//! The multi-vat link (journals `j.<id>`, one spool) under injected faults.
//!
//! Three vats run a deterministic resident on `BoardLink` over a disk that kills a process
//! inside any operation, loses power, and fills up. After the faults stop and the vats are
//! restarted, the disk must be a state of the specification machine `vatSys`:
//!
//!   I1  a journal never holds the same message twice, and every record is a spool message
//!       addressed to that vat, with its bytes
//!   I2  a vat's spool is exactly the outputs of its resident folded over its journal
//!       (so a replay sent nothing twice and nothing different)
//!   I3  every message addressed to a vat is in its journal
//!   I4  every acknowledged message is in the spool, unchanged
//!   I5  a journal is, at every restart, its acknowledged records and at most the one record
//!       whose `jput` was cut short
//!
//! Each property has a tooth: the same run with deduplication off, or on a disk whose
//! `sync` or directory `sync` lies, must be caught.

use g3_core::codec::Rng;
use g3_core::fs::{Crash, Fs, MemFs};
use g3_core::legacy::{inject, parse_spool_name, BoardConfig, BoardLink, VatLink, REC};
use g3_core::oracle::ClusterModel;
use std::collections::BTreeSet;

const VATS: [u8; 3] = [1, 2, 3];
const DIR: &str = "/sys";

/// The resident: a hash of everything consumed, and messages that depend on it.
fn turn(state: &mut u64, rec: &[u8]) -> Vec<Vec<u8>> {
    let mut h = *state ^ 0x9E37_79B9_7F4A_7C15;
    for &b in rec {
        h = (h ^ b as u64).wrapping_mul(0x100_0000_01B3);
    }
    *state = h;
    let ttl = rec[4];
    let mut out = vec![vec![254, (h >> 8) as u8, (h >> 16) as u8]];
    if ttl > 0 {
        for k in 0..1 + (h % 2) {
            let dst = VATS[((h >> (8 * k + 3)) % 3) as usize];
            let mut m = vec![dst, ttl - 1];
            m.extend((0..(h >> 20) % 50).map(|i| (h >> (i % 56)) as u8));
            out.push(m);
        }
    }
    out
}

enum Pc {
    Replay,
    Recv,
    Jput([u8; REC]),
    Emit(Vec<Vec<u8>>, bool),
}

struct Vat {
    id: u8,
    link: BoardLink<MemFs>,
    fs: MemFs,
    state: u64,
    pc: Pc,
    emitted: u64,
    idle: bool,
}

struct World {
    disk: MemFs,
    vats: Vec<Option<Vat>>,
    model: ClusterModel<u8>,
    /// a record whose `jput` was in progress when the vat's process stopped
    pending: [Option<[u8; REC]>; 3],
    pids: u32,
    nodedup: bool,
    user_next: u64,
}

fn journal_on_disk(disk: &MemFs, id: u8) -> Vec<Vec<u8>> {
    let b = disk.peek(&format!("{DIR}/j.{id}")).unwrap_or_default();
    b.chunks_exact(REC).map(|c| c.to_vec()).collect()
}

impl World {
    fn start(&mut self, i: usize) -> Result<(), String> {
        let id = VATS[i];
        self.pids += 1;
        let fs = self.disk.process();
        // I5, before the new process touches the file
        let found = journal_on_disk(&self.disk, id);
        let pending = self.pending[i];
        self.model
            .journal(&id)
            .reopen(&found, pending.as_ref().map(|r| &r[..]))
            .map_err(|e| format!("vat {id}: {e}"))?;
        let cfg = BoardConfig {
            id,
            dir: DIR.into(),
            order_high: self.pids % 2 == 0,
            nodedup: self.nodedup,
            die_at: None,
            pid: self.pids,
        };
        self.vats[i] = match BoardLink::open(fs.clone(), cfg) {
            Ok(link) => {
                self.pending[i] = None;
                Some(Vat { id, link, fs, state: 0, pc: Pc::Replay, emitted: 0, idle: false })
            }
            Err(e) if e.what.contains("no space") => None,
            Err(e) => return Err(format!("vat {id} does not start: {}", e.what)),
        };
        Ok(())
    }

    /// One foreign call of vat `i`. A failed call ends the process.
    fn step(&mut self, i: usize) -> Result<(), String> {
        let Some(v) = self.vats[i].as_mut() else { return Ok(()) };
        v.idle = false;
        let mut a = [0u8; REC];
        let r = match std::mem::replace(&mut v.pc, Pc::Recv) {
            Pc::Replay => v.link.jget(&mut a).map(|()| {
                v.pc = if a[0] == 0 { Pc::Recv } else { Pc::Emit(turn(&mut v.state, &a), true) };
            }),
            Pc::Recv => v.link.recv(&mut a).map(|got| {
                if got {
                    a[0] = 1;
                    v.pc = Pc::Jput(a);
                } else {
                    v.idle = true;
                }
            }),
            Pc::Jput(rec) => match v.link.jput(&rec) {
                Ok(()) => {
                    self.model.journal(&v.id).jput(&rec);
                    v.pc = Pc::Emit(turn(&mut v.state, &rec), false);
                    Ok(())
                }
                Err(e) => {
                    self.pending[i] = Some(rec);
                    Err(e)
                }
            },
            Pc::Emit(mut q, replay) => {
                if q.is_empty() {
                    v.pc = if replay { Pc::Replay } else { Pc::Recv };
                    Ok(())
                } else {
                    let m = q.remove(0);
                    let n = v.emitted;
                    v.emitted += 1;
                    let r = v.link.emit(&m);
                    if r.is_ok() && !self.nodedup {
                        self.model.emitted(&v.id, n, &m)?;
                    }
                    v.pc = Pc::Emit(q, replay);
                    r
                }
            }
        };
        if let Err(e) = r {
            if e.code == 6 || !(v_crashed(&self.vats[i]) || e.what.contains("no space")) {
                return Err(format!("vat {}: stopped with no fault injected: {} (exit {})", VATS[i], e.what, e.code));
            }
            self.vats[i] = None;
        }
        Ok(())
    }

    fn inject(&mut self, rng: &mut Rng, kill: bool) -> Result<(), String> {
        let fs = self.disk.process();
        if kill {
            fs.crash_in(1 + rng.below(6));
        }
        let mut m = vec![VATS[rng.below(3) as usize], rng.below(4) as u8];
        let n = rng.below(40) as usize;
        m.extend(rng.bytes(n));
        self.pids += 1;
        if let Ok(i) = inject(&fs, DIR, self.pids, &mut self.user_next, &m) {
            self.model.emitted(&255, i, &m)?;
        }
        Ok(())
    }

    fn power_loss(&mut self) -> Result<(), String> {
        // a vat stopped by the power loss while inside `jput` leaves that record pending
        for (i, v) in self.vats.iter_mut().enumerate() {
            *v = None;
            let _ = i;
        }
        self.disk = self.disk.recover(Crash::Power);
        self.user_next = 0;
        for i in 0..3 {
            self.start(i)?;
        }
        Ok(())
    }

    fn check(&self) -> Result<(), String> {
        let spool: std::collections::BTreeMap<(u8, u16), Vec<u8>> = self
            .disk
            .list(&format!("{DIR}/spool"))
            .unwrap()
            .iter()
            .filter_map(|n| parse_spool_name(n).map(|k| (k, self.disk.peek(&format!("{DIR}/spool/{n}")).unwrap())))
            .collect();
        for (k, m) in &self.model.spool {
            // I4
            if spool.get(&(k.0, k.1 as u16)) != Some(m) {
                return Err(format!("I4: acknowledged message {k:?} is not in the spool as sent"));
            }
        }
        let mut consumed = BTreeSet::new();
        for id in VATS {
            let j = journal_on_disk(&self.disk, id);
            let mut state = 0;
            let mut outs = vec![];
            for r in &j {
                let k = (r[1], r[2] as u16 + 256 * r[3] as u16);
                if !consumed.insert(k) {
                    return Err(format!("I1: message {k:?} is in a journal twice"));
                }
                let Some(m) = spool.get(&k) else {
                    return Err(format!("I1: vat {id} consumed {k:?}, which no spool file holds"));
                };
                let mut want = [0u8; REC];
                want[0] = 1;
                want[1] = k.0;
                want[2] = r[2];
                want[3] = r[3];
                want[4..4 + m.len() - 1].copy_from_slice(&m[1..]);
                if m[0] != id || r[..] != want[..] {
                    return Err(format!("I1: vat {id}'s record of {k:?} is not that message"));
                }
                outs.extend(turn(&mut state, r));
            }
            let mine: Vec<&Vec<u8>> = spool.range((id, 0)..=(id, u16::MAX)).map(|(_, m)| m).collect();
            let idx: Vec<u16> = spool.range((id, 0)..=(id, u16::MAX)).map(|(k, _)| k.1).collect();
            if idx != (0..idx.len() as u16).collect::<Vec<_>>()
                || mine.len() != outs.len()
                || mine.iter().zip(&outs).any(|(a, b)| *a != b)
            {
                return Err(format!(
                    "I2: vat {id}'s spool ({} messages) is not its resident's outputs ({})",
                    mine.len(),
                    outs.len()
                ));
            }
        }
        for (k, m) in &spool {
            if VATS.contains(&m[0]) && !consumed.contains(k) {
                return Err(format!("I3: message {k:?} to vat {} was never consumed", m[0]));
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct Faults {
    kills: bool,
    power: bool,
    full: bool,
    nodedup: bool,
    lie_files: bool,
    lie_dirs: bool,
}

fn run(seed: u64, f: Faults) -> Result<(), String> {
    let mut rng = Rng::new(seed);
    let disk = MemFs::new(seed);
    disk.set_lying_sync(f.lie_files, f.lie_dirs);
    let mut w = World {
        disk,
        vats: vec![None, None, None],
        model: ClusterModel::default(),
        pending: [None; 3],
        pids: 0,
        nodedup: f.nodedup,
        user_next: 0,
    };
    for i in 0..3 {
        w.start(i)?;
    }
    for _ in 0..600 {
        match rng.below(100) {
            0..=69 => w.step(rng.below(3) as usize)?,
            70..=77 => {
                let kill = f.kills && rng.chance(1, 3);
                w.inject(&mut rng, kill)?
            }
            78..=83 if f.kills => {
                if let Some(v) = &w.vats[rng.below(3) as usize] {
                    v.fs.crash_in(1 + rng.below(6));
                }
            }
            84..=89 => {
                let i = rng.below(3) as usize;
                if w.vats[i].is_none() {
                    w.start(i)?;
                }
            }
            90 if f.power => w.power_loss()?,
            91..=92 if f.full => w.disk.set_capacity(Some(w.disk.used() + rng.below(200))),
            93..=95 => w.disk.set_capacity(None),
            _ => {}
        }
    }
    // the faults stop; everything is restarted and runs until nothing is deliverable
    w.disk.set_capacity(None);
    for i in 0..3 {
        if w.vats[i].is_none() {
            w.start(i)?;
        }
    }
    for round in 0.. {
        if round > 100_000 {
            return Err("the system does not come to rest".into());
        }
        // a kill armed earlier may still fall due: the vat is started again
        if w.vats[round % 3].is_none() {
            w.start(round % 3)?;
        }
        w.step(round % 3)?;
        if w.vats.iter().any(|v| v.is_none()) {
            continue;
        }
        if w.vats.iter().all(|v| v.as_ref().unwrap().idle) {
            break;
        }
    }
    w.check()
}

const NONE: Faults =
    Faults { kills: false, power: false, full: false, nodedup: false, lie_files: false, lie_dirs: false };

fn all_pass(f: Faults, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run(seed, f) {
            panic!("seed {seed}: {e}");
        }
    }
}
/// A tooth: the broken variant must be caught for some seed.
fn some_fail(f: Faults, seeds: u64, want: &str) {
    let found: Vec<String> = (0..seeds).filter_map(|s| run(s, f).err()).collect();
    assert!(!found.is_empty(), "tooth missing: {seeds} runs of a broken machine passed");
    assert!(found.iter().any(|e| e.contains(want)), "caught, but not as {want}: {:?}", &found[..found.len().min(3)]);
}

#[test]
fn no_faults() {
    all_pass(NONE, 100);
}
#[test]
fn kill_inside_any_operation() {
    all_pass(Faults { kills: true, ..NONE }, 400);
}
#[test]
fn full_disk() {
    all_pass(Faults { full: true, ..NONE }, 300);
}
#[test]
fn power_loss_kills_and_full_disk() {
    all_pass(Faults { kills: true, power: true, full: true, ..NONE }, 600);
}
#[test]
fn tooth_no_deduplication_is_caught() {
    some_fail(Faults { kills: true, nodedup: true, ..NONE }, 60, "I2");
}
#[test]
fn tooth_lying_file_sync_is_caught() {
    some_fail(Faults { power: true, lie_files: true, ..NONE }, 200, "journal after a stop");
}
#[test]
fn tooth_lying_directory_sync_is_caught() {
    some_fail(Faults { kills: true, power: true, lie_dirs: true, ..NONE }, 400, "");
}

fn v_crashed(v: &Option<Vat>) -> bool {
    v.as_ref().is_some_and(|v| v.fs.is_crashed())
}
