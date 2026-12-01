//! The machine's vat link (logs `j/<vid>.g3j`, `out/<vid>.g3s`) under injected faults: the
//! properties of `board_faults.rs`, for records of any length and vat identifiers that are
//! paths. Three vats run a deterministic resident over a disk that kills a process inside
//! any operation, loses power and fills up; when the faults stop, the disk must be a replay
//! of its logs:
//!
//!   I1  no journal acknowledges a message twice; every delivery record is a spool message
//!       addressed to that vat, with its bytes
//!   I2  a vat's spool is exactly its resident's outputs folded over its journal
//!   I3  every message addressed to a vat is acknowledged
//!   I4  every acknowledged emit and injection is in the spool, unchanged
//!   I5  a journal is, at every restart, its acknowledged records and at most the one whose
//!       `jput` was cut short

use g3_core::codec::{enc_vid, Rng, Vid};
use g3_core::fs::{Crash, MemFs};
use g3_core::log::records;
use g3_core::oracle::ClusterModel;
use g3_core::wide::{frame_dest, inject, journal_path, parse_delivery, spool_path, WideConfig, WideLink};
use std::collections::BTreeSet;

const DIR: &str = "/m";
fn vats() -> [Vid; 3] {
    [vec![0], vec![1], vec![0, 300]]
}

fn turn(state: &mut u64, rec: &[u8]) -> Vec<Vec<u8>> {
    let mut h = *state ^ 0x9E37_79B9_7F4A_7C15;
    for &b in rec {
        h = (h ^ b as u64).wrapping_mul(0x100_0000_01B3);
    }
    *state = h;
    let (_, _, at) = parse_delivery(rec).unwrap();
    let frame = &rec[at..];
    let mut p = 0;
    g3_core::codec::dec_vid(frame, &mut p).unwrap();
    let ttl = frame[p];
    // one frame to the world, of a length that varies a lot
    let mut out = vec![vec![0u8, (h >> 8) as u8]];
    out[0].extend((0..(h >> 30) % 700).map(|i| (h >> (i % 56)) as u8));
    if ttl > 0 {
        for k in 0..1 + (h % 2) {
            let mut m = vec![];
            enc_vid(&vats()[((h >> (8 * k + 3)) % 3) as usize], &mut m);
            m.push(ttl - 1);
            m.extend((0..(h >> 20) % 90).map(|i| (h >> (i % 56)) as u8));
            out.push(m);
        }
    }
    out
}

enum Pc {
    Replay,
    Recv,
    Jput(Vec<u8>),
    Emit(Vec<Vec<u8>>, bool),
}
struct Vat {
    link: WideLink<MemFs>,
    fs: MemFs,
    state: u64,
    pc: Pc,
    emitted: u64,
    idle: bool,
}
struct World {
    disk: MemFs,
    vats: Vec<Option<Vat>>,
    model: ClusterModel<Vid>,
    pending: [Option<Vec<u8>>; 3],
    starts: u64,
}

fn log_on_disk(disk: &MemFs, path: &str) -> Vec<Vec<u8>> {
    disk.peek(path).and_then(|b| records(&b)).unwrap_or_default()
}

impl World {
    fn start(&mut self, i: usize) -> Result<(), String> {
        let id = vats()[i].clone();
        self.starts += 1;
        let found = log_on_disk(&self.disk, &journal_path(DIR, &id));
        self.model.journal(&id).reopen(&found, self.pending[i].as_deref()).map_err(|e| format!("vat {id:?}: {e}"))?;
        let fs = self.disk.process();
        let cfg = WideConfig { dir: DIR.into(), vat: id.clone(), order_high: self.starts % 2 == 0 };
        self.vats[i] = match WideLink::open(fs.clone(), cfg) {
            Ok(link) => {
                self.pending[i] = None;
                Some(Vat { link, fs, state: 0, pc: Pc::Replay, emitted: 0, idle: false })
            }
            Err(e) if e.what.contains("no space") => None,
            Err(e) => return Err(format!("vat {id:?} does not start: {}", e.what)),
        };
        Ok(())
    }
    fn step(&mut self, i: usize) -> Result<(), String> {
        let id = vats()[i].clone();
        let Some(v) = self.vats[i].as_mut() else { return Ok(()) };
        v.idle = false;
        let r = match std::mem::replace(&mut v.pc, Pc::Recv) {
            Pc::Replay => v.link.jget().map(|r| {
                v.pc = match r {
                    None => Pc::Recv,
                    Some(r) => Pc::Emit(turn(&mut v.state, &r), true),
                }
            }),
            Pc::Recv => v.link.recv().map(|r| match r {
                Some(r) => v.pc = Pc::Jput(r),
                None => v.idle = true,
            }),
            Pc::Jput(rec) => match v.link.jput(&rec) {
                Ok(()) => {
                    self.model.journal(&id).jput(&rec);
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
                    if r.is_ok() {
                        self.model.emitted(&id, n, &m)?;
                    }
                    v.pc = Pc::Emit(q, replay);
                    r
                }
            }
        };
        if let Err(e) = r {
            if e.code == 6 || !(v.fs.is_crashed() || e.what.contains("no space")) {
                return Err(format!("vat {id:?}: stopped with no fault injected: {} (exit {})", e.what, e.code));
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
        let mut m = vec![];
        enc_vid(&vats()[rng.below(3) as usize], &mut m);
        m.push(rng.below(4) as u8);
        let n = rng.below(3000) as usize;
        m.extend(rng.bytes(n));
        if let Ok(i) = inject(&fs, DIR, &m) {
            self.model.emitted(&vec![], i, &m)?;
        }
        Ok(())
    }
    fn power_loss(&mut self) -> Result<(), String> {
        self.vats.iter_mut().for_each(|v| *v = None);
        self.disk = self.disk.recover(Crash::Power);
        (0..3).try_for_each(|i| self.start(i))
    }
    fn check(&self) -> Result<(), String> {
        let spool = |v: &Vid| log_on_disk(&self.disk, &spool_path(DIR, v));
        for ((v, n), m) in &self.model.spool {
            if spool(v).get(*n as usize) != Some(m) {
                return Err(format!("I4: acknowledged message ({v:?},{n}) is not in the spool as sent"));
            }
        }
        let mut consumed = BTreeSet::new();
        for id in vats() {
            let mut state = 0;
            let mut outs = vec![];
            for r in log_on_disk(&self.disk, &journal_path(DIR, &id)) {
                let (s, i, at) = parse_delivery(&r).ok_or("I1: a journal record is not a delivery")?;
                if !consumed.insert((s.clone(), i)) {
                    return Err(format!("I1: message ({s:?},{i}) is acknowledged twice"));
                }
                match spool(&s).get(i as usize) {
                    Some(m) if m[..] == r[at..] && frame_dest(m).as_ref() == Some(&id) => {}
                    _ => {
                        return Err(format!(
                            "I1: vat {id:?} consumed ({s:?},{i}), which the spool does not hold as recorded"
                        ))
                    }
                }
                outs.extend(turn(&mut state, &r));
            }
            if spool(&id) != outs {
                return Err(format!(
                    "I2: vat {id:?}'s spool ({} frames) is not its resident's outputs ({})",
                    spool(&id).len(),
                    outs.len()
                ));
            }
        }
        for s in vats().iter().chain([&vec![]]) {
            for (i, m) in spool(s).iter().enumerate() {
                let d = frame_dest(m).unwrap();
                if vats().contains(&d) && !consumed.contains(&(s.clone(), i as u64)) {
                    return Err(format!("I3: message ({s:?},{i}) to {d:?} was never consumed"));
                }
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Default)]
struct Faults {
    kills: bool,
    power: bool,
    full: bool,
    lie_files: bool,
}

fn run(seed: u64, f: Faults) -> Result<(), String> {
    let mut rng = Rng::new(seed);
    let disk = MemFs::new(seed);
    disk.set_lying_sync(f.lie_files, false);
    let mut w = World {
        disk,
        vats: vec![None, None, None],
        model: ClusterModel::default(),
        pending: [None, None, None],
        starts: 0,
    };
    (0..3).try_for_each(|i| w.start(i))?;
    for _ in 0..500 {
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
            91..=92 if f.full => w.disk.set_capacity(Some(w.disk.used() + rng.below(900))),
            93..=95 => w.disk.set_capacity(None),
            _ => {}
        }
    }
    w.disk.set_capacity(None);
    for round in 0.. {
        if round > 200_000 {
            return Err("the system does not come to rest".into());
        }
        if w.vats[round % 3].is_none() {
            w.start(round % 3)?;
        }
        w.step(round % 3)?;
        if w.vats.iter().all(|v| v.as_ref().is_some_and(|v| v.idle)) {
            break;
        }
    }
    w.check()
}

fn all_pass(f: Faults, seeds: u64) {
    for seed in 0..seeds {
        if let Err(e) = run(seed, f) {
            panic!("seed {seed}: {e}");
        }
    }
}

#[test]
fn no_faults() {
    all_pass(Faults::default(), 100);
}
#[test]
fn kill_inside_any_operation() {
    all_pass(Faults { kills: true, ..Default::default() }, 400);
}
#[test]
fn full_disk() {
    all_pass(Faults { full: true, ..Default::default() }, 300);
}
#[test]
fn power_loss_kills_and_full_disk() {
    all_pass(Faults { kills: true, power: true, full: true, ..Default::default() }, 600);
}
#[test]
fn tooth_lying_sync_is_caught() {
    let caught = (0..200)
        .filter(|&s| run(s, Faults { power: true, kills: true, lie_files: true, ..Default::default() }).is_err())
        .count();
    assert!(caught > 0, "200 runs on a disk whose sync lies all passed");
}
