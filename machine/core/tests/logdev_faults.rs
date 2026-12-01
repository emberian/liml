//! The log device (`logdev`) under injected faults. Machine A writes a log; a replicator
//! reads it through A's device and appends it to a replica through B's device, on a disk
//! that kills the replicator inside any operation, loses power and fills up. Whatever
//! happens:
//!
//!   R1  the replica is a prefix of the source, record for record
//!   R2  a record whose `append` answered APPENDED or SAME is in the replica after any stop
//!   R3  an `append` answers SAME for a record that is there, DIFFERS for other bytes at an
//!       index that is there (and changes nothing), GAP beyond the end (and changes nothing)
//!   R4  when the faults stop the replica becomes the whole source
//!   R5  a log this machine writes itself is never appended to

use g3_core::codec::Rng;
use g3_core::fs::{Crash, MemFs};
use g3_core::log::{records, Log};
use g3_core::logdev::{Logs, APPENDED, DIFFERS, FAILED, GAP, JOURNAL, NOT_A_REPLICA, SAME, SPOOL};

#[derive(Clone, Copy, Default)]
struct Faults {
    kills: bool,
    power: bool,
    full: bool,
    lie: bool,
}

fn on_disk(disk: &MemFs, path: &str) -> Vec<Vec<u8>> {
    disk.peek(path).and_then(|b| records(&b)).unwrap_or_default()
}

fn run(seed: u64, f: Faults) -> Result<(), String> {
    let mut rng = Rng::new(seed ^ 0x10_95);
    let mut disk = MemFs::new(seed);
    let kind = if seed % 2 == 0 { SPOOL } else { JOURNAL };
    let vid = vec![3, seed % 5];
    let (src_path, dst_path) = match kind {
        SPOOL => ("/a/out/3.x.g3s", "/b/out/3.x.g3s"),
        _ => ("/a/j/3.x.g3j", "/b/rj/3.x.g3j"),
    };
    let (src_path, dst_path) =
        (src_path.replace('x', &(seed % 5).to_string()), dst_path.replace('x', &(seed % 5).to_string()));
    // machine A has the vat: its journal exists, so both of its logs are local there
    let afs = disk.process();
    let mut ajournal = Log::open(&afs, &format!("/a/j/3.{}.g3j", seed % 5)).map_err(|e| e.what)?;
    let mut source: Vec<Vec<u8>> = vec![];
    let mut writer = if kind == SPOOL { Some(Log::open(&afs, &src_path).map_err(|e| e.what)?) } else { None };
    let mut acked = 0u64; // records the replicator was told are in the replica
    let mut fs = disk.process();
    let mut a = Logs::new(fs.clone(), "/a");
    let mut b = Logs::new(fs.clone(), "/b");
    disk.set_lying_sync(f.lie, false);
    let check = |disk: &MemFs, source: &[Vec<u8>], acked: u64, when: &str| -> Result<(), String> {
        let rep = on_disk(disk, &dst_path);
        if rep.len() > source.len() || rep[..] != source[..rep.len()] {
            return Err(format!("R1 {when}: the replica is not a prefix of the source"));
        }
        if (rep.len() as u64) < acked {
            return Err(format!("R2 {when}: {acked} records were acknowledged and {} are there", rep.len()));
        }
        Ok(())
    };
    for step in 0..400 {
        match rng.below(100) {
            0..=24 => {
                let n = rng.below(600) as usize;
                let rec = rng.bytes(n);
                let w = writer.as_mut().unwrap_or(&mut ajournal);
                // a full disk refuses the writer; nothing was written
                if w.append(&rec).is_ok() {
                    source.push(rec);
                }
            }
            25..=79 => {
                if fs.is_crashed() {
                    continue;
                }
                // the replicator's step: the next record the replica lacks
                let have = b.count(kind, &vid);
                if a.is_local(&vid) && a.append(kind, &vid, have, b"x") != NOT_A_REPLICA {
                    return Err("R5: appended to a local log".into());
                }
                if let Some(rec) = a.read(kind, &vid, have) {
                    if rec != source[have as usize] {
                        return Err(format!("read {have} is not the source's record"));
                    }
                    match b.append(kind, &vid, have, &rec) {
                        APPENDED => acked = acked.max(have + 1),
                        SAME if !fs.is_crashed() => return Err("R3: a new record answered SAME".into()),
                        FAILED | SAME => {}
                        s => return Err(format!("append of the next record answered {s}")),
                    }
                }
                if fs.is_crashed() || rng.chance(3, 4) {
                    continue;
                }
                let have = b.count(kind, &vid);
                if have > 0 {
                    let i = rng.below(have);
                    let s = b.append(kind, &vid, i, &source[i as usize]);
                    if s != SAME && s != FAILED {
                        return Err(format!("R3: record {i} again did not answer SAME"));
                    }
                    let mut other = source[i as usize].clone();
                    other.push(1);
                    let s = b.append(kind, &vid, i, &other);
                    if s != DIFFERS && s != FAILED {
                        return Err(format!("R3: other bytes at {i} did not answer DIFFERS"));
                    }
                }
                let s = b.append(kind, &vid, have + 1 + rng.below(3), b"beyond");
                if s != GAP && s != FAILED {
                    return Err("R3: an append beyond the end did not answer GAP".into());
                }
            }
            80..=86 if f.kills => fs.crash_in(1 + rng.below(5)),
            87..=91 => {
                if fs.is_crashed() {
                    check(&disk, &source, acked, "after a kill")?;
                    fs = disk.process();
                    a = Logs::new(fs.clone(), "/a");
                    b = Logs::new(fs.clone(), "/b");
                }
            }
            92 if f.power && step > 5 => {
                // every process stops; A's log was synced by its writer, record by record
                disk = disk.recover(Crash::Power);
                disk.set_lying_sync(f.lie, false);
                check(&disk, &source, acked, "after a loss of power")?;
                let afs = disk.process();
                ajournal = Log::open(&afs, &format!("/a/j/3.{}.g3j", seed % 5)).map_err(|e| e.what)?;
                if kind == SPOOL {
                    writer = Some(Log::open(&afs, &src_path).map_err(|e| e.what)?);
                }
                fs = disk.process();
                a = Logs::new(fs.clone(), "/a");
                b = Logs::new(fs.clone(), "/b");
            }
            93..=94 if f.full => disk.set_capacity(Some(disk.used() + rng.below(700))),
            95..=97 => disk.set_capacity(None),
            _ => {}
        }
    }
    disk.set_capacity(None);
    let fs = disk.process();
    let (mut a, mut b) = (Logs::new(fs.clone(), "/a"), Logs::new(fs, "/b"));
    loop {
        let have = b.count(kind, &vid);
        match a.read(kind, &vid, have) {
            Some(rec) => {
                let s = b.append(kind, &vid, have, &rec);
                if s != APPENDED {
                    return Err(format!("the replicator cannot finish: record {have} of {} answered {s}; opening it: {:?}; bytes {:?}", source.len(), Log::open(&disk.process(), &dst_path).err(), disk.peek(&dst_path)));
                }
            }
            None => break,
        }
    }
    if on_disk(&disk, &dst_path) != source {
        return Err("R4: at rest the replica is not the source".into());
    }
    let listed = b.list();
    if !listed.iter().any(|(k, v, local, n)| *k == kind && *v == vid && !*local && *n == source.len() as u64) {
        return Err(format!("the replica is not listed as one: {listed:?}"));
    }
    Ok(())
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
fn power_loss_kills_and_full_disk() {
    all_pass(Faults { kills: true, power: true, full: true, ..Default::default() }, 600);
}
#[test]
fn tooth_lying_sync_is_caught() {
    let caught =
        (0..300).filter(|&s| run(s, Faults { power: true, kills: true, lie: true, ..Default::default() }).is_err()).count();
    assert!(caught > 0, "300 runs on a disk whose sync lies all passed");
}
