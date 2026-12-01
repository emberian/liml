//! The log device (port 10): the machine's journals and spools as numbered records, and
//! replicas of other machines' logs (design/MACHINE.md section 12a, design/NETSTORE.md).
//!
//! ```text
//! $G3_DIR/j/<vid>.g3j     kind 0, local: the journal a vat of this machine writes
//! $G3_DIR/rj/<vid>.g3j    kind 0, replica: a copy of a journal written on another machine
//! $G3_DIR/out/<vid>.g3s   kind 1: a spool; local if this machine has that vat's journal
//! ```
//!
//! A local log has one writer, the vat's process; this device only reads it. A replica has
//! one writer, this device; `append` gives it record `index` and nothing else, so it is at
//! every moment a prefix of whatever sequence its one caller hands over, and handing over
//! the same record twice changes nothing. A replica spool is read by the vat link like any
//! spool: a message arriving from another machine is delivered, once, by (sender, index).
//!
//! The device moves bytes and compares them. It does not hash, choose what to copy, or know
//! what a peer is: those are the software's.

use crate::codec::{parse_vid, vid_name, Vid};
use crate::fs::{File, Fs, Mode};
use crate::log::{read_at, Log, MAGIC};
use std::collections::BTreeMap;

pub const JOURNAL: u8 = 0;
pub const SPOOL: u8 = 1;

/// `append`: the record is now in the replica, durably
pub const APPENDED: u8 = 0;
/// `append`: it was there with these bytes
pub const SAME: u8 = 1;
/// `append`: record `index` is there with other bytes; nothing changed
pub const DIFFERS: u8 = 2;
/// `append`: the replica is shorter than `index`; nothing changed
pub const GAP: u8 = 3;
/// the host failed (a full disk is this); the record is not in the replica
pub const FAILED: u8 = 4;
/// `append` to a log this machine writes itself, or to the world's spool
pub const NOT_A_REPLICA: u8 = 6;
/// `read`: no such record (yet)
pub const NO_RECORD: u8 = 3;

/// A reader's index of a log some process is appending to.
struct Reader<F: File> {
    f: F,
    /// offs[i] is where record i starts; the last element is where the next will
    offs: Vec<u64>,
    synced: u64,
}

impl<F: File> Reader<F> {
    fn open<S: Fs<F = F>>(fs: &S, path: &str) -> Option<Self> {
        let mut f = fs.open(path, Mode::Read).ok()?;
        let mut m = [0u8; 8];
        f.read_exact_at(0, &mut m).ok()?;
        (m == MAGIC).then_some(Reader { f, offs: vec![8], synced: 8 })
    }
    /// Takes in the whole records the writer has added.
    fn refresh(&mut self) {
        let Ok(len) = self.f.len() else { return };
        while let Ok(Some((_, next))) = read_at(&mut self.f, *self.offs.last().unwrap(), len) {
            self.offs.push(next);
        }
    }
    fn count(&self) -> u64 {
        self.offs.len() as u64 - 1
    }
    /// Record `i`, durable: a record handed to another machine must not be one a loss of
    /// power here could still take back.
    fn read(&mut self, i: u64) -> Option<Vec<u8>> {
        if i >= self.count() {
            self.refresh();
        }
        if i >= self.count() {
            return None;
        }
        let end = self.offs[i as usize + 1];
        if end > self.synced {
            self.f.sync().ok()?;
            self.synced = *self.offs.last().unwrap();
        }
        read_at(&mut self.f, self.offs[i as usize], end).ok()?.map(|(b, _)| b)
    }
}

pub struct Logs<S: Fs> {
    fs: S,
    dir: String,
    readers: BTreeMap<(u8, Vid), Reader<S::F>>,
    writers: BTreeMap<(u8, Vid), Log<S::F>>,
}

impl<S: Fs> Logs<S> {
    pub fn new(fs: S, dir: &str) -> Self {
        Logs { fs, dir: dir.into(), readers: BTreeMap::new(), writers: BTreeMap::new() }
    }
    /// True if this machine has the journal of `vid`: its vat runs, or ran, here.
    pub fn is_local(&self, vid: &[u64]) -> bool {
        vid.is_empty() || self.fs.exists(&format!("{}/j/{}.g3j", self.dir, vid_name(vid)))
    }
    fn path(&self, kind: u8, vid: &[u64]) -> Option<String> {
        let n = vid_name(vid);
        match kind {
            JOURNAL if vid.is_empty() => None,
            JOURNAL if self.is_local(vid) => Some(format!("{}/j/{n}.g3j", self.dir)),
            JOURNAL => Some(format!("{}/rj/{n}.g3j", self.dir)),
            SPOOL => Some(format!("{}/out/{n}.g3s", self.dir)),
            _ => None,
        }
    }
    fn reader(&mut self, kind: u8, vid: &[u64]) -> Option<&mut Reader<S::F>> {
        let k = (kind, vid.to_vec());
        if !self.readers.contains_key(&k) {
            let r = Reader::open(&self.fs, &self.path(kind, vid)?)?;
            self.readers.insert(k.clone(), r);
        }
        self.readers.get_mut(&k)
    }
    /// The number of whole records the log holds now; 0 if there is no such log.
    pub fn count(&mut self, kind: u8, vid: &[u64]) -> u64 {
        match self.reader(kind, vid) {
            Some(r) => {
                r.refresh();
                r.count()
            }
            None => 0,
        }
    }
    pub fn read(&mut self, kind: u8, vid: &[u64], index: u64) -> Option<Vec<u8>> {
        self.reader(kind, vid)?.read(index)
    }
    /// Every log of the machine: kind, vat, whether it is local, how many records.
    pub fn list(&mut self) -> Vec<(u8, Vid, bool, u64)> {
        let mut out = vec![];
        for (sub, ext, kind) in [("j", ".g3j", JOURNAL), ("rj", ".g3j", JOURNAL), ("out", ".g3s", SPOOL)] {
            for name in self.fs.list(&format!("{}/{sub}", self.dir)).unwrap_or_default() {
                let Some(v) = name.strip_suffix(ext).and_then(parse_vid) else { continue };
                if kind == JOURNAL && (sub == "rj") == self.is_local(&v) {
                    continue; // a replica journal of a vat that is local now is not the journal
                }
                let n = self.count(kind, &v);
                out.push((kind, v.clone(), self.is_local(&v), n));
            }
        }
        out.sort();
        out
    }
    /// Gives a replica its record `index`. See the status constants.
    pub fn append(&mut self, kind: u8, vid: &[u64], index: u64, bytes: &[u8]) -> u8 {
        if self.is_local(vid) {
            return NOT_A_REPLICA;
        }
        let Some(path) = self.path(kind, vid) else { return NOT_A_REPLICA };
        let k = (kind, vid.to_vec());
        if !self.writers.contains_key(&k) {
            match Log::open(&self.fs, &path) {
                Ok(l) => self.writers.insert(k.clone(), l),
                Err(_) => return FAILED,
            };
        }
        let have = self.writers[&k].count();
        if index > have {
            return GAP;
        }
        if index < have {
            return match self.read(kind, vid, index) {
                Some(old) if old == bytes => SAME,
                Some(_) => DIFFERS,
                None => FAILED,
            };
        }
        match self.writers.get_mut(&k).unwrap().append(bytes) {
            Ok(()) => APPENDED,
            Err(_) => {
                // the writer's view of the file may be stale: open it again next time
                self.writers.remove(&k);
                FAILED
            }
        }
    }
}
