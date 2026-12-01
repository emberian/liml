//! The store: named cells of bytes on the machine's disk, and parameter memory.
//!
//! A name is 1 to 200 bytes of `A-Z a-z 0-9 . _ - /`; no component is empty or begins
//! with a dot. Every operation either happens entirely or not at all, across a kill, a loss
//! of power and a full disk, and an operation that reported success is durable.

use crate::fs::{create_atomic, parent, replace_atomic, File, Fs, Mode};
use std::io;

pub const OK: u8 = 0;
/// PUT: the cell existed with the same bytes.
pub const SAME: u8 = 1;
/// PUT: the cell exists with other bytes; nothing changed.
pub const CONFLICT: u8 = 2;
pub const NOT_FOUND: u8 = 3;
/// The disk is full; nothing changed.
pub const NO_SPACE: u8 = 4;
/// The host failed the operation; nothing is known to have changed.
pub const IO: u8 = 5;
pub const BAD_NAME: u8 = 6;

pub fn valid_name(n: &[u8]) -> bool {
    !n.is_empty()
        && n.len() <= 200
        && n.iter().all(|c| c.is_ascii_alphanumeric() || b"._-/".contains(c))
        && n.split(|&c| c == b'/').all(|part| !part.is_empty() && part[0] != b'.')
}

fn status(e: &io::Error) -> u8 {
    match e.kind() {
        io::ErrorKind::StorageFull => NO_SPACE,
        io::ErrorKind::NotFound => NOT_FOUND,
        _ => IO,
    }
}

pub struct Store<S: Fs> {
    fs: S,
    root: String,
    /// distinguishes this process's temporary files
    pid: u32,
    seq: u64,
}

impl<S: Fs> Store<S> {
    pub fn new(fs: S, root: &str, pid: u32) -> Self {
        Store { fs, root: root.into(), pid, seq: 0 }
    }
    fn path(&self, name: &[u8]) -> Option<String> {
        valid_name(name).then(|| format!("{}/{}", self.root, std::str::from_utf8(name).unwrap()))
    }
    fn tmp(&mut self) -> String {
        self.seq += 1;
        format!("{}/.tmp.{}.{}", self.root, self.pid, self.seq)
    }
    /// Creates a cell that never changes. Asking again with the same bytes answers `SAME`.
    pub fn put(&mut self, name: &[u8], bytes: &[u8]) -> u8 {
        let Some(p) = self.path(name) else { return BAD_NAME };
        let tmp = self.tmp();
        let _ = self.fs.mkdir(parent(&p));
        match create_atomic(&self.fs, &p, &tmp, bytes) {
            Ok(true) => OK,
            Ok(false) => {
                let same = self.fs.open(&p, Mode::Read).and_then(|mut f| f.read_all()).map(|b| b == bytes);
                match same {
                    // whoever made it may not have made its name durable yet
                    Ok(true) => self.fs.sync_dir(parent(&p)).map_or(IO, |()| SAME),
                    Ok(false) => CONFLICT,
                    Err(e) => status(&e),
                }
            }
            Err(e) => status(&e),
        }
    }
    /// Sets a cell: afterwards it holds the old bytes or the new, never a mixture.
    pub fn set(&mut self, name: &[u8], bytes: &[u8]) -> u8 {
        let Some(p) = self.path(name) else { return BAD_NAME };
        let tmp = self.tmp();
        let _ = self.fs.mkdir(parent(&p));
        replace_atomic(&self.fs, &p, &tmp, bytes).map_or_else(|e| status(&e), |()| OK)
    }
    /// (status, the cell's whole length, at most `len` bytes from `off`)
    pub fn get(&mut self, name: &[u8], off: u32, len: u32) -> (u8, u32, Vec<u8>) {
        let Some(p) = self.path(name) else { return (BAD_NAME, 0, vec![]) };
        match self.fs.open(&p, Mode::Read).and_then(|mut f| f.read_all()) {
            Ok(b) => {
                let lo = (off as usize).min(b.len());
                let hi = lo.saturating_add(len as usize).min(b.len());
                (OK, b.len() as u32, b[lo..hi].to_vec())
            }
            Err(e) => (status(&e), 0, vec![]),
        }
    }
    pub fn del(&mut self, name: &[u8]) -> u8 {
        let Some(p) = self.path(name) else { return BAD_NAME };
        match self.fs.remove(&p).and_then(|()| self.fs.sync_dir(parent(&p))) {
            Ok(()) => OK,
            Err(e) => status(&e),
        }
    }
    /// The names in one directory (`""` is the top), sorted; a directory ends in `/`.
    pub fn list(&mut self, dir: &[u8]) -> (u8, Vec<String>) {
        let d = if dir.is_empty() {
            self.root.clone()
        } else {
            match self.path(dir) {
                Some(p) => p,
                None => return (BAD_NAME, vec![]),
            }
        };
        match self.fs.list(&d) {
            Ok(mut v) => {
                v.retain(|n| !n.starts_with('.'));
                v.sort();
                (OK, v)
            }
            Err(e) => (status(&e), vec![]),
        }
    }
}

/// Parameter memory: 256 bytes that survive power-off, and the count of starts.
pub struct Pram<S: Fs> {
    fs: S,
    path: String,
    pub boots: u64,
    pub bytes: [u8; 256],
}

impl<S: Fs> Pram<S> {
    /// Reads parameter memory (zeros if there is none) without changing it.
    pub fn load(fs: S, path: &str) -> Self {
        let b = fs.open(path, Mode::Read).and_then(|mut f| f.read_all()).unwrap_or_default();
        let mut p = Pram { fs, path: path.into(), boots: 0, bytes: [0; 256] };
        if b.len() == 264 {
            p.boots = crate::codec::u64le(&b, 0);
            p.bytes.copy_from_slice(&b[8..]);
        }
        p
    }
    fn save(&mut self) -> io::Result<()> {
        let mut b = self.boots.to_le_bytes().to_vec();
        b.extend_from_slice(&self.bytes);
        replace_atomic(&self.fs, &self.path, &format!("{}.tmp", self.path), &b)
    }
    /// Counts a start.
    pub fn boot(&mut self) -> io::Result<u64> {
        self.boots += 1;
        self.save()?;
        Ok(self.boots)
    }
    /// Writes bytes at `off`; those that would fall beyond byte 255 are ignored.
    pub fn write(&mut self, off: u8, data: &[u8]) -> io::Result<()> {
        let old = self.bytes;
        let n = data.len().min(256 - off as usize);
        self.bytes[off as usize..off as usize + n].copy_from_slice(&data[..n]);
        self.save().inspect_err(|_| self.bytes = old)
    }
}
