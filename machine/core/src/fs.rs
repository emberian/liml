//! The file system the storage devices are written against, twice: the host's, and one
//! in memory that loses power, kills the process in the middle of an operation, fills up
//! and returns errors on request. The devices are the same code over either.

use crate::codec::Rng;
use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::sync::{Arc, Mutex};

/// Why a machine process stops. The codes are the ones the C shims used.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Exit {
    pub code: i32,
    pub what: String,
}
impl Exit {
    pub fn new(code: i32, what: impl Into<String>) -> Exit {
        Exit { code, what: what.into() }
    }
    /// 4: the host failed an operation the device cannot do without.
    pub fn io(what: &str, e: io::Error) -> Exit {
        Exit::new(4, format!("{what}: {e}"))
    }
    /// 5: the program broke the calling convention.
    pub fn proto(what: &str) -> Exit {
        Exit::new(5, what)
    }
}
pub type R<T> = Result<T, Exit>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Read,
    /// read and write, created empty if absent
    ReadWrite,
    /// write, created or emptied
    Truncate,
}

pub trait File {
    fn len(&mut self) -> io::Result<u64>;
    fn read_at(&mut self, off: u64, buf: &mut [u8]) -> io::Result<usize>;
    fn write_at(&mut self, off: u64, buf: &[u8]) -> io::Result<usize>;
    fn set_len(&mut self, len: u64) -> io::Result<()>;
    /// On return the file's bytes are as durable as the file system was asked to make them.
    fn sync(&mut self) -> io::Result<()>;

    fn read_exact_at(&mut self, mut off: u64, mut buf: &mut [u8]) -> io::Result<()> {
        while !buf.is_empty() {
            let n = self.read_at(off, buf)?;
            if n == 0 {
                return Err(io::ErrorKind::UnexpectedEof.into());
            }
            off += n as u64;
            buf = &mut buf[n..];
        }
        Ok(())
    }
    fn write_all_at(&mut self, mut off: u64, mut buf: &[u8]) -> io::Result<()> {
        while !buf.is_empty() {
            let n = self.write_at(off, buf)?;
            if n == 0 {
                return Err(io::ErrorKind::WriteZero.into());
            }
            off += n as u64;
            buf = &buf[n..];
        }
        Ok(())
    }
    fn read_all(&mut self) -> io::Result<Vec<u8>> {
        let n = self.len()? as usize;
        let mut v = vec![0; n];
        let mut got = 0;
        while got < n {
            let k = self.read_at(got as u64, &mut v[got..])?;
            if k == 0 {
                break;
            }
            got += k;
        }
        v.truncate(got);
        Ok(v)
    }
}

pub trait Fs: Clone {
    type F: File;
    fn open(&self, path: &str, mode: Mode) -> io::Result<Self::F>;
    /// A second name for a file; `AlreadyExists` if `to` is taken. This is how a file appears atomically.
    fn link(&self, from: &str, to: &str) -> io::Result<()>;
    /// Replaces `to` atomically.
    fn rename(&self, from: &str, to: &str) -> io::Result<()>;
    fn remove(&self, path: &str) -> io::Result<()>;
    fn exists(&self, path: &str) -> bool;
    /// Makes the directory and its parents; no error if it is there.
    fn mkdir(&self, path: &str) -> io::Result<()>;
    /// The names in a directory, in no order.
    fn list(&self, dir: &str) -> io::Result<Vec<String>>;
    /// Makes the names in a directory durable.
    fn sync_dir(&self, dir: &str) -> io::Result<()>;
}

pub fn parent(path: &str) -> &str {
    match path.rfind('/') {
        Some(0) => "/",
        Some(i) => &path[..i],
        None => ".",
    }
}

/// Writes `bytes` under a temporary name, makes them durable, then links them at `path`.
/// `Ok(false)`: `path` existed and nothing changed.
pub fn create_atomic<S: Fs>(fs: &S, path: &str, tmp: &str, bytes: &[u8]) -> io::Result<bool> {
    let w = (|| {
        let mut f = fs.open(tmp, Mode::Truncate)?;
        f.write_all_at(0, bytes)?;
        f.sync()
    })();
    if let Err(e) = w {
        let _ = fs.remove(tmp);
        return Err(e);
    }
    let made = match fs.link(tmp, path) {
        Ok(()) => true,
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => false,
        Err(e) => {
            let _ = fs.remove(tmp);
            return Err(e);
        }
    };
    let _ = fs.remove(tmp);
    if made {
        fs.sync_dir(parent(path))?;
    }
    Ok(made)
}

/// Replaces the file at `path` with `bytes`: after a crash the file holds the old bytes or the new.
pub fn replace_atomic<S: Fs>(fs: &S, path: &str, tmp: &str, bytes: &[u8]) -> io::Result<()> {
    let w = (|| {
        let mut f = fs.open(tmp, Mode::Truncate)?;
        f.write_all_at(0, bytes)?;
        f.sync()?;
        fs.rename(tmp, path)
    })();
    if let Err(e) = w {
        let _ = fs.remove(tmp);
        return Err(e);
    }
    fs.sync_dir(parent(path))
}

// ---------------------------------------------------------------- the host's

/// How durable `sync` is. See design/MACHINE.md, "Durability".
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Durability {
    /// Survives loss of power: the drive is told to flush (`F_FULLFSYNC` on macOS).
    Power,
    /// `fsync(2)`: what the C shims did. Survives a crash of the operating system; on macOS not
    /// necessarily a loss of power.
    Os,
    /// Nothing is flushed: survives the death of the process only.
    Process,
}

#[derive(Clone, Copy, Debug)]
pub struct RealFs {
    pub durability: Durability,
}

pub struct RealFile {
    f: std::fs::File,
    durability: Durability,
}

extern "C" {
    fn fsync(fd: std::os::raw::c_int) -> std::os::raw::c_int;
}

fn sync_file(f: &std::fs::File, d: Durability) -> io::Result<()> {
    use std::os::fd::AsRawFd;
    match d {
        Durability::Power => f.sync_all(),
        Durability::Os => {
            if unsafe { fsync(f.as_raw_fd()) } < 0 {
                Err(io::Error::last_os_error())
            } else {
                Ok(())
            }
        }
        Durability::Process => Ok(()),
    }
}

impl File for RealFile {
    fn len(&mut self) -> io::Result<u64> {
        Ok(self.f.metadata()?.len())
    }
    fn read_at(&mut self, off: u64, buf: &mut [u8]) -> io::Result<usize> {
        std::os::unix::fs::FileExt::read_at(&self.f, buf, off)
    }
    fn write_at(&mut self, off: u64, buf: &[u8]) -> io::Result<usize> {
        std::os::unix::fs::FileExt::write_at(&self.f, buf, off)
    }
    fn set_len(&mut self, len: u64) -> io::Result<()> {
        self.f.set_len(len)
    }
    fn sync(&mut self) -> io::Result<()> {
        sync_file(&self.f, self.durability)
    }
}

impl Fs for RealFs {
    type F = RealFile;
    fn open(&self, path: &str, mode: Mode) -> io::Result<RealFile> {
        let mut o = std::fs::OpenOptions::new();
        match mode {
            Mode::Read => o.read(true),
            Mode::ReadWrite => o.read(true).write(true).create(true),
            Mode::Truncate => o.write(true).create(true).truncate(true),
        };
        Ok(RealFile { f: o.open(path)?, durability: self.durability })
    }
    fn link(&self, from: &str, to: &str) -> io::Result<()> {
        std::fs::hard_link(from, to)
    }
    fn rename(&self, from: &str, to: &str) -> io::Result<()> {
        std::fs::rename(from, to)
    }
    fn remove(&self, path: &str) -> io::Result<()> {
        std::fs::remove_file(path)
    }
    fn exists(&self, path: &str) -> bool {
        std::fs::symlink_metadata(path).is_ok()
    }
    fn mkdir(&self, path: &str) -> io::Result<()> {
        std::fs::create_dir_all(path)
    }
    fn list(&self, dir: &str) -> io::Result<Vec<String>> {
        let mut v = vec![];
        for e in std::fs::read_dir(dir)? {
            if let Ok(s) = e?.file_name().into_string() {
                v.push(s);
            }
        }
        Ok(v)
    }
    fn sync_dir(&self, dir: &str) -> io::Result<()> {
        if self.durability == Durability::Process {
            return Ok(());
        }
        sync_file(&std::fs::File::open(dir)?, self.durability)
    }
}

// ---------------------------------------------------------------- the one that fails

/// What kind of stop `MemFs::recover` models.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Crash {
    /// Every process is killed: every completed write is kept.
    Kill,
    /// Loss of power: what was not synced is kept, lost or torn, file by file and name by name.
    Power,
}

#[derive(Clone, Default)]
struct Node {
    data: Vec<u8>,
    durable: Vec<u8>,
}

struct Disk {
    nodes: Vec<Node>,
    names: BTreeMap<String, usize>,
    durable_names: BTreeMap<String, usize>,
    dirs: BTreeSet<String>,
    capacity: Option<u64>,
    rng: Rng,
    /// `sync` (0) and `sync_dir` (1) do nothing: teeth for the durability tests
    lying: [bool; 2],
}

#[derive(Default)]
struct Proc {
    ops: u64,
    crash_at: Option<u64>,
    eio_at: Option<u64>,
    crashed: bool,
}

/// An in-memory disk with a durable and a volatile state, seen through a process that can
/// be killed inside any operation. Clones are the same process; `process()` is another
/// process on the same disk.
#[derive(Clone)]
pub struct MemFs {
    disk: Arc<Mutex<Disk>>,
    proc: Arc<Mutex<Proc>>,
}

pub struct MemFile {
    fs: MemFs,
    node: usize,
    writable: bool,
}

fn crashed() -> io::Error {
    io::Error::new(io::ErrorKind::Other, "crashed")
}
fn full() -> io::Error {
    io::Error::new(io::ErrorKind::StorageFull, "no space left on device")
}

impl Disk {
    fn used(&self) -> u64 {
        self.nodes.iter().map(|n| n.data.len() as u64).sum()
    }
    fn room(&self) -> u64 {
        match self.capacity {
            Some(c) => c.saturating_sub(self.used()),
            None => u64::MAX,
        }
    }
}

impl MemFs {
    pub fn new(seed: u64) -> MemFs {
        MemFs {
            disk: Arc::new(Mutex::new(Disk {
                nodes: vec![],
                names: BTreeMap::new(),
                durable_names: BTreeMap::new(),
                dirs: BTreeSet::new(),
                capacity: None,
                rng: Rng::new(seed),
                lying: [false; 2],
            })),
            proc: Arc::default(),
        }
    }
    /// Another process on the same disk.
    pub fn process(&self) -> MemFs {
        MemFs { disk: self.disk.clone(), proc: Arc::default() }
    }
    /// Counts one mutating operation of this process. `Ok(true)`: the process dies inside it.
    fn tick(&self) -> io::Result<bool> {
        let mut p = self.proc.lock().unwrap();
        if p.crashed {
            return Err(crashed());
        }
        p.ops += 1;
        if p.eio_at == Some(p.ops) {
            return Err(io::Error::new(io::ErrorKind::Other, "injected input/output error"));
        }
        if p.crash_at == Some(p.ops) {
            p.crashed = true;
            return Ok(true);
        }
        Ok(false)
    }
    fn alive(&self) -> io::Result<()> {
        if self.proc.lock().unwrap().crashed {
            Err(crashed())
        } else {
            Ok(())
        }
    }
    /// This process dies inside its `n`-th mutating operation from now (1 is the next).
    pub fn crash_in(&self, n: u64) {
        let mut p = self.proc.lock().unwrap();
        p.crash_at = Some(p.ops + n);
    }
    /// The `n`-th mutating operation from now fails with an input/output error and changes nothing.
    pub fn eio_in(&self, n: u64) {
        let mut p = self.proc.lock().unwrap();
        p.eio_at = Some(p.ops + n);
    }
    /// The disk holds at most `bytes` of file contents; `None` lifts the limit.
    pub fn set_capacity(&self, bytes: Option<u64>) {
        self.disk.lock().unwrap().capacity = bytes;
    }
    /// From now on `sync` (if `files`) and `sync_dir` (if `dirs`) make nothing durable: a disk that lies.
    pub fn set_lying_sync(&self, files: bool, dirs: bool) {
        self.disk.lock().unwrap().lying = [files, dirs];
    }
    pub fn used(&self) -> u64 {
        self.disk.lock().unwrap().used()
    }
    pub fn ops(&self) -> u64 {
        self.proc.lock().unwrap().ops
    }
    pub fn is_crashed(&self) -> bool {
        self.proc.lock().unwrap().crashed
    }
    /// Kills this process now, between operations.
    pub fn crash_now(&self) {
        self.proc.lock().unwrap().crashed = true;
    }
    /// The disk a new process finds after every process stopped. The old handles keep the old disk.
    pub fn recover(&self, how: Crash) -> MemFs {
        let mut m = self.disk.lock().unwrap();
        let mut rng = Rng::new(m.rng.next());
        let mut nodes = m.nodes.clone();
        let mut names = m.names.clone();
        if how == Crash::Power {
            for n in nodes.iter_mut() {
                let old = std::mem::take(&mut n.durable);
                let new = std::mem::take(&mut n.data);
                let mut out;
                if new.len() >= old.len() && new[..old.len()] == old[..] {
                    // an append: some prefix of the unsynced part arrived, its end possibly garbage
                    let extra = &new[old.len()..];
                    let keep = rng.below(extra.len() as u64 + 1) as usize;
                    out = old.clone();
                    out.extend_from_slice(&extra[..keep]);
                    if keep > 0 && rng.chance(1, 2) {
                        let g = 1 + rng.below(keep.min(24) as u64) as usize;
                        let at = out.len() - g;
                        for b in &mut out[at..] {
                            *b = rng.next() as u8;
                        }
                    }
                } else {
                    // overwrites: each 512-byte sector is the old one or the new one
                    let len = if rng.chance(1, 2) { old.len() } else { new.len() };
                    out = vec![0; len];
                    for s in (0..len).step_by(512) {
                        let e = (s + 512).min(len);
                        let src = if rng.chance(1, 2) { &old } else { &new };
                        for (i, o) in out.iter_mut().enumerate().take(e).skip(s) {
                            *o = *src.get(i).or(old.get(i)).or(new.get(i)).unwrap_or(&0);
                        }
                    }
                }
                n.data = out.clone();
                n.durable = out;
            }
            // each name change not yet synced happened or did not
            let all: BTreeSet<String> = m.names.keys().chain(m.durable_names.keys()).cloned().collect();
            names = BTreeMap::new();
            let (mut kept_old, mut took_new) = (vec![], BTreeSet::new());
            for k in all {
                let (v, d) = (m.names.get(&k), m.durable_names.get(&k));
                let new = v == d || rng.chance(1, 2);
                if let Some(&i) = if new { v } else { d } {
                    names.insert(k.clone(), i);
                    if v != d {
                        if new {
                            took_new.insert(i);
                        } else if v.is_none() {
                            kept_old.push((k, i));
                        }
                    }
                }
            }
            // a rename is one change: its old name does not survive beside its new one
            for (k, i) in kept_old {
                if took_new.contains(&i) {
                    names.remove(&k);
                }
            }
        } else {
            for n in nodes.iter_mut() {
                n.durable = n.data.clone();
            }
        }
        MemFs {
            disk: Arc::new(Mutex::new(Disk {
                nodes,
                durable_names: names.clone(),
                names,
                dirs: m.dirs.clone(),
                capacity: m.capacity,
                rng,
                lying: m.lying,
            })),
            proc: Arc::default(),
        }
    }
    /// A file's bytes as a running process sees them.
    pub fn peek(&self, path: &str) -> Option<Vec<u8>> {
        let m = self.disk.lock().unwrap();
        m.names.get(path).map(|&i| m.nodes[i].data.clone())
    }
    /// Every name on the disk.
    pub fn names(&self) -> Vec<String> {
        self.disk.lock().unwrap().names.keys().cloned().collect()
    }
    /// Overwrites a file's bytes behind the device's back (a damaged disk, an edited journal).
    pub fn poke(&self, path: &str, bytes: Vec<u8>) {
        let mut m = self.disk.lock().unwrap();
        let i = match m.names.get(path) {
            Some(&i) => i,
            None => {
                m.nodes.push(Node::default());
                let i = m.nodes.len() - 1;
                m.names.insert(path.into(), i);
                m.durable_names.insert(path.into(), i);
                i
            }
        };
        m.nodes[i] = Node { data: bytes.clone(), durable: bytes };
    }
}

impl File for MemFile {
    fn len(&mut self) -> io::Result<u64> {
        self.fs.alive()?;
        Ok(self.fs.disk.lock().unwrap().nodes[self.node].data.len() as u64)
    }
    fn read_at(&mut self, off: u64, buf: &mut [u8]) -> io::Result<usize> {
        self.fs.alive()?;
        let m = self.fs.disk.lock().unwrap();
        let d = &m.nodes[self.node].data;
        let off = off as usize;
        if off >= d.len() {
            return Ok(0);
        }
        let n = buf.len().min(d.len() - off);
        buf[..n].copy_from_slice(&d[off..off + n]);
        Ok(n)
    }
    fn write_at(&mut self, off: u64, buf: &[u8]) -> io::Result<usize> {
        if !self.writable {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        let dying = self.fs.tick()?;
        let mut m = self.fs.disk.lock().unwrap();
        let off = off as usize;
        let have = m.nodes[self.node].data.len();
        let grow = (off + buf.len()).saturating_sub(have) as u64;
        let mut n = buf.len();
        if grow > m.room() {
            n = buf.len() - (grow - m.room()) as usize;
            if n == 0 && !dying {
                return Err(full());
            }
        }
        if dying {
            n = m.rng.below(n as u64 + 1) as usize;
        }
        let d = &mut m.nodes[self.node].data;
        if d.len() < off + n {
            d.resize(off + n, 0);
        }
        d[off..off + n].copy_from_slice(&buf[..n]);
        if dying {
            return Err(crashed());
        }
        Ok(n)
    }
    fn set_len(&mut self, len: u64) -> io::Result<()> {
        let dying = self.fs.tick()?;
        let mut m = self.fs.disk.lock().unwrap();
        if dying && m.rng.chance(1, 2) {
            return Err(crashed());
        }
        let have = m.nodes[self.node].data.len() as u64;
        if len > have && len - have > m.room() {
            return Err(full());
        }
        m.nodes[self.node].data.resize(len as usize, 0);
        if dying {
            return Err(crashed());
        }
        Ok(())
    }
    fn sync(&mut self) -> io::Result<()> {
        let dying = self.fs.tick()?;
        let mut m = self.fs.disk.lock().unwrap();
        if dying && m.rng.chance(1, 2) {
            return Err(crashed());
        }
        if !m.lying[0] {
            let n = &mut m.nodes[self.node];
            n.durable = n.data.clone();
        }
        if dying {
            return Err(crashed());
        }
        Ok(())
    }
}

impl MemFs {
    /// A name operation: `Ok(false)` means the process died before it took effect.
    fn name_op(&self) -> io::Result<(std::sync::MutexGuard<'_, Disk>, bool)> {
        let dying = self.tick()?;
        let mut m = self.disk.lock().unwrap();
        if dying && m.rng.chance(1, 2) {
            return Err(crashed());
        }
        Ok((m, dying))
    }
}

fn done(dying: bool) -> io::Result<()> {
    if dying {
        Err(crashed())
    } else {
        Ok(())
    }
}

impl Fs for MemFs {
    type F = MemFile;
    fn open(&self, path: &str, mode: Mode) -> io::Result<MemFile> {
        self.alive()?;
        let existing = self.disk.lock().unwrap().names.get(path).copied();
        let node = match (existing, mode) {
            (Some(i), Mode::Truncate) => {
                let (mut m, dying) = self.name_op()?;
                m.nodes[i].data.clear();
                done(dying)?;
                i
            }
            (Some(i), _) => i,
            (None, Mode::Read) => return Err(io::ErrorKind::NotFound.into()),
            (None, _) => {
                let (mut m, dying) = self.name_op()?;
                m.nodes.push(Node::default());
                let i = m.nodes.len() - 1;
                m.names.insert(path.into(), i);
                done(dying)?;
                i
            }
        };
        Ok(MemFile { fs: self.clone(), node, writable: mode != Mode::Read })
    }
    fn link(&self, from: &str, to: &str) -> io::Result<()> {
        self.alive()?;
        {
            let m = self.disk.lock().unwrap();
            if !m.names.contains_key(from) {
                return Err(io::ErrorKind::NotFound.into());
            }
            if m.names.contains_key(to) {
                return Err(io::ErrorKind::AlreadyExists.into());
            }
        }
        let (mut m, dying) = self.name_op()?;
        let i = m.names[from];
        m.names.insert(to.into(), i);
        done(dying)
    }
    fn rename(&self, from: &str, to: &str) -> io::Result<()> {
        self.alive()?;
        if !self.disk.lock().unwrap().names.contains_key(from) {
            return Err(io::ErrorKind::NotFound.into());
        }
        let (mut m, dying) = self.name_op()?;
        let i = m.names.remove(from).unwrap();
        m.names.insert(to.into(), i);
        done(dying)
    }
    fn remove(&self, path: &str) -> io::Result<()> {
        self.alive()?;
        if !self.disk.lock().unwrap().names.contains_key(path) {
            return Err(io::ErrorKind::NotFound.into());
        }
        let (mut m, dying) = self.name_op()?;
        m.names.remove(path);
        done(dying)
    }
    fn exists(&self, path: &str) -> bool {
        let m = self.disk.lock().unwrap();
        m.names.contains_key(path) || m.dirs.contains(path)
    }
    fn mkdir(&self, path: &str) -> io::Result<()> {
        self.alive()?;
        self.disk.lock().unwrap().dirs.insert(path.into());
        Ok(())
    }
    fn list(&self, dir: &str) -> io::Result<Vec<String>> {
        self.alive()?;
        let m = self.disk.lock().unwrap();
        let pre = format!("{dir}/");
        Ok(m.names.keys().filter_map(|k| k.strip_prefix(&pre)).filter(|r| !r.contains('/')).map(String::from).collect())
    }
    fn sync_dir(&self, dir: &str) -> io::Result<()> {
        let (mut m, dying) = self.name_op()?;
        if !m.lying[1] {
            let pre = format!("{dir}/");
            let inside = |k: &String| k.strip_prefix(&pre).is_some_and(|r| !r.contains('/'));
            let now: Vec<(String, usize)> =
                m.names.iter().filter(|(k, _)| inside(k)).map(|(k, v)| (k.clone(), *v)).collect();
            m.durable_names.retain(|k, _| !inside(k));
            m.durable_names.extend(now);
        }
        done(dying)
    }
}
