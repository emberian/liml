//! The vat link of the programs compiled before the machine existed: four calls
//! (`jget`, `recv`, `jput`, `emit`) over 64-byte records, in the four variants the C shims
//! `vat_ffi.c`, `display_ffi.c`, `ws_ffi.c` and `board_ffi.c` implemented. File formats and
//! observable behaviour are theirs, byte for byte; design/MACHINE.md section 11 lists the
//! differences (all of them on failure paths).

use crate::fs::{Exit, File, Fs, Mode, R};
use std::collections::BTreeSet;
use std::io;

pub const REC: usize = 64;
pub const PAY: usize = 60;
pub const MAXIDX: u64 = 65536;

/// Bytes arriving from outside the machine (a terminal, a pipe). `Ok(0)` is the end.
pub trait Input {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize>;
}
/// Bytes leaving the machine.
pub trait Output {
    fn write(&mut self, bytes: &[u8]) -> io::Result<()>;
}
impl Output for Vec<u8> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<()> {
        self.extend_from_slice(bytes);
        Ok(())
    }
}
impl Input for std::collections::VecDeque<Vec<u8>> {
    /// Each element is what one `read` returns (cut to the buffer).
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self.pop_front() {
            None => Ok(0),
            Some(mut v) => {
                let n = v.len().min(buf.len());
                buf[..n].copy_from_slice(&v[..n]);
                if n < v.len() {
                    self.push_front(v.split_off(n));
                }
                Ok(n)
            }
        }
    }
}

/// The four calls. `recv` returns `Ok(false)` when nothing can be delivered yet (only the
/// multi-vat link does; the caller waits and asks again).
pub trait VatLink {
    fn jget(&mut self, a: &mut [u8]) -> R<()>;
    fn recv(&mut self, a: &mut [u8]) -> R<bool>;
    fn jput(&mut self, c: &[u8]) -> R<()>;
    fn emit(&mut self, c: &[u8]) -> R<()>;
    /// The program is leaving through `cml_exit`.
    fn close(&mut self) {}
}

/// A journal of 64-byte records with one cursor. `jget` hands out the record at the cursor
/// and advances; at the end it answers with tag 0. `jput` appends durably and leaves the
/// cursor at the end. A partial trailing record is cut off when the journal is opened.
pub struct Journal64<F: File> {
    f: Option<F>,
    read: u64,
    size: u64,
}

impl<F: File> Journal64<F> {
    pub fn open<S: Fs<F = F>>(fs: &S, path: &str) -> R<Self> {
        let mut f = fs.open(path, Mode::ReadWrite).map_err(|e| Exit::io("journal", e))?;
        // the name must be durable before the first record is acknowledged
        fs.sync_dir(crate::fs::parent(path)).map_err(|e| Exit::io("journal", e))?;
        let len = f.len().map_err(|e| Exit::io("journal", e))?;
        let size = len - len % REC as u64;
        if size != len {
            f.set_len(size).map_err(|e| Exit::io("journal truncate", e))?;
        }
        // A record a killed process wrote and did not sync is about to be replayed and acted
        // on: it is made durable first, or a loss of power would take it back.
        f.sync().map_err(|e| Exit::io("journal", e))?;
        Ok(Journal64 { f: Some(f), read: 0, size })
    }
    /// No journal is kept (the state worker without `WS_JOURNAL`).
    pub fn absent() -> Self {
        Journal64 { f: None, read: 0, size: 0 }
    }
    pub fn present(&self) -> bool {
        self.f.is_some()
    }
    pub fn records(&self) -> u64 {
        self.size / REC as u64
    }
    pub fn record(&mut self, i: u64) -> R<[u8; REC]> {
        let mut r = [0u8; REC];
        let f = self.f.as_mut().ok_or_else(|| Exit::new(4, "no journal"))?;
        f.read_exact_at(i * REC as u64, &mut r).map_err(|e| Exit::io("journal read", e))?;
        Ok(r)
    }
    pub fn jget(&mut self, a: &mut [u8]) -> R<()> {
        if a.len() != REC {
            return Err(Exit::proto("jget: the buffer is not 64 bytes"));
        }
        match &mut self.f {
            Some(f) if self.read < self.size => {
                f.read_exact_at(self.read, a).map_err(|e| Exit::io("journal read", e))?;
                self.read += REC as u64;
            }
            _ => a.fill(0),
        }
        Ok(())
    }
    /// `Ok(false)`: no journal is kept and nothing was done.
    pub fn jput(&mut self, c: &[u8]) -> R<bool> {
        if c.len() != REC {
            return Err(Exit::proto("jput: the record is not 64 bytes"));
        }
        let Some(f) = &mut self.f else {
            return Ok(false);
        };
        f.write_all_at(self.size, c).map_err(|e| Exit::io("journal write", e))?;
        f.sync().map_err(|e| Exit::io("journal write", e))?;
        self.size += REC as u64;
        self.read = self.size;
        Ok(true)
    }
}

/// C's `fgets(line, 256, stdin)`: at most 255 bytes, ending after a newline.
struct Lines<I: Input> {
    input: I,
    buf: Vec<u8>,
    at: usize,
    eof: bool,
}
impl<I: Input> Lines<I> {
    fn fgets(&mut self) -> R<Option<Vec<u8>>> {
        let mut line = vec![];
        loop {
            if self.at == self.buf.len() && !self.eof {
                self.buf.resize(4096, 0);
                let n = self.input.read(&mut self.buf).map_err(|e| Exit::io("input", e))?;
                self.buf.truncate(n);
                self.at = 0;
                self.eof = n == 0;
            }
            if self.at == self.buf.len() {
                return Ok(if line.is_empty() { None } else { Some(line) });
            }
            let b = self.buf[self.at];
            self.at += 1;
            line.push(b);
            if b == b'\n' || line.len() == 255 {
                return Ok(Some(line));
            }
        }
    }
}

/// C's `(unsigned char)strtoul(s, 0, 10)`.
fn strtoul_u8(s: &[u8]) -> u8 {
    let mut i = 0;
    while i < s.len() && matches!(s[i], b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r') {
        i += 1;
    }
    let mut neg = false;
    if i < s.len() && (s[i] == b'+' || s[i] == b'-') {
        neg = s[i] == b'-';
        i += 1;
    }
    let mut n: u64 = 0;
    let mut over = false;
    while i < s.len() && s[i].is_ascii_digit() {
        let (m, o1) = n.overflowing_mul(10);
        let (m, o2) = m.overflowing_add((s[i] - b'0') as u64);
        over |= o1 | o2;
        n = m;
        i += 1;
    }
    if over {
        return 0xff; // ULONG_MAX
    }
    (if neg { n.wrapping_neg() } else { n }) as u8
}

/// `vat_ffi.c`: live input is a line `<op character><decimal argument>`; an effect is a line of text.
pub struct PlainLink<F: File, I: Input, O: Output> {
    j: Journal64<F>,
    lines: Lines<I>,
    out: O,
}
impl<F: File, I: Input, O: Output> PlainLink<F, I, O> {
    pub fn new(j: Journal64<F>, input: I, out: O) -> Self {
        PlainLink { j, lines: Lines { input, buf: vec![], at: 0, eof: false }, out }
    }
    pub fn out(&self) -> &O {
        &self.out
    }
}
impl<F: File, I: Input, O: Output> VatLink for PlainLink<F, I, O> {
    fn jget(&mut self, a: &mut [u8]) -> R<()> {
        self.j.jget(a)
    }
    fn recv(&mut self, a: &mut [u8]) -> R<bool> {
        if a.len() != REC {
            return Err(Exit::proto("recv: the buffer is not 64 bytes"));
        }
        let Some(line) = self.lines.fgets()? else {
            return Err(Exit::new(0, "end of input"));
        };
        a.fill(0);
        a[1] = line[0];
        let skip = (line[0] != 0 && line[0] != b'\n') as usize;
        // C's strtoul stops at a NUL as at any other non-digit
        let rest = &line[skip..];
        let rest = &rest[..rest.iter().position(|&b| b == 0).unwrap_or(rest.len())];
        a[2] = strtoul_u8(rest);
        Ok(true)
    }
    fn jput(&mut self, c: &[u8]) -> R<()> {
        self.j.jput(c).map(|_| ())
    }
    fn emit(&mut self, c: &[u8]) -> R<()> {
        if c.len() != 8 {
            return Err(Exit::proto("emit: the effect is not 8 bytes"));
        }
        let s =
            format!("turn {}: {:02x} {:02x} {:02x} {:02x}\n", c[0] as u32 + 256 * c[1] as u32, c[4], c[5], c[6], c[7]);
        self.out.write(s.as_bytes()).map_err(|e| Exit::io("write", e))
    }
}

/// `display_ffi.c` and `ws_ffi.c`: live input is raw bytes from the console (sender 255),
/// at most `take` at a time, as a record `[0; 255; index lo; index hi; header..; bytes]`.
pub struct ConsoleLink<F: File, I: Input, O: Output> {
    j: Journal64<F>,
    input: I,
    out: O,
    kind: Console,
    /// live records taken since the last journal append
    live: u64,
    replaying: bool,
    /// `WS_REPLAY_ECHO`
    pub echo: bool,
    /// `DISPLAY_TRACE`: messages to other vats, as text
    pub trace: Option<Box<dyn Output>>,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Console {
    /// payload `[1; n; n bytes]`, n <= 58; a message to 254 is written out, others dropped
    Display,
    /// payload `[n; n bytes]`, n <= 59; every message is written out without its first byte,
    /// except those emitted before the first `recv` (replies to journalled requests)
    Worker,
}
impl<F: File, I: Input, O: Output> ConsoleLink<F, I, O> {
    pub fn new(kind: Console, j: Journal64<F>, input: I, out: O) -> Self {
        ConsoleLink { j, input, out, kind, live: 0, replaying: true, echo: false, trace: None }
    }
    pub fn out(&self) -> &O {
        &self.out
    }
}
impl<F: File, I: Input, O: Output> VatLink for ConsoleLink<F, I, O> {
    fn jget(&mut self, a: &mut [u8]) -> R<()> {
        self.j.jget(a)
    }
    fn recv(&mut self, a: &mut [u8]) -> R<bool> {
        if a.len() != REC {
            return Err(Exit::proto("recv: the buffer is not 64 bytes"));
        }
        let idx = self.j.records() + self.live;
        self.replaying = false;
        a.fill(0);
        let at = if self.kind == Console::Display { 6 } else { 5 };
        let n = self.input.read(&mut a[at..]).unwrap_or(0);
        if n == 0 {
            return Err(Exit::new(0, "end of input"));
        }
        a[1] = 255;
        a[2] = idx as u8;
        a[3] = (idx >> 8) as u8;
        if self.kind == Console::Display {
            a[4] = 1;
        }
        a[at - 1] = n as u8;
        self.live += 1;
        Ok(true)
    }
    fn jput(&mut self, c: &[u8]) -> R<()> {
        if self.j.jput(c)? {
            self.live = 0;
        }
        Ok(())
    }
    fn emit(&mut self, c: &[u8]) -> R<()> {
        if c.is_empty() {
            return Ok(());
        }
        match self.kind {
            Console::Display if c[0] == 254 => self.out.write(&c[1..]).map_err(|e| Exit::io("screen write", e)),
            Console::Display => {
                if let Some(t) = &mut self.trace {
                    let mut s = format!("to {}:", c[0]);
                    for b in &c[1..] {
                        s.push_str(&format!(" {b}"));
                    }
                    s.push('\n');
                    let _ = t.write(s.as_bytes());
                }
                Ok(())
            }
            Console::Worker if self.replaying && !self.echo => Ok(()),
            Console::Worker => self.out.write(&c[1..]).map_err(|e| Exit::io("write", e)),
        }
    }
}

// ---------------------------------------------------------------- several vats, one spool

/// A spool file name is `<sender>.<index>`, decimal, canonical, nothing else.
pub fn parse_spool_name(n: &str) -> Option<(u8, u16)> {
    let (a, b) = n.split_once('.')?;
    let canon = |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()) && (s == "0" || !s.starts_with('0'));
    if !canon(a) || !canon(b) {
        return None;
    }
    let (a, b): (u32, u32) = (a.parse().ok()?, b.parse().ok()?);
    if a > 255 || b as u64 >= MAXIDX {
        return None;
    }
    Some((a as u8, b as u16))
}

#[derive(Clone, Debug)]
pub struct BoardConfig {
    /// `VAT_ID`, 1..253
    pub id: u8,
    /// `VAT_DIR`
    pub dir: String,
    /// `VAT_ORDER=high`
    pub order_high: bool,
    /// `VAT_NODEDUP=1`: a tooth; a replay sends everything again
    pub nodedup: bool,
    /// `VAT_DIE_AT=n`: exit 9 on reaching the n-th emit, before writing it
    pub die_at: Option<u64>,
    /// distinguishes this process's temporary file
    pub pid: u32,
}

/// `board_ffi.c`: one process is one vat; a journal `j.<id>` and a spool directory of one
/// write-once file per message, shared by all vats.
pub struct BoardLink<S: Fs> {
    fs: S,
    cfg: BoardConfig,
    j: Journal64<S::F>,
    emitted: u64,
    next_free: u64,
    /// (sender, index) in the header of a record of my journal
    seen: BTreeSet<(u8, u16)>,
    notmine: BTreeSet<(u8, u16)>,
    /// addressed to me, read from the spool, not yet in my journal
    mine: BTreeSet<(u8, u16)>,
}

impl<S: Fs> BoardLink<S> {
    pub fn open(fs: S, cfg: BoardConfig) -> R<Self> {
        if cfg.id < 1 || cfg.id > 253 {
            return Err(Exit::new(2, "VAT_ID must be 1..253"));
        }
        let _ = fs.mkdir(&format!("{}/spool", cfg.dir));
        let mut j = Journal64::open(&fs, &format!("{}/j.{}", cfg.dir, cfg.id))?;
        let mut seen = BTreeSet::new();
        for i in 0..j.records() {
            let r = j.record(i)?;
            seen.insert((r[1], r[2] as u16 + 256 * r[3] as u16));
        }
        Ok(BoardLink { fs, cfg, j, emitted: 0, next_free: 0, seen, notmine: BTreeSet::new(), mine: BTreeSet::new() })
    }
    fn spool(&self) -> String {
        format!("{}/spool", self.cfg.dir)
    }
    pub fn stop_requested(&self) -> bool {
        self.fs.exists(&format!("{}/stop", self.cfg.dir))
    }
    pub fn journal_records(&self) -> u64 {
        self.j.records()
    }
}

impl<S: Fs> VatLink for BoardLink<S> {
    fn jget(&mut self, a: &mut [u8]) -> R<()> {
        self.j.jget(a)
    }
    fn jput(&mut self, c: &[u8]) -> R<()> {
        if c.len() != REC {
            return Err(Exit::proto("jput: the record is not 64 bytes"));
        }
        // The record acknowledges a spool message. Its name must be durable before the
        // acknowledgement is: the sender may be the outside world, which replays nothing.
        self.fs.sync_dir(&self.spool()).map_err(|e| Exit::io("spool sync", e))?;
        self.j.jput(c)?;
        let k = (c[1], c[2] as u16 + 256 * c[3] as u16);
        self.seen.insert(k);
        self.mine.remove(&k);
        Ok(())
    }
    /// Takes a spool message addressed to this vat whose (sender, index) is in no record of
    /// its journal: the lowest, or with `order_high` the highest. It is not marked consumed:
    /// until its record is in the journal it is delivered again.
    fn recv(&mut self, a: &mut [u8]) -> R<bool> {
        if a.len() != REC {
            return Err(Exit::proto("recv: the buffer is not 64 bytes"));
        }
        let sp = self.spool();
        for name in self.fs.list(&sp).map_err(|e| Exit::io("spool", e))? {
            let Some(k) = parse_spool_name(&name) else {
                continue;
            };
            if self.seen.contains(&k) || self.notmine.contains(&k) || self.mine.contains(&k) {
                continue;
            }
            let Ok(mut f) = self.fs.open(&format!("{sp}/{name}"), Mode::Read) else {
                continue;
            };
            let mut dst = [0u8; 1];
            if f.read_at(0, &mut dst).unwrap_or(0) != 1 {
                dst[0] = 0;
            }
            if dst[0] == self.cfg.id {
                self.mine.insert(k);
            } else {
                self.notmine.insert(k);
            }
        }
        let pick = if self.cfg.order_high { self.mine.iter().next_back() } else { self.mine.iter().next() };
        let Some(&(s, i)) = pick else {
            return Ok(false);
        };
        let mut f = self.fs.open(&format!("{sp}/{s}.{i}"), Mode::Read).map_err(|e| Exit::io("spool message", e))?;
        let mut m = [0u8; 1 + PAY];
        let mut n = 0;
        while n < m.len() {
            let k = f.read_at(n as u64, &mut m[n..]).map_err(|e| Exit::io("spool message read", e))?;
            if k == 0 {
                break;
            }
            n += k;
        }
        if n < 1 {
            return Err(Exit::new(4, "spool message read: empty"));
        }
        a.fill(0);
        a[1] = s;
        a[2] = i as u8;
        a[3] = (i >> 8) as u8;
        a[4..4 + n - 1].copy_from_slice(&m[1..n]);
        Ok(true)
    }
    /// The n-th emit of this process (from 0) is message (id, n). If the file is there an
    /// earlier incarnation sent it and nothing is written; if it holds other bytes, the
    /// journal being replayed is not the one that produced the spool: exit 6.
    fn emit(&mut self, c: &[u8]) -> R<()> {
        let n = self.emitted;
        self.emitted += 1;
        if self.cfg.die_at == Some(n) {
            return Err(Exit::new(9, "VAT_DIE_AT"));
        }
        let sp = self.spool();
        let id = self.cfg.id;
        let tmp = format!("{sp}/.tmp.{id}.{}", self.cfg.pid);
        let w = (|| {
            let mut f = self.fs.open(&tmp, Mode::Truncate)?;
            f.write_all_at(0, c)?;
            f.sync()
        })();
        if let Err(e) = w {
            let _ = self.fs.remove(&tmp);
            return Err(Exit::io("spool write", e));
        }
        let made = if self.cfg.nodedup {
            loop {
                if self.next_free >= MAXIDX {
                    return Err(Exit::new(7, "message indices exhausted"));
                }
                let path = format!("{sp}/{id}.{}", self.next_free);
                self.next_free += 1;
                match self.fs.link(&tmp, &path) {
                    Ok(()) => break true,
                    Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(e) => return Err(Exit::io("spool link", e)),
                }
            }
        } else {
            if n >= MAXIDX {
                return Err(Exit::new(7, "message indices exhausted"));
            }
            let path = format!("{sp}/{id}.{n}");
            match self.fs.link(&tmp, &path) {
                Ok(()) => true,
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
                    let same =
                        self.fs.open(&path, Mode::Read).and_then(|mut f| f.read_all()).map(|b| b == c).unwrap_or(false);
                    if !same {
                        let _ = self.fs.remove(&tmp);
                        return Err(Exit::new(
                            6,
                            format!(
                                "vat {id}: replay diverged: message ({id},{n}) in the spool is not what this journal produces"
                            ),
                        ));
                    }
                    false
                }
                Err(e) => return Err(Exit::io("spool link", e)),
            }
        };
        let _ = self.fs.remove(&tmp);
        if made {
            self.fs.sync_dir(&sp).map_err(|e| Exit::io("spool sync", e))?;
        }
        Ok(())
    }
}

/// The outside world's side of a spool directory: the next message of sender 255.
/// Returns its index.
pub fn inject<S: Fs>(fs: &S, dir: &str, pid: u32, from: &mut u64, m: &[u8]) -> io::Result<u64> {
    let sp = format!("{dir}/spool");
    fs.mkdir(&sp)?;
    let tmp = format!("{sp}/.tmp.255.{pid}");
    let w = (|| {
        let mut f = fs.open(&tmp, Mode::Truncate)?;
        f.write_all_at(0, m)?;
        f.sync()
    })();
    if let Err(e) = w {
        let _ = fs.remove(&tmp);
        return Err(e);
    }
    let r = loop {
        if *from >= MAXIDX {
            break Err(io::Error::new(io::ErrorKind::Other, "message indices exhausted"));
        }
        match fs.link(&tmp, &format!("{sp}/255.{from}")) {
            Ok(()) => break Ok(*from),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => *from += 1,
            Err(e) => break Err(e),
        }
    };
    let _ = fs.remove(&tmp);
    if r.is_ok() {
        fs.sync_dir(&sp)?;
    }
    r
}
