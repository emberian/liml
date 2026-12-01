//! A log: a file of framed records with one writer and any number of readers.
//!
//! ```text
//! file   = "G3LOG" 00 01 0A, record*
//! record = len u32 LE, crc u32 LE, len bytes        crc = CRC-32 of (len LE ++ bytes)
//! ```
//!
//! `append` returns when the record is durable. A record is in the log entirely or not at
//! all: whatever follows the last whole record (a cut-short append) is removed by the next
//! writer and never shown to a reader. A record that fails its checksum with a whole
//! record after it is damage, not a cut-short append, and the log is refused (exit 6).

use crate::codec::{crc32, crc32_more, u32le};
use crate::fs::{parent, Exit, File, Fs, Mode, R};
use std::io;

pub const MAGIC: [u8; 8] = *b"G3LOG\x00\x01\n";
/// The largest record, 16 MiB.
pub const MAX_REC: usize = 16 << 20;

/// Reads the record at `off`. `None`: there is no whole, sound record there.
fn read_at<F: File>(f: &mut F, off: u64, len: u64) -> io::Result<Option<(Vec<u8>, u64)>> {
    if off + 8 > len {
        return Ok(None);
    }
    let mut h = [0u8; 8];
    f.read_exact_at(off, &mut h)?;
    let n = u32le(&h, 0) as u64;
    if n as usize > MAX_REC || off + 8 + n > len {
        return Ok(None);
    }
    let mut b = vec![0u8; n as usize];
    f.read_exact_at(off + 8, &mut b)?;
    if crc32_more(crc32(&h[..4]), &b) != u32le(&h, 4) {
        return Ok(None);
    }
    Ok(Some((b, off + 8 + n)))
}

/// The writer's end of a log, which can also read it back from the start.
pub struct Log<F: File> {
    f: F,
    end: u64,
    count: u64,
    /// where `next` reads
    cursor: u64,
}

impl<F: File> Log<F> {
    /// Opens or creates the log, makes its name and everything it holds durable, and removes
    /// a cut-short tail.
    pub fn open<S: Fs<F = F>>(fs: &S, path: &str) -> R<Self> {
        let e = |x| Exit::io(path, x);
        let _ = fs.mkdir(parent(path));
        let mut f = fs.open(path, Mode::ReadWrite).map_err(e)?;
        fs.sync_dir(parent(path)).map_err(e)?;
        let len = f.len().map_err(e)?;
        if len < 8 {
            let mut have = vec![0u8; len as usize];
            f.read_exact_at(0, &mut have).map_err(e)?;
            if have[..] != MAGIC[..len as usize] {
                return Err(Exit::new(6, format!("{path}: not a log")));
            }
            f.write_all_at(0, &MAGIC).map_err(e)?;
            f.sync().map_err(e)?;
            return Ok(Log { f, end: 8, count: 0, cursor: 8 });
        }
        let mut m = [0u8; 8];
        f.read_exact_at(0, &mut m).map_err(e)?;
        if m != MAGIC {
            return Err(Exit::new(6, format!("{path}: not a log")));
        }
        let (mut end, mut count) = (8, 0);
        while let Some((_, next)) = read_at(&mut f, end, len).map_err(e)? {
            end = next;
            count += 1;
        }
        if end < len {
            // cut short, or damaged? a whole record after the bad one says damaged
            let mut h = [0u8; 8];
            if end + 8 <= len {
                f.read_exact_at(end, &mut h).map_err(e)?;
                let after = end + 8 + u32le(&h, 0) as u64;
                if u32le(&h, 0) as usize <= MAX_REC && after < len && read_at(&mut f, after, len).map_err(e)?.is_some()
                {
                    return Err(Exit::new(6, format!("{path}: record {count} is damaged")));
                }
            }
            f.set_len(end).map_err(e)?;
        }
        // what a killed writer left unsynced is about to be relied on
        f.sync().map_err(e)?;
        Ok(Log { f, end, count, cursor: 8 })
    }
    pub fn count(&self) -> u64 {
        self.count
    }
    /// Reads from the start again.
    pub fn rewind(&mut self) {
        self.cursor = 8;
    }
    /// The next record from the start, or `None` at the end.
    pub fn next(&mut self) -> R<Option<Vec<u8>>> {
        match read_at(&mut self.f, self.cursor, self.end).map_err(|e| Exit::io("log read", e))? {
            Some((b, next)) => {
                self.cursor = next;
                Ok(Some(b))
            }
            None => Ok(None),
        }
    }
    /// Appends durably and leaves the read cursor at the end.
    pub fn append(&mut self, rec: &[u8]) -> R<()> {
        if rec.len() > MAX_REC {
            return Err(Exit::proto("a record is larger than 16 MiB"));
        }
        let mut b = Vec::with_capacity(8 + rec.len());
        b.extend_from_slice(&(rec.len() as u32).to_le_bytes());
        b.extend_from_slice(&crc32_more(crc32(&b[..4]), rec).to_le_bytes());
        b.extend_from_slice(rec);
        self.f.write_all_at(self.end, &b).map_err(|e| Exit::io("log write", e))?;
        self.f.sync().map_err(|e| Exit::io("log write", e))?;
        self.end += b.len() as u64;
        self.count += 1;
        self.cursor = self.end;
        Ok(())
    }
}

/// A reader following a log another process writes.
pub struct Tail<F: File> {
    f: F,
    off: u64,
    /// records read so far: the index of the next
    pub index: u64,
}

impl<F: File> Tail<F> {
    /// `None`: the file is not there yet, or has no header yet.
    pub fn open<S: Fs<F = F>>(fs: &S, path: &str) -> Option<Self> {
        let mut f = fs.open(path, Mode::Read).ok()?;
        let mut m = [0u8; 8];
        f.read_exact_at(0, &mut m).ok()?;
        (m == MAGIC).then_some(Tail { f, off: 8, index: 0 })
    }
    /// The next whole record, if the writer has got that far.
    pub fn next(&mut self) -> Option<Vec<u8>> {
        let len = self.f.len().ok()?;
        let (b, next) = read_at(&mut self.f, self.off, len).ok()??;
        self.off = next;
        self.index += 1;
        Some(b)
    }
    /// Makes what has been read durable (a reader may see a record before its writer's sync returns).
    pub fn sync(&mut self) -> io::Result<()> {
        self.f.sync()
    }
}

/// Every whole record of a log file's bytes, for tools and tests.
pub fn records(bytes: &[u8]) -> Option<Vec<Vec<u8>>> {
    if bytes.len() < 8 || bytes[..8] != MAGIC {
        return None;
    }
    let (mut at, mut out) = (8, vec![]);
    while at + 8 <= bytes.len() {
        let n = u32le(bytes, at) as usize;
        if n > MAX_REC || at + 8 + n > bytes.len() {
            break;
        }
        let b = &bytes[at + 8..at + 8 + n];
        if crc32_more(crc32(&bytes[at..at + 4]), b) != u32le(bytes, at + 4) {
            break;
        }
        out.push(b.to_vec());
        at += 8 + n;
    }
    Some(out)
}
