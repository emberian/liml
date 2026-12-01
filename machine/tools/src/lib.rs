//! What the tools share: reading a legacy system directory (journals `j.<id>`, spool
//! `spool/<sender>.<index>`), and the 80 by 24 terminal picture.
pub mod font;
pub mod term;

use g3_core::legacy::{parse_spool_name, REC};
use std::collections::BTreeSet;

pub struct Msg {
    pub s: u8,
    pub i: u16,
    pub b: Vec<u8>,
}
impl Msg {
    pub fn dst(&self) -> u8 {
        self.b.first().copied().unwrap_or(0)
    }
    /// the bytes after the destination
    pub fn payload(&self) -> &[u8] {
        self.b.get(1..).unwrap_or(&[])
    }
}

/// Every message in the spool, by (sender, index); at most `cap` bytes of each.
pub fn load_spool(dir: &str, cap: usize) -> Vec<Msg> {
    let mut v = vec![];
    let Ok(rd) = std::fs::read_dir(format!("{dir}/spool")) else {
        return v;
    };
    for e in rd.flatten() {
        let Some(name) = e.file_name().to_str().map(String::from) else {
            continue;
        };
        let Some((s, i)) = parse_spool_name(&name) else {
            continue;
        };
        let Ok(mut b) = std::fs::read(e.path()) else {
            continue;
        };
        b.truncate(cap);
        v.push(Msg { s, i, b });
    }
    v.sort_by_key(|m| (m.s, m.i));
    v
}

pub fn journal_ids(dir: &str) -> Vec<String> {
    let mut v = vec![];
    if let Ok(rd) = std::fs::read_dir(dir) {
        for e in rd.flatten() {
            if let Some(id) = e.file_name().to_str().and_then(|n| n.strip_prefix("j.")) {
                v.push(id.to_string());
            }
        }
    }
    v
}

/// The whole records of a journal.
pub fn journal(dir: &str, id: &str) -> std::io::Result<Vec<[u8; REC]>> {
    let b = std::fs::read(format!("{dir}/j.{id}"))?;
    Ok(b.chunks_exact(REC).map(|c| c.try_into().unwrap()).collect())
}

/// (sender, index) of every record of every journal.
pub fn consumed(dir: &str) -> BTreeSet<(u8, u16)> {
    let mut seen = BTreeSet::new();
    for id in journal_ids(dir) {
        for r in journal(dir, &id).unwrap_or_default() {
            seen.insert((r[1], r[2] as u16 + 256 * r[3] as u16));
        }
    }
    seen
}

/// C's `atoi`, then cut to a byte.
pub fn atoi(s: &str) -> u8 {
    let s = s.trim_start();
    let (neg, d) = match s.as_bytes().first() {
        Some(b'-') => (true, &s[1..]),
        Some(b'+') => (false, &s[1..]),
        _ => (false, s),
    };
    let mut n: i64 = 0;
    for c in d.bytes().take_while(|c| c.is_ascii_digit()) {
        n = n.wrapping_mul(10).wrapping_add((c - b'0') as i64);
    }
    (if neg { n.wrapping_neg() } else { n }) as u8
}

/// The first free index of the outside world's spool.
pub fn world_next(dir: &str) -> u64 {
    (0..g3_core::legacy::MAXIDX)
        .find(|i| !std::path::Path::new(&format!("{dir}/spool/255.{i}")).exists())
        .unwrap_or(g3_core::legacy::MAXIDX)
}
