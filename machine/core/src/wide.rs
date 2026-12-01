//! The vat link of the machine: the four calls over records of any length, vat identifiers
//! that are spawn paths, and unbounded indices (design/MACHINE.md section 3).
//!
//! ```text
//! $G3_DIR/j/<vid>.g3j     the journal of vat <vid>: a log of the records it was given
//! $G3_DIR/out/<vid>.g3s   the spool of vat <vid>: a log of the frames it emitted; record n is message (vid, n)
//! $G3_DIR/out/w.g3s       the outside world's spool
//! ```
//!
//! A journal record is whatever the program passes to `jput`. The link reads only records
//! that begin with 1, `1 :: enc_vid sender ++ enc_num index ++ frame`: such a record
//! acknowledges message (sender, index). A frame is `enc_vid dest ++ bytes`; the link reads
//! only `dest`.

use crate::codec::{dec_num, dec_vid, enc_num, enc_vid, parse_vid, vid_name, Vid};
use crate::fs::{Exit, Fs, R};
use crate::log::{Log, Tail};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub struct WideConfig {
    /// `G3_DIR`
    pub dir: String,
    /// `G3_VAT`
    pub vat: Vid,
    /// `G3_ORDER=high`: take the highest deliverable (sender, index) first, not the lowest
    pub order_high: bool,
}

pub fn journal_path(dir: &str, v: &[u64]) -> String {
    format!("{dir}/j/{}.g3j", vid_name(v))
}
pub fn spool_path(dir: &str, v: &[u64]) -> String {
    format!("{dir}/out/{}.g3s", vid_name(v))
}

/// The record that delivers message (sender, index).
pub fn delivery(sender: &[u64], index: u64, frame: &[u8]) -> Vec<u8> {
    let mut r = vec![1];
    enc_vid(sender, &mut r);
    enc_num(index, &mut r);
    r.extend_from_slice(frame);
    r
}

/// (sender, index, offset of the frame) of a delivery record.
pub fn parse_delivery(rec: &[u8]) -> Option<(Vid, u64, usize)> {
    if rec.first() != Some(&1) {
        return None;
    }
    let mut p = 1;
    let s = dec_vid(rec, &mut p)?;
    let i = dec_num(rec, &mut p)?;
    Some((s, i, p))
}

pub fn frame_dest(frame: &[u8]) -> Option<Vid> {
    dec_vid(frame, &mut 0)
}

pub struct WideLink<S: Fs> {
    fs: S,
    cfg: WideConfig,
    journal: Log<S::F>,
    out: Log<S::F>,
    emitted: u64,
    consumed: BTreeSet<(Vid, u64)>,
    tails: BTreeMap<String, (Vid, Tail<S::F>)>,
    /// addressed to me, read from a spool, not yet in my journal
    mine: BTreeMap<(Vid, u64), Vec<u8>>,
}

impl<S: Fs> WideLink<S> {
    pub fn open(fs: S, cfg: WideConfig) -> R<Self> {
        let mut journal = Log::open(&fs, &journal_path(&cfg.dir, &cfg.vat))?;
        let mut consumed = BTreeSet::new();
        while let Some(r) = journal.next()? {
            if let Some((s, i, _)) = parse_delivery(&r) {
                consumed.insert((s, i));
            }
        }
        journal.rewind();
        let out = Log::open(&fs, &spool_path(&cfg.dir, &cfg.vat))?;
        Ok(WideLink { fs, cfg, journal, out, emitted: 0, consumed, tails: BTreeMap::new(), mine: BTreeMap::new() })
    }
    pub fn stop_requested(&self) -> bool {
        self.fs.exists(&format!("{}/stop", self.cfg.dir))
    }
    /// The next journal record, or `None` at its end.
    pub fn jget(&mut self) -> R<Option<Vec<u8>>> {
        self.journal.next()
    }
    /// Appends a record, durably. A delivery record acknowledges its message: nothing else does.
    pub fn jput(&mut self, rec: &[u8]) -> R<()> {
        if let Some((s, i, _)) = parse_delivery(rec) {
            // the message must be durable before its acknowledgement is
            if let Some((_, t)) = self.tails.get_mut(&format!("{}.g3s", vid_name(&s))) {
                t.sync().map_err(|e| Exit::io("spool sync", e))?;
            }
            self.journal.append(rec)?;
            self.mine.remove(&(s.clone(), i));
            self.consumed.insert((s, i));
        } else {
            self.journal.append(rec)?;
        }
        Ok(())
    }
    /// A delivery record for a message addressed to this vat that no record of its journal
    /// acknowledges; `None` if there is none now. The message stays deliverable until journalled.
    pub fn recv(&mut self) -> R<Option<Vec<u8>>> {
        let dir = format!("{}/out", self.cfg.dir);
        for name in self.fs.list(&dir).map_err(|e| Exit::io("spool", e))? {
            if self.tails.contains_key(&name) {
                continue;
            }
            let Some(v) = name.strip_suffix(".g3s").and_then(parse_vid) else { continue };
            if let Some(t) = Tail::open(&self.fs, &format!("{dir}/{name}")) {
                self.tails.insert(name, (v, t));
            }
        }
        for (v, t) in self.tails.values_mut() {
            while let Some(frame) = t.next() {
                let k = (v.clone(), t.index - 1);
                if frame_dest(&frame).as_ref() == Some(&self.cfg.vat) && !self.consumed.contains(&k) {
                    self.mine.insert(k, frame);
                }
            }
        }
        let pick = if self.cfg.order_high { self.mine.iter().next_back() } else { self.mine.iter().next() };
        Ok(pick.map(|((s, i), frame)| delivery(s, *i, frame)))
    }
    /// The n-th emit of this process (from 0) is message (vat, n). Already in the spool and
    /// equal: nothing is written. Different: the journal being replayed is not the one that
    /// produced the spool (exit 6).
    pub fn emit(&mut self, frame: &[u8]) -> R<()> {
        let n = self.emitted;
        self.emitted += 1;
        if n < self.out.count() {
            let old = self.out.next()?.ok_or_else(|| Exit::new(4, "spool read"))?;
            if old != frame {
                let v = vid_name(&self.cfg.vat);
                return Err(Exit::new(
                    6,
                    format!(
                        "vat {v}: replay diverged: message ({v},{n}) in the spool is not what this journal produces"
                    ),
                ));
            }
            return Ok(());
        }
        self.out.append(frame)
    }
}

/// The outside world's side: appends one frame to its spool. One writer at a time (the
/// caller holds the lock; see `g3 inject`). Returns the frame's index.
pub fn inject<S: Fs>(fs: &S, dir: &str, frame: &[u8]) -> R<u64> {
    let mut log = Log::open(fs, &spool_path(dir, &[]))?;
    log.append(frame)?;
    Ok(log.count() - 1)
}
