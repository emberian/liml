//! The contracts as state machines. Each model here is the thing design/MACHINE.md states
//! in prose and as a HOL definition; the property tests drive the real device and the
//! model with the same calls and compare.

use std::collections::BTreeMap;

/// The journal: a list of records and a cursor.
///
/// ```text
/// jget  (recs, cur) = if cur < LENGTH recs then (EL cur recs, (recs, cur + 1)) else (none, (recs, cur))
/// jput r (recs, cur) = (recs ++ [r], LENGTH recs + 1)          -- returns only when r is durable
/// stop  (recs, cur) pending = (recs' , 0)  where recs' = recs  or  recs' = recs ++ [r], pending = SOME r
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct JournalModel {
    pub recs: Vec<Vec<u8>>,
    pub cursor: usize,
}
impl JournalModel {
    pub fn jget(&mut self) -> Option<Vec<u8>> {
        let r = self.recs.get(self.cursor).cloned();
        if r.is_some() {
            self.cursor += 1;
        }
        r
    }
    pub fn jput(&mut self, r: &[u8]) {
        self.recs.push(r.to_vec());
        self.cursor = self.recs.len();
    }
    /// The process stopped, perhaps inside `jput pending`, and another opened the journal
    /// and found `found`. Says whether the contract allows that, and adopts it.
    pub fn reopen(&mut self, found: &[Vec<u8>], pending: Option<&[u8]>) -> Result<(), String> {
        let n = self.recs.len();
        let ok = found.len() >= n
            && found[..n] == self.recs[..]
            && (found.len() == n || (found.len() == n + 1 && pending == Some(&found[n][..])));
        if !ok {
            return Err(format!(
                "journal after a stop: {} acknowledged records, {} found{}",
                n,
                found.len(),
                if found.len() >= n && found[..n] == self.recs[..] {
                    ""
                } else {
                    ", and an acknowledged record changed"
                }
            ));
        }
        self.recs = found.to_vec();
        self.cursor = 0;
        Ok(())
    }
}

/// Several vats and one spool: what every acknowledged call has established. `V` names a vat.
///
/// The spool is a partial map from (sender, index) to bytes that only grows and never
/// changes an entry. A journal is a list of deliveries. `emit` by a vat whose process has
/// emitted `n` messages so far names entry (vat, n): absent, it is added; present and
/// equal, nothing happens; present and different is a refusal (the journal being replayed
/// is not the one that produced the spool).
#[derive(Clone, Debug)]
pub struct ClusterModel<V: Ord + Clone> {
    pub spool: BTreeMap<(V, u64), Vec<u8>>,
    pub journals: BTreeMap<V, JournalModel>,
}
impl<V: Ord + Clone + std::fmt::Debug> Default for ClusterModel<V> {
    fn default() -> Self {
        ClusterModel { spool: BTreeMap::new(), journals: BTreeMap::new() }
    }
}
impl<V: Ord + Clone + std::fmt::Debug> ClusterModel<V> {
    /// An acknowledged `emit` (or an acknowledged injection by the outside world).
    pub fn emitted(&mut self, v: &V, n: u64, bytes: &[u8]) -> Result<(), String> {
        match self.spool.get(&(v.clone(), n)) {
            Some(old) if old != bytes => Err(format!("message ({v:?},{n}) changed in the spool")),
            Some(_) => Ok(()),
            None => {
                self.spool.insert((v.clone(), n), bytes.to_vec());
                Ok(())
            }
        }
    }
    pub fn journal(&mut self, v: &V) -> &mut JournalModel {
        self.journals.entry(v.clone()).or_default()
    }
}

/// The video device, written plainly: a function from pixel coordinates to three bytes,
/// changed one pixel and one channel at a time.
///
/// ```text
/// vram : (num # num) -> (word8 # word8 # word8), all zero at power-on, defined on x < 1024, y < 768
/// xfer Copy s d = s            xfer Or s d = d && s        xfer Xor s d = d ?? ~s
/// xfer Bic s d = d || ~s       xfer (Blend a) s d = (s * a + d * (255 - a)) DIV 255
/// span (y, x0, x1, mode, paint) v = \(x, y'). if y' = y /\ x0 <= x /\ x < x1 /\ x < 1024 /\ y < 768
///                                            then xfer mode (paint_at paint x y) (v (x, y')) else v (x, y')
/// SPANS msg v = if well_formed msg then FOLDL (\v s. span s v) v (spans msg) else v
/// ```
#[derive(Clone, PartialEq, Eq)]
pub struct VideoModel {
    pub px: Vec<[u8; 3]>,
}
impl Default for VideoModel {
    fn default() -> Self {
        VideoModel { px: vec![[0; 3]; 1024 * 768] }
    }
}
impl VideoModel {
    fn xfer(mode: u8, a: u8, s: u8, d: u8) -> u8 {
        match mode {
            0 => s,
            1 => d & s,
            2 => d ^ !s,
            3 => d | !s,
            _ => ((s as u32 * a as u32 + d as u32 * (255 - a as u32)) / 255) as u8,
        }
    }
    /// Applies a SPANS message; false (and no change) if it is malformed.
    pub fn spans(&mut self, msg: &[u8]) -> bool {
        let mut next = self.clone();
        let mut at = 0;
        let take = |at: &mut usize, n: usize| -> Option<&[u8]> {
            let s = msg.get(*at..*at + n)?;
            *at += n;
            Some(s)
        };
        while at < msg.len() {
            let Some(h) = take(&mut at, 9) else { return false };
            let word = |i: usize| h[i] as usize + 256 * h[i + 1] as usize;
            let (y, x0, x1, mode, alpha, paint) = (word(0), word(2), word(4), h[6], h[7], h[8]);
            if x1 < x0 || mode > 4 || paint > 2 {
                return false;
            }
            let Some(data) = take(&mut at, [3, 16, 3 * (x1 - x0)][paint as usize]) else { return false };
            for x in x0..x1 {
                if x >= 1024 || y >= 768 {
                    continue;
                }
                let src: [u8; 3] = match paint {
                    0 => [data[0], data[1], data[2]],
                    1 => {
                        let row = data[(y + 8 - data[9] as usize % 8) % 8];
                        let on = (row << ((x + 8 - data[8] as usize % 8) % 8)) & 0x80 != 0;
                        let c = if on { 10 } else { 13 };
                        [data[c], data[c + 1], data[c + 2]]
                    }
                    _ => {
                        let i = 3 * (x - x0);
                        [data[i], data[i + 1], data[i + 2]]
                    }
                };
                let d = &mut next.px[y * 1024 + x];
                for c in 0..3 {
                    d[c] = Self::xfer(mode, alpha, src[c], d[c]);
                }
            }
        }
        *self = next;
        true
    }
    pub fn blit(&mut self, x: usize, y: usize, w: usize, h: usize, rgb: &[u8]) {
        for j in 0..h {
            for i in 0..w {
                if x + i < 1024 && y + j < 768 {
                    self.px[(y + j) * 1024 + x + i] =
                        [rgb[3 * (j * w + i)], rgb[3 * (j * w + i) + 1], rgb[3 * (j * w + i) + 2]];
                }
            }
        }
    }
}

/// The store: a finite map from names to bytes.
///
/// ```text
/// PUT n b m = if n IN FDOM m then (if m ' n = b then (SAME, m) else (CONFLICT, m)) else (OK, m |+ (n, b))
/// SET n b m = (OK, m |+ (n, b))        DEL n m = if n IN FDOM m then (OK, m \\ n) else (NOT_FOUND, m)
/// GET n m   = if n IN FDOM m then (OK, m ' n) else NOT_FOUND
/// any of PUT, SET may instead answer NO_SPACE or IO and leave m unchanged;
/// a stop inside an operation leaves m or the m the operation would have made
/// ```
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct StoreModel {
    pub cells: BTreeMap<String, Vec<u8>>,
}

/// The sound device's PCM path with no tone playing: a queue of frames.
///
/// ```text
/// write fs q   = q ++ TAKE (CAP - LENGTH q) fs
/// play n q     = (TAKE n q ++ REPLICATE (n - LENGTH q) silence, DROP n q)
/// ```
#[derive(Default)]
pub struct PcmModel {
    pub q: std::collections::VecDeque<[i16; 2]>,
}
impl PcmModel {
    pub fn write(&mut self, frames: &[[i16; 2]], cap: usize) {
        let room = cap - self.q.len();
        self.q.extend(frames.iter().take(room));
    }
    pub fn play(&mut self, n: usize) -> Vec<[i16; 2]> {
        (0..n).map(|_| self.q.pop_front().unwrap_or([0, 0])).collect()
    }
}
