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
