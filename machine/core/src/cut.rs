//! The capture's cut over legacy journals, as functions of the bytes read: `ccJ` of
//! deep/screenshot/hol/sys/vatMarkerScript.sml. A record's colour is its byte 4 (byte 1 of
//! the message it holds); a spool message's colour is its byte 1.

use crate::legacy::REC;

/// The highest colour in a journal.
pub fn max_colour(journal: &[u8]) -> u8 {
    journal.chunks_exact(REC).map(|r| r[4]).max().unwrap_or(0)
}

/// The index of the first record of colour at least `k`: the journal is cut before it.
pub fn first_coloured(journal: &[u8], k: u8) -> Option<usize> {
    journal.chunks_exact(REC).position(|r| r[4] >= k)
}
