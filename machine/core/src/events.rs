//! The queue between the devices and `recv`: every input the machine gives a program.
//! An event is `port :: kind :: bytes`.

use std::collections::VecDeque;

pub const SYS: u8 = 0;
pub const VIDEO: u8 = 1;
pub const INPUT: u8 = 2;
pub const CLOCK: u8 = 3;
pub const SOUND: u8 = 4;
pub const STORE: u8 = 5;
pub const PRAM: u8 = 6;
pub const NET: u8 = 7;
pub const SERIAL: u8 = 8;
pub const IR: u8 = 9;
pub const LOGS: u8 = 10;

pub const SYS_BOOT: u8 = 1;
pub const SYS_OVERRUN: u8 = 2;
pub const IN_DOWN: u8 = 1;
pub const IN_UP: u8 = 2;
pub const IN_MOVE: u8 = 3;
pub const IN_KEY: u8 = 4;
pub const IN_KEYUP: u8 = 5;
pub const IN_WHEEL: u8 = 6;
pub const CLOCK_TICK: u8 = 1;
pub const CLOCK_TIMER: u8 = 2;
pub const CLOCK_RTC: u8 = 3;

/// Events the queue holds before it starts losing them.
pub const CAP: usize = 1024;

/// An input event: 20 bytes after the port.
#[allow(clippy::too_many_arguments)]
pub fn input(kind: u8, mods: u8, x: u16, y: u16, code: u16, ch: u32, t: u64) -> Vec<u8> {
    let mut e = vec![INPUT, kind, mods];
    e.extend_from_slice(&x.to_le_bytes());
    e.extend_from_slice(&y.to_le_bytes());
    e.extend_from_slice(&code.to_le_bytes());
    e.extend_from_slice(&ch.to_le_bytes());
    e.extend_from_slice(&t.to_le_bytes());
    e
}

pub fn tick(n: u32, missed: u16, t: u64) -> Vec<u8> {
    let mut e = vec![CLOCK, CLOCK_TICK];
    e.extend_from_slice(&n.to_le_bytes());
    e.extend_from_slice(&missed.to_le_bytes());
    e.extend_from_slice(&t.to_le_bytes());
    e
}

/// What the contract says of the queue:
///
/// * events come out in the order they went in;
/// * a pointer move that arrives while the newest queued event is a move of the same seat replaces it;
/// * a tick that arrives while a tick is queued is counted in that tick's `missed` and not queued;
/// * when `CAP` events are queued a new event is lost, and the next event delivered is
///   `SYS OVERRUN n` with the number lost since the last such report. Nothing is lost silently.
#[derive(Default)]
pub struct EventQueue {
    q: VecDeque<Vec<u8>>,
    lost: u32,
}

impl EventQueue {
    pub fn push(&mut self, e: Vec<u8>) {
        if e[0] == INPUT && e[1] == IN_MOVE {
            if let Some(last) = self.q.back_mut() {
                // the same seat's pointer (the top two bits of mods name the seat)
                if last[0] == INPUT && last[1] == IN_MOVE && last[2] >> 6 == e[2] >> 6 {
                    *last = e;
                    return;
                }
            }
        }
        if e[0] == CLOCK && e[1] == CLOCK_TICK {
            if let Some(t) = self.q.iter_mut().find(|x| x[0] == CLOCK && x[1] == CLOCK_TICK) {
                let m = u16::from_le_bytes([t[6], t[7]]).saturating_add(1);
                t[6..8].copy_from_slice(&m.to_le_bytes());
                return;
            }
        }
        if self.q.len() >= CAP {
            self.lost = self.lost.saturating_add(1);
        } else {
            self.q.push_back(e);
        }
    }
    pub fn pop(&mut self) -> Option<Vec<u8>> {
        if self.lost > 0 {
            let mut e = vec![SYS, SYS_OVERRUN];
            e.extend_from_slice(&self.lost.to_le_bytes());
            self.lost = 0;
            return Some(e);
        }
        self.q.pop_front()
    }
    pub fn is_empty(&self) -> bool {
        self.q.is_empty() && self.lost == 0
    }
}
