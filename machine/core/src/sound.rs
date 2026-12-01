//! The sound device's mixer: a queue of 16-bit stereo frames at 44100 Hz, four tone voices
//! and one channel of 8-bit samples, summed and clipped. The host's audio thread calls
//! `fill`; what it is given is what the speaker gets.

use std::collections::VecDeque;

pub const RATE: u32 = 44100;
/// Frames the PCM queue holds (about 1.5 s). A write beyond it loses its excess.
pub const PCM_CAP: usize = 65536;
pub const VOICES: usize = 4;

#[derive(Clone, Copy, Debug)]
struct Note {
    wave: u8,
    step: u32,
    frames: u32,
    amp: i32,
}

#[derive(Default)]
struct Voice {
    q: VecDeque<Note>,
    phase: u32,
    lfsr: u16,
}

#[derive(Default)]
pub struct Mixer {
    pcm: VecDeque<[i16; 2]>,
    voices: [Voice; VOICES],
    /// (rate, samples) and a position in 16.16 fixed point
    samples: VecDeque<(u32, Vec<i8>)>,
    sample_pos: u64,
    /// frames handed to the host since power-on
    pub played: u64,
    /// frames of PCM refused because the queue was full
    pub dropped: u64,
    /// one-shot: report when the PCM queue is at or below this many frames
    pub watermark: Option<usize>,
}

impl Mixer {
    /// Queues frames (`s16le` left, right). Returns how many frames were accepted.
    pub fn pcm(&mut self, bytes: &[u8]) -> usize {
        let room = PCM_CAP - self.pcm.len();
        let n = (bytes.len() / 4).min(room);
        for f in bytes.chunks_exact(4).take(n) {
            self.pcm.push_back([i16::from_le_bytes([f[0], f[1]]), i16::from_le_bytes([f[2], f[3]])]);
        }
        self.dropped += (bytes.len() / 4 - n) as u64;
        n
    }
    pub fn queued(&self) -> usize {
        self.pcm.len()
    }
    /// A tone on a voice, after the tones already queued there. `wave`: 0 square, 1 triangle, 2 sine, 3 noise.
    pub fn note(&mut self, voice: u8, wave: u8, hz: u16, ms: u16, vol: u8) -> bool {
        if voice as usize >= VOICES || wave > 3 {
            return false;
        }
        let step = ((hz as u64) << 32) / RATE as u64;
        self.voices[voice as usize].q.push_back(Note {
            wave,
            step: step as u32,
            frames: ms as u32 * RATE / 1000,
            amp: vol as i32 * 32,
        });
        true
    }
    /// Signed 8-bit mono samples at `rate`, after the samples already queued.
    pub fn samples(&mut self, rate: u16, data: &[u8]) {
        if rate > 0 && !data.is_empty() {
            self.samples.push_back((rate as u32, data.iter().map(|&b| b as i8).collect()));
        }
    }
    pub fn flush(&mut self) {
        self.pcm.clear();
        self.samples.clear();
        self.sample_pos = 0;
        for v in &mut self.voices {
            v.q.clear();
        }
    }
    /// Fills `out` (left, right, left, ...). Returns true when the watermark was reached.
    pub fn fill(&mut self, out: &mut [i16]) -> bool {
        for f in out.chunks_exact_mut(2) {
            let [mut l, mut r] = self.pcm.pop_front().map_or([0i32; 2], |p| [p[0] as i32, p[1] as i32]);
            let mut mono = 0i32;
            for v in &mut self.voices {
                let Some(n) = v.q.front_mut() else { continue };
                let x = match n.wave {
                    0 => {
                        if v.phase < 1 << 31 {
                            n.amp
                        } else {
                            -n.amp
                        }
                    }
                    1 => {
                        let p = (v.phase >> 16) as i32; // 0..65535
                        let tri = if p < 32768 { p - 16384 } else { 49152 - p }; // -16384..16384
                        n.amp * tri / 16384
                    }
                    2 => (n.amp as f32 * (v.phase as f32 * (std::f32::consts::TAU / 4_294_967_296.0)).sin()) as i32,
                    _ => {
                        if v.lfsr & 1 != 0 {
                            n.amp
                        } else {
                            -n.amp
                        }
                    }
                };
                mono += x;
                let (next, wrapped) = v.phase.overflowing_add(n.step);
                v.phase = next;
                if wrapped || v.lfsr == 0 {
                    // a 16-bit maximal LFSR, stepped once a period
                    let s = if v.lfsr == 0 { 0xACE1 } else { v.lfsr };
                    v.lfsr = (s >> 1) ^ (if s & 1 != 0 { 0xB400 } else { 0 });
                }
                n.frames = n.frames.saturating_sub(1);
                if n.frames == 0 {
                    v.q.pop_front();
                    v.phase = 0;
                }
            }
            if let Some((rate, data)) = self.samples.front() {
                mono += (data[(self.sample_pos >> 16) as usize] as i32) << 6;
                self.sample_pos += ((*rate as u64) << 16) / RATE as u64;
                if (self.sample_pos >> 16) as usize >= data.len() {
                    self.samples.pop_front();
                    self.sample_pos = 0;
                }
            }
            l += mono;
            r += mono;
            f[0] = l.clamp(-32768, 32767) as i16;
            f[1] = r.clamp(-32768, 32767) as i16;
            self.played += 1;
        }
        match self.watermark {
            Some(w) if self.pcm.len() <= w => {
                self.watermark = None;
                true
            }
            _ => false,
        }
    }
}
