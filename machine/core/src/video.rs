//! The video device: 1024 by 768 pixels of 24-bit colour and the commands that change them.
//! This is the device that runs; `oracle::VideoModel` is the same contract written as
//! plainly as possible, and `tests/video.rs` holds the two together.

use crate::codec::u16le;

pub const W: usize = 1024;
pub const H: usize = 768;

pub const OP_SPANS: u8 = 1;
pub const OP_CURSOR: u8 = 2;
pub const OP_BLIT: u8 = 3;
pub const OP_READ: u8 = 4;

/// Reply status of a video command, in `a[0]`.
pub const OK: u8 = 0;
pub const MALFORMED: u8 = 2;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Cursor {
    /// 16 rows of 2 bytes, most significant bit leftmost; 1 = black
    pub bits: [u8; 32],
    /// 1 = opaque
    pub mask: [u8; 32],
    pub hx: u8,
    pub hy: u8,
}

pub struct Vram {
    /// 0x00RRGGBB, row by row
    pub px: Vec<u32>,
    pub cursor: Option<Cursor>,
    /// counts commands that changed a pixel or the cursor, so a presenter can skip unchanged frames
    pub generation: u64,
}

impl Default for Vram {
    fn default() -> Self {
        Vram { px: vec![0; W * H], cursor: None, generation: 0 }
    }
}

#[inline]
fn xfer(mode: u8, alpha: u32, s: u32, d: u32) -> u32 {
    match mode {
        0 => s,
        1 => d & s,
        2 => d ^ (!s & 0x00ff_ffff),
        3 => d | (!s & 0x00ff_ffff),
        _ => {
            let ch = |sh: u32| (((s >> sh) & 255) * alpha + ((d >> sh) & 255) * (255 - alpha)) / 255;
            ch(16) << 16 | ch(8) << 8 | ch(0)
        }
    }
}

fn rgb(b: &[u8]) -> u32 {
    (b[0] as u32) << 16 | (b[1] as u32) << 8 | b[2] as u32
}

struct Span<'a> {
    y: usize,
    x0: usize,
    x1: usize,
    mode: u8,
    alpha: u32,
    paint: u8,
    data: &'a [u8],
}

/// Cuts a SPANS message into spans, or says it is malformed.
fn parse(mut b: &[u8]) -> Option<Vec<Span<'_>>> {
    let mut out = vec![];
    while !b.is_empty() {
        if b.len() < 9 {
            return None;
        }
        let (y, x0, x1) = (u16le(b, 0) as usize, u16le(b, 2) as usize, u16le(b, 4) as usize);
        let (mode, alpha, paint) = (b[6], b[7] as u32, b[8]);
        if x1 < x0 || mode > 4 {
            return None;
        }
        let n = match paint {
            0 => 3,
            1 => 16,
            2 => 3 * (x1 - x0),
            _ => return None,
        };
        if b.len() < 9 + n {
            return None;
        }
        out.push(Span { y, x0, x1, mode, alpha, paint, data: &b[9..9 + n] });
        b = &b[9 + n..];
    }
    Some(out)
}

impl Vram {
    /// One command: `c` is `op :: arguments`, `a` receives the reply. Returns false if the
    /// command is not one of this device's.
    pub fn command(&mut self, c: &[u8], a: &mut [u8]) -> bool {
        let Some((&op, args)) = c.split_first() else { return false };
        let status = match op {
            OP_SPANS => self.spans(args),
            OP_CURSOR => self.set_cursor(args),
            OP_BLIT => self.blit(args),
            OP_READ => self.read(args, a),
            _ => return false,
        };
        if let Some(s) = a.first_mut() {
            *s = status;
        }
        true
    }

    fn spans(&mut self, b: &[u8]) -> u8 {
        let Some(spans) = parse(b) else { return MALFORMED };
        for s in spans {
            if s.y >= H {
                continue;
            }
            let (lo, hi) = (s.x0.min(W), s.x1.min(W));
            let row = &mut self.px[s.y * W..(s.y + 1) * W];
            match s.paint {
                0 => {
                    let c = rgb(s.data);
                    if s.mode == 0 {
                        row[lo..hi].fill(c);
                    } else {
                        for d in &mut row[lo..hi] {
                            *d = xfer(s.mode, s.alpha, c, *d);
                        }
                    }
                }
                1 => {
                    let (ax, ay) = (s.data[8] as usize % 8, s.data[9] as usize % 8);
                    let bits = s.data[(s.y + 8 - ay) % 8];
                    let (fg, bg) = (rgb(&s.data[10..]), rgb(&s.data[13..]));
                    for (x, d) in row.iter_mut().enumerate().take(hi).skip(lo) {
                        let on = bits & (0x80 >> ((x + 8 - ax) % 8)) != 0;
                        *d = xfer(s.mode, s.alpha, if on { fg } else { bg }, *d);
                    }
                }
                _ => {
                    for (x, d) in row.iter_mut().enumerate().take(hi).skip(lo) {
                        *d = xfer(s.mode, s.alpha, rgb(&s.data[3 * (x - s.x0)..]), *d);
                    }
                }
            }
        }
        self.generation += 1;
        OK
    }

    fn set_cursor(&mut self, b: &[u8]) -> u8 {
        if b.is_empty() {
            self.cursor = None;
        } else if b.len() == 66 {
            self.cursor = Some(Cursor {
                bits: b[..32].try_into().unwrap(),
                mask: b[32..64].try_into().unwrap(),
                hx: b[64],
                hy: b[65],
            });
        } else {
            return MALFORMED;
        }
        self.generation += 1;
        OK
    }

    fn rect(b: &[u8]) -> Option<(usize, usize, usize, usize)> {
        (b.len() >= 8).then(|| (u16le(b, 0) as usize, u16le(b, 2) as usize, u16le(b, 4) as usize, u16le(b, 6) as usize))
    }

    fn blit(&mut self, b: &[u8]) -> u8 {
        let Some((x, y, w, h)) = Self::rect(b) else { return MALFORMED };
        if b.len() != 8 + 3 * w * h {
            return MALFORMED;
        }
        for j in 0..h {
            for i in 0..w {
                if x + i < W && y + j < H {
                    self.px[(y + j) * W + x + i] = rgb(&b[8 + 3 * (j * w + i)..]);
                }
            }
        }
        self.generation += 1;
        OK
    }

    /// `a` = status, then 3 bytes a pixel, row by row; pixels outside the screen read as black.
    fn read(&self, b: &[u8], a: &mut [u8]) -> u8 {
        let Some((x, y, w, h)) = Self::rect(b) else { return MALFORMED };
        if b.len() != 8 || a.len() < 1 + 3 * w * h {
            return MALFORMED;
        }
        for j in 0..h {
            for i in 0..w {
                let p = if x + i < W && y + j < H { self.px[(y + j) * W + x + i] } else { 0 };
                let at = 1 + 3 * (j * w + i);
                a[at..at + 3].copy_from_slice(&[(p >> 16) as u8, (p >> 8) as u8, p as u8]);
            }
        }
        OK
    }

    /// The frame as shown: the pixels with the pointer drawn over them at (`mx`, `my`).
    pub fn present(&self, mx: i32, my: i32, out: &mut [u32]) {
        out.copy_from_slice(&self.px);
        let Some(c) = &self.cursor else { return };
        for j in 0..16i32 {
            for i in 0..16i32 {
                let (x, y) = (mx - c.hx as i32 + i, my - c.hy as i32 + j);
                let bit = |m: &[u8; 32]| m[(j * 2 + i / 8) as usize] & (0x80 >> (i % 8)) != 0;
                if bit(&c.mask) && (0..W as i32).contains(&x) && (0..H as i32).contains(&y) {
                    out[y as usize * W + x as usize] = if bit(&c.bits) { 0 } else { 0x00ff_ffff };
                }
            }
        }
    }
}
