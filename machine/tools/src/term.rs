//! The picture a terminal shows after the bytes the display wrote: cursor moves
//! `ESC [ row ; col H`, background colour `ESC [ 48 ; 5 ; n m`, erase `ESC [ .. J`; every
//! other escape sequence is ignored and every other byte from 32 up is put at the cursor.
//! This is the whole of what `render_op` (deep/hol/display/displayScript.sml) emits.

pub const W: usize = 80;
pub const H: usize = 24;

#[derive(Clone, PartialEq, Eq)]
pub struct Term {
    /// (glyph, background colour 0..255)
    pub cells: Vec<(u8, u8)>,
    x: i64,
    y: i64,
    attr: u8,
    /// an unfinished escape sequence
    esc: Vec<u8>,
}

impl Default for Term {
    fn default() -> Self {
        Term { cells: vec![(b' ', 0); W * H], x: 0, y: 0, attr: 0, esc: vec![] }
    }
}

impl Term {
    /// Feeds bytes; returns the cells that changed, as indices `y * 80 + x`.
    pub fn feed(&mut self, data: &[u8], changed: &mut Vec<usize>) {
        for &b in data {
            if !self.esc.is_empty() {
                if self.esc.len() == 1 {
                    if b == b'[' {
                        self.esc.push(b);
                    } else {
                        self.esc.clear();
                        self.put(b, changed);
                    }
                } else if (64..=126).contains(&b) {
                    let body = String::from_utf8_lossy(&self.esc[2..]).into_owned();
                    self.esc.clear();
                    match b {
                        b'H' => {
                            let (r, c) = body.split_once(';').unwrap_or((&body, ""));
                            self.y = r.parse::<i64>().unwrap_or(1) - 1;
                            self.x = c.parse::<i64>().unwrap_or(1) - 1;
                        }
                        b'm' => {
                            if let Some(n) = body.strip_prefix("48;5;").and_then(|n| n.parse::<u32>().ok()) {
                                self.attr = n as u8;
                            }
                        }
                        b'J' => {
                            for (i, c) in self.cells.iter_mut().enumerate() {
                                if *c != (b' ', 0) {
                                    *c = (b' ', 0);
                                    changed.push(i);
                                }
                            }
                        }
                        _ => {}
                    }
                } else if self.esc.len() < 64 {
                    self.esc.push(b);
                } else {
                    self.esc.clear();
                }
            } else if b == 27 {
                self.esc.push(b);
            } else {
                self.put(b, changed);
            }
        }
    }
    fn put(&mut self, b: u8, changed: &mut Vec<usize>) {
        if (0..H as i64).contains(&self.y) && (0..W as i64).contains(&self.x) && b >= 32 {
            let i = self.y as usize * W + self.x as usize;
            if self.cells[i] != (b, self.attr) {
                self.cells[i] = (b, self.attr);
                changed.push(i);
            }
            self.x += 1;
        }
    }
    /// One line of text per row, trailing spaces removed; with `colour`, each cell as `glyph:colour `.
    pub fn text(&self, colour: bool) -> String {
        let mut out = String::new();
        for row in self.cells.chunks(W) {
            let mut line = String::new();
            for &(g, a) in row {
                // bytes are shown as the Latin-1 characters they are
                if colour {
                    line.push_str(&format!("{}:{} ", g as char, a));
                } else {
                    line.push(g as char);
                }
            }
            out.push_str(line.trim_end());
            out.push('\n');
        }
        out
    }
}
