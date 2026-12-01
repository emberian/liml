//! First light: the machine's screen, pointer and sound, live, with what exists today.
//!
//!   g3light living DIR       a front end for the running living display in DIR (start it
//!                            with deep/living/living.sh fresh DIR): the 80x24 cells its
//!                            compiled compositor emits, drawn as glyphs on the 1024x768
//!                            screen through the video device's SPANS command; the pointer,
//!                            in pixels, mapped to cells and sent to the compositor as the
//!                            terminal's mouse reports; keys as their bytes; a tone on a click.
//!   g3light cmd FILE...      each FILE is one device command (port :: op :: arguments, as
//!                            given to ffig3cmd); they are applied in order and the screen
//!                            stays up. Input events are printed.
//!
//! This is a bridge, in Rust, standing where the pixel compositor in ML will stand (peer
//! `desk`): it turns character cells into pixels and pixels into cells, which is not the
//! machine's business and will not be this program's for long. What it shows is that the
//! window, the retrace, the pointer and the tone generator are real.

use g3_core::events as ev;
use g3_core::fs::RealFs;
use g3_core::legacy::inject;
use g3_host::machine::{shared, Shared};
use g3_tools::font::{cell_spans, CELL_H, CELL_W, LEFT};
use g3_tools::term::{Term, W as COLS};
use std::sync::Arc;

fn video(sh: &Shared, c: &[u8]) -> u8 {
    let mut a = [0u8];
    sh.st.lock().unwrap().vram.command(c, &mut a);
    a[0]
}

fn next_event(sh: &Shared, wait: std::time::Duration) -> Option<Vec<u8>> {
    let mut st = sh.st.lock().unwrap();
    if let Some(e) = st.events.pop() {
        return Some(e);
    }
    st = sh.cv.wait_timeout(st, wait).unwrap().0;
    st.events.pop()
}

struct World {
    fs: RealFs,
    dir: String,
    next: u64,
}
impl World {
    fn send(&mut self, m: &[u8]) {
        let _ = inject(&self.fs, &self.dir, std::process::id(), &mut self.next, m);
    }
    /// terminal bytes to the compositor (vat 1), as `living_tool front` sends them
    fn typed(&mut self, bytes: &[u8]) {
        for part in bytes.chunks(57) {
            let mut m = vec![1, 0, 1, part.len() as u8];
            m.extend_from_slice(part);
            self.send(&m);
        }
    }
}

fn living(sh: Arc<Shared>, dir: String) {
    let mut world = World { fs: g3_host::real_fs(), dir: dir.clone(), next: g3_tools::world_next(&dir) };
    let mut term = Term::default();
    let (mut screen_next, mut last_sec, mut held) = (0u64, 0, None::<u16>);
    // every cell once, so the screen is the terminal's from the start
    for i in 0..COLS * 24 {
        video(&sh, &cell_spans(i % COLS, i / COLS, b' ', 0));
    }
    loop {
        // the compositor's screen messages, in order, from the first
        let mut changed = vec![];
        while let Ok(b) = std::fs::read(format!("{dir}/spool/1.{screen_next}")) {
            if b.len() >= 2 && b[0] == 254 {
                term.feed(&b[2..], &mut changed);
            }
            screen_next += 1;
        }
        changed.sort_unstable();
        changed.dedup();
        for i in changed {
            let (g, a) = term.cells[i];
            video(&sh, &cell_spans(i % COLS, i / COLS, g, a));
        }
        // the wall clock, once a second, to the clock (2) and the feed (4)
        let now = unsafe { g3_host::libc::time(std::ptr::null_mut()) };
        if now != last_sec {
            let mut tm: g3_host::libc::tm = unsafe { std::mem::zeroed() };
            unsafe { g3_host::libc::localtime_r(&now, &mut tm) };
            for dst in [2u8, 4] {
                world.send(&[dst, 0, 7, tm.tm_hour as u8, tm.tm_min as u8, tm.tm_sec as u8]);
            }
            last_sec = now;
        }
        let Some(e) = next_event(&sh, std::time::Duration::from_millis(15)) else { continue };
        if e[0] != ev::INPUT {
            continue;
        }
        let (kind, x, y) = (e[1], u16::from_le_bytes([e[3], e[4]]) as usize, u16::from_le_bytes([e[5], e[6]]) as usize);
        let (code, ch) = (u16::from_le_bytes([e[7], e[8]]), u32::from_le_bytes(e[9..13].try_into().unwrap()));
        // pixels to cells
        let (col, row) = (x.saturating_sub(LEFT) / CELL_W, y / CELL_H);
        let inside = x >= LEFT && col < COLS;
        let report = |b: u16, fin: char| format!("\x1b[<{b};{};{}{fin}", col + 1, row + 1).into_bytes();
        match kind {
            ev::IN_DOWN if inside => {
                let b = if code == 1 { 2 } else { 0 };
                held = Some(b);
                world.typed(&report(b, 'M'));
                sh.st.lock().unwrap().mixer.note(0, 0, if b == 0 { 880 } else { 440 }, 40, 120);
            }
            ev::IN_UP => {
                if let Some(b) = held.take() {
                    world.typed(&report(b, 'm'));
                }
            }
            ev::IN_MOVE if inside => {
                if let Some(b) = held {
                    world.typed(&report(b + 32, 'M'));
                }
            }
            ev::IN_KEY => match (code, ch) {
                (0x4f, _) => world.typed(b"\x1b[C"),
                (0x50, _) => world.typed(b"\x1b[D"),
                (0x51, _) => world.typed(b"\x1b[B"),
                (0x52, _) => world.typed(b"\x1b[A"),
                (_, 1..=126) => world.typed(&[if ch == 13 { 10 } else { ch as u8 }]),
                (0x2a, _) => world.typed(&[127]),
                _ => {}
            },
            _ => {}
        }
    }
}

fn commands(sh: Arc<Shared>, files: Vec<String>) {
    for f in &files {
        match std::fs::read(f) {
            Ok(c) if c.len() >= 2 && c[0] == ev::VIDEO => println!("{f}: status {}", video(&sh, &c[1..])),
            Ok(c) if c.len() == 9 && c[0] == ev::SOUND && c[1] == 2 => {
                sh.st.lock().unwrap().mixer.note(
                    c[2],
                    c[3],
                    u16::from_le_bytes([c[4], c[5]]),
                    u16::from_le_bytes([c[6], c[7]]),
                    c[8],
                );
            }
            Ok(_) => println!("{f}: only video commands and sound NOTE are played from files"),
            Err(e) => println!("{f}: {e}"),
        }
    }
    loop {
        if let Some(e) = next_event(&sh, std::time::Duration::from_millis(100)) {
            if e[0] == ev::INPUT && e[1] != ev::IN_MOVE {
                println!("event {e:?}");
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let sh = shared();
    let worker = sh.clone();
    match args.get(1).map(String::as_str) {
        Some("living") if args.len() == 3 => {
            let dir = args[2].clone();
            std::thread::spawn(move || living(worker, dir));
        }
        Some("cmd") if args.len() >= 3 => {
            let files = args[2..].to_vec();
            std::thread::spawn(move || commands(worker, files));
        }
        _ => {
            eprintln!("usage: g3light living DIR | cmd FILE...");
            std::process::exit(2);
        }
    }
    g3_av::run(sh, "Fantasy G3: first light")
}
