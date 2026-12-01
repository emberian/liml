//! The outside world of the living display, and the capture. None of this is a vat: the
//! vats are the program `living` (deep/hol/livingProg) on the multi-vat link, one process
//! per vat, sharing a system directory (journals `j.<id>`, spool `spool/<sender>.<index>`).
//! Replaces `living_tool.c`; the files written and the text printed are the same.
//!
//!   living_tool front DIR      the terminal: every byte typed and every mouse report is
//!                              injected as a message from the outside world (sender 255) to
//!                              the compositor (vat 1); once a second the clock (2) and the
//!                              feed (4) are sent the wall-clock time; every message the
//!                              compositor addresses to the screen (254) is written to the
//!                              terminal, in order, from the first. ctrl-\ starts a capture
//!                              into DIR.cap<n> and keeps going; ctrl-Q quits.
//!   living_tool cut DIR OUT    a capture while the vats run: inject a marker of colour K (one
//!                              more than any colour in the journals) to every vat that has a
//!                              journal, wait until every such journal holds a record of
//!                              colour >= K, then copy, file by file: each journal up to its
//!                              first record of colour >= K, each vat's spool up to its first
//!                              message of colour >= K, and the outside world's spool whole,
//!                              last. This is vatMarker's ccJ / ccG.
//!   living_tool screen DIR     the bytes of every screen message of the compositor, concatenated
//!   living_tool inject DIR DST K A...   one message from the outside world: [DST; 0; K; A...]
//!
//! What stops this being ML: nothing in what it computes. `cut` reads files and takes
//! prefixes, `front` forwards bytes; both need only the store, input and clock devices of
//! design/MACHINE.md. It is Rust because the tree has no CakeML program built on those
//! devices yet (OPEN.md O20, O32).

use g3_core::cut::{first_coloured, max_colour};
use g3_core::fs::RealFs;
use g3_core::legacy::Output;
use g3_core::legacy::{inject, MAXIDX, REC};
use g3_host::{libc, tty, Fd};
use g3_tools::{atoi, world_next};
use std::io::Write;

struct World {
    fs: RealFs,
    dir: String,
    next: u64,
}
impl World {
    fn new(dir: &str) -> World {
        World { fs: g3_host::real_fs(), dir: dir.into(), next: world_next(dir) }
    }
    fn inject(&mut self, m: &[u8]) -> std::io::Result<u64> {
        inject(&self.fs, &self.dir, std::process::id(), &mut self.next, m)
    }
}

// ---------- the capture ----------

fn find_vats(dir: &str) -> Vec<u8> {
    g3_tools::journal_ids(dir)
        .iter()
        .filter_map(|s| s.parse::<u32>().ok())
        .filter(|v| (1..=253).contains(v))
        .map(|v| v as u8)
        .collect()
}

fn copy_prefix(from: &str, to: &str, upto: Option<u64>) -> std::io::Result<()> {
    let mut b = std::fs::read(from)?;
    if let Some(n) = upto {
        b.truncate(n as usize);
    }
    let mut f = std::fs::File::create(to)?;
    f.write_all(&b)?;
    f.sync_all()
}

fn cut(dir: &str, out: &str) -> i32 {
    let vats = find_vats(dir);
    if vats.is_empty() {
        eprintln!("cut: no journals in {dir}");
        return 2;
    }
    let jpath = |v: u8| format!("{dir}/j.{v}");
    let read = |v: u8| std::fs::read(jpath(v)).unwrap_or_default();
    let maxc = vats.iter().map(|&v| max_colour(&read(v))).max().unwrap_or(0);
    if maxc == 255 {
        eprintln!("cut: colours exhausted");
        return 2;
    }
    let k = maxc + 1;
    // the markers: the outside world tells every vat the new colour
    let mut world = World::new(dir);
    for &v in &vats {
        if let Err(e) = world.inject(&[v, k, 9]) {
            eprintln!("cut: marker: {e}");
            return 1;
        }
    }
    // wait until every vat has consumed a record of the new colour
    let mut done = false;
    for _ in 0..1500 {
        if vats.iter().all(|&v| first_coloured(&read(v), k).is_some()) {
            done = true;
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    if !done {
        eprintln!("cut: a vat did not take its marker");
        return 1;
    }
    // copy, file by file, while the vats keep running
    if let Err(e) = std::fs::create_dir_all(format!("{out}/spool")) {
        eprintln!("{out}: {e}");
        return 1;
    }
    let mut lines = vec![];
    for &v in &vats {
        let first = first_coloured(&read(v), k).unwrap_or(0) as u64;
        if let Err(e) = copy_prefix(&jpath(v), &format!("{out}/j.{v}"), Some(first * REC as u64)) {
            eprintln!("cut: journal: {e}");
            return 1;
        }
        let mut j = 0;
        while j < MAXIDX {
            let path = format!("{dir}/spool/{v}.{j}");
            let Ok(m) = std::fs::read(&path) else { break }; // not emitted yet
            if m.len() >= 2 && m[1] >= k {
                break; // the first message of the new colour
            }
            if let Err(e) = copy_prefix(&path, &format!("{out}/spool/{v}.{j}"), None) {
                eprintln!("cut: spool: {e}");
                return 1;
            }
            j += 1;
        }
        lines.push(format!("cut: vat {v}: {first} journal records, {j} messages sent"));
    }
    // the outside world's spool, whole, last
    let mut nu = 0;
    while nu < MAXIDX {
        let path = format!("{dir}/spool/255.{nu}");
        if !std::path::Path::new(&path).exists() {
            break;
        }
        if let Err(e) = copy_prefix(&path, &format!("{out}/spool/255.{nu}"), None) {
            eprintln!("cut: user spool: {e}");
            return 1;
        }
        nu += 1;
    }
    println!("cut: colour {k}; user messages {nu}");
    // messages in the cut that no journal of the cut has consumed
    let seen = g3_tools::consumed(out);
    let pending = g3_tools::load_spool(out, 1)
        .iter()
        .filter(|m| (1..=253).contains(&m.dst()) && !seen.contains(&(m.s, m.i)))
        .count();
    for l in lines {
        println!("{l}");
    }
    println!("cut: {pending} messages in flight in the cut");
    0
}

// ---------- the screen ----------

/// Writes every screen message of the compositor not yet written.
fn pump_screen(dir: &str, next: &mut u64, out: &mut Fd) {
    loop {
        let Ok(b) = std::fs::read(format!("{dir}/spool/1.{next}")) else {
            break;
        };
        if b.len() >= 2 && b[0] == 254 {
            let _ = out.write(&b[2..]);
        }
        *next += 1;
    }
}

// ---------- the terminal ----------

fn title(t: &str) {
    let _ = Fd(1).write(format!("\x1b]0;{t}\x07").as_bytes());
}

fn front(dir: &str, me: &str) -> i32 {
    let mut world = World::new(dir);
    let mut screen_next = 0;
    let mut out = Fd(1);
    let is_tty = unsafe { libc::isatty(0) } != 0;
    if is_tty {
        tty::raw_full();
    }
    let bye = |code: i32| -> i32 {
        if is_tty {
            let _ = Fd(1).write(b"\x1b[24;1H\r");
            tty::restore();
        }
        code
    };
    title("living display");
    let mut last = 0;
    let mut ncap = 0;
    let mut capping: Option<(std::process::Child, String)> = None;
    loop {
        pump_screen(dir, &mut screen_next, &mut out);
        let now = unsafe { libc::time(std::ptr::null_mut()) };
        if now != last {
            let mut tm: libc::tm = unsafe { std::mem::zeroed() };
            unsafe { libc::localtime_r(&now, &mut tm) };
            for dst in [2u8, 4] {
                let _ = world.inject(&[dst, 0, 7, tm.tm_hour as u8, tm.tm_min as u8, tm.tm_sec as u8]);
            }
            last = now;
        }
        if let Some((child, capdir)) = &mut capping {
            if let Ok(Some(st)) = child.try_wait() {
                title(&format!(
                    "living display: captured into {capdir} ({})",
                    if st.success() { "ok" } else { "FAILED, see cut.log" }
                ));
                capping = None;
            }
        }
        let mut p = libc::pollfd { fd: 0, events: libc::POLLIN, revents: 0 };
        if unsafe { libc::poll(&mut p, 1, 20) } > 0 && p.revents & (libc::POLLIN | libc::POLLHUP) != 0 {
            let mut inb = [0u8; 57];
            let n = unsafe { libc::read(0, inb.as_mut_ptr().cast(), inb.len()) };
            if n <= 0 {
                break;
            }
            let mut m = vec![1u8, 0, 1, 0];
            for &b in &inb[..n as usize] {
                if b == 17 {
                    return bye(0); // ctrl-Q
                }
                if b == 28 && capping.is_none() {
                    // ctrl-\ : capture
                    let mut capdir;
                    loop {
                        ncap += 1;
                        capdir = format!("{dir}.cap{ncap}");
                        if !std::path::Path::new(&capdir).exists() {
                            break;
                        }
                    }
                    let log = std::fs::OpenOptions::new().create(true).append(true).open(format!("{dir}/cut.log"));
                    let mut c = std::process::Command::new(me);
                    c.args(["cut", dir, &capdir]).stdin(std::process::Stdio::null());
                    if let Ok(l) = log {
                        if let Ok(l2) = l.try_clone() {
                            c.stdout(l).stderr(l2);
                        }
                    }
                    if let Ok(child) = c.spawn() {
                        title(&format!("living display: capturing into {capdir} ..."));
                        capping = Some((child, capdir));
                    }
                    continue;
                }
                m.push(b);
            }
            if m.len() > 4 {
                m[3] = (m.len() - 4) as u8;
                let _ = world.inject(&m);
            }
        }
    }
    bye(0)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let a = |i: usize| args.get(i).map(String::as_str);
    let code = match (a(1), args.len()) {
        (Some("front"), 3..) => front(&args[2], &args[0]),
        (Some("cut"), 4..) => cut(&args[2], &args[3]),
        (Some("screen"), 3..) => {
            pump_screen(&args[2], &mut 0, &mut Fd(1));
            0
        }
        (Some("inject"), 5..) => {
            let mut m = vec![atoi(&args[3]), 0];
            m.extend(args[4..].iter().take(59).map(|s| atoi(s)));
            match World::new(&args[2]).inject(&m) {
                Ok(_) => 0,
                Err(_) => 1,
            }
        }
        _ => {
            eprintln!("usage: living_tool front DIR | cut DIR OUT | screen DIR | inject DIR DST KIND ARG...");
            2
        }
    };
    let _ = std::io::stdout().flush();
    std::process::exit(code);
}
