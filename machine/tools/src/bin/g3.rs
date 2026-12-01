//! Small tools of the machine room. Each replaces a few lines of Python a demo used.
//!
//!   g3 term FILE [--colour]        the 80x24 picture a terminal shows after the bytes in FILE
//!   g3 flip FILE OFFSET MASK       xor one byte of a file (a tooth)
//!   g3 replace IN OUT FIND WITH    copy IN to OUT with the first occurrence of the bytes FIND
//!                                  (hex) replaced by WITH (hex, same length)
//!   g3 missing DIR                 how many messages the journals of DIR consumed that its spool lacks

use std::io::Write;

fn hex(s: &str) -> Option<Vec<u8>> {
    if s.len() % 2 != 0 {
        return None;
    }
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(s.get(i..i + 2)?, 16).ok()).collect()
}

fn run(args: &[String]) -> Result<i32, String> {
    let a = |i: usize| args.get(i).map(String::as_str).ok_or_else(|| "missing argument".to_string());
    let io = |e: std::io::Error| e.to_string();
    match a(1)? {
        "term" => {
            let data = std::fs::read(a(2)?).map_err(io)?;
            let mut t = g3_tools::term::Term::default();
            t.feed(&data, &mut vec![]);
            // the bytes are Latin-1; written as such, as the tool this replaces did not
            std::io::stdout().write_all(t.text(args.iter().any(|x| x == "--colour")).as_bytes()).map_err(io)?;
            Ok(0)
        }
        "flip" => {
            let mut b = std::fs::read(a(2)?).map_err(io)?;
            let (o, m): (usize, u8) = (a(3)?.parse().map_err(|_| "offset")?, a(4)?.parse().map_err(|_| "mask")?);
            *b.get_mut(o).ok_or("offset beyond the file")? ^= m;
            std::fs::write(a(2)?, b).map_err(io)?;
            Ok(0)
        }
        "replace" => {
            let mut b = std::fs::read(a(2)?).map_err(io)?;
            let (f, w) = (hex(a(4)?).ok_or("FIND is not hex")?, hex(a(5)?).ok_or("WITH is not hex")?);
            if f.len() != w.len() || f.is_empty() {
                return Err("FIND and WITH must have the same length".into());
            }
            let i = b.windows(f.len()).position(|x| x == &f[..]).ok_or("FIND does not occur")?;
            b[i..i + w.len()].copy_from_slice(&w);
            std::fs::write(a(3)?, b).map_err(io)?;
            Ok(0)
        }
        "missing" => {
            let dir = a(2)?;
            let have: std::collections::BTreeSet<(u8, u16)> =
                g3_tools::load_spool(dir, 1).iter().map(|m| (m.s, m.i)).collect();
            let mut bad = 0;
            for id in g3_tools::journal_ids(dir) {
                for r in g3_tools::journal(dir, &id).map_err(io)? {
                    if !have.contains(&(r[1], r[2] as u16 + 256 * r[3] as u16)) {
                        bad += 1;
                    }
                }
            }
            println!("{bad}");
            Ok(0)
        }
        "winject" => {
            // one frame from the outside world to a vat of the machine: enc_vid dest ++ bytes
            let (dir, dest) = (a(2)?, g3_core::codec::parse_vid(a(3)?).ok_or("VID is a path such as 0.3.1")?);
            let mut frame = vec![];
            g3_core::codec::enc_vid(&dest, &mut frame);
            // the bytes after the destination: text, or with --file the contents of a file (an
            // Install is binary: `resboot frame` makes one)
            if a(4)? == "--file" {
                frame.extend_from_slice(&std::fs::read(a(5)?).map_err(io)?);
            } else {
                frame.extend_from_slice(a(4)?.as_bytes());
            }
            let fs = g3_host::real_fs();
            std::fs::create_dir_all(format!("{dir}/out")).map_err(io)?;
            // one writer at a time: the lock is a name only one process can make
            let lock = format!("{dir}/out/w.lock");
            let mut tries = 0;
            while std::fs::OpenOptions::new().write(true).create_new(true).open(&lock).is_err() {
                tries += 1;
                if tries > 2000 {
                    let _ = std::fs::remove_file(&lock); // its holder died
                }
                std::thread::sleep(std::time::Duration::from_millis(1));
            }
            let r = g3_core::wide::inject(&fs, dir, &frame);
            let _ = std::fs::remove_file(&lock);
            println!("{}", r.map_err(|e| e.what)?);
            Ok(0)
        }
        "run" => {
            // The launcher: g3 run DIR PROGRAM. A vat is born when a frame first names it:
            // every vat identifier some spool frame is addressed to gets a process running
            // PROGRAM (G3_VAT set; vat 0 is the console), started again if it dies, until
            // DIR/stop exists. PID files DIR/pid/<vid>.pid. It reads only destinations.
            let (dir, prog) = (a(2)?.to_string(), a(3)?.to_string());
            let fs = g3_host::real_fs();
            for d in ["out", "pid", "j"] {
                std::fs::create_dir_all(format!("{dir}/{d}")).map_err(io)?;
            }
            let mut tails = std::collections::BTreeMap::new();
            // a vat's process, and whether it was started with a console
            let mut vats: std::collections::BTreeMap<String, Option<(std::process::Child, bool)>> =
                std::collections::BTreeMap::new();
            vats.insert("0".into(), None);
            let mut closed = false;
            // a whole machine started as a branch (a copied directory, MACHINE.md section 14)
            let inherited_branch = std::env::var("G3_BRANCH").as_deref() == Ok("1");
            while !closed && !std::path::Path::new(&format!("{dir}/stop")).exists() {
                for e in std::fs::read_dir(format!("{dir}/out")).map_err(io)?.flatten() {
                    let name = e.file_name().to_string_lossy().into_owned();
                    if name.ends_with(".g3s") && !tails.contains_key(&name) {
                        if let Some(t) = g3_core::log::Tail::open(&fs, &format!("{dir}/out/{name}")) {
                            tails.insert(name, t);
                        }
                    }
                }
                for t in tails.values_mut() {
                    while let Some(frame) = t.next() {
                        if let Some(v) = g3_core::wide::frame_dest(&frame).filter(|v| !v.is_empty()) {
                            vats.entry(g3_core::codec::vid_name(&v)).or_insert(None);
                        }
                    }
                }
                for (vid, child) in vats.iter_mut() {
                    // DIR/view/<vid>: the vat has a viewport (a console of its own, as a branch).
                    // DIR/gone/<vid>: the vat is retired; its process is ended and not started.
                    // Both are written by the machine when a program asks (system port, ops 2, 3).
                    let view = std::path::Path::new(&format!("{dir}/view/{vid}")).exists();
                    let gone = std::path::Path::new(&format!("{dir}/gone/{vid}")).exists();
                    let console = vid == "0" || view;
                    let dead = match child {
                        None => true,
                        Some((c, had)) => {
                            if gone || *had != console {
                                // a vat resumes from its journal, so ending its process loses nothing
                                let _ = c.kill();
                                let _ = c.wait();
                                true
                            } else {
                                match c.try_wait().map_err(io)? {
                                    None => false,
                                    Some(st) => {
                                        if st.code() == Some(0) && *had {
                                            // its window was closed: the machine's own ends the
                                            // run, a branch's ends the viewport
                                            if vid == "0" {
                                                closed = true;
                                            } else {
                                                let _ = std::fs::remove_file(format!("{dir}/view/{vid}"));
                                            }
                                        }
                                        true
                                    }
                                }
                            }
                        }
                    };
                    if gone || closed {
                        *child = None;
                        continue;
                    }
                    if dead {
                        let log = std::fs::OpenOptions::new()
                            .create(true)
                            .append(true)
                            .open(format!("{dir}/pid/{vid}.log"))
                            .map_err(io)?;
                        let c = std::process::Command::new(&prog)
                            .env("G3_DIR", &dir)
                            .env("G3_VAT", vid)
                            .env("G3_CONSOLE", if console { "1" } else { "0" })
                            .env("G3_BRANCH", if view || inherited_branch { "1" } else { "0" })
                            .stdout(log.try_clone().map_err(io)?)
                            .stderr(log)
                            .spawn()
                            .map_err(io)?;
                        std::fs::write(format!("{dir}/pid/{vid}.pid"), c.id().to_string()).map_err(io)?;
                        *child = Some((c, console));
                    }
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
            if closed {
                std::fs::write(format!("{dir}/stop"), b"").map_err(io)?;
            }
            // the vats see DIR/stop themselves and leave
            Ok(0)
        }
        "seat" => {
            // input from another seat of a running machine: g3 seat DIR SEAT KIND X Y CODE CH
            let n = |i: usize| -> Result<u32, String> { a(i)?.parse().map_err(|_| "a number".to_string()) };
            let mut d = vec![n(3)? as u8, n(4)? as u8, 0];
            d.extend_from_slice(&(n(5)? as u16).to_le_bytes());
            d.extend_from_slice(&(n(6)? as u16).to_le_bytes());
            d.extend_from_slice(&(n(7)? as u16).to_le_bytes());
            d.extend_from_slice(&n(8)?.to_le_bytes());
            let mut pipe = std::fs::OpenOptions::new().write(true).open(format!("{}/seat", a(2)?)).map_err(io)?;
            pipe.write_all(&d).map_err(io)?;
            Ok(0)
        }
        "vshow" => {
            // the picture after a file of video commands (`length u32, op, arguments`, as
            // `resboot sim` writes them), as a BMP: a screen without a window
            let data = std::fs::read(a(2)?).map_err(io)?;
            let mut v = g3_core::video::Vram::default();
            let (mut i, mut n, mut bad) = (0usize, 0, 0);
            while i + 4 <= data.len() {
                let len = u32::from_le_bytes(data[i..i + 4].try_into().unwrap()) as usize;
                let end = (i + 4 + len).min(data.len());
                let mut reply = [0u8];
                if !v.command(&data[i + 4..end], &mut reply) || reply[0] != 0 {
                    bad += 1;
                }
                n += 1;
                i = end;
            }
            let (w, h) = (g3_core::video::W, g3_core::video::H);
            let mut out = Vec::with_capacity(54 + w * h * 3);
            out.extend_from_slice(b"BM");
            for x in [(54 + w * h * 3) as u32, 0, 54, 40, w as u32, h as u32] {
                out.extend_from_slice(&x.to_le_bytes());
            }
            out.extend_from_slice(&[1, 0, 24, 0]);
            for x in [0u32, (w * h * 3) as u32, 2835, 2835, 0, 0] {
                out.extend_from_slice(&x.to_le_bytes());
            }
            for y in (0..h).rev() {
                for x in 0..w {
                    let p = v.px[y * w + x];
                    out.extend_from_slice(&[p as u8, (p >> 8) as u8, (p >> 16) as u8]);
                }
            }
            std::fs::write(a(3)?, out).map_err(io)?;
            println!("{n} commands, {bad} refused");
            Ok(0)
        }
        "wlog" => {
            let recs = g3_core::log::records(&std::fs::read(a(2)?).map_err(io)?).ok_or("not a log")?;
            for (i, r) in recs.iter().enumerate() {
                let head: String = r.iter().take(24).map(|b| format!("{b:02x}")).collect();
                println!("{i}: {} bytes {head}", r.len());
            }
            Ok(0)
        }
        other => Err(format!("unknown command {other}")),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match run(&args) {
        Ok(c) => std::process::exit(c),
        Err(e) => {
            eprintln!("g3: {e}\nusage: g3 term FILE [--colour] | flip FILE OFFSET MASK | replace IN OUT FIND WITH | missing DIR");
            std::process::exit(2)
        }
    }
}
