//! Tools for looking at and feeding a vat system directory (journals `j.<id>`, spool
//! `spool/<sender>.<index>`). None of them is part of a vat: they inject the outside
//! world's messages, and print what is in the spool and the journals. Replaces
//! `board_tool.c`; the output is the same text.
//!
//!   board_tool inject  DIR DST TAG [ARG...]   the outside world (sender 255) sends a 61-byte message
//!   board_tool screen  DIR     every message addressed to the screen (254), per sender in index order
//!   board_tool surface DIR     the same messages without their names
//!   board_tool pending DIR     messages addressed to a vat (1..253) that are in no journal
//!   board_tool settle  DIR [ID...]   wait until nothing is pending for any vat other than those listed
//!   board_tool journal DIR ID  the records of a vat's journal
//!   board_tool spool   DIR ID  the messages a sender has emitted

use g3_tools::{atoi, consumed, journal, load_spool, Msg};
use std::io::Write;

fn who(v: u8) -> String {
    match v {
        0 => "nobody".into(),
        1 => "harbor".into(),
        2 => "rail".into(),
        3 => "panel".into(),
        254 => "screen".into(),
        255 => "user".into(),
        _ => format!("vat{v}"),
    }
}

/// The payload (tag, then arguments) of a board message, in words.
fn say_payload(p: &[u8]) -> String {
    let mut q = [0u8; 8];
    let n = p.len().min(8);
    q[..n].copy_from_slice(&p[..n]);
    match q[0] {
        0 => "(null)".into(),
        1 => format!("CONFIG role={} v0={}", q[1], q[2]),
        2 => format!("PUB value={}", q[1]),
        3 => format!("SUB epoch={}", q[1]),
        4 => format!("POKE epoch={}", q[1]),
        5 => format!("DATA epoch={} rev={} value={}", q[1], q[2], q[3]),
        6 => format!("CLICK provider={}", who(q[1])),
        7 => "REFRESH".into(),
        8 => format!("PATCH clicks={} headline={} value={} rev={} epoch={}", q[1], who(q[2]), q[3], q[4], q[5]),
        _ => {
            let mut s = String::from("bytes");
            for b in p.iter().take(16) {
                s.push_str(&format!(" {b:02x}"));
            }
            s
        }
    }
}

fn pending(dir: &str, skip: &[String], print: bool) -> (usize, usize) {
    let seen = consumed(dir);
    let msgs = load_spool(dir, 1024);
    let mut n = 0;
    for m in &msgs {
        let d = m.dst();
        if !(1..=253).contains(&d) || seen.contains(&(m.s, m.i)) || skip.iter().any(|s| atoi(s) == d) {
            continue;
        }
        n += 1;
        if print {
            println!("({},{}) -> {}: {}", who(m.s), m.i, who(d), say_payload(m.payload()));
        }
    }
    (n, msgs.len())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: board_tool inject|screen|surface|pending|settle|journal|spool DIR ...");
        std::process::exit(2);
    }
    let (t, dir) = (args[1].as_str(), args[2].as_str());
    let code = match t {
        "inject" => {
            let mut m = [0u8; 61];
            for (j, a) in args[3..].iter().take(61).enumerate() {
                m[j] = atoi(a);
            }
            let fs = g3_host::real_fs();
            let mut from = 0;
            match g3_core::legacy::inject(&fs, dir, std::process::id(), &mut from, &m) {
                Ok(i) => {
                    println!("(user,{i}) -> {}: {}", who(m[0]), say_payload(&m[1..]));
                    0
                }
                Err(e) => {
                    eprintln!("inject: {e}");
                    1
                }
            }
        }
        "screen" | "surface" => {
            let msgs = load_spool(dir, 1024);
            let mut last: Option<&Msg> = None;
            for m in msgs.iter().filter(|m| m.dst() == 254) {
                if t == "screen" {
                    print!("({},{}) ", who(m.s), m.i);
                }
                println!("{}", say_payload(m.payload()));
                last = Some(m);
            }
            match last {
                Some(m) if m.b.len() >= 7 && m.b[1] == 8 => {
                    println!("shown: {} clicks, headline from {}: {}", m.b[2], who(m.b[3]), m.b[4])
                }
                _ => println!("shown: nothing"),
            }
            0
        }
        "pending" => {
            let (n, _) = pending(dir, &[], true);
            println!("pending: {n}");
            0
        }
        "settle" => {
            let (mut quiet, mut files) = (0, usize::MAX);
            let mut code = 1;
            for _ in 0..200 {
                let (n, now) = pending(dir, &args[3..], false);
                if n == 0 && now == files {
                    quiet += 1;
                    if quiet >= 2 {
                        code = 0;
                        break;
                    }
                } else {
                    quiet = 0;
                }
                files = now;
                std::thread::sleep(std::time::Duration::from_millis(150));
            }
            if code != 0 {
                eprintln!("settle: still pending after 30 s");
            }
            code
        }
        "journal" if args.len() >= 4 => match journal(dir, &args[3]) {
            Ok(recs) => {
                for (k, r) in recs.iter().enumerate() {
                    println!("{k}: ({},{}) {}", who(r[1]), r[2] as u32 + 256 * r[3] as u32, say_payload(&r[4..]));
                }
                0
            }
            Err(e) => {
                eprintln!("{dir}/j.{}: {e}", args[3]);
                1
            }
        },
        "spool" if args.len() >= 4 => {
            let id = atoi(&args[3]);
            for m in load_spool(dir, 1024).iter().filter(|m| m.s == id) {
                println!("({},{}) -> {}: {}", who(m.s), m.i, who(m.dst()), say_payload(m.payload()));
            }
            0
        }
        _ => {
            eprintln!("unknown tool {t}");
            2
        }
    };
    let _ = std::io::stdout().flush();
    std::process::exit(code);
}
