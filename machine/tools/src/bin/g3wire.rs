//! A wire between machines that misbehaves, for tests: a UDP relay.
//!
//!   g3wire LISTEN SEED MODE CUTFILE PORT...
//!
//! Every station names `127.0.0.1:LISTEN` as its peer (`G3_NET_PEERS`) and listens on its own
//! PORT. A datagram from one port is passed to every other, and on the way (MODE `hostile`)
//! it may be lost, repeated, held back behind later ones, damaged or cut short; and the wire
//! adds datagrams of its own, made without the key: frames in the machines' own format that
//! claim to come from a station it has heard, saying a log has a head it does not have.
//! MODE `clean` passes everything in order. While CUTFILE exists nothing passes: a partition.
//! It stops when CUTFILE's sibling `stop` exists.

use g3_core::codec::Rng;
use g3_host::net::{encode, Frame};
use std::net::{Ipv4Addr, SocketAddr, UdpSocket};
use std::time::Duration;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 7 {
        eprintln!("usage: g3wire LISTEN SEED clean|hostile CUTFILE PORT PORT...");
        std::process::exit(2);
    }
    let listen: u16 = a[1].parse().expect("LISTEN");
    let mut r = Rng::new(a[2].parse().expect("SEED"));
    let hostile = a[3] == "hostile";
    let cut = std::path::PathBuf::from(&a[4]);
    let stop = cut.with_file_name("stop");
    let ports: Vec<u16> = a[5..].iter().map(|p| p.parse().expect("PORT")).collect();
    let sock = UdpSocket::bind((Ipv4Addr::LOCALHOST, listen)).expect("bind");
    sock.set_read_timeout(Some(Duration::from_millis(20))).unwrap();
    let to = |p: u16| -> SocketAddr { (Ipv4Addr::LOCALHOST, p).into() };
    let mut held: Vec<(u16, Vec<u8>)> = vec![];
    let mut heard: Vec<[u8; 6]> = vec![];
    let (mut passed, mut lost, mut forged) = (0u64, 0u64, 0u64);
    let mut said = std::time::Instant::now();
    let mut buf = [0u8; 2048];
    while !stop.exists() {
        if said.elapsed() > Duration::from_millis(500) {
            said = std::time::Instant::now();
            println!("wire: passed {passed}, lost {lost}, forged {forged}");
        }
        if let Ok((n, from)) = sock.recv_from(&mut buf) {
            let d = buf[..n].to_vec();
            if n >= 14 && !heard.contains(&d[8..14].try_into().unwrap()) {
                heard.push(d[8..14].try_into().unwrap());
            }
            for &p in ports.iter().filter(|&&p| p != from.port()) {
                held.push((p, d.clone()));
            }
        }
        if cut.exists() {
            lost += held.len() as u64;
            held.clear();
            continue;
        }
        // hostile: keep a few back so that later datagrams overtake them
        let keep = if hostile { r.below(12) as usize } else { 0 };
        while held.len() > keep {
            let i = if hostile { r.below(held.len() as u64) as usize } else { 0 };
            let (p, d) = held.remove(i);
            match if hostile { r.below(20) } else { 19 } {
                0..=2 => lost += 1,
                3 | 4 => {
                    let _ = sock.send_to(&d, to(p));
                    let _ = sock.send_to(&d, to(p));
                    passed += 1;
                }
                5 => {
                    let mut x = d.clone();
                    let at = r.below(x.len() as u64) as usize;
                    x[at] ^= 1 << r.below(8);
                    let _ = sock.send_to(&x, to(p));
                }
                6 => {
                    let _ = sock.send_to(&d[..d.len() - 1 - r.below(10.min(d.len() as u64 - 1)) as usize], to(p));
                }
                _ => {
                    let _ = sock.send_to(&d, to(p));
                    passed += 1;
                }
            }
            if hostile && !heard.is_empty() && r.chance(1, 4) {
                // HAVE: the spool of vat 0 (and of vat 1) has n records and this head
                let src = heard[r.below(heard.len() as u64) as usize];
                let mut payload = vec![78, 1];
                for vat in [0u8, 1] {
                    payload.extend_from_slice(&[1, 1, vat, 1 + r.below(60) as u8]);
                    payload.extend_from_slice(&[0xEE; 32]);
                }
                let f = Frame { dst: [0xff; 6], src, payload };
                let _ = sock.send_to(&encode(None, &f), to(p));
                let _ = sock.send_to(&encode(Some(&[8u8; 32]), &f), to(p));
                forged += 2;
                // and the datagram just passed, if it says what a station holds, with one byte of a
                // head changed: read as an unkeyed frame and as a keyed one
                for tl in [4usize, 16] {
                    if d.len() > 14 + 12 + tl && d[14..16] == [78, 1] {
                        let mut payload = d[14..d.len() - tl].to_vec();
                        payload[10] ^= 0x40;
                        let f = Frame { dst: d[2..8].try_into().unwrap(), src: d[8..14].try_into().unwrap(), payload };
                        let _ = sock.send_to(&encode(None, &f), to(p));
                        let _ = sock.send_to(&encode(Some(&[8u8; 32]), &f), to(p));
                        forged += 2;
                    }
                }
            }
        }
    }
    println!("wire: passed {passed}, lost {lost}, forged {forged}");
}
