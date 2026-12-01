//! The network interface and the serial line on real sockets, with a hostile wire between.

use g3_core::codec::Rng;
use g3_host::net::{decode, encode, Frame, Net, NetConfig, BROADCAST, GROUP};
use g3_host::serial::{Line, Serial};
use std::collections::BTreeSet;
use std::net::{Ipv4Addr, SocketAddr, UdpSocket};
use std::time::Duration;

fn station(n: u8) -> [u8; 6] {
    [2, 0, 0, 0, 0, n]
}
fn cfg(n: u8, port: u16, key: Option<[u8; 32]>, peers: Vec<SocketAddr>) -> NetConfig {
    NetConfig { station: station(n), port, interface: Ipv4Addr::LOCALHOST, peers, key }
}
fn drain(n: &Net) -> Vec<Frame> {
    std::iter::from_fn(|| n.recv(Some(Duration::from_millis(150)))).collect()
}

#[test]
fn frames_between_processes_on_one_machine_are_never_invented() {
    let port = 41000 + (std::process::id() % 2000) as u16;
    let (a, b, c) = (
        Net::open(cfg(1, port, None, vec![])).unwrap(),
        Net::open(cfg(2, port, None, vec![])).unwrap(),
        Net::open(cfg(3, port, None, vec![])).unwrap(),
    );
    let mut r = Rng::new(1);
    let mut sent = BTreeSet::new();
    let noise = UdpSocket::bind("127.0.0.1:0").unwrap();
    for i in 0..300u32 {
        let mut p = i.to_le_bytes().to_vec();
        let n = r.below(1300) as usize;
        p.extend(r.bytes(n));
        let dst = if i % 3 == 0 { BROADCAST } else { station(2) };
        a.send(dst, &p);
        sent.insert((dst, p));
        // garbage and damaged frames on the same wire
        let mut bad = encode(None, &Frame { dst: station(2), src: station(1), payload: r.bytes(40) });
        let at = r.below(bad.len() as u64) as usize;
        bad[at] ^= 1 << r.below(8);
        let _ = noise.send_to(&bad, (GROUP, port));
        let _ = noise.send_to(&r.bytes(60), (GROUP, port));
    }
    a.send(station(2), &vec![0; 1401]); // over the MTU: not sent
    let (gb, gc) = (drain(&b), drain(&c));
    assert!(gb.len() > 150, "station 2 heard {} of 300 frames on a quiet loopback", gb.len());
    for f in &gb {
        assert!(
            f.src == station(1) && sent.contains(&(f.dst, f.payload.clone())),
            "station 2 was given a frame nobody sent"
        );
    }
    assert!(
        !gc.is_empty() && gc.iter().all(|f| f.dst == BROADCAST && sent.contains(&(f.dst, f.payload.clone()))),
        "station 3 hears the broadcasts and only those"
    );
    assert!(drain(&a).is_empty(), "a station does not hear itself");
}

#[test]
fn a_keyed_wire_may_lose_repeat_and_reorder_but_not_forge() {
    let key = [7u8; 32];
    let base = 44000 + (std::process::id() % 2000) as u16;
    let relay = UdpSocket::bind("127.0.0.1:0").unwrap();
    relay.set_read_timeout(Some(Duration::from_millis(100))).unwrap();
    let a = Net::open(cfg(1, base, Some(key), vec![relay.local_addr().unwrap()])).unwrap();
    let b = Net::open(cfg(2, base + 1, Some(key), vec![])).unwrap();
    let to_b: SocketAddr = (Ipv4Addr::LOCALHOST, base + 1).into();
    let mut r = Rng::new(2);
    let mut sent = BTreeSet::new();
    for i in 0..400u32 {
        let mut p = i.to_le_bytes().to_vec();
        let n = r.below(200) as usize;
        p.extend(r.bytes(n));
        a.send(station(2), &p);
        sent.insert(p);
    }
    // the wire: holds everything, then delivers it shuffled, some lost, some twice, some
    // damaged, and adds frames of its own made without the key or with another
    let mut held = vec![];
    let mut buf = [0u8; 2048];
    while let Ok((n, _)) = relay.recv_from(&mut buf) {
        held.push(buf[..n].to_vec());
    }
    assert!(held.len() > 300);
    for i in (1..held.len()).rev() {
        held.swap(i, r.below(i as u64 + 1) as usize);
    }
    for d in &held {
        match r.below(10) {
            0 | 1 => {}
            2 => {
                relay.send_to(d, to_b).unwrap();
                relay.send_to(d, to_b).unwrap();
            }
            3 => {
                let mut x = d.clone();
                let at = r.below(x.len() as u64) as usize;
                x[at] ^= 1 << r.below(8);
                relay.send_to(&x, to_b).unwrap();
            }
            4 => {
                relay.send_to(&d[..d.len() - 1 - r.below(10) as usize], to_b).unwrap();
            }
            _ => {
                relay.send_to(d, to_b).unwrap();
            }
        }
        let forged = Frame { dst: station(2), src: station(1), payload: b"forged".to_vec() };
        relay.send_to(&encode(Some(&[8u8; 32]), &forged), to_b).unwrap();
        relay.send_to(&encode(None, &forged), to_b).unwrap();
    }
    let got = drain(&b);
    let distinct: BTreeSet<_> = got.iter().map(|f| f.payload.clone()).collect();
    assert!(
        got.iter().all(|f| f.src == station(1) && sent.contains(&f.payload)),
        "a frame was delivered that station 1 did not send"
    );
    assert!(
        distinct.len() > 150 && distinct.len() < 400,
        "{} of 400 arrived: the wire should have lost some and not all",
        distinct.len()
    );
    assert!(
        got.len() > distinct.len(),
        "the wire repeated frames and the repeats are delivered: removing them is the software's"
    );
    let order: Vec<u32> = got.iter().map(|f| u32::from_le_bytes(f.payload[..4].try_into().unwrap())).collect();
    assert!(order.windows(2).any(|w| w[0] > w[1]), "the wire reordered and the order is delivered as it came");
    // tooth: what the key is for. The same forgery passes a wire that has none.
    let forged = Frame { dst: station(2), src: station(1), payload: b"forged".to_vec() };
    assert_eq!(decode(None, &encode(None, &forged)), Some(forged));
}

#[test]
fn a_wire_that_leaves_the_machine_needs_a_key() {
    let off: SocketAddr = "192.0.2.1:7133".parse().unwrap();
    assert!(Net::open(cfg(1, 47001, None, vec![off])).is_err());
    assert!(Net::open(NetConfig { interface: Ipv4Addr::new(192, 0, 2, 9), ..cfg(1, 47002, None, vec![]) }).is_err());
}

#[test]
fn a_serial_line_delivers_a_prefix_in_order() {
    for seed in 0..20 {
        let mut r = Rng::new(seed);
        let (txa, rxa) = std::sync::mpsc::channel();
        let (txb, rxb) = std::sync::mpsc::channel();
        let (a, b) = (Serial::new(txa), Serial::new(txb));
        let addr = b.answer("127.0.0.1:0").unwrap();
        a.dial(&addr.to_string());
        assert!(matches!(rxa.recv_timeout(Duration::from_secs(2)), Ok(Line::Up(1))));
        assert!(matches!(rxb.recv_timeout(Duration::from_secs(2)), Ok(Line::Up(1))));
        let (mut sent_a, mut sent_b) = (vec![], vec![]);
        for _ in 0..r.below(60) {
            let n = r.below(3000) as usize;
            let chunk = r.bytes(n);
            if r.chance(1, 2) {
                a.write(&chunk);
                sent_a.extend(chunk);
            } else {
                b.write(&chunk);
                sent_b.extend(chunk);
            }
        }
        // one side hangs up without waiting for anything
        if r.chance(1, 2) {
            a.hangup()
        } else {
            b.hangup()
        }
        let collect = |rx: &std::sync::mpsc::Receiver<Line>| {
            let mut got = vec![];
            loop {
                match rx.recv_timeout(Duration::from_secs(2)) {
                    Ok(Line::Data(1, d)) => got.extend(d),
                    Ok(Line::Down(1)) => return got,
                    other => panic!("seed {seed}: the line neither carried data nor dropped: {}", other.is_ok()),
                }
            }
        };
        let (got_a, got_b) = (collect(&rxa), collect(&rxb));
        assert!(sent_b.starts_with(&got_a), "seed {seed}: what A received is not a prefix of what B sent");
        assert!(sent_a.starts_with(&got_b), "seed {seed}: what B received is not a prefix of what A sent");
        // after the carrier dropped, writes go nowhere and a new call is a new session
        a.write(b"into the void");
        let addr = b.answer("127.0.0.1:0").unwrap();
        a.dial(&addr.to_string());
        assert!(matches!(rxa.recv_timeout(Duration::from_secs(2)), Ok(Line::Up(2))));
        assert!(matches!(rxb.recv_timeout(Duration::from_secs(2)), Ok(Line::Up(2))));
        a.hangup();
    }
}
