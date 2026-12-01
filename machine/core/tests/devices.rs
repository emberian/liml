//! Video, sound, the event queue and the store against their reference models.

use g3_core::codec::Rng;
use g3_core::events::{self, EventQueue};
use g3_core::fs::{Crash, MemFs};
use g3_core::oracle::{PcmModel, StoreModel, VideoModel};
use g3_core::sound::{Mixer, PCM_CAP};
use g3_core::store::{self, Pram, Store};
use g3_core::video::{Vram, H, OP_BLIT, OP_READ, OP_SPANS, W};

fn coord(r: &mut Rng, max: u64) -> u16 {
    // mostly on the screen, sometimes beyond it
    if r.chance(1, 8) {
        r.below(1400) as u16
    } else {
        r.below(max) as u16
    }
}

fn random_span(r: &mut Rng, out: &mut Vec<u8>) {
    let y = coord(r, H as u64);
    let x0 = coord(r, W as u64);
    let x1 = if r.chance(1, 20) { x0 } else { (x0 as u64 + r.below(200)).min(65535) as u16 };
    out.extend_from_slice(&y.to_le_bytes());
    out.extend_from_slice(&x0.to_le_bytes());
    out.extend_from_slice(&x1.to_le_bytes());
    let paint = r.below(3) as u8;
    out.extend_from_slice(&[r.below(5) as u8, r.next() as u8, paint]);
    let n = [3, 16, 3 * (x1 - x0) as usize][paint as usize];
    out.extend(r.bytes(n));
}

fn same(v: &Vram, m: &VideoModel) -> bool {
    v.px.iter().zip(&m.px).all(|(p, q)| *p == (q[0] as u32) << 16 | (q[1] as u32) << 8 | q[2] as u32)
}

#[test]
fn video_refines_its_model() {
    for seed in 0..40 {
        let mut r = Rng::new(seed);
        let (mut v, mut m) = (Vram::default(), VideoModel::default());
        for _ in 0..60 {
            let mut c = vec![OP_SPANS];
            for _ in 0..r.below(40) {
                random_span(&mut r, &mut c);
            }
            // a third of the messages are damaged: cut short, or a field out of range
            match r.below(6) {
                0 if c.len() > 2 => c.truncate(1 + r.below(c.len() as u64 - 1) as usize),
                1 if c.len() > 10 => c[7] = 5 + r.below(250) as u8,
                _ => {}
            }
            let mut a = [9u8];
            assert!(v.command(&c, &mut a));
            let ok = m.spans(&c[1..]);
            assert_eq!(a[0] == 0, ok, "seed {seed}: device and model disagree on whether a message is well formed");
            if r.chance(1, 4) {
                let (x, y, w, h) = (coord(&mut r, 1024), coord(&mut r, 768), r.below(40) as u16, r.below(40) as u16);
                let rgb = r.bytes(3 * w as usize * h as usize);
                let mut c = vec![OP_BLIT];
                for q in [x, y, w, h] {
                    c.extend_from_slice(&q.to_le_bytes());
                }
                c.extend_from_slice(&rgb);
                assert!(v.command(&c, &mut a));
                assert_eq!(a[0], 0);
                m.blit(x as usize, y as usize, w as usize, h as usize, &rgb);
            }
        }
        assert!(same(&v, &m), "seed {seed}: the screen is not the model's");
        // read back through the command, as a program would
        let mut c = vec![OP_READ];
        for q in [1000u16, 760, 40, 20] {
            c.extend_from_slice(&q.to_le_bytes());
        }
        let mut a = vec![9u8; 1 + 3 * 40 * 20];
        v.command(&c, &mut a);
        assert_eq!(a[0], 0);
        for j in 0..20 {
            for i in 0..40 {
                let want = if 1000 + i < 1024 && 760 + j < 768 { m.px[(760 + j) * 1024 + 1000 + i] } else { [0; 3] };
                assert_eq!(a[1 + 3 * (j * 40 + i)..][..3], want);
            }
        }
    }
}

#[test]
fn video_transfer_modes_on_known_values() {
    // one span of each mode over a known pixel: the numbers a program can count on
    let mut v = Vram::default();
    let put = |v: &mut Vram, mode: u8, alpha: u8, rgb: [u8; 3]| {
        let mut c = vec![OP_SPANS, 5, 0, 7, 0, 8, 0, mode, alpha, 0];
        c.extend_from_slice(&rgb);
        let mut a = [9];
        v.command(&c, &mut a);
        assert_eq!(a[0], 0);
        v.px[5 * W + 7]
    };
    assert_eq!(put(&mut v, 0, 0, [0xf0, 0x0f, 0x33]), 0xf00f33);
    assert_eq!(put(&mut v, 1, 0, [0x3c, 0xff, 0x00]), 0x300f00); // Or = dst AND src
    assert_eq!(put(&mut v, 2, 0, [0xff, 0xff, 0x00]), 0x300fff); // Xor = dst XOR NOT src
    assert_eq!(put(&mut v, 3, 0, [0x0f, 0xff, 0xff]), 0xf00fff); // Bic = dst OR NOT src
    assert_eq!(put(&mut v, 4, 51, [0, 255, 0]), 0xc03fcc); // (s*51 + d*204) DIV 255
    assert_eq!(v.px[5 * W + 8], 0, "the span ends before x1");
}

#[test]
fn sound_pcm_is_a_queue() {
    for seed in 0..50 {
        let mut r = Rng::new(seed);
        let (mut mx, mut model) = (Mixer::default(), PcmModel::default());
        let (mut heard, mut want) = (vec![], vec![]);
        for _ in 0..200 {
            if r.chance(1, 2) {
                let n = if r.chance(1, 10) { PCM_CAP } else { r.below(3000) as usize };
                let frames: Vec<[i16; 2]> = (0..n).map(|_| [r.next() as i16, r.next() as i16]).collect();
                let bytes: Vec<u8> =
                    frames.iter().flat_map(|f| [f[0].to_le_bytes(), f[1].to_le_bytes()].concat()).collect();
                let took = mx.pcm(&bytes);
                let before = model.q.len();
                model.write(&frames, PCM_CAP);
                assert_eq!(took, model.q.len() - before);
            } else {
                let n = r.below(4000) as usize;
                let mut out = vec![0i16; 2 * n];
                mx.fill(&mut out);
                heard.extend(out.chunks(2).map(|f| [f[0], f[1]]));
                want.extend(model.play(n));
            }
        }
        assert_eq!(heard, want, "seed {seed}");
    }
}

#[test]
fn sound_notes_last_as_long_as_asked_and_at_the_pitch_asked() {
    let mut mx = Mixer::default();
    assert!(mx.note(0, 0, 441, 500, 200)); // square, 441 Hz, half a second
    assert!(mx.note(0, 0, 882, 250, 200)); // then an octave up
    assert!(!mx.note(4, 0, 440, 10, 1) && !mx.note(0, 4, 440, 10, 1));
    let mut out = vec![0i16; 2 * 44100];
    mx.fill(&mut out);
    let left: Vec<i16> = out.chunks(2).map(|f| f[0]).collect();
    let rises = |s: &[i16]| s.windows(2).filter(|w| w[0] <= 0 && w[1] > 0).count();
    assert_eq!(rises(&left[..22050]), 220, "441 Hz for half a second");
    assert_eq!(rises(&left[22050..33075]), 220, "882 Hz for a quarter");
    assert!(left[..33075].iter().all(|&x| x.abs() == 6400));
    assert!(left[33075..].iter().all(|&x| x == 0), "silence after the last note");
}

#[test]
fn sound_watermark_fires_once() {
    let mut mx = Mixer::default();
    mx.pcm(&[1u8; 4 * 1000]);
    mx.watermark = Some(200);
    let mut out = vec![0i16; 2 * 700];
    assert!(!mx.fill(&mut out));
    assert!(mx.fill(&mut out[..400]));
    assert!(!mx.fill(&mut out[..400]));
}

#[test]
fn event_queue_loses_nothing_silently() {
    for seed in 0..200 {
        let mut r = Rng::new(seed);
        let mut q = EventQueue::default();
        // what was pushed (keys and buttons only), what came out, and how many were reported lost
        let (mut pushed, mut popped, mut lost) = (vec![], vec![], 0u64);
        let (mut last_move, mut ticks_in, mut ticks_out) = (None, 0u64, 0u64);
        for i in 0..6000u32 {
            match r.below(10) {
                0..=3 => {
                    let e = events::input(events::IN_KEY, 0, 0, 0, i as u16, i, i as u64);
                    pushed.push(e.clone());
                    q.push(e);
                }
                4..=5 => {
                    let e = events::input(events::IN_MOVE, 0, i as u16, 0, 0, 0, i as u64);
                    last_move = Some(e.clone());
                    q.push(e);
                }
                6 => {
                    ticks_in += 1;
                    q.push(events::tick(i, 0, 0));
                }
                _ => {
                    for _ in 0..r.below(if seed % 2 == 0 { 3 } else { 12 }) {
                        let Some(e) = q.pop() else { break };
                        match (e[0], e[1]) {
                            (events::SYS, events::SYS_OVERRUN) => {
                                lost += u32::from_le_bytes(e[2..6].try_into().unwrap()) as u64
                            }
                            (events::INPUT, events::IN_KEY) => popped.push(e),
                            (events::CLOCK, _) => ticks_out += 1 + u16::from_le_bytes([e[6], e[7]]) as u64,
                            _ => {}
                        }
                    }
                }
            }
        }
        let mut final_move = None;
        while let Some(e) = q.pop() {
            match (e[0], e[1]) {
                (events::SYS, events::SYS_OVERRUN) => lost += u32::from_le_bytes(e[2..6].try_into().unwrap()) as u64,
                (events::INPUT, events::IN_KEY) => popped.push(e),
                (events::INPUT, events::IN_MOVE) => final_move = Some(e),
                (events::CLOCK, _) => ticks_out += 1 + u16::from_le_bytes([e[6], e[7]]) as u64,
                _ => {}
            }
        }
        // keys come out in order, and every one that did not is counted
        let mut it = pushed.iter();
        assert!(popped.iter().all(|p| it.any(|x| x == p)), "seed {seed}: keys out of order or invented");
        assert!(
            popped.len() as u64 <= pushed.len() as u64 && (pushed.len() - popped.len()) as u64 <= lost,
            "seed {seed}: a key was lost and not reported"
        );
        if seed % 2 == 1 {
            assert_eq!(lost, 0, "seed {seed}: a queue that is drained loses nothing");
            assert_eq!(final_move.or(last_move.clone()), last_move, "the last pointer position is the one delivered");
            assert_eq!(ticks_in, ticks_out, "seed {seed}: every tick is delivered or counted as missed");
        }
    }
}

const NAMES: [&str; 5] = ["a", "b/c", "b/d", "sys/prefs", "x.y-z_0"];

#[test]
fn store_refines_its_model_across_kills_power_loss_and_a_full_disk() {
    for seed in 0..400 {
        let mut r = Rng::new(seed);
        let mut disk = MemFs::new(seed);
        let mut model = StoreModel::default();
        let mut st = Store::new(disk.process(), "/disk", 1);
        for step in 0..120 {
            // faults
            match r.below(40) {
                0 => disk.set_capacity(Some(disk.used() + r.below(300))),
                1 | 2 => disk.set_capacity(None),
                _ => {}
            }
            let fs = disk.process();
            if r.chance(1, 12) {
                fs.crash_in(1 + r.below(7));
            }
            st = Store::new(fs.clone(), "/disk", step + 2);
            let name = NAMES[r.below(5) as usize];
            let n = r.below(600) as usize;
            let bytes = if r.chance(1, 4) { model.cells.get(name).cloned().unwrap_or_default() } else { r.bytes(n) };
            let before = model.clone();
            let mut after = model.clone();
            let (got, want) = match r.below(4) {
                0 => {
                    let want = match model.cells.get(name) {
                        Some(b) if *b == bytes => store::SAME,
                        Some(_) => store::CONFLICT,
                        None => {
                            after.cells.insert(name.into(), bytes.clone());
                            store::OK
                        }
                    };
                    (st.put(name.as_bytes(), &bytes), want)
                }
                1 => {
                    after.cells.insert(name.into(), bytes.clone());
                    (st.set(name.as_bytes(), &bytes), store::OK)
                }
                2 => {
                    let want = if after.cells.remove(name).is_some() { store::OK } else { store::NOT_FOUND };
                    (st.del(name.as_bytes()), want)
                }
                _ => {
                    let (s, total, b) = st.get(name.as_bytes(), 0, u32::MAX);
                    match model.cells.get(name) {
                        Some(m) if s == store::OK => assert_eq!((&b, total as usize), (m, m.len()), "seed {seed}: GET"),
                        None if s == store::OK => panic!("seed {seed}: GET found a cell the model lacks"),
                        _ => {}
                    }
                    continue;
                }
            };
            let stopped = fs.is_crashed();
            if stopped || r.chance(1, 25) {
                // the process died inside the operation, or the power goes now
                disk = disk.recover(if r.chance(1, 2) { Crash::Power } else { Crash::Kill });
            }
            // what is on the disk now
            let mut probe = Store::new(disk.process(), "/disk", 0);
            let mut found = StoreModel::default();
            for name in NAMES {
                if let (store::OK, _, b) = probe.get(name.as_bytes(), 0, u32::MAX) {
                    found.cells.insert(name.into(), b);
                }
            }
            if stopped {
                assert!(
                    found == before || found == after,
                    "seed {seed} step {step}: a stop inside an operation left neither the old store nor the new"
                );
            } else if got == want {
                assert_eq!(found, after, "seed {seed} step {step}: an acknowledged operation is not on the disk");
            } else {
                assert!(
                    matches!(got, store::NO_SPACE | store::IO),
                    "seed {seed} step {step}: status {got}, the model says {want}"
                );
                assert_eq!(found, before, "seed {seed} step {step}: a refused operation changed the store");
            }
            model = found;
        }
        let _ = &st;
    }
}

#[test]
fn store_refuses_names_that_leave_the_disk() {
    for bad in ["", "/a", "a/", "a//b", "../x", "a/../b", ".hidden", "a/.b", "sp ace", "a\\b"] {
        assert!(!store::valid_name(bad.as_bytes()), "{bad:?}");
    }
    assert!(store::valid_name(b"Documents/Notes-1.txt"));
}

#[test]
fn parameter_memory_is_old_or_new_never_a_mixture() {
    for seed in 0..300 {
        let mut r = Rng::new(seed);
        let mut disk = MemFs::new(seed);
        let mut want = [0u8; 256];
        let mut boots = 0;
        for _ in 0..30 {
            let fs = disk.process();
            let mut p = Pram::load(fs.clone(), "/m/pram");
            assert_eq!((p.bytes, p.boots), (want, boots), "seed {seed}");
            if r.chance(1, 3) {
                fs.crash_in(1 + r.below(5));
            }
            let mut next = want;
            let dn = r.below(40) as usize;
            let (off, data) = (r.next() as u8, r.bytes(dn));
            let n = data.len().min(256 - off as usize);
            next[off as usize..off as usize + n].copy_from_slice(&data[..n]);
            let boot_first = r.chance(1, 2);
            let ok1 = if boot_first { p.boot().is_ok() } else { true };
            let ok2 = p.write(off, &data).is_ok();
            disk = disk.recover(if r.chance(1, 2) { Crash::Power } else { Crash::Kill });
            let found = Pram::load(disk.process(), "/m/pram");
            let b1 = boots + (boot_first && ok1) as u64;
            if ok1 && ok2 {
                assert_eq!((found.bytes, found.boots), (next, b1), "seed {seed}: an acknowledged write was lost");
            } else {
                let choices = [(want, boots), (want, boots + boot_first as u64), (next, boots + boot_first as u64)];
                assert!(choices.contains(&(found.bytes, found.boots)), "seed {seed}: parameter memory is a mixture");
            }
            want = found.bytes;
            boots = found.boots;
        }
    }
}
