//! A program for the machine written in Rust where a compiled CakeML program would be: it
//! defines `cml_main` and calls the same five foreign functions, through the same symbols,
//! that the static library gives a CakeML binary. It is the test vehicle for the real
//! process on real files (machine/tests/kill9.sh) and a way to see the devices work by hand:
//!
//!   G3_DIR=/tmp/m G3_CONSOLE=1 g3probe     click: a square and a tone; type q: quit
//!
//! The resident is the vat discipline in small: replay the journal, then take a record,
//! journal it, act on it. Its acts: paint (a band for every message, a square for every
//! press), sound a tone on a press, and for every message emit a frame to the world carrying
//! the checksum of the whole screen read back. So a replay that rebuilt a different screen
//! emits a different frame, and the link refuses it (exit 6).
#![no_main]

use g3_core::codec::crc32;

g3_host::machine_personality!(g3_av::console);

static mut HEAP: [u8; 8] = [0; 8];
#[no_mangle]
pub static mut cml_heap: *mut std::ffi::c_void = std::ptr::null_mut();
#[no_mangle]
pub static mut cml_stack: *mut std::ffi::c_void = std::ptr::null_mut();
#[no_mangle]
pub static mut cml_stackend: *mut std::ffi::c_void = std::ptr::null_mut();

fn call(f: unsafe extern "C" fn(*const u8, usize, *mut u8, usize), c: &[u8], a: &mut [u8]) {
    unsafe { f(c.as_ptr(), c.len(), a.as_mut_ptr(), a.len()) }
}

/// `g3jget` or `g3recv`, with a buffer that grows when the machine says it is too small.
fn take(f: unsafe extern "C" fn(*const u8, usize, *mut u8, usize), buf: &mut Vec<u8>) -> Option<Vec<u8>> {
    loop {
        call(f, &[], buf);
        let len = u32::from_le_bytes(buf[1..5].try_into().unwrap()) as usize;
        match buf[0] {
            0 => return None,
            1 => return Some(buf[5..5 + len].to_vec()),
            _ => buf.resize(5 + len, 0),
        }
    }
}

fn cmd(c: &[u8]) -> u8 {
    let mut a = [9u8];
    call(g3_entry::ffig3cmd, c, &mut a);
    a[0]
}

fn span(out: &mut Vec<u8>, y: u16, x0: u16, x1: u16, mode: u8, alpha: u8, paint: &[u8]) {
    for v in [y, x0, x1] {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out.extend_from_slice(&[mode, alpha]);
    out.extend_from_slice(paint);
}

fn screen_crc() -> u32 {
    let mut crc = 0;
    let mut a = vec![0u8; 1 + 3 * 1024 * 64];
    for band in 0..12u16 {
        let mut c = vec![1, 4];
        for v in [0, band * 64, 1024, 64] {
            c.extend_from_slice(&v.to_le_bytes());
        }
        call(g3_entry::ffig3cmd, &c, &mut a);
        assert_eq!(a[0], 0);
        crc = g3_core::codec::crc32_more(crc, &a[1..]);
    }
    crc
}

fn act(_records: u32, r: &[u8]) {
    let h = crc32(r).to_le_bytes();
    match r[0] {
        1 => {
            // what is painted depends on the messages and the presses, not on how many other
            // records (answers from devices) fell between them: a branch gets fewer of those
            let (_, index, at) = g3_core::wide::parse_delivery(r).unwrap();
            let n = index as u32;
            let body = &r[at + 2..]; // after the destination, a one-component path
            if body.starts_with(b"quit") && std::env::var_os("G3_PROBE_STAY").is_none() {
                unsafe { g3_host::libc::_exit(0) }
            }
            // a band of eight rows: solid, then a pattern laid over it, then a blended stripe
            let mut c = vec![1, 1];
            let y0 = (n * 7 % 760) as u16;
            for y in y0..y0 + 8 {
                span(&mut c, y, 0, 1024, 0, 0, &[0, h[0], h[1], h[2]]);
                span(
                    &mut c,
                    y,
                    100,
                    600,
                    2,
                    0,
                    &[1, 0x80, 0x40, 0x20, 0x10, 8, 4, 2, 1, h[3] % 8, 0, 255, 255, 255, 0, 0, 0],
                );
                span(&mut c, y, 300, 1200, 4, h[3], &[0, 255, 255, 255]);
            }
            assert_eq!(cmd(&c), 0);
            if body == b"describe" {
                cmd(&[0, 1]);
            }
            // an effect: a cell named after the message, holding it (status 3 in a branch: refused)
            let name = format!("msg/{}", n);
            let mut p = vec![5, 1];
            p.extend_from_slice(&n.to_le_bytes());
            p.push(name.len() as u8);
            p.extend_from_slice(name.as_bytes());
            p.extend_from_slice(body);
            cmd(&p);
            let mut f = vec![0]; // to the world
            f.extend_from_slice(&n.to_le_bytes());
            f.extend_from_slice(&screen_crc().to_le_bytes());
            call(g3_entry::ffig3emit, &f, &mut []);
        }
        2 if r[1] == 2 => {
            let (kind, x, y, ch) = (r[2], u16::from_le_bytes([r[4], r[5]]), u16::from_le_bytes([r[6], r[7]]), r[10]);
            if kind == 1 {
                let mut c = vec![1, 1];
                for j in 0..16 {
                    span(&mut c, y + j, x, x + 16, 0, 0, &[0, 255, 64 * (r[3] >> 6), 0]);
                    // the seat picks the colour
                }
                cmd(&c);
                cmd(&[4, 2, 0, 0, 0x70, 0x03, 80, 0, 200]); // voice 0, square, 880 Hz, 80 ms
            } else if kind == 3 {
                let mut c = vec![1, 1];
                span(&mut c, y, x, x + 1, 0, 0, &[0, 255, 255, 255]);
                cmd(&c);
            } else if kind == 4 && ch == b'q' {
                unsafe { g3_host::libc::_exit(0) }
            }
        }
        _ => {}
    }
}

#[no_mangle]
pub extern "C" fn cml_main() {
    let _ = unsafe { HEAP[0] };
    let mut buf = vec![0u8; 4096];
    let mut n = 0;
    while let Some(r) = take(g3_entry::ffig3jget, &mut buf) {
        n += 1;
        act(n, &r);
    }
    loop {
        let r = take(g3_entry::ffig3recv, &mut buf).unwrap();
        call(g3_entry::ffig3jput, &r, &mut []);
        n += 1;
        act(n, &r);
    }
}
