//! The terminal in raw mode, and its restoration on every way out of the process.

use std::sync::atomic::{AtomicBool, Ordering};

static RAW: AtomicBool = AtomicBool::new(false);
static mut SAVED: std::mem::MaybeUninit<libc::termios> = std::mem::MaybeUninit::uninit();

/// Shows the cursor, stops mouse reports, resets colours.
const BYE: &[u8] = b"\x1b[?1002l\x1b[?1006l\x1b[?25h\x1b[0m\n";

/// Gives the terminal back as it was found. Async-signal-safe.
pub fn restore() {
    if RAW.swap(false, Ordering::SeqCst) {
        unsafe {
            libc::tcsetattr(0, libc::TCSANOW, std::ptr::addr_of!(SAVED).cast());
            libc::write(1, BYE.as_ptr().cast(), BYE.len());
        }
    }
}

extern "C" fn on_signal(sig: libc::c_int) {
    restore();
    unsafe { libc::_exit(128 + sig) }
}

/// No echo, no line editing, bytes as typed; ctrl-C still interrupts. Does nothing when
/// standard input is not a terminal.
pub fn raw() {
    unsafe {
        let mut t: libc::termios = std::mem::zeroed();
        if libc::isatty(0) == 0 || libc::tcgetattr(0, &mut t) < 0 {
            return;
        }
        std::ptr::addr_of_mut!(SAVED).cast::<libc::termios>().write(t);
        RAW.store(true, Ordering::SeqCst);
        t.c_iflag &= !(libc::IGNBRK
            | libc::BRKINT
            | libc::PARMRK
            | libc::ISTRIP
            | libc::INLCR
            | libc::IGNCR
            | libc::ICRNL
            | libc::IXON);
        t.c_lflag &= !(libc::ECHO | libc::ECHONL | libc::ICANON | libc::IEXTEN);
        t.c_cflag &= !(libc::CSIZE | libc::PARENB);
        t.c_cflag |= libc::CS8;
        t.c_cc[libc::VMIN] = 1;
        t.c_cc[libc::VTIME] = 0;
        libc::tcsetattr(0, libc::TCSANOW, &t);
        for s in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP] {
            libc::signal(s, on_signal as extern "C" fn(libc::c_int) as libc::sighandler_t);
        }
    }
}

/// `cfmakeraw`: also no signals from keys. For a front end that reads every byte itself.
pub fn raw_full() {
    unsafe {
        let mut t: libc::termios = std::mem::zeroed();
        if libc::tcgetattr(0, &mut t) < 0 {
            return;
        }
        std::ptr::addr_of_mut!(SAVED).cast::<libc::termios>().write(t);
        RAW.store(true, Ordering::SeqCst);
        libc::cfmakeraw(&mut t);
        libc::tcsetattr(0, libc::TCSAFLUSH, &t);
        for s in [libc::SIGTERM, libc::SIGHUP] {
            libc::signal(s, on_signal as extern "C" fn(libc::c_int) as libc::sighandler_t);
        }
    }
}
