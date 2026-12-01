//! The machine on a Unix host, and the entry point of a compiled CakeML program.
//!
//! A CakeML binary is the assembly the compiler printed plus a static library that defines
//! `main`, the foreign functions `ffi<name>(c, clen, a, alen)` and `cml_exit`. The
//! `personality!` macro defines those symbols in a `staticlib` crate (machine/link/*);
//! everything they do is here and in `g3-core`.

pub use g3_core as core;
pub use libc;

pub mod machine;
pub mod net;
pub mod serial;
pub mod tty;

use g3_core::fs::{Durability, Exit, RealFs, R};
use g3_core::legacy::{BoardConfig, BoardLink, Console, ConsoleLink, Input, Journal64, Output, PlainLink, VatLink};
use std::cell::UnsafeCell;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Personality {
    /// `deep/vat`: one vat, lines on standard input (was `vat_ffi.c`)
    Vat,
    /// `deep/display`: one vat on a terminal (was `display_ffi.c`)
    Display,
    /// the state worker's vat on a pipe (was `ws_ffi.c`)
    Worker,
    /// one vat of several on a shared spool (was `board_ffi.c`)
    Board,
}

/// Standard input, unbuffered: one `read` is one `read(2)`.
pub struct Stdin;
impl Input for Stdin {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        loop {
            let n = unsafe { libc::read(0, buf.as_mut_ptr().cast(), buf.len()) };
            if n >= 0 {
                return Ok(n as usize);
            }
            let e = std::io::Error::last_os_error();
            if e.kind() != std::io::ErrorKind::Interrupted {
                return Err(e);
            }
        }
    }
}

/// A file descriptor written without buffering.
pub struct Fd(pub i32);
impl Output for Fd {
    fn write(&mut self, mut bytes: &[u8]) -> std::io::Result<()> {
        while !bytes.is_empty() {
            let n = unsafe { libc::write(self.0, bytes.as_ptr().cast(), bytes.len()) };
            if n < 0 {
                let e = std::io::Error::last_os_error();
                if e.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(e);
            }
            if n == 0 {
                return Err(std::io::ErrorKind::WriteZero.into());
            }
            bytes = &bytes[n as usize..];
        }
        Ok(())
    }
}

/// `G3_SYNC=power|os|process`. The default is `os`, which is what the C shims did (`fsync`).
pub fn durability() -> Durability {
    match std::env::var("G3_SYNC").as_deref() {
        Ok("power") => Durability::Power,
        Ok("process") => Durability::Process,
        Ok("os") | Err(_) => Durability::Os,
        Ok(other) => die(Exit::new(2, format!("G3_SYNC={other}: expected power, os or process"))),
    }
}

pub fn real_fs() -> RealFs {
    RealFs { durability: durability() }
}

struct Machine {
    link: Box<dyn VatLink>,
    /// called when `recv` has nothing to deliver; returns when it is worth asking again
    idle: Box<dyn FnMut(u32) -> R<()>>,
}
struct Global(UnsafeCell<Option<Machine>>);
// A CakeML program has one thread, and only it calls in.
unsafe impl Sync for Global {}
static MACHINE: Global = Global(UnsafeCell::new(None));

fn machine() -> &'static mut Machine {
    unsafe { (*MACHINE.0.get()).as_mut().expect("the machine is not started") }
}

/// Ends the process the way the device asked.
pub fn die(e: Exit) -> ! {
    tty::restore();
    if !e.what.is_empty() && !matches!(e.code, 0 | 5 | 9) {
        eprintln!("{}", e.what);
    }
    unsafe { libc::_exit(e.code) }
}

fn mb(var: &str, default: usize) -> usize {
    match std::env::var(var) {
        Ok(s) => s.trim().parse::<usize>().unwrap_or(0),
        Err(_) => default,
    }
}

/// Reads the environment, opens the journal and whatever else the personality has, and
/// returns the sizes of the CakeML heap and stack in bytes.
pub fn boot(p: Personality) -> (usize, usize) {
    const MB: usize = 1024 * 1024;
    let (dh, ds) = match p {
        Personality::Vat | Personality::Worker => (64, 64),
        Personality::Display => (256, 64),
        Personality::Board => (16, 16),
    };
    let (heap, stack) = (mb("CML_HEAP_SIZE", dh), mb("CML_STACK_SIZE", ds));
    if heap < 1 || stack < 1 {
        unsafe { libc::_exit(3) }
    }
    let fs = real_fs();
    let never: Box<dyn FnMut(u32) -> R<()>> = Box::new(|_| Ok(()));
    let env = |k: &str| std::env::var(k).ok();
    let m = match p {
        Personality::Vat => {
            let path = env("VAT_JOURNAL").unwrap_or_else(|| "vat.journal".into());
            let j = Journal64::open(&fs, &path).unwrap_or_else(|e| die(e));
            Machine { link: Box::new(PlainLink::new(j, Stdin, Fd(1))), idle: never }
        }
        Personality::Display => {
            let path = env("DISPLAY_JOURNAL").unwrap_or_else(|| "display.journal".into());
            let j = Journal64::open(&fs, &path).unwrap_or_else(|e| die(e));
            let mut l = ConsoleLink::new(Console::Display, j, Stdin, Fd(1));
            if env("DISPLAY_TRACE").is_some() {
                l.trace = Some(Box::new(Fd(2)));
            }
            tty::raw();
            Machine { link: Box::new(l), idle: never }
        }
        Personality::Worker => {
            let j = match env("WS_JOURNAL") {
                Some(path) if !path.is_empty() => Journal64::open(&fs, &path).unwrap_or_else(|e| die(e)),
                _ => Journal64::absent(),
            };
            let mut l = ConsoleLink::new(Console::Worker, j, Stdin, Fd(1));
            l.echo = env("WS_REPLAY_ECHO").is_some();
            Machine { link: Box::new(l), idle: never }
        }
        Personality::Board => board_machine(fs),
    };
    unsafe { *MACHINE.0.get() = Some(m) };
    (heap * MB, stack * MB)
}

fn board_machine(fs: RealFs) -> Machine {
    let env = |k: &str| std::env::var(k).ok();
    let id = env("VAT_ID").and_then(|s| s.trim().parse::<u32>().ok()).unwrap_or(0);
    if !(1..=253).contains(&id) {
        die(Exit::new(2, "VAT_ID must be 1..253"));
    }
    let Some(dir) = env("VAT_DIR") else { die(Exit::new(2, "VAT_DIR not set")) };
    let cfg = BoardConfig {
        id: id as u8,
        dir: dir.clone(),
        order_high: env("VAT_ORDER").as_deref() == Some("high"),
        nodedup: env("VAT_NODEDUP").as_deref() == Some("1"),
        die_at: env("VAT_DIE_AT").and_then(|s| s.trim().parse().ok()),
        pid: std::process::id(),
    };
    let link = BoardLink::open(fs, cfg).unwrap_or_else(|e| die(e));
    let stop = format!("{dir}/stop");
    let idle = Box::new(move |polls: u32| {
        if std::path::Path::new(&stop).exists() {
            return Err(Exit::new(0, ""));
        }
        // the C shim slept 20 ms between scans; the first few waits are shorter
        std::thread::sleep(std::time::Duration::from_millis(if polls < 10 { 2 } else { 20 }));
        Ok(())
    });
    Machine { link: Box::new(link), idle }
}

/// The memory the CakeML program runs in. It is never freed.
pub fn memory(bytes: usize) -> *mut u8 {
    let p = unsafe { libc::malloc(bytes) } as *mut u8;
    if p.is_null() {
        unsafe { libc::_exit(3) }
    }
    p
}

unsafe fn args<'a>(c: *const u8, clen: usize, a: *mut u8, alen: usize) -> (&'a [u8], &'a mut [u8]) {
    let c = if clen == 0 { &[][..] } else { std::slice::from_raw_parts(c, clen) };
    let a = if alen == 0 { &mut [][..] } else { std::slice::from_raw_parts_mut(a, alen) };
    (c, a)
}

/// # Safety
/// `c` and `a` are the buffers of a CakeML foreign call.
pub unsafe fn jget(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
    let (_, a) = args(c, clen, a, alen);
    machine().link.jget(a).unwrap_or_else(|e| die(e))
}
/// # Safety
/// As `jget`.
pub unsafe fn recv(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
    let (_, a) = args(c, clen, a, alen);
    let m = machine();
    let mut polls = 0;
    loop {
        match m.link.recv(a) {
            Ok(true) => return,
            Ok(false) => {
                (m.idle)(polls).unwrap_or_else(|e| die(e));
                polls += 1;
            }
            Err(e) => die(e),
        }
    }
}
/// # Safety
/// As `jget`.
pub unsafe fn jput(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
    let (c, _) = args(c, clen, a, alen);
    machine().link.jput(c).unwrap_or_else(|e| die(e))
}
/// # Safety
/// As `jget`.
pub unsafe fn emit(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
    let (c, _) = args(c, clen, a, alen);
    machine().link.emit(c).unwrap_or_else(|e| die(e))
}

/// `cml_exit` and `cml_err`.
pub fn exit(code: i32) -> ! {
    tty::restore();
    unsafe { libc::_exit(code) }
}

/// Defines, in a `staticlib` crate, the symbols a compiled CakeML program links against:
/// `main`, `ffijget`, `ffirecv`, `ffijput`, `ffiemit`, `cml_exit`, `cml_err`, `cml_clear`.
#[macro_export]
macro_rules! personality {
    ($p:expr) => {
        #[allow(non_upper_case_globals)]
        mod g3_entry {
            use std::ffi::{c_char, c_int, c_uint, c_void};
            extern "C" {
                fn cml_main();
                static mut cml_heap: *mut c_void;
                static mut cml_stack: *mut c_void;
                static mut cml_stackend: *mut c_void;
            }
            // some targets' startup code reads these
            #[no_mangle]
            pub static mut argc: c_uint = 0;
            #[no_mangle]
            pub static mut argv: *mut *mut c_char = std::ptr::null_mut();

            #[no_mangle]
            pub unsafe extern "C" fn main(ac: c_int, av: *mut *mut c_char) -> c_int {
                argc = ac as c_uint;
                argv = av;
                let (heap, stack) = $crate::boot($p);
                let base = $crate::memory(heap + stack);
                cml_heap = base.cast();
                cml_stack = base.add(heap).cast();
                cml_stackend = base.add(heap + stack).cast();
                cml_main();
                0
            }
            #[no_mangle]
            pub unsafe extern "C" fn ffijget(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
                $crate::jget(c, clen, a, alen)
            }
            #[no_mangle]
            pub unsafe extern "C" fn ffirecv(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
                $crate::recv(c, clen, a, alen)
            }
            #[no_mangle]
            pub unsafe extern "C" fn ffijput(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
                $crate::jput(c, clen, a, alen)
            }
            #[no_mangle]
            pub unsafe extern "C" fn ffiemit(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
                $crate::emit(c, clen, a, alen)
            }
            #[no_mangle]
            pub extern "C" fn cml_exit(code: c_int) {
                $crate::exit(code)
            }
            #[no_mangle]
            pub extern "C" fn cml_err(code: c_int) {
                $crate::exit(code)
            }
            #[no_mangle]
            pub extern "C" fn cml_clear() {}
        }
    };
}

/// The multi-vat link behind the one foreign function CakeML's read-eval-print loop leaves
/// free, `custom`, with the operation in the first byte of its argument: 1 jget, 2 recv,
/// 3 jput, 4 emit (was `evat_ffi.c`). The link is opened on the first call.
///
/// # Safety
/// `c` and `a` are the buffers of a CakeML foreign call.
pub unsafe fn evat_custom(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
    if (*MACHINE.0.get()).is_none() {
        *MACHINE.0.get() = Some(board_machine(real_fs()));
    }
    if clen < 1 {
        die(Exit::proto("custom: no operation"));
    }
    let (op, c) = (*c, c.add(1));
    match op {
        1 => jget(c, clen - 1, a, alen),
        2 => recv(c, clen - 1, a, alen),
        3 => jput(c, clen - 1, a, alen),
        4 => emit(c, clen - 1, a, alen),
        _ => die(Exit::proto("custom: unknown operation")),
    }
}
