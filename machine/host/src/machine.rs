//! The whole machine behind five calls: the vat link over records of any length
//! (`g3jget`, `g3recv`, `g3jput`, `g3emit`) and the devices (`g3cmd`).
//!
//! The machine is an event source and a command sink. Everything a program learns from
//! outside itself arrives through `g3recv`, as a record it is expected to journal; a
//! command's reply is a function of the commands the program has issued, so a journal
//! determines a run. See design/MACHINE.md.

use crate::net::{Net, NetConfig};
use crate::serial::{Line, Serial};
use crate::{die, real_fs};
use g3_core::codec::{parse_vid, u16le, u32le, u64le};
use g3_core::events::{self as ev, EventQueue};
use g3_core::fs::{Exit, RealFs, R};
use g3_core::logdev::Logs;
use g3_core::sound::Mixer;
use g3_core::store::{Pram, Store};
use g3_core::video::Vram;
use g3_core::wide::{WideConfig, WideLink};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};

/// What the devices share between the program's thread, the window, the audio callback and
/// the clock.
pub struct State {
    pub vram: Vram,
    pub events: EventQueue,
    pub mixer: Mixer,
    /// the pointer, in pixels
    pub mouse: (i32, i32),
    pub ticks_on: bool,
    pub tick: u32,
    pub sound_in: bool,
    timers: Vec<(Instant, u32)>,
}

pub struct Shared {
    pub st: Mutex<State>,
    pub cv: Condvar,
    pub start: Instant,
}

impl Shared {
    /// Microseconds since power-on.
    pub fn now(&self) -> u64 {
        self.start.elapsed().as_micros() as u64
    }
    /// Queues an event and wakes `recv`.
    pub fn push(&self, e: Vec<u8>) {
        self.st.lock().unwrap().events.push(e);
        self.cv.notify_all();
    }
    /// A key, a button or a pointer move from the host.
    pub fn input(&self, kind: u8, mods: u8, x: i32, y: i32, code: u16, ch: u32) {
        let (x, y) = (x.clamp(0, 1023), y.clamp(0, 767));
        let mut st = self.st.lock().unwrap();
        st.mouse = (x, y);
        st.events.push(ev::input(kind, mods, x as u16, y as u16, code, ch, self.now()));
        drop(st);
        self.cv.notify_all();
    }
    /// Sixty times a second: the retrace. Counts it, reports it if asked, fires timers.
    pub fn retrace(&self) {
        let now = Instant::now();
        let t = self.now();
        let mut st = self.st.lock().unwrap();
        st.tick = st.tick.wrapping_add(1);
        if st.ticks_on {
            let n = st.tick;
            st.events.push(ev::tick(n, 0, t));
        }
        let due: Vec<u32> = st.timers.iter().filter(|x| x.0 <= now).map(|x| x.1).collect();
        st.timers.retain(|x| x.0 > now);
        for id in due {
            let mut e = vec![ev::CLOCK, ev::CLOCK_TIMER];
            e.extend_from_slice(&id.to_le_bytes());
            e.extend_from_slice(&t.to_le_bytes());
            st.events.push(e);
        }
        drop(st);
        self.cv.notify_all();
    }
    /// The audio thread's request for frames (left, right, ...).
    pub fn audio(&self, out: &mut [i16]) {
        let mut st = self.st.lock().unwrap();
        if st.mixer.fill(out) {
            let mut e = vec![ev::SOUND, 1];
            e.extend_from_slice(&st.mixer.played.to_le_bytes());
            st.events.push(e);
            drop(st);
            self.cv.notify_all();
        }
    }
    /// Frames from the microphone, 16-bit stereo; delivered while input is on.
    pub fn audio_in(&self, frames: &[i16]) {
        let mut st = self.st.lock().unwrap();
        if st.sound_in {
            let mut e = vec![ev::SOUND, 2];
            e.extend(frames.iter().flat_map(|s| s.to_le_bytes()));
            st.events.push(e);
            drop(st);
            self.cv.notify_all();
        }
    }
}

static SHARED: OnceLock<Arc<Shared>> = OnceLock::new();

/// The devices' shared state; made on first use.
pub fn shared() -> Arc<Shared> {
    SHARED
        .get_or_init(|| {
            Arc::new(Shared {
                st: Mutex::new(State {
                    vram: Vram::default(),
                    events: EventQueue::default(),
                    mixer: Mixer::default(),
                    mouse: (0, 0),
                    ticks_on: false,
                    tick: 0,
                    sound_in: false,
                    timers: vec![],
                }),
                cv: Condvar::new(),
                start: Instant::now(),
            })
        })
        .clone()
}

/// Seconds since 1904-01-01 UTC, microseconds, and the local zone's offset in seconds.
pub fn rtc() -> (u64, u32, i32) {
    let d = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap_or_default();
    let t = d.as_secs() as libc::time_t;
    let mut tm: libc::tm = unsafe { std::mem::zeroed() };
    unsafe { libc::localtime_r(&t, &mut tm) };
    (d.as_secs() + 2_082_844_800, d.subsec_micros(), tm.tm_gmtoff as i32)
}

struct Console {
    store: Store<RealFs>,
    logs: Logs<RealFs>,
    pram: Pram<RealFs>,
    station: [u8; 6],
    net: Option<Net>,
    serial: Serial,
}

struct Machine {
    link: WideLink<RealFs>,
    dir: String,
    console: Option<Console>,
    /// false until the first `recv`: the journal is being replayed
    live: bool,
    /// a record `recv` could not hand over because the buffer was too small
    held: Option<Vec<u8>>,
}

struct Global(std::cell::UnsafeCell<Option<Machine>>);
// Only the program's one thread calls the five foreign functions.
unsafe impl Sync for Global {}
static MACHINE: Global = Global(std::cell::UnsafeCell::new(None));
fn machine() -> &'static mut Machine {
    unsafe { (*MACHINE.0.get()).as_mut().expect("the machine is not started") }
}

/// True if this process has the devices (`G3_CONSOLE=1`).
pub fn is_console() -> bool {
    std::env::var("G3_CONSOLE").as_deref() == Ok("1")
}

fn station(dir: &str) -> [u8; 6] {
    let path = format!("{dir}/station");
    if let Ok(b) = std::fs::read(&path) {
        if let Ok(a) = <[u8; 6]>::try_from(&b[..]) {
            return a;
        }
    }
    let mut a = [0u8; 6];
    if let Ok(mut f) = std::fs::File::open("/dev/urandom") {
        let _ = std::io::Read::read_exact(&mut f, &mut a);
    }
    a[0] = (a[0] & 0xfe) | 0x02; // one station, locally administered
    let _ = std::fs::write(&path, a);
    a
}

fn open_net(station: [u8; 6]) -> Option<Net> {
    let env = |k: &str| std::env::var(k).ok();
    let spec = env("G3_NET").unwrap_or_default();
    if spec == "off" {
        return None;
    }
    let key = env("G3_NET_KEY").map(|path| {
        let b = std::fs::read(&path).unwrap_or_else(|e| die(Exit::new(2, format!("G3_NET_KEY {path}: {e}"))));
        *blake3::hash(&b).as_bytes()
    });
    let cfg = NetConfig {
        station,
        port: spec.parse().unwrap_or(crate::net::DEFAULT_PORT),
        interface: env("G3_NET_IF").and_then(|s| s.parse().ok()).unwrap_or(std::net::Ipv4Addr::LOCALHOST),
        peers: env("G3_NET_PEERS")
            .map(|s| s.split(',').filter_map(|p| std::net::ToSocketAddrs::to_socket_addrs(p).ok()?.next()).collect())
            .unwrap_or_default(),
        key,
    };
    match Net::open(cfg) {
        Ok(n) => Some(n),
        Err(e) if e.kind() == std::io::ErrorKind::PermissionDenied => die(Exit::new(2, e.to_string())),
        Err(_) => None, // no interface: every frame is lost, which the contract allows
    }
}

/// Reads the environment and opens the link and, in the console process, the devices.
/// Returns the sizes of the CakeML heap and stack in bytes.
pub fn boot() -> (usize, usize) {
    const MB: usize = 1024 * 1024;
    let env = |k: &str| std::env::var(k).ok();
    let mb = |k: &str, d: usize| env(k).map_or(d, |s| s.trim().parse().unwrap_or(0));
    let (heap, stack) = (mb("CML_HEAP_SIZE", 256), mb("CML_STACK_SIZE", 64));
    if heap < 1 || stack < 1 {
        unsafe { libc::_exit(3) }
    }
    let Some(dir) = env("G3_DIR") else { die(Exit::new(2, "G3_DIR not set")) };
    let vat = env("G3_VAT").unwrap_or_else(|| "0".into());
    let Some(vat) = parse_vid(&vat).filter(|v| !v.is_empty()) else {
        die(Exit::new(2, "G3_VAT must be a path of numbers, such as 0.3.1"))
    };
    let fs = real_fs();
    let cfg = WideConfig { dir: dir.clone(), vat, order_high: env("G3_ORDER").as_deref() == Some("high") };
    let link = WideLink::open(fs, cfg).unwrap_or_else(|e| die(e));
    let console = is_console().then(|| {
        let _ = std::fs::create_dir_all(format!("{dir}/disk"));
        let station = station(&dir);
        let sh = shared();
        let net = open_net(station);
        if let Some(rx) = net.as_ref().and_then(|n| n.try_clone().ok()) {
            let sh = sh.clone();
            std::thread::spawn(move || {
                while let Some(f) = rx.recv(None) {
                    let mut e = vec![ev::NET, 1];
                    e.extend_from_slice(&f.src);
                    e.extend_from_slice(&f.dst);
                    e.extend_from_slice(&f.payload);
                    sh.push(e);
                }
            });
        }
        seats(&dir, sh.clone());
        shots(&dir, sh.clone());
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            for l in rx {
                let (kind, session, data) = match l {
                    Line::Up(s) => (1, s, vec![]),
                    Line::Data(s, d) => (2, s, d),
                    Line::Down(s) => (3, s, vec![]),
                };
                let mut e = vec![ev::SERIAL, kind];
                let session = BOOTS.load(std::sync::atomic::Ordering::SeqCst) << 16 | (session & 0xffff);
                e.extend_from_slice(&session.to_le_bytes());
                e.extend_from_slice(&data);
                sh.push(e);
            }
        });
        Console {
            store: Store::new(fs, &format!("{dir}/disk"), std::process::id()),
            logs: Logs::new(fs, &dir),
            pram: Pram::load(fs, &format!("{dir}/pram")),
            station,
            net,
            serial: Serial::new(tx),
        }
    });
    unsafe { *MACHINE.0.get() = Some(Machine { link, dir, console, live: false, held: None }) };
    (heap * MB, stack * MB)
}

/// More people at one machine: seats 1 to 3 write their input to the pipe `<dir>/seat`
/// as 13-byte records `seat, kind, mods, x u16, y u16, code u16, ch u32`. The event a program
/// gets is the usual one with the seat in the top two bits of `mods`; seat 0 is the
/// machine's own keyboard and pointer.
fn seats(dir: &str, sh: Arc<Shared>) {
    let path = format!("{dir}/seat");
    let Ok(cpath) = std::ffi::CString::new(path.clone()) else { return };
    unsafe { libc::mkfifo(cpath.as_ptr(), 0o600) };
    // read and write: the pipe never reports its end when a writer leaves
    let Ok(mut pipe) = std::fs::OpenOptions::new().read(true).write(true).open(&path) else { return };
    std::thread::spawn(move || {
        let mut b = [0u8; 13];
        while std::io::Read::read_exact(&mut pipe, &mut b).is_ok() {
            if (1..=3).contains(&b[0]) && (1..=6).contains(&b[1]) {
                let mut st = sh.st.lock().unwrap();
                let t = sh.now();
                st.events.push(ev::input(
                    b[1],
                    (b[2] & 0x3f) | b[0] << 6,
                    u16le(&b, 3).min(1023),
                    u16le(&b, 5).min(767),
                    u16le(&b, 7),
                    u32le(&b, 9),
                    t,
                ));
                drop(st);
                sh.cv.notify_all();
            }
        }
    });
}

/// The machine room's camera: when the file `<dir>/shot` appears, video memory is written to
/// `<dir>/shot.bmp` (24-bit, without the pointer) and the file is removed. Nothing a program
/// can observe: it reads the device's state and changes none of it.
fn shots(dir: &str, sh: Arc<Shared>) {
    let (req, out) = (format!("{dir}/shot"), format!("{dir}/shot.bmp"));
    std::thread::spawn(move || loop {
        std::thread::sleep(Duration::from_millis(50));
        if !std::path::Path::new(&req).exists() {
            continue;
        }
        let px = sh.st.lock().unwrap().vram.px.clone();
        let (w, h) = (g3_core::video::W, g3_core::video::H);
        let mut b = Vec::with_capacity(54 + w * h * 3);
        b.extend_from_slice(b"BM");
        for x in [(54 + w * h * 3) as u32, 0, 54, 40, w as u32, h as u32] {
            b.extend_from_slice(&x.to_le_bytes());
        }
        b.extend_from_slice(&[1, 0, 24, 0]);
        for x in [0u32, (w * h * 3) as u32, 2835, 2835, 0, 0] {
            b.extend_from_slice(&x.to_le_bytes());
        }
        for y in (0..h).rev() {
            for x in 0..w {
                let p = px[y * w + x];
                b.extend_from_slice(&[p as u8, (p >> 8) as u8, (p >> 16) as u8]);
            }
        }
        let tmp = format!("{out}.tmp");
        let _ = std::fs::write(&tmp, b).and_then(|_| std::fs::rename(&tmp, &out));
        let _ = std::fs::remove_file(&req);
    });
}

/// The first live event: what a program needs to know after any start.
fn boot_event(c: &mut Console) -> Vec<u8> {
    let boots = c.pram.boot().unwrap_or(c.pram.boots);
    let (secs, micros, tz) = rtc();
    let mut e = vec![ev::SYS, ev::SYS_BOOT];
    e.extend_from_slice(&(boots as u32).to_le_bytes());
    e.extend_from_slice(&secs.to_le_bytes());
    e.extend_from_slice(&micros.to_le_bytes());
    e.extend_from_slice(&tz.to_le_bytes());
    e.extend_from_slice(&c.station);
    e.extend_from_slice(&1024u16.to_le_bytes());
    e.extend_from_slice(&768u16.to_le_bytes());
    let mouse = shared().st.lock().unwrap().mouse;
    e.push(is_branch() as u8);
    e.extend_from_slice(&(mouse.0 as u16).to_le_bytes());
    e.extend_from_slice(&(mouse.1 as u16).to_le_bytes());
    e.push(0); // buttons held: none; a start ends every gesture the last one left open
    e.extend_from_slice(&c.pram.bytes);
    BOOTS.store(boots as u32, std::sync::atomic::Ordering::SeqCst);
    e
}

static BOOTS: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);

/// True if this process is a branch of a fork (`G3_BRANCH=1`): it has its own screen and
/// sound and may ask questions, and every command that would change the world is refused.
pub fn is_branch() -> bool {
    std::env::var("G3_BRANCH").as_deref() == Ok("1")
}

/// What a command does to the world (design/G3.md S6).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    /// shown or sounded for whoever is at this machine; each branch of a fork has its own
    View,
    /// changes something outside the image; held by a branch until it is enacted
    Effect,
    /// asks the world something; the answer is an event, and so an input
    Question,
}

/// Every device operation, its class and its name. `DESCRIBE` is this table.
pub const OPS: [(u8, u8, Class, &str); 33] = [
    (ev::SYS, 1, Class::Question, "sys.describe"),
    (ev::SYS, 2, Class::View, "sys.viewport"),
    (ev::SYS, 3, Class::View, "sys.retire"),
    (ev::VIDEO, 1, Class::View, "video.spans"),
    (ev::VIDEO, 2, Class::View, "video.cursor"),
    (ev::VIDEO, 3, Class::View, "video.blit"),
    (ev::VIDEO, 4, Class::View, "video.read"),
    (ev::CLOCK, 1, Class::View, "clock.ticks"),
    (ev::CLOCK, 2, Class::View, "clock.timer"),
    (ev::CLOCK, 3, Class::Question, "clock.rtc"),
    (ev::SOUND, 1, Class::View, "sound.pcm"),
    (ev::SOUND, 2, Class::View, "sound.note"),
    (ev::SOUND, 3, Class::View, "sound.samples"),
    (ev::SOUND, 4, Class::View, "sound.input"),
    (ev::SOUND, 5, Class::View, "sound.watermark"),
    (ev::SOUND, 6, Class::View, "sound.flush"),
    (ev::SOUND, 7, Class::Question, "sound.position"),
    (ev::STORE, 1, Class::Effect, "store.put"),
    (ev::STORE, 2, Class::Effect, "store.set"),
    (ev::STORE, 3, Class::Question, "store.get"),
    (ev::STORE, 4, Class::Question, "store.list"),
    (ev::STORE, 5, Class::Effect, "store.del"),
    (ev::PRAM, 1, Class::Effect, "pram.write"),
    (ev::NET, 1, Class::Effect, "net.send"),
    (ev::SERIAL, 1, Class::Effect, "serial.dial"),
    (ev::SERIAL, 2, Class::Effect, "serial.answer"),
    (ev::SERIAL, 3, Class::Effect, "serial.write"),
    (ev::SERIAL, 4, Class::Effect, "serial.hangup"),
    (ev::IR, 1, Class::Effect, "ir.beam"),
    (ev::LOGS, 1, Class::Question, "logs.stat"),
    (ev::LOGS, 2, Class::Question, "logs.read"),
    (ev::LOGS, 3, Class::Effect, "logs.append"),
    (ev::LOGS, 4, Class::Question, "logs.list"),
];

/// The machine's account of itself, for a program that asks: one line a fact.
pub fn describe() -> String {
    let mut s = String::from(
        "machine fantasy-g3 1\nvideo 1024 768 rgb24 60hz\nsound 44100 s16 stereo voices 4\ninput seats 4 keys usb-hid\nnet mtu 1400 loses repeats reorders never-forges\nserial ordered prefix-on-hangup\nstore cells atomic durable\nlogs journals spools replicas append-idempotent\npram 256\n",
    );
    for (port, op, class, name) in OPS {
        s.push_str(&format!("op {port} {op} {} {name}\n", format!("{class:?}").to_lowercase()));
    }
    s.push_str(&format!("branch {}\ndurability {:?}\n", is_branch() as u8, crate::durability()).to_lowercase());
    s.push_str(
        "trusted host-os files-as-synced clock audio-driver window-system udp-delivery keyed-blake3-if-keyed\n\
         trusted this-library moves-bytes decides-nothing-about-messages\n\
         replay video-reapplied others-discarded\nmanual design/MACHINE.md\n",
    );
    s
}

/// Writes a record into a reply buffer: `1, len u32, bytes`; or `3, len` if it does not fit.
fn hand_over(rec: Vec<u8>, a: &mut [u8], held: &mut Option<Vec<u8>>) {
    if a.len() < 5 {
        die(Exit::proto("the reply buffer is smaller than 5 bytes"));
    }
    a[1..5].copy_from_slice(&(rec.len() as u32).to_le_bytes());
    if a.len() < 5 + rec.len() {
        a[0] = 3;
        *held = Some(rec);
    } else {
        a[0] = 1;
        a[5..5 + rec.len()].copy_from_slice(&rec);
    }
}

pub fn jget(a: &mut [u8]) {
    let m = machine();
    if let Some(r) = m.held.take() {
        return hand_over(r, a, &mut m.held);
    }
    match m.link.jget().unwrap_or_else(|e| die(e)) {
        Some(r) => hand_over(r, a, &mut m.held),
        None => {
            if a.is_empty() {
                die(Exit::proto("the reply buffer is empty"));
            }
            a[0] = 0;
        }
    }
}

pub fn recv(a: &mut [u8]) {
    let m = machine();
    if let Some(r) = m.held.take() {
        return hand_over(r, a, &mut m.held);
    }
    let sh = shared();
    if !m.live {
        m.live = true;
        if let Some(c) = &mut m.console {
            let e = boot_event(c);
            sh.st.lock().unwrap().events.push(e);
        }
    }
    let mut polls = 0u32;
    loop {
        if m.console.is_some() {
            if let Some(e) = sh.st.lock().unwrap().events.pop() {
                let mut r = vec![2];
                r.extend_from_slice(&e);
                return hand_over(r, a, &mut m.held);
            }
        }
        if let Some(r) = m.link.recv().unwrap_or_else(|e| die(e)) {
            return hand_over(r, a, &mut m.held);
        }
        if m.link.stop_requested() {
            die(Exit::new(0, ""));
        }
        let wait = Duration::from_millis(if polls < 10 { 2 } else { 20 });
        polls += 1;
        let st = sh.st.lock().unwrap();
        if st.events.is_empty() {
            let _ = sh.cv.wait_timeout(st, wait);
        }
    }
}

pub fn jput(c: &[u8]) {
    machine().link.jput(c).unwrap_or_else(|e| die(e))
}

pub fn emit(c: &[u8]) {
    machine().link.emit(c).unwrap_or_else(|e| die(e))
}

const OK: u8 = 0;
const NO_DEVICE: u8 = 1;
const MALFORMED: u8 = 2;
/// an effect asked of a branch: not performed
const HELD: u8 = 3;

fn store_cmd(c: &mut Console, op: u8, b: &[u8]) -> R<Option<Vec<u8>>> {
    // req u32, name length u8, name, then the operation's bytes
    if b.len() < 5 || b.len() < 5 + b[4] as usize {
        return Ok(None);
    }
    let (req, name, rest) = (&b[..4], &b[5..5 + b[4] as usize], &b[5 + b[4] as usize..]);
    let mut e = vec![ev::STORE, 1];
    e.extend_from_slice(req);
    match op {
        1 => e.push(c.store.put(name, rest)),
        2 => e.push(c.store.set(name, rest)),
        3 => {
            if rest.len() != 8 {
                return Ok(None);
            }
            let (s, total, bytes) = c.store.get(name, u32le(rest, 0), u32le(rest, 4).min(1 << 20));
            e[1] = 2;
            e.push(s);
            e.extend_from_slice(&total.to_le_bytes());
            e.extend_from_slice(&bytes);
        }
        4 => {
            let (s, names) = c.store.list(name);
            e[1] = 3;
            e.push(s);
            e.extend_from_slice(names.join("\n").as_bytes());
        }
        5 => e.push(c.store.del(name)),
        _ => return Ok(None),
    }
    Ok(Some(e))
}

/// The log device (port 10). Every command begins `req u32`; its answer is an event carrying `req`.
fn logs_cmd(c: &mut Console, op: u8, b: &[u8]) -> Option<Vec<u8>> {
    use g3_core::codec::{dec_num, dec_vid, enc_num, enc_vid};
    if b.len() < 4 {
        return None;
    }
    let mut e = vec![ev::LOGS, op];
    e.extend_from_slice(&b[..4]);
    let mut p = 4;
    if op == 4 {
        e.push(0);
        for (kind, vid, local, n) in c.logs.list() {
            e.extend_from_slice(&[kind, local as u8]);
            enc_vid(&vid, &mut e);
            enc_num(n, &mut e);
        }
        return (b.len() == 4).then_some(e);
    }
    let kind = *b.get(p)?;
    p += 1;
    let vid = dec_vid(b, &mut p)?;
    match op {
        1 if p == b.len() => {
            let n = c.logs.count(kind, &vid);
            e.extend_from_slice(&[0, c.logs.is_local(&vid) as u8]);
            enc_num(n, &mut e);
        }
        2 => {
            let i = dec_num(b, &mut p)?;
            if p != b.len() {
                return None;
            }
            match c.logs.read(kind, &vid, i) {
                Some(r) => {
                    e.push(0);
                    e.extend_from_slice(&r);
                }
                None => e.push(g3_core::logdev::NO_RECORD),
            }
        }
        3 => {
            let i = dec_num(b, &mut p)?;
            e.push(c.logs.append(kind, &vid, i, &b[p..]));
        }
        _ => return None,
    }
    Some(e)
}

/// One device command: `c` = `port :: op :: arguments`. The reply's first byte is 0 (done),
/// 1 (no such device or operation here) or 2 (malformed, nothing done).
pub fn cmd(c: &[u8], a: &mut [u8]) {
    let m = machine();
    let status = (|| {
        let (Some(con), true) = (&mut m.console, c.len() >= 2) else { return NO_DEVICE };
        let (port, op, args) = (c[0], c[1], &c[2..]);
        let sh = shared();
        if port == ev::VIDEO {
            // the only device whose commands are applied during replay: its state is rebuilt
            let mut st = sh.st.lock().unwrap();
            let mut tmp = [OK];
            let reply: &mut [u8] = if a.is_empty() { &mut tmp } else { a };
            return if st.vram.command(&c[1..], reply) { reply[0] } else { NO_DEVICE };
        }
        if !m.live {
            return OK;
        }
        if is_branch() && OPS.iter().any(|o| o.0 == port && o.1 == op && o.2 == Class::Effect) {
            return HELD;
        }
        match (port, op) {
            // A viewport for a vat of this machine (a console of its own, as a branch: its own
            // window, input and sound; effects refused), or none; and the end of a vat's
            // process. The launcher acts on the files; the vat's journal and spool stay.
            (ev::SYS, 2 | 3) => {
                let text = if op == 2 { args.get(1..) } else { Some(args) };
                let Some(v) =
                    text.and_then(|t| std::str::from_utf8(t).ok()).and_then(parse_vid).filter(|v| !v.is_empty())
                else {
                    return MALFORMED;
                };
                let name = g3_core::codec::vid_name(&v);
                let (view, gone) = (format!("{}/view", m.dir), format!("{}/gone", m.dir));
                let _ = std::fs::create_dir_all(&view).and_then(|_| std::fs::create_dir_all(&gone));
                if op == 3 {
                    let _ = std::fs::write(format!("{gone}/{name}"), b"");
                } else if args[0] == 0 {
                    let _ = std::fs::remove_file(format!("{view}/{name}"));
                } else {
                    let _ = std::fs::write(format!("{view}/{name}"), b"");
                }
            }
            (ev::SYS, 1) if args.is_empty() => {
                let mut e = vec![ev::SYS, 3];
                e.extend_from_slice(describe().as_bytes());
                sh.push(e);
            }
            (ev::SOUND, 7) if args.is_empty() => {
                let st = sh.st.lock().unwrap();
                let mut e = vec![ev::SOUND, 3];
                e.extend_from_slice(&st.mixer.played.to_le_bytes());
                e.extend_from_slice(&(st.mixer.queued() as u32).to_le_bytes());
                drop(st);
                sh.push(e);
            }
            (ev::CLOCK, 1) if args.len() == 1 => sh.st.lock().unwrap().ticks_on = args[0] != 0,
            (ev::CLOCK, 2) if args.len() == 12 => {
                let due = Instant::now() + Duration::from_micros(u64le(args, 4));
                sh.st.lock().unwrap().timers.push((due, u32le(args, 0)));
            }
            (ev::CLOCK, 3) if args.is_empty() => {
                let (secs, micros, tz) = rtc();
                let mut e = vec![ev::CLOCK, ev::CLOCK_RTC];
                e.extend_from_slice(&secs.to_le_bytes());
                e.extend_from_slice(&micros.to_le_bytes());
                e.extend_from_slice(&tz.to_le_bytes());
                sh.push(e);
            }
            (ev::SOUND, 1) if args.len() % 4 == 0 => {
                sh.st.lock().unwrap().mixer.pcm(args);
            }
            (ev::SOUND, 2) if args.len() == 7 => {
                if !sh.st.lock().unwrap().mixer.note(args[0], args[1], u16le(args, 2), u16le(args, 4), args[6]) {
                    return MALFORMED;
                }
            }
            (ev::SOUND, 3) if args.len() >= 2 => sh.st.lock().unwrap().mixer.samples(u16le(args, 0), &args[2..]),
            (ev::SOUND, 4) if args.len() == 1 => sh.st.lock().unwrap().sound_in = args[0] != 0,
            (ev::SOUND, 5) if args.len() == 4 => sh.st.lock().unwrap().mixer.watermark = Some(u32le(args, 0) as usize),
            (ev::SOUND, 6) if args.is_empty() => sh.st.lock().unwrap().mixer.flush(),
            (ev::STORE, 1..=5) => match store_cmd(con, op, args) {
                Ok(Some(e)) => sh.push(e),
                _ => return MALFORMED,
            },
            (ev::PRAM, 1) if !args.is_empty() => {
                if con.pram.write(args[0], &args[1..]).is_err() {
                    sh.push(vec![ev::PRAM, 1]); // the write did not happen
                }
            }
            (ev::NET, 1) if args.len() >= 6 && args.len() <= 6 + crate::net::MTU => {
                if let Some(n) = &con.net {
                    n.send(args[..6].try_into().unwrap(), &args[6..]);
                }
            }
            (ev::SERIAL, 1) => con.serial.dial(&String::from_utf8_lossy(args)),
            (ev::SERIAL, 2) => {
                // an address that cannot be listened on is a line nobody calls: no reply says so
                let _ = con.serial.answer(&String::from_utf8_lossy(args));
            }
            (ev::SERIAL, 3) => con.serial.write(args),
            (ev::SERIAL, 4) if args.is_empty() => con.serial.hangup(),
            (ev::LOGS, 1..=4) => match logs_cmd(con, op, args) {
                Some(e) => sh.push(e),
                None => return MALFORMED,
            },
            (ev::SYS | ev::CLOCK | ev::SOUND | ev::PRAM | ev::NET | ev::SERIAL, 1..=7) => return MALFORMED,
            _ => return NO_DEVICE,
        }
        OK
    })();
    if let Some(s) = a.first_mut() {
        *s = status;
    }
    let _ = &m.dir;
}

/// Runs the machine with no window: the clock ticks sixty times a second and nothing is shown.
pub fn run_headless() -> ! {
    let sh = shared();
    let mut next = Instant::now();
    loop {
        next += Duration::from_micros(16_667);
        std::thread::sleep(next.saturating_duration_since(Instant::now()));
        sh.retrace();
    }
}

/// Defines, in a `staticlib` crate, the symbols a CakeML program for the machine links
/// against: `main`, `ffig3jget`, `ffig3recv`, `ffig3jput`, `ffig3emit`, `ffig3cmd`,
/// `cml_exit`. `$ui` is called on the main thread of the console process and does not
/// return: it owns the window, or is `run_headless`.
#[macro_export]
macro_rules! machine_personality {
    ($ui:expr) => {
        #[allow(non_upper_case_globals)]
        mod g3_entry {
            use std::ffi::{c_char, c_int, c_uint, c_void};
            extern "C" {
                fn cml_main();
                static mut cml_heap: *mut c_void;
                static mut cml_stack: *mut c_void;
                static mut cml_stackend: *mut c_void;
            }
            #[no_mangle]
            pub static mut argc: c_uint = 0;
            #[no_mangle]
            pub static mut argv: *mut *mut c_char = std::ptr::null_mut();

            #[no_mangle]
            pub unsafe extern "C" fn main(ac: c_int, av: *mut *mut c_char) -> c_int {
                argc = ac as c_uint;
                argv = av;
                let (heap, stack) = $crate::machine::boot();
                let base = $crate::memory(heap + stack);
                cml_heap = base.cast();
                cml_stack = base.add(heap).cast();
                cml_stackend = base.add(heap + stack).cast();
                if !$crate::machine::is_console() {
                    cml_main();
                    return 0;
                }
                // the window must live on the first thread; the program gets the second
                std::thread::Builder::new().stack_size(16 << 20).spawn(|| cml_main()).expect("thread");
                let ui: fn() -> ! = $ui;
                ui()
            }
            unsafe fn bufs<'a>(c: *const u8, clen: usize, a: *mut u8, alen: usize) -> (&'a [u8], &'a mut [u8]) {
                let c = if clen == 0 { &[][..] } else { std::slice::from_raw_parts(c, clen) };
                let a = if alen == 0 { &mut [][..] } else { std::slice::from_raw_parts_mut(a, alen) };
                (c, a)
            }
            #[no_mangle]
            pub unsafe extern "C" fn ffig3jget(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
                $crate::machine::jget(bufs(c, clen, a, alen).1)
            }
            #[no_mangle]
            pub unsafe extern "C" fn ffig3recv(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
                $crate::machine::recv(bufs(c, clen, a, alen).1)
            }
            #[no_mangle]
            pub unsafe extern "C" fn ffig3jput(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
                $crate::machine::jput(bufs(c, clen, a, alen).0)
            }
            #[no_mangle]
            pub unsafe extern "C" fn ffig3emit(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
                $crate::machine::emit(bufs(c, clen, a, alen).0)
            }
            #[no_mangle]
            pub unsafe extern "C" fn ffig3cmd(c: *const u8, clen: usize, a: *mut u8, alen: usize) {
                let (c, a) = bufs(c, clen, a, alen);
                $crate::machine::cmd(c, a)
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
