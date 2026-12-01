//! The serial port with a modem on it: one point-to-point line at a time, carried by TCP.
//!
//! `dial` connects to an address, `answer` waits for one caller. While the carrier is up
//! each side's bytes reach the other in order, none twice, none invented; when it drops,
//! what was received is a prefix of what was sent. A new call is a new session.

use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::sync::mpsc::Sender;
use std::sync::{Arc, Mutex};

pub enum Line {
    Up(u32),
    Data(u32, Vec<u8>),
    Down(u32),
}

#[derive(Default)]
struct Inner {
    stream: Option<TcpStream>,
    session: u32,
}

#[derive(Clone)]
pub struct Serial {
    inner: Arc<Mutex<Inner>>,
    events: Sender<Line>,
}

impl Serial {
    pub fn new(events: Sender<Line>) -> Serial {
        Serial { inner: Arc::default(), events }
    }
    fn carry(&self, s: TcpStream) {
        let _ = s.set_nodelay(true);
        let session = {
            let mut i = self.inner.lock().unwrap();
            if i.stream.is_some() {
                return; // the line is busy
            }
            i.session += 1;
            i.stream = s.try_clone().ok();
            i.session
        };
        let _ = self.events.send(Line::Up(session));
        let me = self.clone();
        std::thread::spawn(move || {
            let mut s = s;
            let mut buf = [0u8; 4096];
            loop {
                match s.read(&mut buf) {
                    Ok(n) if n > 0 => {
                        let _ = me.events.send(Line::Data(session, buf[..n].to_vec()));
                    }
                    _ => break,
                }
            }
            let mut i = me.inner.lock().unwrap();
            if i.session == session {
                i.stream = None;
            }
            let _ = me.events.send(Line::Down(session));
        });
    }
    /// Calls `addr` (`host:port`). No carrier: nothing happens.
    pub fn dial(&self, addr: &str) {
        let (me, addr) = (self.clone(), addr.to_string());
        std::thread::spawn(move || {
            if let Ok(s) = TcpStream::connect(&addr) {
                me.carry(s)
            }
        });
    }
    /// Waits for one caller on `addr` (`host:port`); returns the address listened on.
    pub fn answer(&self, addr: &str) -> std::io::Result<std::net::SocketAddr> {
        let l = TcpListener::bind(addr)?;
        let local = l.local_addr()?;
        let me = self.clone();
        std::thread::spawn(move || {
            if let Ok((s, _)) = l.accept() {
                me.carry(s)
            }
        });
        Ok(local)
    }
    /// Sends bytes down the line. With no carrier they go nowhere.
    pub fn write(&self, bytes: &[u8]) {
        let s = self.inner.lock().unwrap().stream.as_ref().and_then(|s| s.try_clone().ok());
        if let Some(mut s) = s {
            let _ = s.write_all(bytes);
        }
    }
    pub fn hangup(&self) {
        if let Some(s) = self.inner.lock().unwrap().stream.take() {
            let _ = s.shutdown(Shutdown::Both);
        }
    }
}
