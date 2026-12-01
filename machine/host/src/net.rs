//! The network interface: frames between stations over UDP.
//!
//! ```text
//! datagram = "G3" ++ dst[6] ++ src[6] ++ payload ++ tag
//! tag      = CRC-32 of everything before it (4 bytes)                    on an unkeyed wire
//!          | first 16 bytes of keyed BLAKE3 of everything before it      on a keyed wire
//! ```
//!
//! A wire is a UDP port. Every station on it joins one multicast group on one interface and
//! may name further stations by address (`peers`); a frame is sent to the group and to each
//! peer. A datagram whose tag does not verify is dropped, so on a keyed wire a station
//! delivers only frames some holder of the key sent: the wire may lose, repeat and reorder
//! frames and cannot forge them. An unkeyed wire is confined to the loopback interface,
//! where every sender is a process of this machine's owner.

use std::io;
use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4, UdpSocket};

pub const MTU: usize = 1400;
pub const BROADCAST: [u8; 6] = [0xff; 6];
pub const GROUP: Ipv4Addr = Ipv4Addr::new(239, 71, 51, 7);
pub const DEFAULT_PORT: u16 = 7133;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    pub dst: [u8; 6],
    pub src: [u8; 6],
    pub payload: Vec<u8>,
}

fn tag(key: Option<&[u8; 32]>, body: &[u8]) -> Vec<u8> {
    match key {
        Some(k) => blake3::keyed_hash(k, body).as_bytes()[..16].to_vec(),
        None => g3_core::codec::crc32(body).to_le_bytes().to_vec(),
    }
}

pub fn encode(key: Option<&[u8; 32]>, f: &Frame) -> Vec<u8> {
    let mut d = b"G3".to_vec();
    d.extend_from_slice(&f.dst);
    d.extend_from_slice(&f.src);
    d.extend_from_slice(&f.payload);
    let t = tag(key, &d);
    d.extend_from_slice(&t);
    d
}

/// The frame a datagram carries, if it is one of this wire's.
pub fn decode(key: Option<&[u8; 32]>, d: &[u8]) -> Option<Frame> {
    let tl = if key.is_some() { 16 } else { 4 };
    if d.len() < 14 + tl || d.len() > 14 + MTU + tl || &d[..2] != b"G3" {
        return None;
    }
    let (body, t) = d.split_at(d.len() - tl);
    // every byte of the tag is compared, whatever the first difference
    if tag(key, body).iter().zip(t).fold(0, |acc, (a, b)| acc | (a ^ b)) != 0 {
        return None;
    }
    Some(Frame {
        dst: body[2..8].try_into().unwrap(),
        src: body[8..14].try_into().unwrap(),
        payload: body[14..].to_vec(),
    })
}

#[derive(Clone, Debug)]
pub struct NetConfig {
    pub station: [u8; 6],
    pub port: u16,
    /// the interface the group is joined on; anything but loopback needs a key
    pub interface: Ipv4Addr,
    pub peers: Vec<SocketAddr>,
    pub key: Option<[u8; 32]>,
}

pub struct Net {
    sock: UdpSocket,
    cfg: NetConfig,
}

impl Net {
    pub fn open(cfg: NetConfig) -> io::Result<Net> {
        if cfg.key.is_none() && (!cfg.interface.is_loopback() || cfg.peers.iter().any(|p| !p.ip().is_loopback())) {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "a wire that leaves this machine needs a key (G3_NET_KEY)",
            ));
        }
        unsafe {
            let fd = libc::socket(libc::AF_INET, libc::SOCK_DGRAM, 0);
            if fd < 0 {
                return Err(io::Error::last_os_error());
            }
            let sock = <UdpSocket as std::os::fd::FromRawFd>::from_raw_fd(fd);
            let one: libc::c_int = 1;
            for opt in [libc::SO_REUSEADDR, libc::SO_REUSEPORT] {
                if libc::setsockopt(fd, libc::SOL_SOCKET, opt, (&one as *const libc::c_int).cast(), 4) < 0 {
                    return Err(io::Error::last_os_error());
                }
            }
            let mut sa: libc::sockaddr_in = std::mem::zeroed();
            sa.sin_family = libc::AF_INET as _;
            sa.sin_port = cfg.port.to_be();
            if libc::bind(fd, (&sa as *const libc::sockaddr_in).cast(), std::mem::size_of::<libc::sockaddr_in>() as _)
                < 0
            {
                return Err(io::Error::last_os_error());
            }
            sock.join_multicast_v4(&GROUP, &cfg.interface)?;
            sock.set_multicast_loop_v4(true)?;
            let ifa = libc::in_addr { s_addr: u32::from(cfg.interface).to_be() };
            if libc::setsockopt(fd, libc::IPPROTO_IP, libc::IP_MULTICAST_IF, (&ifa as *const libc::in_addr).cast(), 4)
                < 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(Net { sock, cfg })
        }
    }
    pub fn try_clone(&self) -> io::Result<Net> {
        Ok(Net { sock: self.sock.try_clone()?, cfg: self.cfg.clone() })
    }
    /// Sends a frame from this station. Errors are losses.
    pub fn send(&self, dst: [u8; 6], payload: &[u8]) {
        if payload.len() > MTU {
            return;
        }
        let d = encode(self.cfg.key.as_ref(), &Frame { dst, src: self.cfg.station, payload: payload.to_vec() });
        let _ = self.sock.send_to(&d, SocketAddrV4::new(GROUP, self.cfg.port));
        for p in &self.cfg.peers {
            let _ = self.sock.send_to(&d, p);
        }
    }
    /// The next frame addressed to this station or to all, from another station.
    pub fn recv(&self, timeout: Option<std::time::Duration>) -> Option<Frame> {
        let _ = self.sock.set_read_timeout(timeout);
        let mut buf = [0u8; 2048];
        loop {
            let (n, from) = self.sock.recv_from(&mut buf).ok()?;
            // an unkeyed wire hears this machine only
            if self.cfg.key.is_none() && !from.ip().is_loopback() {
                continue;
            }
            match decode(self.cfg.key.as_ref(), &buf[..n]) {
                Some(f) if (f.dst == self.cfg.station || f.dst == BROADCAST) && f.src != self.cfg.station => {
                    return Some(f)
                }
                _ => {}
            }
        }
    }
}
