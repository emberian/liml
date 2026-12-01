//! Numbers and vat identifiers on the wire, and the checksum of every framed record.
//!
//! `enc_num` is LEB128 (seven bits a byte, low group first); a vat identifier is its
//! length followed by its components (design/PROTOCOL.md section 2).

pub fn enc_num(mut n: u64, out: &mut Vec<u8>) {
    loop {
        let b = (n & 0x7f) as u8;
        n >>= 7;
        if n == 0 {
            out.push(b);
            return;
        }
        out.push(b | 0x80);
    }
}

/// Decodes one number at `*pos`, advancing it. Refuses encodings longer than ten bytes
/// and values that do not fit 64 bits.
pub fn dec_num(b: &[u8], pos: &mut usize) -> Option<u64> {
    let mut n: u64 = 0;
    for i in 0..10 {
        let x = *b.get(*pos)?;
        *pos += 1;
        let part = (x & 0x7f) as u64;
        if i == 9 && part > 1 {
            return None;
        }
        n |= part << (7 * i);
        if x & 0x80 == 0 {
            return Some(n);
        }
    }
    None
}

/// A vat identifier: the spawn path. `[]` is the outside world.
pub type Vid = Vec<u64>;

pub fn enc_vid(v: &[u64], out: &mut Vec<u8>) {
    enc_num(v.len() as u64, out);
    for &x in v {
        enc_num(x, out);
    }
}

pub fn dec_vid(b: &[u8], pos: &mut usize) -> Option<Vid> {
    let n = dec_num(b, pos)?;
    if n > 64 {
        return None;
    }
    (0..n).map(|_| dec_num(b, pos)).collect()
}

/// `0.3.1`; the world is `w`.
pub fn vid_name(v: &[u64]) -> String {
    if v.is_empty() {
        return "w".into();
    }
    v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(".")
}

pub fn parse_vid(s: &str) -> Option<Vid> {
    if s == "w" {
        return Some(vec![]);
    }
    s.split('.')
        .map(|p| if p.is_empty() || !p.bytes().all(|c| c.is_ascii_digit()) { None } else { p.parse().ok() })
        .collect()
}

/// CRC-32 (IEEE 802.3, reflected, polynomial 0xEDB88320).
pub fn crc32(data: &[u8]) -> u32 {
    crc32_more(0, data)
}

pub fn crc32_more(crc: u32, data: &[u8]) -> u32 {
    static TABLE: std::sync::OnceLock<[u32; 256]> = std::sync::OnceLock::new();
    let t = TABLE.get_or_init(|| {
        let mut t = [0u32; 256];
        for (i, e) in t.iter_mut().enumerate() {
            let mut c = i as u32;
            for _ in 0..8 {
                c = if c & 1 != 0 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 };
            }
            *e = c;
        }
        t
    });
    let mut c = !crc;
    for &b in data {
        c = t[((c ^ b as u32) & 0xff) as usize] ^ (c >> 8);
    }
    !c
}

pub fn u16le(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([b[at], b[at + 1]])
}
pub fn u32le(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}
pub fn u64le(b: &[u8], at: usize) -> u64 {
    let mut x = [0u8; 8];
    x.copy_from_slice(&b[at..at + 8]);
    u64::from_le_bytes(x)
}

/// A small deterministic generator for the property tests and for fault choice. Not for secrets.
#[derive(Clone, Debug)]
pub struct Rng(pub u64);
impl Rng {
    pub fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xD1B5_4A32_D192_ED03)
    }
    pub fn next(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    /// A number below `n` (`n > 0`).
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    pub fn chance(&mut self, num: u64, den: u64) -> bool {
        self.below(den) < num
    }
    pub fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn num_round_trip_and_canonical_refusals() {
        let mut r = Rng::new(1);
        for i in 0..20_000u64 {
            let n = match i % 4 {
                0 => i,
                1 => r.next(),
                2 => r.next() >> r.below(64),
                _ => u64::MAX - i,
            };
            let mut b = vec![];
            enc_num(n, &mut b);
            let mut p = 0;
            assert_eq!(dec_num(&b, &mut p), Some(n));
            assert_eq!(p, b.len());
            // a cut encoding is refused, never read as a smaller number
            if b.len() > 1 {
                let mut p = 0;
                assert_eq!(dec_num(&b[..b.len() - 1], &mut p), None);
            }
        }
        let mut p = 0;
        assert_eq!(dec_num(&[0xff; 11], &mut p), None);
        let mut p = 0;
        assert_eq!(dec_num(&[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02], &mut p), None);
    }
    #[test]
    fn vid_round_trip() {
        let mut r = Rng::new(2);
        for _ in 0..2000 {
            let v: Vid = (0..r.below(6)).map(|_| r.next() >> r.below(64)).collect();
            let mut b = vec![];
            enc_vid(&v, &mut b);
            let mut p = 0;
            assert_eq!(dec_vid(&b, &mut p), Some(v.clone()));
            assert_eq!(parse_vid(&vid_name(&v)), Some(v));
        }
        assert_eq!(parse_vid("1..2"), None);
        assert_eq!(parse_vid(""), None);
    }
    #[test]
    fn crc_known_value() {
        assert_eq!(crc32(b"123456789"), 0xCBF4_3926);
    }
}
