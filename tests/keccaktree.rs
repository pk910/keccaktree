//! Every kernel this CPU supports, checked against the `sha3` crate's
//! Keccak256 for 0..=300 nodes, unaligned buffers and in-place hashing, and
//! its keccak320 twin the same way.

use keccaktree::Backend;
use sha3::digest::{ExtendableOutput, XofReader};
use sha3::{Digest, Keccak256, Keccak256Full, Shake256};

fn input(nodes: usize, offset: usize) -> Vec<u8> {
    let mut v = vec![0u8; nodes * 64 + offset];
    let mut x: u32 = 0x9e37_79b9 ^ nodes as u32;
    for b in v.iter_mut() {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        *b = x as u8;
    }
    v
}

fn reference(chunks: &[u8]) -> Vec<u8> {
    chunks.chunks(64).flat_map(|node| Keccak256::digest(node).to_vec()).collect()
}

fn supported() -> Vec<Backend> {
    Backend::ALL.iter().copied().filter(|b| b.is_supported()).collect()
}

#[test]
fn known_vector() {
    // keccak256 of 64 zero bytes
    let mut out = [0u8; 32];
    keccaktree::hash(&mut out, &[0u8; 64], 1);
    let expect = "ad3228b676f7d3cd4284a5443f17f1962b36e491b30a40b2405849e597ba5fb5";
    let got: String = out.iter().map(|b| format!("{:02x}", b)).collect();
    assert_eq!(got, expect);
}

#[test]
fn every_backend_matches_reference() {
    let backends = supported();
    println!("supported: {:?}", backends);
    assert!(backends.contains(&Backend::Generic));
    for &b in &backends {
        for nodes in 0..=300 {
            for offset in [0usize, 1, 7] {
                let buf = input(nodes, offset);
                let chunks = &buf[offset..];
                let expect = reference(chunks);
                let mut out = vec![0u8; nodes * 32 + offset];
                b.hash(&mut out[offset..], chunks, nodes).unwrap();
                assert_eq!(&out[offset..], &expect[..], "{} nodes={} offset={}", b, nodes, offset);
            }
        }
    }
}

#[test]
fn dispatch_and_in_place() {
    keccaktree::init();
    for nodes in [0usize, 1, 2, 3, 5, 8, 17, 64, 255, 256] {
        let mut buf = input(nodes, 0);
        let expect = reference(&buf);
        let mut out = vec![0u8; nodes * 32];
        keccaktree::hash(&mut out, &buf, nodes);
        assert_eq!(out, expect, "dispatch nodes={}", nodes);
        keccaktree::hash_in_place(&mut buf, nodes);
        assert_eq!(&buf[..nodes * 32], &expect[..], "in place nodes={}", nodes);
    }
}

#[test]
fn hash_chunks_pairs() {
    let chunks: Vec<[u8; 32]> = (0..34u8).map(|i| [i; 32]).collect();
    let mut digests = vec![[0u8; 32]; 17];
    keccaktree::hash_chunks(&mut digests, &chunks);
    for (i, d) in digests.iter().enumerate() {
        let mut h = Keccak256::new();
        h.update(chunks[2 * i]);
        h.update(chunks[2 * i + 1]);
        assert_eq!(&d[..], &h.finalize()[..]);
    }
}

#[test]
fn unsupported_backends_are_rejected() {
    for &b in Backend::ALL.iter().filter(|b| !b.is_supported()) {
        assert_eq!(b.hash(&mut [0u8; 32], &[0u8; 64], 1), Err(keccaktree::Unsupported(b)));
    }
}

#[test]
#[should_panic]
fn short_output_panics() {
    keccaktree::hash(&mut [0u8; 31], &[0u8; 64], 1);
}

// keccak320: 80-byte nodes, 40-byte digests.

fn input320(nodes: usize, offset: usize) -> Vec<u8> {
    let mut v = vec![0u8; nodes * 80 + offset];
    let mut x: u32 = 0x9e37_79b9 ^ (nodes as u32) ^ 320;
    for b in v.iter_mut() {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        *b = x as u8;
    }
    v
}

/// With SHAKE's domain byte and rate 136 the digest is the `sha3` crate's
/// Shake256 read for 40 bytes; with the padding and the rate of keccak256
/// it is the first 40 bytes of the state its Keccak256Full returns. The
/// other parameters have no implementation there, so the portable C kernel
/// (checked against fixed vectors below) is the reference.
fn reference320(chunks: &[u8]) -> Vec<u8> {
    match (keccaktree::keccak320_domain(), keccaktree::keccak320_rate()) {
        (0x1f, 136) => {
            return chunks
                .chunks(80)
                .flat_map(|node| {
                    let mut digest = [0u8; 40];
                    let mut hasher = Shake256::default();
                    sha3::digest::Update::update(&mut hasher, node);
                    hasher.finalize_xof().read(&mut digest);
                    digest
                })
                .collect();
        }
        (0x01, 136) => {
            return chunks.chunks(80).flat_map(|node| Keccak256Full::digest(node)[..40].to_vec()).collect();
        }
        _ => {}
    }
    let nodes = chunks.len() / 80;
    let mut out = vec![0u8; nodes * 40];
    Backend::Generic.hash320(&mut out, chunks, nodes).unwrap();
    out
}

#[test]
fn keccak320_known_vectors() {
    // SHAKE256 (0x1f, 136) from Python's hashlib.shake_256, the others from
    // an independent implementation (Python) of the sponge
    let seq: Vec<u8> = (0..80u8).collect();
    let expect = match (keccaktree::keccak320_domain(), keccaktree::keccak320_rate()) {
        (0x1f, 136) => [
            "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399",
            "c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9",
        ],
        (0x1f, 120) => [
            "a08406f30215e726cc297fb4daeef2651d050e8aeacdcb759ed2f7475bbf9b61e353aee5d1375d39",
            "6a3765e9e2eb2f95e8f8af45b7e748462fc1e985a285b24e874521b46bcfcb62506e98eab4076f9b",
        ],
        (0x01, 136) => [
            "3a709301f7eafe917c7a06e209b077a9f3942799fb24b913407674a4c148589306c324ceb1e04988",
            "f0fe5c66fa31e6089ce5553a1bee59a71251a9801e1cbcd133353ce8079e085fc7f316c045df4e02",
        ],
        (0x01, 120) => [
            "7c3ac5178c263028cfb80e9bbe4985c1f5add16fa1d5521ea73c73d5b75c701ae65009e5e1e077e9",
            "a6a2e13d3c03e00da3acfbc7471d39fe4d1d19f5067186cb16ad7a92305275e93e11714ee5772e67",
        ],
        (domain, rate) => panic!("unexpected keccak320 domain {:#04x}, rate {}", domain, rate),
    };
    for (input, want) in [&[0u8; 80][..], &seq[..]].iter().zip(expect) {
        for backend in [None, Some(Backend::Generic)] {
            let mut out = [0u8; 40];
            match backend {
                None => keccaktree::hash320(&mut out, input, 1),
                Some(b) => b.hash320(&mut out, input, 1).unwrap(),
            }
            let got: String = out.iter().map(|b| format!("{:02x}", b)).collect();
            assert_eq!(got, want, "backend {:?}", backend);
        }
    }
}

#[test]
fn keccak320_every_backend_matches_reference() {
    for &b in &supported() {
        for nodes in 0..=300 {
            for offset in [0usize, 1, 7] {
                let buf = input320(nodes, offset);
                let chunks = &buf[offset..];
                let expect = reference320(chunks);
                let mut out = vec![0u8; nodes * 40 + offset];
                b.hash320(&mut out[offset..], chunks, nodes).unwrap();
                assert_eq!(&out[offset..], &expect[..], "{} nodes={} offset={}", b, nodes, offset);
            }
        }
    }
}

#[test]
fn keccak320_dispatch_in_place_and_chunks() {
    keccaktree::init320();
    for nodes in [0usize, 1, 2, 3, 5, 8, 17, 64, 255, 256] {
        let mut buf = input320(nodes, 0);
        let expect = reference320(&buf);
        let mut out = vec![0u8; nodes * 40];
        keccaktree::hash320(&mut out, &buf, nodes);
        assert_eq!(out, expect, "dispatch nodes={}", nodes);
        keccaktree::hash320_in_place(&mut buf, nodes);
        assert_eq!(&buf[..nodes * 40], &expect[..], "in place nodes={}", nodes);
    }
    let chunks: Vec<[u8; 40]> = (0..34u8).map(|i| [i; 40]).collect();
    let mut digests = vec![[0u8; 40]; 17];
    keccaktree::hash320_chunks(&mut digests, &chunks);
    let flat: Vec<u8> = chunks.iter().flatten().copied().collect();
    let expect = reference320(&flat);
    for (i, d) in digests.iter().enumerate() {
        assert_eq!(&d[..], &expect[40 * i..40 * i + 40]);
    }
}

#[test]
fn keccak320_unsupported_backends_are_rejected() {
    for &b in Backend::ALL.iter().filter(|b| !b.is_supported()) {
        assert_eq!(b.hash320(&mut [0u8; 40], &[0u8; 80], 1), Err(keccaktree::Unsupported(b)));
    }
}

#[test]
#[should_panic]
fn keccak320_short_input_panics() {
    keccaktree::hash320(&mut [0u8; 40], &[0u8; 64], 1);
}
