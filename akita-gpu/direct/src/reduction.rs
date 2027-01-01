//! First fold and public reduction for the direct quadratic request.
//!
//! The only public result is a pending opening. No method here returns
//! an acceptance bit. The app must first derive the request from arithmetic.
use super::{
    backend, fusion, lane, link, matrix, range, range_sum, response, successor, Digest, Image,
    Input, OpeningRequestV1, Profile, Result, E, F,
};
use jolt_field::Ring;

/// Naming used when inspecting the three concatenated messages separately.
pub const SECTIONS: [&str; 3] = [range::FILE, range_sum::FILE, fusion::FILE];

const DOMAIN: &[u8; 16] = b"IX.Akita.Dir1601";

#[derive(Clone, Debug, Eq, PartialEq)]
#[must_use = "the successor commitment still requires an opening"]
pub struct Pending {
    pub commitment: Image,
    pub point: Vec<E>,
    pub value: E,
    pub session: Digest,
}

impl Pending {
    /// Diagnostic encoding. The receiver computes all four fields by replay.
    pub fn bytes(&self) -> Result<Vec<u8>> {
        let mut wire = self.commitment.to_vec();
        for z in self.point.iter().chain([&self.value]) {
            super::append(&mut wire, &z.coeffs)?;
        }
        wire.extend(self.session);
        Ok(wire)
    }
}

pub(crate) fn challenges(x: &Input, q: &OpeningRequestV1, op: &Image) -> Result<Vec<[i8; 256]>> {
    let seed = q.fold_seed(x, op)?;
    (0..x.profile.width()).map(|i| lane(&seed, i)).collect()
}

pub(crate) fn witness<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    op: &Image,
    bank: &[[i8; 256]],
    words: I,
) -> Result<(Vec<u8>, Vec<i16>)> {
    x.check(cm, q)?;
    let w = x.profile.width();
    let shells = bank
        .iter()
        .map(response::shell)
        .collect::<Result<Vec<_>>>()?;
    backend::with_setup(x, |setup| {
        let mut z = vec![[0i64; 1024]; 8 * w];
        let mut inner = vec![F::from_u64(0); w * 1024];
        let (coords, y) = backend::partials(x, &q.point, words, |first, blocks, cells| {
            let hi = first + blocks;
            inner[first * 1024..hi * 1024]
                .copy_from_slice(&matrix::rows::<1024>(setup, w, blocks, cells)?);
            response::add_blocks(&mut z, cells, &shells[first..hi])
        })?;
        if q.value != y {
            return Err("incorrect MLE before folding".into());
        }
        // The two recomputed images below must fold to A z and contracted G z.
        response::verify(setup, &q.point, &shells, &z, &inner, &coords)?;
        // Reconstruct both supplied compressed images from the very same carries.
        let next = successor::build(
            setup,
            &z,
            &coords,
            &inner,
            successor::Paths {
                cm,
                opening: op,
                radix: true,
                retain: true,
            },
        )?;
        eprintln!(
            "direct fold rows OK, active={} padded={} pack={:.3?} commit={:.3?}",
            next.active, next.padded, next.packing, next.commitment
        );
        Ok((
            next.payload,
            next.private.ok_or("missing private successor")?,
        ))
    })
}

fn lengths(a: Profile) -> [usize; 3] {
    let n = a.width().ilog2() as usize + 16;
    [264 + 4 * n, 328 + 392 * n, 36 + 68 * (n + 2)]
}

/// H and the three public messages, excluding the initial F image and arithmetic.
pub fn size(a: Profile) -> usize {
    256 + lengths(a).iter().sum::<usize>()
}

pub fn prove<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    op: &Image,
    words: I,
) -> Result<Vec<u8>> {
    Ok(prove_retained(x, cm, q, op, words)?.0)
}

pub(crate) fn prove_retained<I: ExactSizeIterator<Item = u128>>(
    x: &Input,
    cm: &Image,
    q: &OpeningRequestV1,
    op: &Image,
    words: I,
) -> Result<(Vec<u8>, Vec<i16>)> {
    x.check(cm, q)?;
    if x.arithmetic_size + x.profile.heights() + 256 + size(x.profile) >= 100000 {
        return Err("first reduction exceeds cap".into());
    }
    let nv = x.profile.nv();
    let bank = challenges(x, q, op)?;
    let (cm2, u) = witness(x, cm, q, op, &bank, words)?;
    let raw = q.encode(x)?;
    let packet: [&[u8]; 4] = [DOMAIN, cm, &raw, op];
    let header = range::generate(nv, packet, &cm2)?;
    let point = range::replay(nv, packet, &header)?;
    let sc = range_sum::prove(nv, packet, &header, &point, &u)?;
    let pending = range_sum::replay(nv, packet, &header, &point, &sc)?;
    let inputs = fusion::Inputs {
        nv,
        packet,
        header: &header,
        sc: &sc,
        prior_request: &raw[296..],
        challenges: &bank,
        pending: &pending,
    };
    let product = inputs.prove(&u)?;
    Ok(([op.as_slice(), &header, &sc, &product].concat(), u))
}

/// Public replay of the reduction only. No FRI, WHIR, or caller-provided weights.
/// The pending point and value must still be authenticated under the next row.
pub fn replay(x: &Input, cm: &Image, q: &OpeningRequestV1, proof: &[u8]) -> Result<Pending> {
    x.check(cm, q)?;
    let a = x.profile;
    let nv = a.nv();
    if proof.len() != size(a) || (256 + a.heights() + x.arithmetic_size + proof.len()) >= 100000 {
        return Err("direct reduction length or packet lower bound".into());
    }
    let [nh, ns, _] = lengths(a);
    let (op, rest) = proof.split_at(256);
    let (header, rest) = rest.split_at(nh);
    let (sc, product) = rest.split_at(ns);
    let raw = q.encode(x)?;
    let bank = challenges(x, q, op.try_into()?)?;
    let packet: [&[u8]; 4] = [DOMAIN, cm, &raw, op];
    let point = range::replay(nv, packet, header)?;
    let pending = range_sum::replay(nv, packet, header, &point, sc)?;
    let inputs = fusion::Inputs {
        nv,
        packet,
        header,
        sc,
        prior_request: &raw[296..],
        challenges: &bank,
        pending: &pending,
    };
    let endpoint = inputs.replay(product)?;
    let mut terms = endpoint
        .chunks_exact(32)
        .map(link::pair)
        .collect::<Result<Vec<_>>>()?;
    let value = terms.pop().ok_or("no pending value")?;
    if terms.len() != a.width().ilog2() as usize + 18 {
        return Err("pending dimension".into());
    }
    let commitment = header[8..264].try_into()?;
    let session = super::hash(b"IX.Akita.PNext01", &[&raw, cm, proof, &endpoint]);
    Ok(Pending {
        commitment,
        point: terms,
        value,
        session,
    })
}

/// Actual front end must supply a fresh validated request for this exact root.
pub fn derive_and_replay(
    x: &Input,
    cm: &Image,
    arithmetic: &[u8],
    proof: &[u8],
    front: impl FnOnce(&Input, &[u8], &Digest) -> Result<OpeningRequestV1>,
) -> Result<Pending> {
    let q = x.derive(cm, arithmetic, front)?;
    replay(x, cm, &q, proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn lengths_for_both_widths() {
        assert_eq!(size(Profile::A26), 12620);
        assert_eq!(size(Profile::A27), size(Profile::A26));
        assert_eq!(size(Profile::C30), 13084);
    }
}
