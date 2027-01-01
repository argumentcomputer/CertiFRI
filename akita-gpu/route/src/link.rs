//! Public cross-field consistency experiment, fp128_dense only.
//!
//! The first half of sumcheck uses the prover's projections onto the
//! high-axis public factors. At the split we instead fold the committed
//! cells on the low axis. Both computations give the same partial sum.
//! Verification only needs the two public axes and one Akita opening.
use crate::{
    link_math::{project, Projections, PROBES},
    link_source::{lift, ms},
    link_wire::{
        encode, f, signed, Axes, Coeff, Hash, Inputs, Replay, Reports, Signs, BOUND, F, HEADER,
        TRIALS,
    },
    pcs, Result,
};
use rayon::prelude::*;
use std::time::Instant;

const WIDTH: usize = 5 + PROBES;

fn eq(point: &[F]) -> Vec<F> {
    let mut out = Vec::with_capacity(1 << point.len());
    out.push(f(1));
    for &x in point {
        let n = out.len();
        for i in 0..n {
            let hi = out[i] * x;
            out[i] = out[i] - hi;
            out.push(hi);
        }
    }
    out
}

fn sign(words: &Signs, l: usize, x: F) -> F {
    if (words[l / 64] >> (l % 64)) & 1 != 0 {
        x
    } else {
        f(0) - x
    }
}

fn powers<const N: usize>(base: F, mut start: F) -> [F; N] {
    std::array::from_fn(|_| {
        let p = start;
        start = start * base;
        p
    })
}

struct Factors {
    bits: [F; 64],
    mix: [[F; 5]; 5],
    probes: [F; PROBES],
}

impl Factors {
    fn new(replay: &Replay) -> Self {
        let s = powers::<5>(replay.s, f(1));
        let mix = std::array::from_fn(|a| {
            std::array::from_fn(|b| {
                let v = s[(a + b) % 5];
                if a + b >= 5 {
                    v + v + v
                } else {
                    v
                }
            })
        });
        Self {
            bits: powers(replay.r, f(1)),
            mix,
            probes: powers(replay.w, replay.w),
        }
    }

    fn decompose(&self, c: &Coeff) -> [F; 5] {
        c.map(|mut x| {
            let mut z = f(0);
            while x != 0 {
                z = z + self.bits[x.trailing_zeros() as usize];
                x &= x - 1;
            }
            z
        })
    }

    fn right(&self, limbs: [F; 5]) -> [F; 5] {
        self.mix.map(|row| dot(&row, &limbs))
    }

    fn low(&self, axes: &Axes, i: usize, dst: &mut [F]) {
        dst[..5].copy_from_slice(&self.decompose(&axes.a[i]).map(|x| x + x + x + x));
        for (l, z) in dst[5..].iter_mut().enumerate() {
            *z = sign(&axes.left[i], l, self.probes[l]);
        }
    }

    fn high_dot(&self, axes: &Axes, j: usize, low: &[F]) -> F {
        let v = dot(&low[..5], &self.right(self.decompose(&axes.b[j])));
        low[5..]
            .iter()
            .enumerate()
            .fold(v, |s, (l, &x)| s + sign(&axes.right[j], l, x))
    }

    /// Sum of X_ij times each public high-axis factor, one row per i.
    fn projected(&self, p: &Projections, i: usize, dst: &mut [F]) {
        let limbs = std::array::from_fn(|b| {
            p.bits[i][64 * b..64 * (b + 1)]
                .iter()
                .zip(self.bits)
                .fold(f(0), |acc, (&v, r)| acc + signed(v) * r)
        });
        dst[..5].copy_from_slice(&self.right(limbs));
        for (v, &x) in dst[5..].iter_mut().zip(&p.masks[i]) {
            *v = signed(x);
        }
    }

    /// Evaluate the public kernel at the transcript-derived point, in
    /// O((2^k+2^(nv-k)) * WIDTH) time with no access to the source.
    fn evaluate(&self, axes: &Axes, point: &[F]) -> F {
        let (lo, hi) = point.split_at(point.len() / 2);
        // Rayon can retain a partial accumulator at every split. Keep
        // the 709 scalars on the heap even for a deeply nested reduction.
        let sums = eq(lo)
            .par_iter()
            .enumerate()
            .with_min_len(256)
            .fold(
                || vec![f(0); WIDTH],
                |mut acc: Vec<F>, (i, &v)| {
                    let four = v + v + v + v;
                    for (z, x) in acc[..5].iter_mut().zip(self.decompose(&axes.a[i])) {
                        *z = *z + x * four;
                    }
                    for (l, z) in acc[5..].iter_mut().enumerate() {
                        *z = *z + sign(&axes.left[i], l, v);
                    }
                    acc
                },
            )
            .reduce(
                || vec![f(0); WIDTH],
                |mut a, b| {
                    for (v, t) in a.iter_mut().zip(b) {
                        *v = *v + t;
                    }
                    a
                },
            );
        let mut low = sums;
        for (z, &w) in low[5..].iter_mut().zip(&self.probes) {
            *z = *z * w;
        }
        eq(hi)
            .par_iter()
            .enumerate()
            .map(|(j, &v)| v * self.high_dot(axes, j, &low))
            .reduce(|| f(0), |x, y| x + y)
    }
}

fn dot(x: &[F], y: &[F]) -> F {
    debug_assert_eq!(x.len(), y.len());
    x.iter().zip(y).fold(f(0), |z, (&a, &b)| z + a * b)
}

fn fold_rows(src: &[F], width: usize, r: F) -> Vec<F> {
    let mut out = vec![f(0); src.len() / 2];
    out.par_chunks_mut(width)
        .zip(src.par_chunks_exact(2 * width))
        .for_each(|(z, pair)| {
            let (lo, hi) = pair.split_at(width);
            for ((dst, &a), &b) in z.iter_mut().zip(lo).zip(hi) {
                *dst = a + (b - a) * r;
            }
        });
    out
}

fn rounds(
    mut x: Vec<F>,
    mut y: Vec<F>,
    width: usize,
    replay: &mut Replay,
    wire: &mut Vec<u8>,
) -> Result<(Vec<F>, Vec<F>)> {
    debug_assert_eq!(x.len(), y.len());
    while x.len() > width {
        let (c0, c2) = x
            .par_chunks_exact(2 * width)
            .zip(y.par_chunks_exact(2 * width))
            .map(|(a, b)| {
                let (a0, a1) = a.split_at(width);
                let (b0, b1) = b.split_at(width);
                let mut c0 = f(0);
                let mut c2 = f(0);
                for j in 0..width {
                    c0 = c0 + a0[j] * b0[j];
                    c2 = c2 + (a1[j] - a0[j]) * (b1[j] - b0[j]);
                }
                (c0, c2)
            })
            .reduce(|| (f(0), f(0)), |(a, b), (c, d)| (a + c, b + d));
        let pos = wire.len();
        wire.extend_from_slice(&encode(c0));
        wire.extend_from_slice(&encode(c2));
        let r = replay.round(&wire[pos..])?;
        (x, y) = rayon::join(|| fold_rows(&x, width, r), || fold_rows(&y, width, r));
    }
    if dot(&x, &y) != replay.claim {
        return Err("sumcheck projection disagrees at split or terminal".into());
    }
    Ok((x, y))
}

pub struct Argument {
    pub wire: Vec<u8>,
    pub point: Vec<F>,
    pub session: Hash,
    pub value: F,
}

fn reduce_projections(
    x: &[i64],
    axes: &Axes,
    p: Projections,
    inputs: &Inputs<'_>,
    nonce: u32,
) -> Result<Argument> {
    let mut wire = Reports::write(&p, nonce)?;
    let (_, reports) = Reports::parse(&wire)?;
    let mut replay = Replay::start(axes, &reports, &wire)?;
    let factors = Factors::new(&replay);
    let mut a = vec![f(0); axes.a.len() * WIDTH];
    let mut b = vec![f(0); a.len()];
    a.par_chunks_mut(WIDTH)
        .zip(b.par_chunks_mut(WIDTH))
        .enumerate()
        .for_each(|(i, (u, v))| {
            factors.low(axes, i, u);
            factors.projected(&p, i, v);
        });
    drop(p);
    let (low, _) = rounds(a, b, WIDTH, &mut replay, &mut wire)?;
    let low_eq = eq(&replay.point);
    let mut col: Vec<_> = x
        .par_chunks_exact(low_eq.len())
        .map(|chunk| {
            chunk.iter().zip(&low_eq).fold(f(0), |acc, (&v, &weight)| {
                if v == 0 {
                    acc
                } else {
                    acc + f(lift(v)) * weight
                }
            })
        })
        .collect();
    col.resize(axes.b.len(), f(0));
    let high: Vec<_> = (0..col.len())
        .into_par_iter()
        .map(|j| factors.high_dot(axes, j, &low))
        .collect();
    if dot(&col, &high) != replay.claim {
        return Err("low-to-high projection mismatch".into());
    }
    let (last, _) = rounds(col, high, 1, &mut replay, &mut wire)?;
    if replay.point.len() != inputs.nv {
        return Err("wrong number of linked rounds".into());
    }
    let session = replay.session(inputs.root);
    Ok(Argument {
        wire,
        point: replay.point,
        session,
        value: last[0],
    })
}

pub fn prove(inputs: &Inputs<'_>, x: &[i64]) -> Result<Argument> {
    if inputs
        .opening
        .targets
        .len()
        .checked_shl(inputs.opening.point.len() as u32)
        != Some(x.len())
    {
        return Err("linked column count mismatch".into());
    }
    for nonce in 0..TRIALS {
        let now = Instant::now();
        let axes = inputs.axes(nonce)?;
        let p = project(x, &axes.a, &axes.b, &axes.left, &axes.right)?;
        let peak = p.claims.iter().map(|x| x.unsigned_abs()).max().unwrap_or(0);
        println!(
            "nonce={nonce} projection_ms={:.2} peak_bits={}",
            ms(now),
            128 - peak.leading_zeros()
        );
        if peak <= BOUND as u128 {
            let now = Instant::now();
            let arg = reduce_projections(x, &axes, p, inputs, nonce)?;
            println!("sumcheck_ms={:.2} link_bytes={}", ms(now), arg.wire.len());
            return Ok(arg);
        }
    }
    Err("signed report retries exhausted".into())
}

struct Terminal {
    point: Vec<F>,
    session: Hash,
    claim: F,
    weight: F,
}

impl Terminal {
    fn check(&self, value: F) -> Result<()> {
        if self.claim != value * self.weight {
            return Err("sumcheck does not match Akita opening".into());
        }
        Ok(())
    }
}

fn replay(inputs: &Inputs<'_>, wire: &[u8]) -> Result<Terminal> {
    if inputs.nv > 32 || wire.len() != HEADER + 32 * inputs.nv {
        return Err("wrong link proof length".into());
    }
    let (header, bodies) = wire.split_at(HEADER);
    let (nonce, reports) = Reports::parse(header)?;
    let axes = inputs.axes(nonce)?;
    let mut replay = Replay::start(&axes, &reports, header)?;
    for body in bodies.chunks_exact(32) {
        replay.round(body)?;
    }
    let weight = Factors::new(&replay).evaluate(&axes, &replay.point);
    let session = replay.session(inputs.root);
    Ok(Terminal {
        point: replay.point,
        session,
        claim: replay.claim,
        weight,
    })
}

/// Requires the exact verified AIR request from the application. Derive
/// every Akita opening coordinate anew. No prover-selected point or value.
pub fn verify(inputs: &Inputs<'_>, wire: &[u8], packet: &[u8]) -> Result<()> {
    let pins = pcs::inspect(inputs.nv, inputs.ctx, packet)?;
    if pins.commitment != *inputs.root
        || inputs
            .opening
            .targets
            .len()
            .checked_shl(inputs.opening.point.len() as u32)
            != Some(pins.word_count)
    {
        return Err("AIR and Akita disagree on commitment or dimensions".into());
    }
    let end = replay(inputs, wire)?;
    let value = pcs::verify_columns(inputs.ctx, &pins, packet, end.point.clone(), end.session)?;
    end.check(value)
}

// Only the argument and PCS are exercised here. The synthetic opening
// replaces the AIR verifier's output. Neither the public AIR parser nor
// the production schedule selector admits this tiny shape.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::link_source::{centered, P, Q};
    use crate::link_wire::CAP;
    use std::sync::OnceLock;
    use whir_prover::{
        check_air_targets,
        field_ext5::{bytes_to_digest64, ext5_from_base, ext5_from_coeffs},
        sumcheck::eq_table,
        ExternalAirOpening, Val,
    };

    const NV: usize = 14;
    const M: usize = 9;
    const ROWS: usize = 1 << M;
    const COUNT: usize = 20 * ROWS;
    const CTX: &[u8] = b"test-only linked fp128_dense nv14";
    const AIR: &[u8] = b"test-only AIR opening request";
    const FIRST_DIAGONAL: usize = 4 + PROBES * 11;

    struct Fixture {
        opening: ExternalAirOpening,
        link: Argument,
        proof: pcs::Proof,
    }

    impl Fixture {
        fn inputs(&self) -> Inputs<'_> {
            Inputs {
                ctx: CTX,
                air: AIR,
                root: &self.proof.pins.commitment,
                opening: &self.opening,
                nv: NV,
            }
        }
    }

    fn fixture() -> &'static Fixture {
        static DATA: OnceLock<Fixture> = OnceLock::new();
        DATA.get_or_init(|| {
            // Include zero, both signed extremes, and nonconstant columns.
            let cols: Vec<Vec<Val>> = (0..20)
                .map(|c| {
                    (0..ROWS)
                        .map(|r| {
                            let i = (c * ROWS + r) as u64;
                            Val::new(match i % 101 {
                                0 => 0,
                                1 => P / 2,
                                2 => P / 2 + 1,
                                _ => i.wrapping_mul(0x9e37_79b9_7f4a_7c15) % P,
                            })
                        })
                        .collect()
                })
                .collect();
            let x: Vec<_> = cols.iter().flatten().copied().map(centered).collect();
            let pins = pcs::commit_columns(NV, x.iter().copied().map(lift), CTX).unwrap();
            assert_eq!(pins.word_count, COUNT);
            let point: Vec<_> = (0..M)
                .map(|i| {
                    ext5_from_coeffs(std::array::from_fn(|j| {
                        Val::new((101 + 109 * i + j * j + 7 * j) as u64)
                    }))
                })
                .collect();
            let weights = eq_table(&point);
            let targets = std::array::from_fn(|c| {
                cols[c]
                    .iter()
                    .zip(&weights)
                    .fold(ext5_from_base(Val::new(0)), |v, (&cell, &weight)| {
                        v + ext5_from_base(cell) * weight
                    })
            });
            let opening = ExternalAirOpening {
                root0: bytes_to_digest64(&pins.commitment),
                point,
                targets,
            };
            check_air_targets(&cols, &opening).unwrap();
            let inputs = Inputs {
                ctx: CTX,
                air: AIR,
                root: &pins.commitment,
                opening: &opening,
                nv: NV,
            };
            assert!(prove(&inputs, &x[..COUNT - 1]).is_err());
            let link = prove(&inputs, &x).unwrap();

            // Independently fold the zero-padded fp128 table, LSB first.
            let mut table: Vec<_> = x.iter().map(|&v| f(lift(v))).collect();
            table.resize(1 << NV, f(0));
            for &r in &link.point {
                table = table
                    .chunks_exact(2)
                    .map(|pair| pair[0] * (f(1) - r) + pair[1] * r)
                    .collect();
            }
            assert_eq!(table, vec![link.value]);
            let proof = pcs::open_columns(
                x.into_iter().map(lift),
                CTX,
                &pins.commitment,
                link.point.clone(),
                link.session,
                link.value,
            )
            .unwrap();
            assert_eq!(pins, proof.pins);
            Fixture {
                opening,
                link,
                proof,
            }
        })
    }

    #[test]
    fn linked_commitment_and_sumcheck_roundtrip() {
        let t = fixture();
        assert!(crate::link_source::nv(M).is_err());
        assert_eq!(t.link.wire.len(), HEADER + NV * 32);
        let axes = t.inputs().axes(0).unwrap();
        assert_eq!((axes.a.len(), axes.b.len()), (128, 128));
        assert!(axes.b[COUNT / 128..].iter().all(|v| *v == [0; 5]));
        let end = replay(&t.inputs(), &t.link.wire).unwrap();
        assert_eq!(end.point, t.link.point);
        assert_eq!(end.session, t.link.session);
        end.check(t.link.value).unwrap();
        assert!(end.check(t.link.value + f(1)).is_err());
        verify(&t.inputs(), &t.link.wire, &t.proof.wire).unwrap();
    }

    #[test]
    fn linked_request_binds_context_air_root_target_and_point() {
        let t = fixture();
        let rejected = |inputs: Inputs<'_>| {
            assert!(verify(&inputs, &t.link.wire, &t.proof.wire).is_err());
        };
        rejected(Inputs {
            ctx: b"changed context",
            ..t.inputs()
        });
        rejected(Inputs {
            air: b"changed AIR",
            ..t.inputs()
        });
        let mut root = t.proof.pins.commitment;
        root[63] ^= 1;
        rejected(Inputs {
            root: &root,
            ..t.inputs()
        });
        let mut opening = t.opening.clone();
        opening.root0[0] ^= 1;
        rejected(Inputs {
            opening: &opening,
            ..t.inputs()
        });
        let mut opening = t.opening.clone();
        opening.targets[0] += ext5_from_base(Val::new(1));
        rejected(Inputs {
            opening: &opening,
            ..t.inputs()
        });
        let mut opening = t.opening.clone();
        opening.point[3] += ext5_from_base(Val::new(1));
        rejected(Inputs {
            opening: &opening,
            ..t.inputs()
        });
        opening.point.truncate(M - 1);
        rejected(Inputs {
            opening: &opening,
            ..t.inputs()
        });
        let mut session = t.link.session;
        session[13] ^= 1;
        assert!(pcs::verify_columns(
            CTX,
            &t.proof.pins,
            &t.proof.wire,
            t.link.point.clone(),
            session,
        )
        .is_err());
    }

    #[test]
    fn linked_report_and_diagonal_bounds() {
        let mut header = vec![0; HEADER];
        header[..4].copy_from_slice(&(TRIALS - 1).to_le_bytes());
        header[4..15].copy_from_slice(&(2 * BOUND).to_le_bytes()[..11]);
        header[FIRST_DIAGONAL..FIRST_DIAGONAL + 16].copy_from_slice(&CAP.to_le_bytes());
        header[HEADER - 16..].copy_from_slice(&(-CAP).to_le_bytes());
        let (_, values) = Reports::parse(&header).unwrap();
        assert_eq!(values.claims[0], BOUND);
        assert_eq!(values.claims[1], -BOUND);
        assert_eq!(values.diagonals[0][0], CAP);
        assert_eq!(values.diagonals[4][126], -CAP);
        assert!(Reports::parse(&header[1..]).is_err());
        for d in [CAP + 1, -CAP - 1, i128::MIN] {
            let mut bad = header.clone();
            bad[HEADER - 16..].copy_from_slice(&d.to_le_bytes());
            assert!(Reports::parse(&bad).is_err());
        }
        let mut bad = header.clone();
        bad[4..15].copy_from_slice(&(2 * BOUND + 1).to_le_bytes()[..11]);
        assert!(Reports::parse(&bad).is_err());
        header[..4].copy_from_slice(&TRIALS.to_le_bytes());
        assert!(Reports::parse(&header).is_err());
    }

    #[test]
    fn linked_wire_canonical_scalars_and_transcript() {
        let t = fixture();
        let verify_wire = |wire: &[u8]| verify(&t.inputs(), wire, &t.proof.wire);
        let wire = &t.link.wire;
        for i in [0, 4, FIRST_DIAGONAL, HEADER, HEADER + 16, wire.len() - 1] {
            let mut bad = wire.clone();
            bad[i] ^= 1;
            assert!(verify_wire(&bad).is_err(), "accepted link byte {i}");
        }
        for i in [HEADER, HEADER + 16, wire.len() - 16] {
            let mut bad = wire.clone();
            bad[i..i + 16].copy_from_slice(&Q.to_le_bytes());
            assert!(
                matches!(replay(&t.inputs(), &bad), Err(e) if e.to_string() == "noncanonical link scalar")
            );
        }
        assert!(verify_wire(&wire[..wire.len() - 1]).is_err());
        let mut bad = wire.clone();
        bad.push(0);
        assert!(verify_wire(&bad).is_err());
    }

    #[test]
    fn linked_pcs_binds_prefix_live_count_and_opening() {
        let t = fixture();
        let packet = &t.proof.wire;
        let verify_packet = |p: &[u8]| verify(&t.inputs(), &t.link.wire, p);
        let value = 85 + t.proof.group_bytes;
        for i in [
            0,
            8,
            17,
            49,
            81,
            value - 1,
            value,
            value + 16,
            packet.len() - 1,
        ] {
            let mut bad = packet.clone();
            bad[i] ^= 1;
            assert!(verify_packet(&bad).is_err(), "accepted PCS byte {i}");
        }
        for count in [0, COUNT as u64 - 1, (1 << NV) + 1] {
            let mut bad = packet.clone();
            bad[9..17].copy_from_slice(&count.to_le_bytes());
            assert!(verify_packet(&bad).is_err());
        }
        assert!(verify_packet(&packet[..packet.len() - 1]).is_err());
        let mut bad = packet.clone();
        bad.push(0);
        assert!(verify_packet(&bad).is_err());
    }
}
