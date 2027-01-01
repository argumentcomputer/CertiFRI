//! Diagnostic for a quadratic extension opening over the candidate p275 field.
//!
//! The existing root identifies the AIR fixture. No PCS authenticates
//! the lifted p275 cells in this experiment. This binary checks the
//! requested value against the rebuilt source and emits no PCS proof.

use super::{append, candidate_only, decode, Result, E, F, Q};
use ix_prover_akita::{
    link_math::{project, Projections, PROBES},
    link_source::{self as source, centered, ms},
    link_wire::{Axes, Coeff, Hash, Inputs, Reports, Signs, BOUND, HEADER, TRIALS},
};
use jolt_field::{CanonicalEncoding, Ring};
use rayon::prelude::*;
use std::{
    ffi::OsString,
    io::{self, Write},
    path::Path,
    sync::atomic::{AtomicU64, Ordering},
    time::Instant,
};
use whir_prover::{
    akita_trace::wide::WideInstance, check_air_targets, field_ext5::bytes_to_digest64,
    verify_air_external,
};

const USAGE: &str = concat!(
    "akita-quadratic (link|check) DIRECTORY --hop25 ROOT_KEY CLAIMS NARROW_KEY PROOF NARROW_CLAIMS\n",
    "akita-quadratic (link|check) DIRECTORY --direct VK PROOF CLAIMS PIN_FILE",
);
const QUAD: &str = "quad.bin";
const REQUEST: &str = "quad-request.bin";
const BODY: &[u8; 16] = b"IX.Akita.QBody01";
const STEP: &[u8; 16] = b"IX.Akita.QStep01";
const DRAW: &[u8; 16] = b"IX.Akita.QDraw01";
const OPEN: &[u8; 16] = b"IX.Akita.QOpen01";
const WIDTH: usize = 5 + PROBES;
const ROUNDS_START: usize = HEADER + 4;
const ROUND_SIZE: usize = 68;
const _: () = assert!(ROUNDS_START == 17_912 && PROBES == 704);

pub(super) fn zero() -> E {
    E::new(F::from_u64(0), F::from_u64(0))
}

pub(super) fn one() -> E {
    E::new(F::from_u64(1), F::from_u64(0))
}

#[inline]
pub(super) fn base(n: i128) -> F {
    let m = n.unsigned_abs();
    F::from_u128_reduced(if n < 0 { Q - m } else { m })
}

#[inline]
pub(super) fn lift(n: i128) -> E {
    E::new(base(n), F::from_u64(0))
}

#[inline]
pub(super) fn scale(x: E, n: i128) -> E {
    let a = base(n);
    E::new(a * x.coeffs[0], a * x.coeffs[1])
}

pub(super) fn pair(bytes: &[u8]) -> Result<E> {
    if bytes.len() != 32 {
        return Err("expected a canonical quadratic element".into());
    }
    Ok(E::new(decode(&bytes[..16])?, decode(&bytes[16..])?))
}

fn framed(tag: &[u8; 16], parts: &[&[u8]]) -> blake2b_simd::State {
    let mut state = blake2b_simd::Params::new()
        .hash_length(64)
        .personal(tag)
        .to_state();
    for bytes in parts {
        state
            .update(&(bytes.len() as u64).to_le_bytes())
            .update(bytes);
    }
    state
}

fn digest(state: &blake2b_simd::State) -> Hash {
    let mut out = [0; 64];
    out.copy_from_slice(state.finalize().as_bytes());
    out
}

pub(super) fn hash(tag: &[u8; 16], parts: &[&[u8]]) -> Hash {
    digest(&framed(tag, parts))
}

/// The four nonce bytes belong to the final framed part. Its length is
/// absorbed before cloning this common prefix for each search candidate.
fn prefix(tag: &[u8; 16], parts: &[&[u8]], partial: &[u8]) -> blake2b_simd::State {
    let mut state = framed(tag, parts);
    state
        .update(&(partial.len() as u64 + 4).to_le_bytes())
        .update(partial);
    state
}

pub(super) fn challenge(bytes: &Hash, work: bool) -> Option<E> {
    if work && (bytes[45] | bytes[46] | bytes[47]) != 0 {
        return None;
    }
    let real = F::from_u128_checked(u128::from_le_bytes(bytes[..16].try_into().ok()?))?;
    let imag = F::from_u128_checked(u128::from_le_bytes(bytes[16..32].try_into().ok()?))?;
    Some(E::new(real, imag))
}

fn draw(state: &Hash, index: u32) -> Option<E> {
    let h = hash(DRAW, &[state, &index.to_le_bytes(), &0_u32.to_le_bytes()]);
    challenge(&h, index == 0 || index == 3)
}

#[derive(Default)]
struct Work {
    attempts: u64,
    minimum: u64,
    millis: f64,
}

// Count speculative Rayon work once per worker partition, avoiding a
// contended atomic increment on every trial.
struct Trials<'a> {
    counter: &'a AtomicU64,
    local: u64,
}

impl Drop for Trials<'_> {
    fn drop(&mut self) {
        self.counter.fetch_add(self.local, Ordering::Relaxed);
    }
}

fn grind(stem: &blake2b_simd::State, body: bool, work: &mut Work) -> Result<u32> {
    grind_with(stem, work, |state| {
        if body {
            draw(state, 0).is_some() && draw(state, 1).is_some() && draw(state, 2).is_some()
        } else {
            draw(state, 3).is_some()
        }
    })
}

pub(super) fn range_nonce(tag: &[u8; 16], parts: &[&[u8]]) -> Result<(u32, u64)> {
    let mut work = Work::default();
    let nonce = grind_with(&prefix(tag, parts, &[]), &mut work, |d| {
        challenge(d, true).is_some()
    })?;
    Ok((nonce, work.attempts))
}

fn grind_with(
    stem: &blake2b_simd::State,
    work: &mut Work,
    accept: impl Fn(&Hash) -> bool + Sync,
) -> Result<u32> {
    let start = Instant::now();
    let count = AtomicU64::new(0);
    let limit = usize::try_from(u64::from(u32::MAX) + 1)?;
    // Cover every u32 in order. Parallel speculation is confined to the
    // current window, even when the first admissible nonce is very small.
    const WINDOW: usize = 1 << 20;
    let mut selected = None;
    for begin in (0..limit).step_by(WINDOW) {
        let end = (begin + WINDOW).min(limit);
        selected = (begin..end)
            .into_par_iter()
            .with_min_len(4096)
            .map_init(
                || Trials {
                    counter: &count,
                    local: 0,
                },
                |stats, n| {
                    stats.local += 1;
                    let nonce = n as u32;
                    let state = digest(stem.clone().update(&nonce.to_le_bytes()));
                    accept(&state).then_some(nonce)
                },
            )
            .find_first(Option::is_some)
            .flatten();
        if selected.is_some() {
            break;
        }
    }
    let nonce = selected.ok_or("quadratic 24-bit work exhausted u32 nonces")?;
    work.millis += ms(start);
    work.attempts += count.load(Ordering::Relaxed);
    work.minimum += u64::from(nonce) + 1;
    Ok(nonce)
}

struct Replay {
    state: Hash,
    r: E,
    s: E,
    w: E,
    point: Vec<E>,
    claim: E,
}

impl Replay {
    fn start(seed: &Hash, reports: &Reports, header: &[u8]) -> Result<Self> {
        if header.len() != ROUNDS_START {
            return Err("wrong quadratic header length".into());
        }
        let state = hash(BODY, &[seed, &header[4..]]);
        let r = draw(&state, 0).ok_or("invalid QBody work or r")?;
        let s = draw(&state, 1).ok_or("noncanonical QBody s")?;
        let w = draw(&state, 2).ok_or("noncanonical QBody w")?;
        let diag = reports.diagonals.iter().rev().fold(zero(), |a, row| {
            a * s + row.iter().rev().fold(zero(), |b, &d| b * r + lift(d))
        });
        let probes = reports
            .claims
            .iter()
            .rev()
            .fold(zero(), |a, &v| (a + lift(v)) * w);
        Ok(Self {
            state,
            r,
            s,
            w,
            point: Vec::new(),
            claim: diag + probes,
        })
    }

    fn round(&mut self, body: &[u8]) -> Result<E> {
        if body.len() != ROUND_SIZE {
            return Err("wrong quadratic round length".into());
        }
        let c0 = pair(&body[..32])?;
        let c2 = pair(&body[32..64])?;
        let index = u32::try_from(self.point.len())?.to_le_bytes();
        let state = hash(STEP, &[&self.state, &index, body]);
        let x = draw(&state, 3).ok_or("invalid QStep work or scalar")?;
        let c1 = self.claim - c0 - c0 - c2;
        self.claim = c0 + x * (c1 + x * c2);
        self.state = state;
        self.point.push(x);
        Ok(x)
    }

    fn session(&self, root: &Hash) -> Hash {
        hash(OPEN, &[root, &self.state])
    }
}

pub(super) fn equality(point: &[E]) -> Vec<E> {
    let mut out = Vec::with_capacity(1 << point.len());
    out.push(one());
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

#[inline]
fn sign(bits: &Signs, k: usize, v: E) -> E {
    if bits[k / 64] >> (k % 64) & 1 != 0 {
        v
    } else {
        -v
    }
}

pub(super) fn powers<const N: usize>(x: E, mut p: E) -> [E; N] {
    std::array::from_fn(|_| {
        let v = p;
        p = p * x;
        v
    })
}

fn dot(x: &[E], y: &[E]) -> E {
    debug_assert_eq!(x.len(), y.len());
    x.iter().zip(y).fold(zero(), |acc, (&u, &v)| acc + u * v)
}

struct Factors {
    bits: [E; 64],
    mix: [[E; 5]; 5],
    probes: Vec<E>,
}

impl Factors {
    fn new(replay: &Replay) -> Self {
        let s = powers::<5>(replay.s, one());
        let mix = std::array::from_fn(|a| {
            std::array::from_fn(|b| {
                let v = s[(a + b) % 5];
                if a + b < 5 {
                    v
                } else {
                    v + v + v
                }
            })
        });
        let probes = std::iter::successors(Some(replay.w), |&x| Some(x * replay.w))
            .take(PROBES)
            .collect();
        Self {
            bits: powers(replay.r, one()),
            mix,
            probes,
        }
    }

    fn limbs(&self, c: &Coeff) -> [E; 5] {
        c.map(|mut word| {
            let mut v = zero();
            while word != 0 {
                v = v + self.bits[word.trailing_zeros() as usize];
                word &= word - 1;
            }
            v
        })
    }

    fn right(&self, b: [E; 5]) -> [E; 5] {
        self.mix.map(|row| dot(&row, &b))
    }

    fn low(&self, axes: &Axes, i: usize, dst: &mut [E]) {
        dst[..5].copy_from_slice(&self.limbs(&axes.a[i]).map(|x| x + x + x + x));
        for (k, slot) in dst[5..].iter_mut().enumerate() {
            *slot = sign(&axes.left[i], k, self.probes[k]);
        }
    }

    fn projected(&self, proj: &Projections, i: usize, dst: &mut [E]) {
        let b = std::array::from_fn(|j| {
            proj.bits[i][j * 64..j * 64 + 64]
                .iter()
                .zip(&self.bits)
                .fold(zero(), |s, (&v, &x)| s + scale(x, v))
        });
        dst[..5].copy_from_slice(&self.right(b));
        for (slot, &v) in dst[5..].iter_mut().zip(&proj.masks[i]) {
            *slot = lift(v);
        }
    }

    fn high_dot(&self, axes: &Axes, j: usize, low: &[E]) -> E {
        let init = dot(&low[..5], &self.right(self.limbs(&axes.b[j])));
        low[5..]
            .iter()
            .enumerate()
            .fold(init, |s, (k, &x)| s + sign(&axes.right[j], k, x))
    }

    /// Independent public reduction. Contract both tables separately at
    /// the final point, before applying any quintic or probe weights.
    fn marginal(&self, point: &[E], coeffs: &[Coeff], signs: &[Signs]) -> Vec<E> {
        let weights = equality(point);
        weights
            .par_iter()
            .enumerate()
            .with_min_len(256)
            .fold(
                || vec![zero(); WIDTH],
                |mut acc, (i, &w)| {
                    for (slot, x) in acc[..5].iter_mut().zip(self.limbs(&coeffs[i])) {
                        *slot = *slot + w * x;
                    }
                    for (k, slot) in acc[5..].iter_mut().enumerate() {
                        *slot = *slot + sign(&signs[i], k, w);
                    }
                    acc
                },
            )
            .reduce(
                || vec![zero(); WIDTH],
                |mut acc, xs| {
                    for (a, b) in acc.iter_mut().zip(xs) {
                        *a = *a + b;
                    }
                    acc
                },
            )
    }

    fn evaluate(&self, axes: &Axes, point: &[E]) -> E {
        let (lo, hi) = point.split_at(point.len() / 2);
        let (a, b) = rayon::join(
            || self.marginal(lo, &axes.a, &axes.left),
            || self.marginal(hi, &axes.b, &axes.right),
        );
        let mut total = zero();
        for (i, &x) in a[..5].iter().enumerate() {
            for (j, &y) in b[..5].iter().enumerate() {
                total = total + self.mix[i][j] * (x * y);
            }
        }
        a[5..]
            .iter()
            .zip(&b[5..])
            .zip(&self.probes)
            .fold(total + total + total + total, |sum, ((&x, &y), &p)| {
                sum + x * y * p
            })
    }
}

fn fold(src: &[E], width: usize, r: E) -> Vec<E> {
    let mut out = vec![zero(); src.len() / 2];
    out.par_chunks_mut(width)
        .zip(src.par_chunks_exact(2 * width))
        .for_each(|(dst, pair)| {
            let (lo, hi) = pair.split_at(width);
            for ((v, &x), &y) in dst.iter_mut().zip(lo).zip(hi) {
                *v = x + r * (y - x);
            }
        });
    out
}

fn rounds(
    mut u: Vec<E>,
    mut v: Vec<E>,
    width: usize,
    replay: &mut Replay,
    wire: &mut Vec<u8>,
    work: &mut Work,
) -> Result<(Vec<E>, Vec<E>)> {
    if u.len() != v.len() || !u.len().is_multiple_of(width) || !(u.len() / width).is_power_of_two()
    {
        return Err("invalid quadratic folding shape".into());
    }
    while u.len() > width {
        let (c0, c2) = u
            .par_chunks_exact(2 * width)
            .zip(v.par_chunks_exact(2 * width))
            .map(|(a, b)| {
                let (a0, a1) = a.split_at(width);
                let (b0, b1) = b.split_at(width);
                let mut c0 = zero();
                let mut c2 = zero();
                for i in 0..width {
                    c0 = c0 + a0[i] * b0[i];
                    c2 = c2 + (a1[i] - a0[i]) * (b1[i] - b0[i]);
                }
                (c0, c2)
            })
            .reduce(|| (zero(), zero()), |(x, y), (z, t)| (x + z, y + t));
        let pos = wire.len();
        append(wire, &c0.coeffs)?;
        append(wire, &c2.coeffs)?;
        let index = u32::try_from(replay.point.len())?.to_le_bytes();
        let stem = prefix(STEP, &[&replay.state, &index], &wire[pos..]);
        let nonce = grind(&stem, false, work)?;
        wire.extend_from_slice(&nonce.to_le_bytes());
        let r = replay.round(&wire[pos..])?;
        (u, v) = rayon::join(|| fold(&u, width, r), || fold(&v, width, r));
    }
    if dot(&u, &v) != replay.claim {
        return Err("quadratic sumcheck failure at split or endpoint".into());
    }
    Ok((u, v))
}

fn fold_cells(x: &[i64], low: &[E]) -> E {
    x.iter().zip(low).fold(zero(), |acc, (&v, &w)| {
        if v == 0 {
            acc
        } else {
            acc + scale(w, i128::from(v))
        }
    })
}

fn evaluate_source(x: &[i64], point: &[E]) -> Result<E> {
    let (lo, hi) = point.split_at(point.len() / 2);
    let (low, high) = (equality(lo), equality(hi));
    if !x.len().is_multiple_of(low.len()) || x.len() / low.len() > high.len() {
        return Err("bad candidate source dimensions".into());
    }
    Ok(x.par_chunks_exact(low.len())
        .zip(&high)
        .map(|(column, &h)| fold_cells(column, &low) * h)
        .reduce(zero, |a, b| a + b))
}

fn validate(inputs: &Inputs<'_>) -> Result<usize> {
    let m = inputs.opening.point.len();
    if inputs.nv != source::nv(m)?
        || inputs.ctx.len() != 280
        || !inputs.ctx.starts_with(source::PREFIX)
        || inputs.air.is_empty()
        || inputs.air.len() > source::MAX_BODY
        || inputs.opening.root0 != bytes_to_digest64(inputs.root)
    {
        return Err("wrong linked AIR fixture or dimension".into());
    }
    Ok(inputs.opening.targets.len() << m)
}

fn phase(name: &str, start: Instant, work: &Work) -> Result<()> {
    println!(
        "phase={name} elapsed_ms={:.2} work_ms={:.2} work_bits=24 work_trials={} minimum_prefix_trials={}",
        ms(start), work.millis, work.attempts, work.minimum,
    );
    io::stdout().flush()?;
    Ok(())
}

fn prove(inputs: &Inputs<'_>, x: &[i64]) -> Result<Vec<u8>> {
    if validate(inputs)? != x.len() {
        return Err("wrong number of lifted cells".into());
    }
    for nonce in 0..TRIALS {
        let start = Instant::now();
        let axes = inputs.axes(nonce)?;
        let proj = project(x, &axes.a, &axes.b, &axes.left, &axes.right)?;
        let peak = proj
            .claims
            .iter()
            .map(|v| v.unsigned_abs())
            .max()
            .unwrap_or(0);
        println!(
            "report_nonce={nonce} projection_ms={:.2} peak_bits={}",
            ms(start),
            128 - peak.leading_zeros()
        );
        io::stdout().flush()?;
        if peak > BOUND as u128 {
            continue;
        }
        let start = Instant::now();
        let mut body_work = Work::default();
        let mut wire = Reports::write(&proj, nonce)?;
        let (_, reports) = Reports::parse(&wire)?;
        reports.check_target(&axes)?;
        let stem = prefix(BODY, &[&axes.seed], &wire[4..]);
        let nonce = grind(&stem, true, &mut body_work)?;
        wire.extend_from_slice(&nonce.to_le_bytes());
        let mut transcript = Replay::start(&axes.seed, &reports, &wire)?;
        phase("body", start, &body_work)?;

        let start = Instant::now();
        let mut low_work = Work::default();
        let factors = Factors::new(&transcript);
        let mut left = vec![zero(); axes.a.len() * WIDTH];
        let mut right = vec![zero(); left.len()];
        left.par_chunks_mut(WIDTH)
            .zip(right.par_chunks_mut(WIDTH))
            .enumerate()
            .for_each(|(i, (a, b))| {
                factors.low(&axes, i, a);
                factors.projected(&proj, i, b);
            });
        drop(proj);
        let (low, _) = rounds(
            left,
            right,
            WIDTH,
            &mut transcript,
            &mut wire,
            &mut low_work,
        )?;
        phase("low", start, &low_work)?;

        let start = Instant::now();
        let mut high_work = Work::default();
        let low_eq = equality(&transcript.point);
        if low_eq.len() != axes.a.len() || !x.len().is_multiple_of(low_eq.len()) {
            return Err("wrong low-axis projection length".into());
        }
        let mut cells: Vec<_> = x
            .par_chunks_exact(low_eq.len())
            .map(|column| fold_cells(column, &low_eq))
            .collect();
        if cells.len() > axes.b.len() {
            return Err("column count exceeds the high axis".into());
        }
        cells.resize(axes.b.len(), zero());
        let high: Vec<_> = (0..cells.len())
            .into_par_iter()
            .map(|j| factors.high_dot(&axes, j, &low))
            .collect();
        if dot(&cells, &high) != transcript.claim {
            return Err("inconsistent high-axis sum at the split".into());
        }
        rounds(cells, high, 1, &mut transcript, &mut wire, &mut high_work)?;
        if transcript.point.len() != inputs.nv {
            return Err("wrong number of quadratic rounds".into());
        }
        phase("high", start, &high_work)?;
        return Ok(wire);
    }
    Err("quadratic report retries exhausted".into())
}

/// Reduction uses only the public AIR request, its fixture and quad.bin.
/// An external PCS still has to authenticate a value at this exact point
/// and session for a commitment over the candidate field.
struct Reduced {
    point: Vec<E>,
    session: Hash,
    claim: E,
    weight: E,
}

fn reduce(inputs: &Inputs<'_>, wire: &[u8]) -> Result<Reduced> {
    validate(inputs)?;
    if wire.len() != ROUNDS_START + ROUND_SIZE * inputs.nv {
        return Err("wrong quadratic proof length".into());
    }
    let (nonce, reports) = Reports::parse(&wire[..HEADER])?;
    let axes = inputs.axes(nonce)?;
    reports.check_target(&axes)?;
    let mut replay = Replay::start(&axes.seed, &reports, &wire[..ROUNDS_START])?;
    for body in wire[ROUNDS_START..].chunks_exact(ROUND_SIZE) {
        replay.round(body)?;
    }
    let weight = Factors::new(&replay).evaluate(&axes, &replay.point);
    let session = replay.session(inputs.root);
    Ok(Reduced {
        point: replay.point,
        session,
        claim: replay.claim,
        weight,
    })
}

fn request(inputs: &Inputs<'_>, quad: &[u8], x: &[i64]) -> Result<Vec<u8>> {
    if validate(inputs)? != x.len() {
        return Err("quadratic request source size mismatch".into());
    }
    let start = Instant::now();
    let terminal = reduce(inputs, quad)?;
    let reduction_ms = ms(start);
    let start = Instant::now();
    let value = evaluate_source(x, &terminal.point)?;
    if value * terminal.weight != terminal.claim {
        return Err("quadratic endpoint does not match the rebuilt source".into());
    }
    let mut out = Vec::with_capacity(inputs.nv * 32 + 96);
    for c in &terminal.point {
        append(&mut out, &c.coeffs)?;
    }
    out.extend_from_slice(&terminal.session);
    append(&mut out, &value.coeffs)?;
    println!(
        "public_reduction_ms={reduction_ms:.2} source_evaluation_ms={:.2}",
        ms(start)
    );
    Ok(out)
}

pub(super) fn load(args: &[OsString]) -> Result<WideInstance> {
    let read = |path: &OsString, limit| source::read(Path::new(path), limit);
    match args {
        [flag, root, claims, vk, proof, narrow] if flag == "--hop25" => Ok(WideInstance::hop25(
            &read(root, 1 << 24)?,
            &read(claims, 160)?,
            &read(vk, 1 << 24)?,
            &read(proof, 1 << 28)?,
            &read(narrow, 176)?,
        )?),
        [flag, vk, proof, claims, pin] if flag == "--direct" => Ok(WideInstance::direct(
            &read(vk, 1 << 24)?,
            &read(proof, 1 << 28)?,
            &read(claims, 160)?,
            &read(pin, 64)?[..].try_into()?,
        )?),
        _ => Err(USAGE.into()),
    }
}

pub(super) fn run(check: bool, directory: &Path, args: &[OsString]) -> Result<()> {
    if directory.join(super::bound::COMMITMENT).try_exists()? {
        return Err("use matrix-finish or matrix-check for a matrix-bound request".into());
    }
    run_source(check, directory, args, Stage::Link)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Stage {
    Link,
    Matrix,
    Response,
    Successor,
    Range,
    RangeProof,
    Fusion,
    Packed,
}

pub(super) fn run_source(
    check: bool,
    directory: &Path,
    args: &[OsString],
    stage: Stage,
) -> Result<()> {
    let bound = stage != Stage::Link;
    candidate_only()?;
    if !check && (directory.join(QUAD).try_exists()? || directory.join(REQUEST).try_exists()?) {
        return Err("quadratic outputs already exist".into());
    }
    let total = Instant::now();
    let instance = load(args)?;
    let m = instance.execution().log_n;
    let nv = source::nv(m)?;
    let ctx = source::read(&directory.join("context.bin"), 280)?;
    if ctx != source::context(&instance) {
        return Err("wide AIR fixture context mismatch".into());
    }
    let root: Hash = source::read(&directory.join("root.bin"), 64)?[..].try_into()?;
    let commitment = if bound {
        Some(super::bound::read_bound(directory, nv, &ctx, &root)?)
    } else {
        None
    };
    let air = source::read(&directory.join("air.bin"), source::MAX_BODY)?;
    let opening = verify_air_external(
        &instance,
        &source::params(m)?,
        &bytes_to_digest64(&root),
        &air,
    )
    .map_err(|e| format!("wide AIR fixture rejected: {e:?}"))?;
    let inputs = Inputs {
        ctx: &ctx,
        root: &root,
        air: &air,
        opening: &opening,
        nv,
    };
    let count = validate(&inputs)?;
    println!(
        "cpu_only=true candidate_only=true q=2^128-275 k=2 m={m} nv={nv} cells={count} threads={} air_fixture_ms={:.2} p275_pcs_pending=true",
        rayon::current_num_threads(), ms(total),
    );
    io::stdout().flush()?;
    let saved = if check {
        let quad = source::read(&directory.join(QUAD), ROUNDS_START + inputs.nv * ROUND_SIZE)?;
        let req = source::read(&directory.join(REQUEST), inputs.nv * 32 + 96)?;
        reduce(&inputs, &quad)?;
        Some((quad, req))
    } else {
        None
    };
    let start = Instant::now();
    let columns = source::materialize(&instance)?;
    check_air_targets(&columns, &opening).map_err(|e| format!("AIR source mismatch: {e:?}"))?;
    let x = cells(columns, count)?;
    println!("rebuild_and_check_ms={:.2}", ms(start));
    io::stdout().flush()?;
    if let Some(cm) = &commitment {
        let before = Instant::now();
        let fresh = super::bound::commit(nv, &x)?;
        if &fresh != cm {
            return Err("matrix commitment differs from rebuilt source".into());
        }
        println!("recommit_ms={:.2}", ms(before));
        io::stdout().flush()?;
    }
    let quad = match &saved {
        Some((wire, _)) => wire.clone(),
        None => prove(&inputs, &x)?,
    };
    let req = request(&inputs, &quad, &x)?;
    if let Some((_, expected)) = saved {
        if req != expected {
            return Err("inconsistent quadratic opening request".into());
        }
    } else {
        source::save(directory, QUAD, &quad)?;
        source::save(directory, REQUEST, &req)?;
    }
    if bound {
        let start = Instant::now();
        let point = req[..nv * 32]
            .chunks_exact(32)
            .map(pair)
            .collect::<Result<Vec<_>>>()?;
        let v = pair(&req[req.len() - 32..])?;
        let raw = super::partial::compute(&x, &point, v)?;
        let payload = super::compress::compress(&raw)?;
        println!(
            "partial_and_compression_ms={:.2} opening_payload_bytes={}",
            ms(start),
            payload.len()
        );
        let tail = [quad.as_slice(), &req[req.len() - 32..], &payload].concat();
        if check {
            if source::read(&directory.join("tail.bin"), tail.len())? != tail {
                return Err("inconsistent public matrix request tail".into());
            }
        } else {
            source::save(directory, "tail.bin", &tail)?;
        }
        if matches!(
            stage,
            Stage::Response | Stage::Successor | Stage::Range | Stage::RangeProof | Stage::Fusion
        ) {
            let issue = super::shell::Issued::new(&root, &req, &payload)?;
            let before = Instant::now();
            let (images, next) = if matches!(
                stage,
                Stage::Successor | Stage::Range | Stage::RangeProof | Stage::Fusion
            ) {
                let cm = commitment.as_deref().ok_or("missing matrix commitment")?;
                super::response::check_with(
                    &x,
                    &point,
                    &issue.challenges,
                    Some(super::successor::Paths {
                        cm,
                        opening: &payload,
                        radix: matches!(stage, Stage::Range | Stage::RangeProof | Stage::Fusion),
                        retain: matches!(stage, Stage::RangeProof | Stage::Fusion),
                    }),
                )?
            } else {
                (super::response::check(&x, &point, &issue.challenges)?, None)
            };
            let elapsed = before.elapsed();
            let check = blake2b_simd::blake2b(&images);
            println!(
                "first_fold_checked=true fold_ms={:.2} checked_image_bytes={} commitment_checks={}",
                elapsed.as_secs_f64() * 1000.0,
                images.len(),
                check.to_hex()
            );
            println!("challenge_trace={}", hex_bytes(&issue.trace()));
            if let Some(trial) = next {
                println!("successor_active={} padded={} packing_and_paths_ms={:.2} commitment_ms={:.2} candidate_commitment_bytes={} successor_payload={}",
                    trial.active, trial.padded, trial.packing.as_secs_f64() * 1000.0,
                    trial.commitment.as_secs_f64() * 1000.0, trial.payload.len(), hex_bytes(&trial.payload));
                if stage == Stage::Range {
                    let cm = commitment.as_deref().ok_or("missing matrix commitment")?;
                    let extra =
                        super::range::generate(nv, [&ctx, cm, &air, &tail], &trial.payload)?;
                    source::save(directory, super::range::FILE, &extra)?;
                } else if let Some(u) = trial.private {
                    let cm = commitment.as_deref().ok_or("missing matrix commitment")?;
                    let parts = [ctx.as_slice(), cm, &air, &tail];
                    let header = source::read(&directory.join(super::range::FILE), 372)?;
                    if header.get(8..264) != Some(trial.payload.as_slice()) {
                        return Err("range extension is for another successor".into());
                    }
                    let point = super::range::replay(nv, parts, &header)?;
                    drop(x);
                    if stage == Stage::Fusion {
                        let sc = source::read(&directory.join(super::range_sum::FILE), 10912)?;
                        let pending = super::range_sum::replay(nv, parts, &header, &point, &sc)?;
                        let inputs = super::fusion::Inputs {
                            nv,
                            packet: parts,
                            header: &header,
                            sc: &sc,
                            prior_request: &req,
                            challenges: &issue.challenges,
                            pending: &pending,
                        };
                        let proof = inputs.prove(&u)?;
                        source::save(directory, super::fusion::FILE, &proof)?;
                    } else {
                        let proof = super::range_sum::prove(nv, parts, &header, &point, &u)?;
                        source::save(directory, super::range_sum::FILE, &proof)?;
                    }
                }
            }
        }
        println!(
            "matrix_bound=true public_request_bytes={} full_opening_pending=true",
            ctx.len() + air.len() + 256 + tail.len()
        );
    }
    println!(
        "quadratic_request_checked=true quad_bytes={} request_bytes={} elapsed_ms={:.2} air_fixture_only={} p275_pcs_pending=true",
        quad.len(), req.len(), ms(total), !bound,
    );
    Ok(())
}

pub(super) fn hex_bytes(v: &[u8]) -> String {
    use std::fmt::Write;
    v.iter().fold(String::new(), |mut s, b| {
        write!(&mut s, "{b:02x}").expect("string write");
        s
    })
}

// Reads exactly the four public sections. No original trace, stored
// root, saved point or expected opening is available to this reducer.
pub(super) fn public(dir: &Path, args: &[OsString], stage: Stage) -> Result<()> {
    use whir_prover::akita_trace::wide::{verify_wide_public, WideMachine};
    let [kind, key, claims] = args else {
        return Err("matrix-public DIRECTORY a|c ROOT_KEY ROOT_CLAIMS".into());
    };
    let mode = match kind.to_str() {
        Some("a") => WideMachine::FixedA,
        Some("c") => WideMachine::FixedC,
        _ => return Err("unknown machine".into()),
    };
    let key = source::read(Path::new(key), 1 << 24)?;
    let claims = source::read(Path::new(claims), 160)?;
    let digest = mode.output_digest(&key, &claims)?;
    let ctx = source::read(&dir.join("context.bin"), 280)?;
    let cm = source::read(&dir.join(super::bound::COMMITMENT), 256)?;
    let air = source::read(&dir.join("air.bin"), 99999)?;
    let packed = stage == Stage::Packed;
    let stage = if packed { Stage::Fusion } else { stage };
    let tail = if packed {
        super::transport::unpack(&source::read(&dir.join(super::transport::FILE), 16647)?)?
    } else {
        source::read(&dir.join("tail.bin"), 20376)?
    };
    let total = ctx.len() + cm.len() + air.len() + tail.len();
    if total >= 100000 {
        return Err("public request exceeds cap".into());
    }
    let nv = match tail.len() {
        20240 => 30,
        20376 => 32,
        _ => return Err("wrong public request width".into()),
    };
    let root = super::bound::root(nv, &ctx, &cm)?;
    let result = verify_wide_public(mode, &key, &digest, &ctx[16..], &root, &air)?;
    let inputs = Inputs {
        ctx: &ctx,
        root: &root,
        air: &air,
        opening: &result,
        nv,
    };
    let (quad, end) = tail.split_at(tail.len() - 288);
    let (value, opening) = end.split_at(32);
    let v = pair(value)?;
    let terminal = reduce(&inputs, quad)?;
    if terminal.claim != terminal.weight * v {
        return Err("endpoint mismatch".into());
    }
    let mut request = Vec::new();
    for z in terminal.point {
        append(&mut request, &z.coeffs)?;
    }
    request.extend_from_slice(&terminal.session);
    request.extend_from_slice(value);
    let issue = super::shell::Issued::new(&root, &request, opening)?;
    println!(
        "request_only=true bytes={total} nv={nv} lanes={} full_opening_pending=true",
        issue.challenges.len()
    );
    println!("challenge_trace={}", hex_bytes(&issue.trace()));
    if matches!(stage, Stage::Range | Stage::RangeProof | Stage::Fusion) {
        let extra = source::read(&dir.join(super::range::FILE), 372)?;
        let parts = [
            ctx.as_slice(),
            cm.as_slice(),
            air.as_slice(),
            tail.as_slice(),
        ];
        let point = super::range::replay(nv, parts, &extra)?;
        if matches!(stage, Stage::RangeProof | Stage::Fusion) {
            let sc = source::read(&dir.join(super::range_sum::FILE), 10912)?;
            let pending = super::range_sum::replay(nv, parts, &extra, &point, &sc)?;
            if stage == Stage::Fusion {
                let inputs = super::fusion::Inputs {
                    nv,
                    packet: parts,
                    header: &extra,
                    sc: &sc,
                    prior_request: &request,
                    challenges: &issue.challenges,
                    pending: &pending,
                };
                let proof = source::read(&dir.join(super::fusion::FILE), 2008)?;
                inputs.replay(&proof)?;
                if packed {
                    println!(
                        "transport_bytes={} restored_bytes={}",
                        total + extra.len() + sc.len() + proof.len() - super::transport::SAVED,
                        total + extra.len() + sc.len() + proof.len()
                    );
                }
            }
        }
    }
    Ok(())
}

pub(super) fn cells(columns: Vec<Vec<whir_prover::Val>>, count: usize) -> Result<Vec<i64>> {
    let mut x = Vec::new();
    x.try_reserve_exact(count)?;
    for column in columns {
        let offset = x.len();
        x.resize(offset + column.len(), 0_i64);
        x[offset..]
            .par_iter_mut()
            .zip(&column)
            .for_each(|(dst, &v)| *dst = centered(v));
    }
    if x.len() != count {
        return Err("wrong number of live source cells".into());
    }
    Ok(x)
}

#[cfg(test)]
mod tests {
    use super::*;
    use whir_prover::{field_ext5::ext5_from_base, Val};

    fn e(a: u64, b: u64) -> E {
        E::new(F::from_u64(a), F::from_u64(b))
    }

    // Independent concatenation of already framed bytes, without the
    // incremental or cloned-state helpers used by the search.
    fn reference(tag: &[u8; 16], bytes: &[u8]) -> Hash {
        let got = blake2b_simd::Params::new()
            .hash_length(64)
            .personal(tag)
            .hash(bytes);
        got.as_bytes().try_into().unwrap()
    }

    #[test]
    fn work_bits_use_exactly_bytes_45_through_47() {
        for index in 0..64 {
            for bit in 0..8 {
                let mut bytes = [0; 64];
                bytes[index] = 1 << bit;
                assert_eq!(
                    challenge(&bytes, true).is_some(),
                    !(45..48).contains(&index),
                    "byte {index} bit {bit}",
                );
                assert!(challenge(&bytes, false).is_some());
            }
        }
        let state = [0xc3; 64];
        for idx in 0..4u32 {
            let mut raw = 64_u64.to_le_bytes().to_vec();
            raw.extend_from_slice(&state);
            raw.extend_from_slice(&4_u64.to_le_bytes());
            raw.extend_from_slice(&idx.to_le_bytes());
            raw.extend_from_slice(&4_u64.to_le_bytes());
            raw.extend_from_slice(&0_u32.to_le_bytes());
            let bytes = reference(b"IX.Akita.QDraw01", &raw);
            assert_eq!(draw(&state, idx), challenge(&bytes, idx == 0 || idx == 3));
        }
    }

    #[test]
    fn quadratic_coordinates_are_independently_canonical() {
        let mut bytes = [0xff; 64];
        bytes[..16].copy_from_slice(&(Q - 1).to_le_bytes());
        bytes[16..32].copy_from_slice(&73_u128.to_le_bytes());
        bytes[45..48].fill(0);
        let want = E::new(base(-1), F::from_u64(73));
        assert_eq!(challenge(&bytes, true), Some(want));
        assert_eq!(pair(&bytes[..32]).unwrap(), want);
        assert!(pair(&bytes[..31]).is_err());
        for offset in [0, 16] {
            for value in [Q, u128::MAX] {
                let mut bad = bytes;
                bad[offset..offset + 16].copy_from_slice(&value.to_le_bytes());
                assert_eq!(challenge(&bad, true), None);
                assert_eq!(challenge(&bad, false), None);
                assert!(pair(&bad[..32]).is_err());
            }
        }
    }

    #[test]
    fn work_prefixes_include_the_nonce_in_the_final_length() {
        let seed = [0x19; 64];
        let work = 0xa236_54ed_u32.to_le_bytes();
        let mut header = vec![0x2f; HEADER];
        header[..4].copy_from_slice(&3_u32.to_le_bytes());
        let mut partial = prefix(BODY, &[&seed], &header[4..]);
        header.extend_from_slice(&work);
        assert_eq!(header.len(), 17912);
        let mut bytes = 64_u64.to_le_bytes().to_vec();
        bytes.extend_from_slice(&seed);
        bytes.extend_from_slice(&17908_u64.to_le_bytes());
        bytes.extend_from_slice(&header[4..]);
        let state = reference(b"IX.Akita.QBody01", &bytes);
        assert_eq!(hash(BODY, &[&seed, &header[4..]]), state);
        assert_eq!(digest(partial.update(&work)), state);

        let idx = 31_u32.to_le_bytes();
        let mut body = Vec::new();
        append(&mut body, &e(11, 12).coeffs).unwrap();
        append(&mut body, &e(13, 14).coeffs).unwrap();
        let mut step = prefix(STEP, &[&state, &idx], &body);
        body.extend_from_slice(&work);
        assert_eq!(body.len(), 68);
        let mut bytes = 64_u64.to_le_bytes().to_vec();
        bytes.extend_from_slice(&state);
        bytes.extend_from_slice(&4_u64.to_le_bytes());
        bytes.extend_from_slice(&idx);
        bytes.extend_from_slice(&68_u64.to_le_bytes());
        for scalar in 11..=14u128 {
            bytes.extend_from_slice(&scalar.to_le_bytes());
        }
        bytes.extend_from_slice(&work);
        let after = reference(b"IX.Akita.QStep01", &bytes);
        assert_eq!(hash(STEP, &[&state, &idx, &body]), after);
        assert_eq!(digest(step.update(&work)), after);

        let mut bytes = 64_u64.to_le_bytes().to_vec();
        bytes.extend_from_slice(&seed);
        bytes.extend_from_slice(&64_u64.to_le_bytes());
        bytes.extend_from_slice(&after);
        assert_eq!(
            hash(OPEN, &[&seed, &after]),
            reference(b"IX.Akita.QOpen01", &bytes)
        );
    }

    #[test]
    fn independent_marginals_agree_with_dense_expansion() {
        let coeffs = |salt: u64| -> Vec<Coeff> {
            (0..4)
                .map(|i| {
                    std::array::from_fn(|j| {
                        ((5 * i + j) as u64 + salt).wrapping_mul(0x9e37_79b9_7f4a_7c15) % source::P
                    })
                })
                .collect()
        };
        let signs = |salt: u64| -> Vec<Signs> {
            (0..4)
                .map(|i| std::array::from_fn(|j| salt.rotate_left((11 * i + j) as u32)))
                .collect()
        };
        let mut axes = Axes {
            seed: [0; 64],
            a: coeffs(3),
            b: coeffs(11),
            left: signs(0x1234_abcd_fedc_7121),
            right: signs(0xa40f_6e4b_22a6_a487),
            four_target: ext5_from_base(Val::new(0)),
        };
        axes.b[3] = [0; 5];
        let x = [
            0,
            13,
            -9,
            44,
            -18,
            1,
            23,
            53,
            1_i64 << 62,
            -34,
            29,
            -(1_i64 << 59),
        ];
        let point = vec![e(2, 3), e(8, 5), e(13, 21), e(34, 55)];
        let replay = Replay {
            state: [0; 64],
            r: e(7, 3),
            s: e(17, 8),
            w: e(101, 31),
            point: point.clone(),
            claim: zero(),
        };
        let p = project(&x, &axes.a, &axes.b, &axes.left, &axes.right).unwrap();
        let factors = Factors::new(&replay);
        let weights = equality(&point);
        let mut source_mle = zero();
        let mut weight_mle = zero();
        let mut initial = zero();
        for i in 0..4 {
            let mut low = vec![zero(); WIDTH];
            let mut projected = vec![zero(); WIDTH];
            factors.low(&axes, i, &mut low);
            factors.projected(&p, i, &mut projected);
            let mut partial = zero();
            for j in 0..4 {
                let idx = i + j * 4;
                let word = lift(i128::from(x.get(idx).copied().unwrap_or(0)));
                let public = factors.high_dot(&axes, j, &low);
                partial = partial + word * public;
                source_mle = source_mle + weights[idx] * word;
                weight_mle = weight_mle + weights[idx] * public;
            }
            assert_eq!(dot(&low, &projected), partial);
            initial = initial + partial;
        }
        assert_eq!(source_mle, evaluate_source(&x, &point).unwrap());
        assert_eq!(weight_mle, factors.evaluate(&axes, &point));
        let mut sum = zero();
        let mut power = one();
        for row in p.diagonals {
            let mut v = power;
            for value in row {
                sum = sum + lift(value) * v;
                v = v * replay.r;
            }
            power = power * replay.s;
        }
        for (claim, weight) in p.claims.iter().zip(&factors.probes) {
            sum = sum + lift(*claim) * *weight;
        }
        assert_eq!(sum, initial);
    }
}
