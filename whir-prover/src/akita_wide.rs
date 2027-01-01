//! Wide verifier AIR. `WideInstance` can replay a witness for the prover.
//! `verify_wide_public` verifies the transparent AIR and GKR proof against
//! an independently pinned statement and returns the pending PCS request.

use super::{AkitaExecution, Input, measure, narrow_claim, paired_auth, prepare, prepare_hop25};
use crate::field_ext5::{
    Digest64, Ext5, Val, bytes_to_digest64, digest64_to_bytes, ext5_from_base,
};
use crate::gadgets::{
    AIR_BANKS, AIR_NUM_COLS, AIR_SHIFT_EVALS, AirSpec, LOGUP_LEAVES_PER_MACRO, SignedBusTuple,
    XOR_LUT_MACRO_ROWS, check_core_air_constraints_wide, compute_pub_io_rational_sum,
    digest64_to_pub_io_tuples, eval_core_16_logup_leaves_base_wide,
    eval_core_16_logup_leaves_wide_gen, eval_core_air_constraints_wide,
    eval_core_logup_leaves_folded_wide, micro_vm_boundary_tuples_wide,
};
use crate::hop3_v7_aggr_air::{
    AGGREGATION_V7_A_VK64_HEX, AGGREGATION_V7_C_VK64_HEX_OPT, CompiledHop3Program,
    HOP3_CDHZ25_MEM_SIZE, HOP3_CDHZ25_PROG_ROM_DIGEST64_HEX, HOP3_CDHZ25_PROG_ROM_LEN,
    build_prog_verify_batch_v7, build_prog_verify_batch_v7_akita, digest64_from_hex,
    v7_claim_digest64,
};
use crate::micro_vm::{MicroVmAirRow as Row, WideAirStats, stream_wide_micro_vm_air};
use crate::sumcheck::blake2b_pred_macro_rows;
use crate::{
    ExternalAirOpening, Hop3Tier, WhirParams, decode_v7_key_bytes, hop3_params_for_tier,
    verify_air_external,
};
use p3_field::PrimeCharacteristicRing;
use rayon::prelude::*;

const TILE: usize = 1 << 15;
const MAX_LOG: usize = 32;
const PREV: usize = 4;

/// The caller selects the machine before parsing any proof or context bytes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WideMachine {
    FixedA,
    FixedC,
}

// Ix 0.7 tools/formal-aiur.keys, as consumed by Ix.Cert.Akita.BindingPins.
// The key's B2M16 address and the layout-8 embedded circuit digest are
// distinct from its DOM_V7_VK_AUTH digest. The two allowed entry indices
// are zero, and each root selects exactly one FixedHopV7Full key.
struct Pins {
    machine: [u8; 64],
    whole: [u8; 64],
    embedded: [u8; 64],
    auth: Digest64,
}

fn b2m16(bytes: &[u8]) -> [u8; 64] {
    // Cryptix.B2M16 uses 16 KiB leaves, a global leaf index, and a
    // separate root flag even when the root itself is a leaf.
    const CHUNK: usize = 16_384;
    fn visit(data: &[u8], first: u64, root: bool) -> [u8; 64] {
        let mut salt = [0_u8; 16];
        let mut params = blake2b_simd::Params::new();
        params.hash_length(64);
        let hash = if data.len() <= CHUNK {
            salt[..8].copy_from_slice(&first.to_le_bytes());
            salt[8..12].copy_from_slice(&(data.len() as u32).to_le_bytes());
            salt[12..].copy_from_slice(&u32::from(root).to_le_bytes());
            params
                .salt(&salt)
                .personal(b"ix/b2m/leaf/v1\0\0")
                .hash(data)
        } else {
            let leaves = data.len().div_ceil(CHUNK);
            let split = 1_usize << (leaves - 1).ilog2();
            let (left, right) = data.split_at(split * CHUNK);
            salt[..4].copy_from_slice(&u32::from(root).to_le_bytes());
            params
                .salt(&salt)
                .personal(b"ix/b2m/node/v1\0\0")
                .to_state()
                .update(&visit(left, first, false))
                .update(&visit(right, first + split as u64, false))
                .finalize()
        };
        let mut out = [0; 64];
        out.copy_from_slice(hash.as_bytes());
        out
    }
    visit(bytes, 0, true)
}

impl WideMachine {
    fn pins(self) -> Result<Pins, String> {
        let (vm, whole, embedded, auth) = match self {
            Self::FixedA => (
                "c9d7366588d3aa9650f57a92ece2cb800dfdbed45a3f86fdd0625c60a8fc70d325d496f20b93c862c3bab4f6124ab67ce771c3c29f1b2c22f45acf5b8befa9ed",
                "7e69875ad6b0fe6a18bb0e157e1d5f43cf8144370ae0038de7e388544d60da085c5a8cf250d7c89546211a0e88e760e06753679cd5f3c2d655af7efdee07d9b8",
                "67790584288c676de2c4fb2f61fef49d112f2c1ca62c22bab90a0ff4b5b9e1aec4235c63b97b2265876a29ed44e46029e0d241878a08df099ca7f4c6f0dddf31",
                AGGREGATION_V7_A_VK64_HEX,
            ),
            Self::FixedC => (
                "64f2906581bbe42e62cb40983fe6b1786ff58f4ec1598adc9693017579d6b4cdbf463d853dd8c7d24fa430df78ed11caf6f14f4af94adaf6d9377e1ed68d5b46",
                "a0825cd3eea25de35c4da547ab682df0fe3bff9020e6ef6203d9c705684530c7cf680459897a96b7f1077003d88a7422a0641c69639ab933b7f3a5073f05a7c6",
                "bf5a04ba60b40568b3c94422b0685a059aba37626945ab42955876d67b23288d17ca3b89994e78b6274cce98128182aea2390b0aaf5763b0988e4e5c3e671c6f",
                AGGREGATION_V7_C_VK64_HEX_OPT.ok_or("missing fixed-C VK pin")?,
            ),
        };
        let bytes = |hex| digest64_to_bytes(&digest64_from_hex(hex));
        Ok(Pins {
            machine: bytes(vm),
            whole: bytes(whole),
            embedded: bytes(embedded),
            auth: digest64_from_hex(auth),
        })
    }

    fn checked(self, root_vk: &[u8]) -> Result<Pins, String> {
        let pins = self.pins()?;
        if root_vk.get(6..70) != Some(pins.embedded.as_slice()) || b2m16(root_vk) != pins.whole {
            return Err("wrong aggregation key for wide machine".into());
        }
        let key = decode_v7_key_bytes(root_vk, true)
            .map_err(|e| format!("invalid wide aggregation key: {e:?}"))?;
        if key.vk_auth_digest_64() != pins.auth {
            return Err("wide aggregation VK authenticator mismatch".into());
        }
        Ok(pins)
    }

    /// Recover the 32-byte digest for a trusted prover fixture. Membership
    /// of the whole canonical one-row claim is checked against the key.
    /// Verification must use the caller's expected digest independently.
    pub fn output_digest(self, root_vk: &[u8], root_claims: &[u8]) -> Result<[u8; 32], String> {
        self.checked(root_vk)?.output_digest(root_claims)
    }
}

impl Pins {
    fn original(&self, digest: &[u8; 32]) -> [u8; 160] {
        let mut allowed = [0_u8; 144];
        allowed[..64].copy_from_slice(&self.machine);
        allowed[72..136].copy_from_slice(&self.whole);
        let allowed_root = b2m16(&allowed);
        let mut out = [0_u8; 160];
        out[0] = 1;
        out[8] = 18;
        out[16] = 1;
        let limbs = allowed_root[..32]
            .chunks_exact(4)
            .chain(digest.chunks_exact(4));
        for (word, limb) in out[32..].chunks_exact_mut(8).zip(limbs) {
            word[..4].copy_from_slice(limb);
        }
        out
    }

    fn output_digest(&self, claims: &[u8]) -> Result<[u8; 32], String> {
        if claims.len() != 160 {
            return Err("expected 160-byte fixed root claim".into());
        }
        let mut digest = [0; 32];
        for (dst, word) in digest.chunks_exact_mut(4).zip(claims[96..].chunks_exact(8)) {
            dst.copy_from_slice(&word[..4]);
        }
        if self.original(&digest).as_slice() != claims {
            return Err("wide root claim differs from pinned statement".into());
        }
        Ok(digest)
    }

    fn public(&self, digest: &[u8; 32]) -> Result<(Digest64, Digest64), String> {
        let key = paired_auth(self.auth).map_err(|e| format!("unpaired wide key: {e:?}"))?;
        let narrow = narrow_claim(&self.original(digest))
            .map_err(|e| format!("invalid wide root claim: {e:?}"))?;
        Ok((key, v7_claim_digest64(&narrow[16..])))
    }
}

/// Shared statement encoding for the prover and the public AIR verifier.
/// The verifier instantiates it from the fixed pins and checked counts.
struct WidePublic {
    key: Digest64,
    claim: Digest64,
    rom: Digest64,
    rom_len: usize,
    mem_size: usize,
    sizes: [usize; 5],
}

impl WidePublic {
    fn from_context(
        key: Digest64,
        claim: Digest64,
        ctx: &[u8],
    ) -> Result<(Self, WhirParams), String> {
        if ctx.len() != 264 {
            return Err("expected a 264-byte wide context".into());
        }
        let mut sizes = [0_usize; 5];
        for (size, bytes) in sizes.iter_mut().zip(ctx[224..].chunks_exact(8)) {
            let word = u64::from_le_bytes(bytes.try_into().map_err(|_| "wide context word")?);
            *size = usize::try_from(word).map_err(|_| "wide context count overflow")?;
        }
        let [log_n, macros, steps, scalars, extensions] = sizes;
        let tier = match log_n {
            24 => Hop3Tier::Shard1,
            26 => Hop3Tier::Shards5,
            27 => Hop3Tier::Shards8,
            _ => return Err("unsupported wide AIR height".into()),
        };
        // Shape.valid in Cryptix.CertiAkita.WideOpening. Check the packed
        // capacity before multiplication and the word budget by subtraction.
        let padded = macros
            .checked_add(XOR_LUT_MACRO_ROWS)
            .ok_or("wide context macro count overflow")?;
        if steps == 0
            || steps > macros
            || scalars > steps
            || extensions > steps - scalars
            || padded > (1 << 30) / 40
            || padded * 4 <= 1 << (log_n - 1)
            || padded * 4 > 1 << log_n
        {
            return Err("wide context outside pinned shape".into());
        }
        let public = Self {
            key,
            claim,
            rom: digest64_from_hex(HOP3_CDHZ25_PROG_ROM_DIGEST64_HEX),
            rom_len: HOP3_CDHZ25_PROG_ROM_LEN,
            mem_size: HOP3_CDHZ25_MEM_SIZE,
            sizes,
        };
        let params = hop3_params_for_tier(tier);
        if params.log_n != log_n || public.pub_io_bytes() != ctx {
            return Err("wide public statement or ROM mismatch".into());
        }
        Ok((public, params))
    }
}

/// Verify the transparent AIR and GKR section against the caller-selected
/// root key, original output digest and PCS commitment. The caller must
/// still authenticate all 20 returned evaluations with the cross-field
/// link and PCS opening. No proof-side opening values are accepted here.
pub fn verify_wide_public(
    mode: WideMachine,
    root_vk: &[u8],
    output_digest: &[u8; 32],
    context: &[u8],
    pcs_root: &[u8; 64],
    payload: &[u8],
) -> Result<ExternalAirOpening, String> {
    let (key, claim) = mode.checked(root_vk)?.public(output_digest)?;
    let (public, params) = WidePublic::from_context(key, claim, context)?;
    let root = bytes_to_digest64(pcs_root);
    let opening = verify_air_external(&public, &params, &root, payload)
        .map_err(|e| format!("wide AIR rejected: {e:?}"))?;
    if opening.root0 != root || opening.point.len() != params.log_n || opening.targets.len() != 20 {
        return Err("wide AIR opening shape or root mismatch".into());
    }
    Ok(opening)
}

/// Fixed statement with private fields so the program, sizing and witness
/// cannot be swapped independently between measurement and replay.
pub struct WideInstance {
    input: Input,
    program: CompiledHop3Program,
    counts: AkitaExecution,
    public: WidePublic,
}

impl WideInstance {
    pub fn direct(
        vk: &[u8],
        envelope: &[u8],
        claims: &[u8],
        auth: &[u8; 64],
    ) -> Result<Self, String> {
        Self::new(
            prepare(vk, envelope, claims, auth, true)
                .map_err(|e| format!("wide v7 input rejected: {e:?}"))?,
        )
    }

    pub fn hop25(
        root_vk: &[u8],
        original: &[u8],
        key: &[u8],
        proof: &[u8],
        claims: &[u8],
    ) -> Result<Self, String> {
        Self::new(
            prepare_hop25(root_vk, original, key, proof, claims)
                .map_err(|e| format!("wide Hop 2.5 input rejected: {e:?}"))?,
        )
    }

    pub(super) fn new(input: Input) -> Result<Self, String> {
        let counts = measure(&input)?;
        let program = if input.extended {
            build_prog_verify_batch_v7_akita()
        } else {
            build_prog_verify_batch_v7(true)
        };
        if !(15..=MAX_LOG).contains(&counts.log_n)
            || counts.memory_cells > 1 << 24
            || counts.steps > u32::MAX as usize
            || counts.rom_len != program.prog.len()
            || counts.memory_cells != program.mem_size
            || counts.rom_digest != digest64_to_bytes(&program.prog_rom_digest_64)
        {
            return Err("wide trace dimensions or program mismatch".into());
        }
        let public = WidePublic {
            key: input.vk_auth,
            claim: input.claim,
            rom: program.prog_rom_digest_64,
            rom_len: program.prog.len(),
            mem_size: program.mem_size,
            sizes: [
                counts.log_n,
                counts.macros,
                counts.steps,
                counts.wit_scalars,
                counts.wit_ext5s,
            ],
        };
        Ok(Self {
            input,
            program,
            counts,
            public,
        })
    }

    pub fn execution(&self) -> &AkitaExecution {
        &self.counts
    }

    /// Rows arrive in the padded, four-bank indexing order. Consumers must
    /// discard all partial output on failure, including a final count mismatch.
    pub fn stream(
        &self,
        mut emit: impl FnMut(usize, &Row) -> Result<(), String>,
    ) -> Result<WideAirStats, String> {
        let n = &self.counts;
        let total = 1usize << (n.log_n - 2);
        let lut = total - XOR_LUT_MACRO_ROWS;
        let mut next = 0usize;
        let stats = stream_wide_micro_vm_air(
            &self.program.prog,
            &self.input.public_io(),
            &self.input.scalars,
            &self.input.ext,
            n.memory_cells,
            n.log_n,
            |g, row| {
                if g != next || g >= total {
                    return Err("wide AIR row sequence mismatch".into());
                }
                if (n.macros..lut).contains(&g) && row.iter().flatten().any(|&v| v != Val::ZERO) {
                    return Err(format!("nonzero padding at row {g}"));
                }
                next += 1;
                emit(g, row)
            },
        )?;
        if next != total
            || stats.total_macros != total
            || stats.lut_start != lut
            || stats.steps != n.steps
            || stats.macros != n.macros
            || stats.cpu_start.checked_add(stats.steps) != Some(n.macros)
            || stats.runtime_compressions != n.runtime_compressions
            || stats.coproc_events != n.coproc_events
            || stats.rom_digest != self.program.prog_rom_digest_64
        {
            return Err("wide AIR replay disagrees with counting run".into());
        }
        Ok(stats)
    }

    /// Host diagnostic only. The context can identify a prior commitment
    /// when replay is part of a larger CPU experiment.
    pub fn check(&self, context: &[u8]) -> Result<WideAirStats, String> {
        let seed = blake2b_simd::Params::new()
            .personal(b"ix/akita/row/v1\0")
            .to_state()
            .update(&self.pub_io_bytes())
            .update(context)
            .finalize();
        let mut words = seed
            .as_bytes()
            .chunks_exact(8)
            .map(|s| Val::from_u64(u64::from_le_bytes(s.try_into().unwrap())));
        let (alpha, beta) = (words.next().unwrap(), words.next().unwrap());
        if alpha == Val::ZERO || beta == Val::ZERO || beta == Val::ONE {
            return Err("degenerate diagnostic challenge".into());
        }
        let mut rows = Vec::with_capacity(TILE + PREV);
        let mut sum = Ratio::ZERO;
        let m = self.counts.log_n - 2;
        let total = 1usize << m;
        let stats = self.stream(|g, row| {
            rows.push(*row);
            if (g + 1).is_multiple_of(TILE) || g + 1 == total {
                let start = (g / TILE) * TILE;
                sum = sum.add(check_tile(start, &rows, m, alpha, beta)?);
                let keep = rows.len() - PREV;
                rows.copy_within(keep.., 0);
                rows.truncate(PREV);
            }
            Ok(())
        })?;
        sum.verify(&self.pub_io_bus_tuples(), alpha, beta)?;
        Ok(stats)
    }
}

impl AirSpec for WideInstance {
    fn pub_io_bytes(&self) -> Vec<u8> {
        self.public.pub_io_bytes()
    }

    fn pub_io_bus_tuples(&self) -> Vec<SignedBusTuple> {
        self.public.pub_io_bus_tuples()
    }

    fn eval_air_constraints(
        &self,
        z: &[Ext5],
        w: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        s: &[Ext5; AIR_SHIFT_EVALS],
        zeta: Ext5,
    ) -> Ext5 {
        self.public.eval_air_constraints(z, w, s, zeta)
    }

    fn eval_logup_leaves_folded(
        &self,
        z: &[Ext5],
        r: &[Ext5; 4],
        w: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        s: &[Ext5; AIR_SHIFT_EVALS],
        a: Ext5,
        b: Ext5,
    ) -> (Ext5, Ext5) {
        self.public.eval_logup_leaves_folded(z, r, w, s, a, b)
    }

    fn eval_macro_row_16_leaves_base(
        &self,
        g: usize,
        m: usize,
        w: &Row,
        s: &[Val; AIR_SHIFT_EVALS],
        a: Ext5,
        b: Ext5,
    ) -> (
        [Ext5; LOGUP_LEAVES_PER_MACRO],
        [Ext5; LOGUP_LEAVES_PER_MACRO],
    ) {
        self.public.eval_macro_row_16_leaves_base(g, m, w, s, a, b)
    }
}

impl AirSpec for WidePublic {
    fn pub_io_bytes(&self) -> Vec<u8> {
        let mut bytes = b"ix/akita/wide/v1".to_vec();
        for digest in [&self.key, &self.claim, &self.rom] {
            bytes.extend_from_slice(&digest64_to_bytes(digest));
        }
        for size in [self.rom_len, self.mem_size].into_iter().chain(self.sizes) {
            bytes.extend_from_slice(&(size as u64).to_le_bytes());
        }
        bytes
    }

    fn pub_io_bus_tuples(&self) -> Vec<SignedBusTuple> {
        let mut out = digest64_to_pub_io_tuples(0, &self.key);
        out.extend(digest64_to_pub_io_tuples(4, &self.claim));
        out.extend(micro_vm_boundary_tuples_wide(
            &self.rom,
            self.rom_len,
            self.mem_size,
        ));
        out
    }

    fn eval_air_constraints(
        &self,
        z: &[Ext5],
        w: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        s: &[Ext5; AIR_SHIFT_EVALS],
        zeta: Ext5,
    ) -> Ext5 {
        eval_core_air_constraints_wide(z, w, s, zeta)
    }

    fn eval_logup_leaves_folded(
        &self,
        z: &[Ext5],
        r: &[Ext5; 4],
        w: &[[Ext5; AIR_NUM_COLS]; AIR_BANKS],
        s: &[Ext5; AIR_SHIFT_EVALS],
        a: Ext5,
        b: Ext5,
    ) -> (Ext5, Ext5) {
        eval_core_logup_leaves_folded_wide(z, r, w, s, a, b)
    }

    fn eval_macro_row_16_leaves_base(
        &self,
        g: usize,
        m: usize,
        w: &Row,
        s: &[Val; AIR_SHIFT_EVALS],
        a: Ext5,
        b: Ext5,
    ) -> (
        [Ext5; LOGUP_LEAVES_PER_MACRO],
        [Ext5; LOGUP_LEAVES_PER_MACRO],
    ) {
        eval_core_16_logup_leaves_base_wide(g, m, w, s, a, b)
    }
}

#[derive(Clone, Copy)]
struct Ratio {
    n: Val,
    d: Val,
}

impl Ratio {
    const ZERO: Self = Self {
        n: Val::ZERO,
        d: Val::ONE,
    };
    fn add(self, other: Self) -> Self {
        Self {
            n: self.n * other.d + other.n * self.d,
            d: self.d * other.d,
        }
    }
    fn verify(self, boundary: &[SignedBusTuple], alpha: Val, beta: Val) -> Result<(), String> {
        let target =
            compute_pub_io_rational_sum(boundary, ext5_from_base(alpha), ext5_from_base(beta))
                .ok_or("zero public LogUp denominator")?;
        if self.d == Val::ZERO || ext5_from_base(self.n) != target * ext5_from_base(self.d) {
            return Err("wide AIR LogUp balance disagrees with public boundary".into());
        }
        Ok(())
    }
}

fn shifts(rows: &[Row], first: usize, g: usize) -> [Val; AIR_SHIFT_EVALS] {
    let mut s = [Val::ZERO; AIR_SHIFT_EVALS];
    if let Some((a, b, c, d)) = blake2b_pred_macro_rows(g) {
        s[..8].copy_from_slice(&rows[a - first][2][..8]);
        s[8..16].copy_from_slice(&rows[c - first][2][8..16]);
        s[16..24].copy_from_slice(&rows[b - first][3][..8]);
        s[24..32].copy_from_slice(&rows[d - first][3][8..16]);
        for (i, p) in [a, b, c, d].into_iter().enumerate() {
            s[32 + i] = rows[p - first][3][16];
            s[36 + i] = rows[p - first][3][17];
        }
    }
    s
}

// A tile begins at a multiple of four. The four preceding rows supply
// all cross-tile shifts, and are excluded from this tile's sum.
fn check_tile(
    start: usize,
    rows: &[Row],
    m: usize,
    alpha: Val,
    beta: Val,
) -> Result<Ratio, String> {
    let skip = if start == 0 { 0 } else { PREV };
    let first = start - skip;
    rows[skip..]
        .par_iter()
        .enumerate()
        .with_min_len(256)
        .try_fold(
            || Ratio::ZERO,
            |mut sum, (i, row)| {
                let g = start + i;
                let mut z = [Val::ZERO; MAX_LOG - 2];
                for (b, v) in z[..m].iter_mut().enumerate() {
                    *v = Val::from_u64(((g >> b) & 1) as u64);
                }
                let s = shifts(rows, first, g);
                if !check_core_air_constraints_wide(&z[..m], row, &s) {
                    return Err(format!("wide AIR constraint failure at macro-row {g}"));
                }
                let (ns, ds) = eval_core_16_logup_leaves_wide_gen(&z[..m], row, &s, alpha, beta);
                for (slot, (n, d)) in ns.into_iter().zip(ds).enumerate() {
                    if d == Val::ZERO {
                        return Err(format!("zero denominator at {g}, slot {slot}"));
                    }
                    if n != Val::ZERO {
                        sum = sum.add(Ratio { n, d });
                    }
                }
                Ok(sum)
            },
        )
        .try_reduce(|| Ratio::ZERO, |x, y| Ok(x.add(y)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gadgets::{TAG_XOR, load_macro_row_and_shift};

    fn fixed_public(machine: WideMachine) -> WidePublic {
        let (key, claim) = machine.pins().unwrap().public(&[0x35; 32]).unwrap();
        WidePublic {
            key,
            claim,
            rom: digest64_from_hex(HOP3_CDHZ25_PROG_ROM_DIGEST64_HEX),
            rom_len: 24_776,
            mem_size: 36_662,
            sizes: [24, 3_000_000, 2_000_000, 1_700_000, 300_000],
        }
    }

    #[test]
    fn fixed_statement_rebuilds_limb_order_and_binds_both_keys() {
        let a = WideMachine::FixedA.pins().unwrap();
        let c = WideMachine::FixedC.pins().unwrap();
        let digest = std::array::from_fn(|i| 0x80 + i as u8);
        let original = a.original(&digest);
        assert_eq!(a.output_digest(&original).unwrap(), digest);
        assert_eq!(&original[96..104], &[0x80, 0x81, 0x82, 0x83, 0, 0, 0, 0]);
        assert!(c.output_digest(&original).is_err());
        assert!(a.output_digest(&original[..159]).is_err());
        for pos in [0, 8, 16, 24, 32, 92, 100, 159] {
            let mut bad = original;
            bad[pos] ^= 1;
            assert!(a.output_digest(&bad).is_err(), "claim byte {pos}");
        }
        let mut fake = [0; 70];
        fake[..6].copy_from_slice(&[8, 0, 5, 0, 1, 0]);
        fake[6..].copy_from_slice(&a.embedded);
        assert!(WideMachine::FixedA.checked(&fake).is_err());
        assert!(WideMachine::FixedC.checked(&fake).is_err());
        assert_ne!(a.public(&digest).unwrap().0, c.public(&digest).unwrap().0);
        assert_ne!(a.public(&digest).unwrap().1, c.public(&digest).unwrap().1);
    }

    #[test]
    fn context_requires_the_expected_narrow_bus_rom_and_output() {
        let x = fixed_public(WideMachine::FixedC);
        let ctx = x.pub_io_bytes();
        let (public, params) = WidePublic::from_context(x.key, x.claim, &ctx).unwrap();
        assert_eq!(params.log_n, 24);
        let mut expected = digest64_to_pub_io_tuples(0, &x.key);
        expected.extend(digest64_to_pub_io_tuples(4, &x.claim));
        expected.extend(micro_vm_boundary_tuples_wide(&x.rom, 24_776, 36_662));
        assert_eq!(public.pub_io_bus_tuples(), expected);
        let a = fixed_public(WideMachine::FixedA);
        assert!(WidePublic::from_context(a.key, a.claim, &ctx).is_err());
        let (_, wrong) = WideMachine::FixedC
            .pins()
            .unwrap()
            .public(&[0x36; 32])
            .unwrap();
        assert!(WidePublic::from_context(x.key, wrong, &ctx).is_err());
        for pos in [0, 15, 16, 79, 80, 143, 144, 207, 208, 215, 216, 223] {
            let mut bad = ctx.clone();
            bad[pos] ^= 1;
            assert!(
                WidePublic::from_context(x.key, x.claim, &bad).is_err(),
                "byte {pos}"
            );
        }
        assert!(WidePublic::from_context(x.key, x.claim, &ctx[..263]).is_err());
        let mut extra = ctx;
        extra.push(0);
        assert!(WidePublic::from_context(x.key, x.claim, &extra).is_err());
    }

    #[test]
    fn context_counts_are_checked_before_arithmetic() {
        let x = fixed_public(WideMachine::FixedA);
        let valid = |sizes: [u64; 5]| {
            let mut ctx = x.pub_io_bytes();
            for (slot, value) in ctx[224..].chunks_exact_mut(8).zip(sizes) {
                slot.copy_from_slice(&value.to_le_bytes());
            }
            WidePublic::from_context(x.key, x.claim, &ctx).is_ok()
        };
        for log_n in [24, 26, 27] {
            let min = (1_u64 << (log_n - 3)) - 4096;
            let max = (1_u64 << (log_n - 2)).min((1_u64 << 30) / 40) - 4096;
            assert!(!valid([log_n, min, 1, 0, 0]));
            assert!(valid([log_n, min + 1, 1, 0, 1]));
            assert!(valid([log_n, max, max, max, 0]));
            assert!(!valid([log_n, max + 1, 1, 0, 0]));
        }
        for invalid in [
            [25, 5_000_000, 1, 1, 0],
            [u64::MAX, 3_000_000, 1, 0, 0],
            [24, u64::MAX, 1, 0, 0],
            [24, 3_000_000, 0, 0, 0],
            [24, 3_000_000, 3_000_001, 0, 0],
            [24, 3_000_000, 8, 4, 5],
            [24, 3_000_000, 8, 1, u64::MAX],
            [24, 3_000_000, 8, u64::MAX, 1],
        ] {
            assert!(!valid(invalid));
        }
    }

    #[test]
    fn public_spec_enforces_wide_air_and_rejects_wrong_air_sections() {
        let x = fixed_public(WideMachine::FixedC);
        let ctx = x.pub_io_bytes();
        let (spec, params) = WidePublic::from_context(x.key, x.claim, &ctx).unwrap();
        let mut row = [[Ext5::ZERO; AIR_NUM_COLS]; AIR_BANKS];
        let shift = [Ext5::ZERO; AIR_SHIFT_EVALS];
        let z = [Ext5::ZERO; 22];
        row[3][7] = Ext5::ONE;
        row[0][0] = ext5_from_base(Val::from_u64(1 << 16));
        row[0][3] = ext5_from_base(Val::from_u64(1 << 24));
        let beta = ext5_from_base(Val::from_u64(7));
        assert_eq!(
            spec.eval_air_constraints(&z, &row, &shift, beta),
            Ext5::ZERO
        );
        let hi = spec.eval_logup_leaves_folded(
            &z,
            &[Ext5::ONE; 4],
            &row,
            &shift,
            ext5_from_base(Val::from_u64(1_000_003)),
            beta,
        );
        assert_ne!(hi, (Ext5::ZERO, Ext5::ONE));
        row[3][18] = Ext5::ONE;
        assert_ne!(
            spec.eval_air_constraints(&z, &row, &shift, beta),
            Ext5::ZERO
        );

        let mut body = crate::HEADER_TRANSPARENT.to_vec();
        body.extend_from_slice(&[0; 64]);
        assert!(matches!(
            verify_air_external(&spec, &params, &[1; 8], &body),
            Err(crate::WireError::MerkleMismatch)
        ));
        assert!(verify_air_external(&spec, &params, &[0; 8], &body).is_err());
        body[..4].copy_from_slice(&crate::HEADER_ZK);
        assert!(matches!(
            verify_air_external(&spec, &params, &[0; 8], &body),
            Err(crate::WireError::InvalidHeader { .. })
        ));
    }

    #[test]
    fn predecessors_across_a_tile_match_materialized_shifts() {
        // Two tiles of eight rows, covering both permutations of b and d.
        let cols: Vec<Vec<_>> = (0..AIR_NUM_COLS)
            .map(|c| (0..64).map(|i| Val::from_u64(100 * c as u64 + i)).collect())
            .collect();
        let rows: Vec<_> = (0..16)
            .map(|g| load_macro_row_and_shift(&cols, g).0)
            .collect();
        for g in 0..16 {
            let first = if g < 8 { 0 } else { 4 };
            assert_eq!(
                shifts(&rows[first..], first, g),
                load_macro_row_and_shift(&cols, g).1
            );
        }
    }

    #[test]
    fn catches_changed_selector_and_wrong_boundary() {
        let mut rows = vec![[[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS]; 8];
        let a = Val::from_u64(1_000_003);
        let b = Val::from_u64(7);
        let lu = check_tile(0, &rows, 13, a, b).unwrap();
        lu.verify(&[], a, b).unwrap();
        let boundary = [(
            -1,
            vec![Val::from_u64(TAG_XOR), Val::ZERO, Val::ZERO, Val::ZERO],
        )];
        assert!(lu.verify(&boundary, a, b).is_err());
        rows[0][0][0] = Val::ONE;
        let lu = check_tile(0, &rows, 13, a, b).unwrap();
        lu.verify(&boundary, a, b).unwrap();
        assert!(lu.verify(&[], a, b).is_err());
        rows[7][3][18] = Val::ONE;
        assert!(check_tile(0, &rows, 13, a, b).is_err());
    }

    #[test]
    fn zero_denominator_rejected_even_at_zero_multiplicity() {
        let rows = [[[Val::ZERO; AIR_NUM_COLS]; AIR_BANKS]; 4];
        // First LUT slot at g=0 contributes the tuple (XOR,0,0,0).
        let err = check_tile(0, &rows, 13, Val::from_u64(TAG_XOR), Val::from_u64(7));
        assert!(matches!(err,Err(msg) if msg.contains("zero denominator")));
    }
}
