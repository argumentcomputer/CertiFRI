import Cryptix.CertiFRI.P3.GoldilocksExt5
import Cryptix.CertiFRI.Stark.Logup
import Cryptix.CertiWHIR.Multilinear

/-!
# `Ext5ArithChip`, Global `4`-Row Banked Selectors, and Frozen `LogUp-GKR` Bus Schema

Pure Mathlib-free executable AIR specification matching `whir-d2-interface-spec.md` §1.2 & §2:

* **Global `4`-row LSB-banked (`(b_0, b_1)`) `20`-column macro-row (`C = 20`, `80` slots):**
  - Bank 3, Cols `16..19` hold `(s_G, s_B, s_E, step_id)`.
  - Global selector constraints `G1..G4` (degree `≤ 2`) enforce mutual exclusion of
    `(s_G, s_B, s_E)` and define `s_T := 1 - s_G - s_B - s_E ∈ {0, 1}`.
* **`Ext5ArithChip` (`s_E = 1`):**
  - 3 parallel `GoldilocksExt5 = Fp[X] / (X^5 - 3)` FMAs (`out_k = a_k * b_k + d_k`)
    in Banks `0, 1, 2` (cols `0..4`, `5..9`, `10..14`, `15..19`).
  - Bank 3 control slots: `bus_en[0..2]` (cols `0..2`), `tag_a[0..2]` (`3..5`),
    `tag_b[0..2]` (`6..8`), `tag_d[0..2]` (`9..11`), `tag_out[0..2]` (`12..14`),
    `chain_mode` (`15`), `(s_G, s_B, s_E, op_id)` (`16..19`).
  - Strict polynomial degree `≤ 3`.
  - 14-mul split-Karatsuba `quintMul` in `Ext5[Y] / (Y^5 - 3)` (matching
    `BatchVerifierV7.lean::quint_mul` and `Cryptix.CertiFRI.Stark.coordMul`),
    field inversion gadget (`a * b = 1`), and canonical Goldilocks `< p` check
    `lo32 * (1 - ((2^32 - 1) - hi32) * inv_diff) = 0`.
* **12 Frozen `LogUp-GKR` Bus Tags (`TAG_XOR = 1 .. TAG_V7_SHARD = 12`):**
  - Fingerprint `fp(tag, v_0, ..., v_{r-1}) = tag + ∑_{i=0}^{r-1} beta_bus^{i+1} * v_i`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Ext5Air

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3

/-! ## 1. Frozen `12` `LogUp-GKR` Bus Tags (`whir-d2-interface-spec.md` §2.2) -/

/-- Byte-XOR lookup: `(1, u, v, u ^ v)`. -/
def tagXor      : Nat := 1
/-- 4-way `add3` carry lookup in `{0, 1, 2}^4`: `(2, c_lo1, c_hi1, c_lo3, c_hi3)`. -/
def tagCarry4   : Nat := 2
/-- `BLAKE2b` `G`-call message pair: `(3, step_id, lane, x_lo, x_hi, y_lo, y_hi)`. -/
def tagMsgPair  : Nat := 3
/-- `BLAKE2b` compression input: `(4, comp_id, lane, half, w_lo, w_hi, t_lo, f0)`. -/
def tagB2In     : Nat := 4
/-- `BLAKE2b` feed-forward carry from `B2Init` to `B2Fin`: `(5, comp_id, lane, half, w_lo, w_hi)`. -/
def tagB2HCarry : Nat := 5
/-- `BLAKE2b` compression output: `(6, comp_id, lane, o0_lo, o0_hi, o4_lo, o4_hi)`. -/
def tagB2Out    : Nat := 6
/-- `Ext5ArithChip` register bus: `(7, reg_id, c0, c1, c2, c3, c4)`. -/
def tagExt5Bus  : Nat := 7
/-- Byte stream ↔ 64-bit word packing: `(8, word_id, lo32, hi32, canon)`. -/
def tagU64Pack  : Nat := 8
/-- Public statement binding (`innerVkDigest64`, `claimDigest64`, `hop3VkDigest64`): `(9, io_idx, v0..3)`. -/
def tagPubIo    : Nat := 9
/-- `Hop 3` compiled-in pinned circuit DAG node: `(10, circ_id, node_id, op, arg0, arg1)`. -/
def tagV7Circ   : Nat := 10
/-- `Hop 4` WHIR coset-fold ↔ Merkle-leaf bus: `(11, round, qry_idx, leaf_idx, x_base, fv0..4)`. -/
def tagWhirQry  : Nat := 11
/-- `Hop 3` cross-shard LogUp residual & `z0` pinning: `(12, shard_id, acc_kind, v0..4)`. -/
def tagV7Shard      : Nat := 12
/-- `CoreChipAir` v2 `s_CPU` acyclic execution state: `(13, step, pc, r0..3, e0..4)`. -/
def tagCpuExec      : Nat := 13
/-- `CoreChipAir` v2 authenticated read-only program ROM: `(14, pc, op, a0, a1, a2, imm)`. -/
def tagRom          : Nat := 14
/-- `CoreChipAir` v2 5-`Fp` offline RAM cell: `(15, addr, ts, v0..4)`. -/
def tagMem          : Nat := 15
/-- `CoreChipAir` v2 acyclic RAM init/drain chain: `(16, addr)` (`0 -> MEM_SIZE`). -/
def tagMemInit      : Nat := 16
/-- `CoreChipAir` v2 acyclic ROM PC chain: `(17, pc)` (`0 -> L`). -/
def tagRomChain     : Nat := 17
/-- `CoreChipAir` v2 ROM block-to-instruction binding: `(18, h_blk, blk_idx)`. -/
def tagRomBlkAuth   : Nat := 18
/-- `CoreChipAir` v2 ROM block `BLAKE2b` hash chain: `(19, h_cur, blk_idx, f0)` (`#1238`). -/
def tagRomHashChain : Nat := 19
/-- `CoreChipAir` v2 CPU-to-`d_chain` `BLAKE2b` call: `(20, call_id, h_cur, t_lo, f0, is_first, dom_or_hprev)`. -/
def tagB2Call       : Nat := 20
/-- `CoreChipAir` v2 CPU-to-`d_merkle` 2-to-1 node call: `(21, call_id, h_node, h_left, h_right, is_v7)`. -/
def tagB2MerkleCall : Nat := 21
/-- `CoreChipAir` v2 CPU-to-`d_pack`/`d_chain` pack/split call: `(22, call_id, mode, in0, in1, out0, out1, extra)`. -/
def tagPackCall     : Nat := 22
/-- `WhirVerAir` (`§8`) acyclic FSM execution chain: `(23, step, st, idx, j, a0, a1, e0..4, y0..4)`. -/
def tagFsmExec      : Nat := 23
/-- `WhirVerAir` (`§8`) declarative phase schedule LUT (`PhaseProgLut(1024)`): `(24, st, op, p0, p1, p2, nxt)`. -/
def tagPhaseCfg     : Nat := 24
/-- `WhirVerAir` (`§8`) authenticated straight-line SSA `Ext5` FMA/Inv op: `(25, tag_a, tag_b, tag_d, tag_o)`. -/
def tagDagOp        : Nat := 25

/-- Terminal sentinel PC emitted ONLY by `HALT_ACCEPT` (`op = 9`) when `r0 == 1`. -/
def pcHaltSentinel  : Nat := 0xFFFF

/-- Terminal sentinel state ID emitted ONLY by `OP_FSM_HALT_ACCEPT` (`op = 17`) when `a0 == 1`. -/
def fsmHaltSentinel : Nat := pcHaltSentinel

/-- Sentinel `tag_d = 0xFFFF` in `TAG_DAG_OP` denoting `Ext5` inversion (`a * b = 1`). -/
def dagInvSentinel  : Nat := 0xFFFF

/-- Fixed `TAG_PUB_IO` base index reserved EXCLUSIVELY for `d_pub` (`progRomDigest64` at
`0x10000..0x10003` and `(L / 8 - 1, 0, 0, 0)` at `0x10004`). Disjoint from all statement
`TAG_PUB_IO` indices `0..11`, preventing any `d_pub` overlap with `innerVk`/`claim`/`hop3Vk`. -/
def romIoBaseFixed  : Nat := 0x10000

/-- All 22 frozen `CoreChipAir` v2 bus tags in canonical order. -/
def allBusTags : List Nat :=
  [tagXor, tagCarry4, tagMsgPair, tagB2In, tagB2HCarry, tagB2Out,
   tagExt5Bus, tagU64Pack, tagPubIo, tagV7Circ, tagWhirQry, tagV7Shard,
   tagCpuExec, tagRom, tagMem, tagMemInit, tagRomChain, tagRomBlkAuth,
   tagRomHashChain, tagB2Call, tagB2MerkleCall, tagPackCall]

/-- All 25 frozen `WhirVerAir` (`§8`) bus tags in canonical order (`1..25`). -/
def allWhirVerBusTags : List Nat :=
  allBusTags ++ [tagFsmExec, tagPhaseCfg, tagDagOp]

/-- Embed a small natural number into `GoldilocksExt5`. -/
@[inline] def ext5OfNat (n : Nat) : GoldilocksExt5 :=
  GoldilocksExt5.embed (Goldilocks.ofNat n)

/-- Helper loop for `busFingerprint` (structurally recursive on `List` for clean `rfl` proofs). -/
def busFingerprintGo (betaBus : GoldilocksExt5) :
    List GoldilocksExt5 → GoldilocksExt5 → GoldilocksExt5 → GoldilocksExt5
  | [], acc, _ => acc
  | v :: rest, acc, pow => busFingerprintGo betaBus rest (acc.add (pow.mul v)) (pow.mul betaBus)

/-- Canonical `LogUp-GKR` bus tuple fingerprint under `betaBus ∈ GoldilocksExt5`:
`fp(tag, v_0, ..., v_{r-1}) = tag + ∑_{i=0}^{r-1} betaBus^{i+1} * v_i`. -/
def busFingerprint (betaBus : GoldilocksExt5) (tag : Nat) (vals : List GoldilocksExt5) :
    GoldilocksExt5 :=
  busFingerprintGo betaBus vals (ext5OfNat tag) betaBus

/-- Base-field specialization of `busFingerprint` (embeds every base element into `GoldilocksExt5`). -/
def busFingerprintBase (betaBus : GoldilocksExt5) (tag : Nat) (vals : List Goldilocks) :
    GoldilocksExt5 :=
  busFingerprint betaBus tag (vals.map GoldilocksExt5.embed)

/-- A single rational LogUp interaction `(mult, fp)` representing `mult / (alpha - fp)`. -/
structure BusInteraction (EF : Type) where
  mult : EF
  fp   : EF
  deriving DecidableEq, Repr, Inhabited

/-- Combine 1 lookup `(m0 / (α - f0))` into a rational leaf `(N, D)`. -/
@[inline] def leafOfOne (alpha : GoldilocksExt5) (i0 : BusInteraction GoldilocksExt5) :
    GoldilocksExt5 × GoldilocksExt5 :=
  (i0.mult, alpha.sub i0.fp)

/-- Combine 2 lookups `(m0 / (α - f0) + m1 / (α - f1))` into a rational leaf `(N, D)`:
`N = m0 * d1 + m1 * d0`, `D = d0 * d1`. -/
@[inline] def leafOfTwo (alpha : GoldilocksExt5)
    (i0 i1 : BusInteraction GoldilocksExt5) : GoldilocksExt5 × GoldilocksExt5 :=
  let d0 := alpha.sub i0.fp
  let d1 := alpha.sub i1.fp
  ((i0.mult.mul d1).add (i1.mult.mul d0), d0.mul d1)

/-- Combine 3 lookups `(m0 / d0 + m1 / d1 + m2 / d2)` into a rational leaf `(N, D)`:
`N = m0 * d1 * d2 + m1 * d0 * d2 + m2 * d0 * d1`, `D = d0 * d1 * d2`. -/
@[inline] def leafOfThree (alpha : GoldilocksExt5)
    (i0 i1 i2 : BusInteraction GoldilocksExt5) : GoldilocksExt5 × GoldilocksExt5 :=
  let d0 := alpha.sub i0.fp
  let d1 := alpha.sub i1.fp
  let d2 := alpha.sub i2.fp
  let d12 := d1.mul d2
  let d02 := d0.mul d2
  let d01 := d0.mul d1
  let num := ((i0.mult.mul d12).add (i1.mult.mul d02)).add (i2.mult.mul d01)
  (num, d01.mul d2)

/-- Empty rational LogUp leaf `(0, 1)`. -/
@[inline] def emptyLeaf : GoldilocksExt5 × GoldilocksExt5 :=
  (GoldilocksExt5.zero, GoldilocksExt5.one)

/-- `4`-ary GKR fractional-addition gate combining 4 child fractions `(n0/d0 + n1/d1 + n2/d2 + n3/d3)`
with linear challenge `lam` (`whir-d2-interface-spec.md` §4.3):
`(n0*d1*d2*d3 + n1*d0*d2*d3 + n2*d0*d1*d3 + n3*d0*d1*d2) + lam * (d0*d1*d2*d3)`. -/
def gate4Ary (n0 n1 n2 n3 d0 d1 d2 d3 lam : GoldilocksExt5) : GoldilocksExt5 :=
  let d01 := d0.mul d1
  let d23 := d2.mul d3
  let dAll := d01.mul d23
  let num :=
    (((n0.mul d1).add (n1.mul d0)).mul d23).add
    (((n2.mul d3).add (n3.mul d2)).mul d01)
  num.add (lam.mul dAll)

/-- Bilinear fold of 4 elements `[v0, v1, v2, v3]` at `(b0, b1)` (LSB-first: `b0` folds
`(v0, v1)` and `(v2, v3)`, then `b1` folds the resulting pair). -/
@[inline] def foldQuad (v0 v1 v2 v3 b0 b1 : GoldilocksExt5) : GoldilocksExt5 :=
  let lo := Cryptix.CertiWHIR.foldPair b0 v0 v1
  let hi := Cryptix.CertiWHIR.foldPair b0 v2 v3
  Cryptix.CertiWHIR.foldPair b1 lo hi

/-! ## 2. Global `4`-Row LSB-Banked `20`-Column Macro-Row Schema -/

/-- A single `4`-row LSB-banked `20`-column macro-row (`80` slots indexed by `(bank, col)`). -/
abbrev MacroRow (EF : Type) := Fin 4 → Fin 20 → EF

/-- Construct a `MacroRow` from a flat `80`-element array (`slot = 20 * bank + col`). -/
def macroRowOfArray {EF : Type} [Inhabited EF] (arr : Array EF) : Option (MacroRow EF) :=
  if arr.size == 80 then
    some fun b c => arr[20 * b.val + c.val]!
  else
    none

/-- Flatten a `MacroRow` into an `80`-element array in bank-major order (`20 * bank + col`). -/
def macroRowToArray {EF : Type} (w : MacroRow EF) : Array EF :=
  Array.ofFn (n := 80) fun i =>
    w ⟨i.val / 20, by omega⟩ ⟨i.val % 20, Nat.mod_lt _ (by decide)⟩

/-- Embed a base-field `MacroRow Goldilocks` into `MacroRow GoldilocksExt5`. -/
def embedMacroRow (w : MacroRow Goldilocks) : MacroRow GoldilocksExt5 :=
  fun b c => GoldilocksExt5.embed (w b c)

section GlobalSelectors

variable {EF : Type} [FieldOps EF]

/-- Global `BLAKE2b` `G`-call selector (`Bank 3, Col 16`, flat slot `76`). -/
@[inline] def selG (w : MacroRow EF) : EF := w 3 16
/-- Global `BLAKE2b` `B2Init` selector (`Bank 3, Col 17`, flat slot `77`, even `h_0 = 0`). -/
@[inline] def selBInit (w : MacroRow EF) : EF := w 3 17
/-- Global `Ext5ArithChip` selector (`Bank 3, Col 18`, flat slot `78`). -/
@[inline] def selE (w : MacroRow EF) : EF := w 3 18
/-- Global `BLAKE2b` `B2Fin` selector (`Bank 3, Col 19`, flat slot `79`, odd `h_0 = 1`). -/
@[inline] def selBFin (w : MacroRow EF) : EF := w 3 19
/-- Derived table / schedule / driver selector `s_T := 1 - s_G - s_B_init - s_E - s_B_fin` (degree `1`). -/
@[inline] def selT (w : MacroRow EF) : EF :=
  (((1 : EF) - selG w) - selBInit w) - selE w - selBFin w

/-- Derived `CoreChipAir` v2 table / VM / driver selector `s_T_core := 1 - s_G - s_B_init - s_B_fin`
(Helium QC P2-1: dead/unauthenticated `s_E` (`W[3][18]`) is removed from `CoreChipAir` v2 and pinned to `0`,
matching `gadgets.rs:593-604` & `:1104-1108`). -/
@[inline] def selTCore (w : MacroRow EF) : EF :=
  ((1 : EF) - selG w) - selBInit w - selBFin w

/-- Global selector constraints `(G1..G5)` (`whir-d2-interface-spec.md` §1.2 & §8, degree `≤ 2`,
used by `WhirVerAir` where `s_E` is authenticated via `TAG_DAG_OP`):
- `G1`: `s_G * (s_G - 1) = 0`
- `G2`: `s_B_init * (s_B_init - 1) = 0`
- `G3`: `s_E * (s_E - 1) = 0`
- `G4`: `s_B_fin * (s_B_fin - 1) = 0`
- `G5`: `(s_G + s_B_init + s_E + s_B_fin) * (s_G + s_B_init + s_E + s_B_fin - 1) = 0`. -/
def globalSelectorResiduals (w : MacroRow EF) : List EF :=
  let sG := selG w
  let sBI := selBInit w
  let sE := selE w
  let sBF := selBFin w
  let sSum := sG + sBI + sE + sBF
  [ sG * (sG - 1),
    sBI * (sBI - 1),
    sE * (sE - 1),
    sBF * (sBF - 1),
    sSum * (sSum - 1) ]

/-- `CoreChipAir` v2 global selector constraints (`gadgets.rs:593-604`, Helium QC P2-1):
pins dead `W[3][18]` (`s_E`) identically to `0` and enforces mutual exclusion of `(s_G, s_B_init, s_B_fin)`:
- `s_G * (s_G - 1) = 0`, `s_B_init * (s_B_init - 1) = 0`, `W[3][18] = 0`,
- `s_B_fin * (s_B_fin - 1) = 0`, `(s_G + s_B_init + s_B_fin) * (s_G + s_B_init + s_B_fin - 1) = 0`. -/
def coreGlobalSelectorResiduals (w : MacroRow EF) : List EF :=
  let sG := selG w
  let sBI := selBInit w
  let sBF := selBFin w
  let sTop := sG + sBI + sBF
  [ sG * (sG - 1),
    sBI * (sBI - 1),
    w 3 18,
    sBF * (sBF - 1),
    sTop * (sTop - 1) ]

/-- Flat 1-level one-hot `s_T` sub-selectors in `Bank 3, Cols 3..15` (`whir-d2-interface-spec.md` §7.1):
- `0`: `s_CpuAlu` (`W[3][3]`, `op = 0..9`),
- `1`: `s_CpuMemExt` (`W[3][4]`, `op = 10..17`),
- `2`: `s_CpuIo` (`W[3][5]`, `op = 18..25`),
- `3`: `s_Rom` (`W[3][6]`),
- `4`: `s_Mem` (`W[3][7]`),
- `5..8`: `s_M0..s_M3` (`W[3][8..11]`),
- `9`: `d_merkle` (`W[3][12]`),
- `10`: `d_pack` (`W[3][13]`),
- `11`: `d_chain` (`W[3][14]`),
- `12`: `d_pub` (`W[3][15]`, restricted ONLY to `progRomDigest64`). -/
@[inline] def selTSub (w : MacroRow EF) (k : Fin 13) : EF :=
  w 3 ⟨3 + k.val, by omega⟩

/-- Sum of all 13 flat `s_T` sub-selectors `∑_{k=3}^{15} W[3][k]`. -/
@[inline] def selTSubSum (w : MacroRow EF) : EF :=
  w 3 3 + w 3 4 + w 3 5 + w 3 6 + w 3 7 +
  w 3 8 + w 3 9 + w 3 10 + w 3 11 + w 3 12 + w 3 13 + w 3 14 + w 3 15

/-- Derived `s_Lut` sub-selector `s_Lut_sub := 1 - ∑_{k=3}^{15} W[3][k]` (degree `1`; active iff
`s_T = 1` and all 13 `s_T` sub-selectors are `0`). -/
@[inline] def selSubLut (w : MacroRow EF) : EF :=
  (1 : EF) - selTSubSum w

/-- Flat 1-level one-hot constraints on all 13 `s_T` sub-selectors (all degree `≤ 3`):
- `s_T * sub_k * (sub_k - 1) = 0` for `k = 0..12`
- `s_T * (∑ sub_k) * (∑ sub_k - 1) = 0`. -/
def sTSubSelectorResiduals (w : MacroRow EF) : List EF :=
  let sT := selT w
  let sSum := selTSubSum w
  let bools := (List.finRange 13).map fun k =>
    let sk := selTSub w k
    sT * sk * (sk - 1)
  (sT * sSum * (sSum - 1)) :: bools

/-- Flat 1-level one-hot `WhirVerAir` (`§8`) `s_T` sub-selectors in `Bank 3, Cols 2..15`
(exact match to `whir_ver_air.rs::eval_whir_ver_air_constraints_gen`):
- `0`: `s_FsmMathA` (`W[3][2]`, `op = 0..6`),
- `1`: `s_FsmMerkle` (`W[3][3]`, `op = 12..18`),
- `2`: `s_FsmMathB` (`W[3][4]`, `op = 7..11`),
- `3`: `s_FsmCh` (`W[3][5]`, `op = 19..38`),
- `4`: `s_DagAuth` (`W[3][6]`),
- `5`: `s_Mem` (`W[3][7]`),
- `6..9`: `s_M0..s_M3` (`W[3][8..11]`),
- `10`: `d_merkle` (`W[3][12]`),
- `11`: `d_pack` (`W[3][13]`),
- `12`: `d_chain` (`W[3][14]`),
- `13`: `d_pub` (`W[3][15]`, restricted ONLY to `innerDagDigest64`). -/
@[inline] def selWhirVerSub (w : MacroRow EF) (k : Fin 14) : EF :=
  w 3 ⟨2 + k.val, by omega⟩

/-- Sum of all 14 flat `WhirVerAir` `s_T` sub-selectors `∑_{k=2}^{15} W[3][k]`. -/
@[inline] def selWhirVerSubSum (w : MacroRow EF) : EF :=
  w 3 2 + w 3 3 + w 3 4 + w 3 5 + w 3 6 + w 3 7 +
  w 3 8 + w 3 9 + w 3 10 + w 3 11 + w 3 12 + w 3 13 + w 3 14 + w 3 15

/-- Derived `WhirVerAir` `s_Lut` sub-selector `1 - ∑_{k=2}^{15} W[3][k]` (degree `1`). -/
@[inline] def selWhirVerLut (w : MacroRow EF) : EF :=
  (1 : EF) - selWhirVerSubSum w

/-- Flat 1-level one-hot constraints on all 14 `WhirVerAir` `s_T` sub-selectors (all degree `≤ 3`):
- `s_T * sub_k * (sub_k - 1) = 0` for `k = 0..13`
- `s_T * (∑ sub_k) * (∑ sub_k - 1) = 0`. -/
def whirVerSubSelectorResiduals (w : MacroRow EF) : List EF :=
  let sT := selT w
  let sSum := selWhirVerSubSum w
  let bools := (List.finRange 14).map fun k =>
    let sk := selWhirVerSub w k
    sT * sk * (sk - 1)
  bools ++ [sT * sSum * (sSum - 1)]

end GlobalSelectors

/-! ## 3. `Ext5ArithChip` Row Layout & Degree `≤ 3` Polynomial Constraints (`§2.1`) -/

section Ext5Chip

variable {EF : Type} [FieldOps EF]

/-- Operand `a_k[r]` (`Bank k, Cols 0..4`) for `k : Fin 3`, `r : Fin 5`. -/
@[inline] def ext5A (w : MacroRow EF) (k : Fin 3) (r : Fin 5) : EF :=
  w ⟨k.val, by omega⟩ ⟨r.val, by omega⟩

/-- Operand `b_k[r]` (`Bank k, Cols 5..9`) for `k : Fin 3`, `r : Fin 5`. -/
@[inline] def ext5B (w : MacroRow EF) (k : Fin 3) (r : Fin 5) : EF :=
  w ⟨k.val, by omega⟩ ⟨5 + r.val, by omega⟩

/-- Operand `d_k[r]` (`Bank k, Cols 10..14`) for `k : Fin 3`, `r : Fin 5`. -/
@[inline] def ext5D (w : MacroRow EF) (k : Fin 3) (r : Fin 5) : EF :=
  w ⟨k.val, by omega⟩ ⟨10 + r.val, by omega⟩

/-- Output `out_k[r]` (`Bank k, Cols 15..19`) for `k : Fin 3`, `r : Fin 5`. -/
@[inline] def ext5Out (w : MacroRow EF) (k : Fin 3) (r : Fin 5) : EF :=
  w ⟨k.val, by omega⟩ ⟨15 + r.val, by omega⟩

/-- Bus enable flag `bus_en[k]` (`Bank 3, Cols 0..2`). -/
@[inline] def ext5BusEn (w : MacroRow EF) (k : Fin 3) : EF :=
  w 3 ⟨k.val, by omega⟩

/-- Register tag `tag_a[k]` (`Bank 3, Cols 3..5`). -/
@[inline] def ext5TagA (w : MacroRow EF) (k : Fin 3) : EF :=
  w 3 ⟨3 + k.val, by omega⟩

/-- Register tag `tag_b[k]` (`Bank 3, Cols 6..8`). -/
@[inline] def ext5TagB (w : MacroRow EF) (k : Fin 3) : EF :=
  w 3 ⟨6 + k.val, by omega⟩

/-- Register tag `tag_d[k]` (`Bank 3, Cols 9..11`). -/
@[inline] def ext5TagD (w : MacroRow EF) (k : Fin 3) : EF :=
  w 3 ⟨9 + k.val, by omega⟩

/-- Register tag `tag_out[k]` (`Bank 3, Cols 12..14`). -/
@[inline] def ext5TagOut (w : MacroRow EF) (k : Fin 3) : EF :=
  w 3 ⟨12 + k.val, by omega⟩

/-- Intra-row chaining mode flag (`Bank 3, Col 15`). -/
@[inline] def ext5ChainMode (w : MacroRow EF) : EF :=
  w 3 15

/-- `WhirVerAir` (`§8`) `s_E` inversion mode flag (`Bank 3, Col 15`, `inv_mode ∈ {0, 1}`). -/
@[inline] def ext5InvMode (w : MacroRow EF) : EF :=
  w 3 15

/-- Scalar `3` in `EF` (the binomial non-residue of `Fp[X] / (X^5 - 3)`). -/
@[inline] def threeF : EF := (1 : EF) + (1 : EF) + (1 : EF)

/-- The 5 coordinate residuals of one `GoldilocksExt5` FMA gate
`s_E * (out[r] - (d[r] + (a * b)[r]))` in `Fp[X] / (X^5 - 3)` (strict degree `≤ 3`). -/
def ext5FmaBankResiduals (sE : EF) (a b d out : Fin 5 → EF) : List EF :=
  let w3 : EF := threeF
  let p0 := d 0 + a 0 * b 0 + w3 * (a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1)
  let p1 := d 1 + a 0 * b 1 + a 1 * b 0 + w3 * (a 2 * b 4 + a 3 * b 3 + a 4 * b 2)
  let p2 := d 2 + a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + w3 * (a 3 * b 4 + a 4 * b 3)
  let p3 := d 3 + a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 + w3 * (a 4 * b 4)
  let p4 := d 4 + a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0
  [ sE * (out 0 - p0),
    sE * (out 1 - p1),
    sE * (out 2 - p2),
    sE * (out 3 - p3),
    sE * (out 4 - p4) ]

/-- Complete `Ext5ArithChip` algebraic constraint residuals for one macro-row
(32 polynomials, ALL strict degree `≤ 3`!):
- 15 FMA residuals (3 banks × 5 coordinates)
- 7 Boolean / gating control constraints (`bus_en[k] * (bus_en[k] - 1) = 0`,
  `bus_en[k] * (1 - s_E) = 0` so `bus_en[k]` is strictly degree 1 and vanishes whenever `s_E = 0`,
  and `s_E * chain_mode * (chain_mode - 1) = 0`)
- 10 intra-row chaining residuals (`a_1 = out_0`, `a_2 = out_1` when `chain_mode = 1`). -/
def ext5ArithResiduals (w : MacroRow EF) : List EF :=
  let sE := selE w
  let fma0 := ext5FmaBankResiduals sE (ext5A w 0) (ext5B w 0) (ext5D w 0) (ext5Out w 0)
  let fma1 := ext5FmaBankResiduals sE (ext5A w 1) (ext5B w 1) (ext5D w 1) (ext5Out w 1)
  let fma2 := ext5FmaBankResiduals sE (ext5A w 2) (ext5B w 2) (ext5D w 2) (ext5Out w 2)
  let en0 := ext5BusEn w 0
  let en1 := ext5BusEn w 1
  let en2 := ext5BusEn w 2
  let cm  := ext5ChainMode w
  let oneMinusE := (1 : EF) - sE
  let ctrl :=
    [ en0 * (en0 - 1),
      en1 * (en1 - 1),
      en2 * (en2 - 1),
      en0 * oneMinusE,
      en1 * oneMinusE,
      en2 * oneMinusE,
      sE * cm * (cm - 1) ]
  let chain01 := (List.finRange 5).map fun r => sE * cm * (ext5A w 1 r - ext5Out w 0 r)
  let chain12 := (List.finRange 5).map fun r => sE * cm * (ext5A w 2 r - ext5Out w 1 r)
  fma0 ++ fma1 ++ fma2 ++ ctrl ++ chain01 ++ chain12

/-- `WhirVerAir` (`§8`) `s_E = 1` algebraic constraint residuals (`whir_ver_air.rs` lines 348–361,
strict degree `≤ 3` everywhere):
- 15 FMA residuals across Banks `0..2`,
- `s_E * inv_mode * (inv_mode - 1) = 0`,
- when `inv_mode = 1`: Bank `0` enforces `d_0 = 0` and `out_0 = [1, 0, 0, 0, 0]` (`a_0 * b_0 = 1`). -/
def ext5DagResiduals (w : MacroRow EF) : List EF :=
  let sE := selE w
  let fma0 := ext5FmaBankResiduals sE (ext5A w 0) (ext5B w 0) (ext5D w 0) (ext5Out w 0)
  let fma1 := ext5FmaBankResiduals sE (ext5A w 1) (ext5B w 1) (ext5D w 1) (ext5Out w 1)
  let fma2 := ext5FmaBankResiduals sE (ext5A w 2) (ext5B w 2) (ext5D w 2) (ext5Out w 2)
  let invM := ext5InvMode w
  let invBool := [sE * invM * (invM - 1)]
  let invZeroD := (List.finRange 5).flatMap fun r =>
    let expO : EF := if r.val == 0 then (1 : EF) else (0 : EF)
    [sE * invM * ext5D w 0 r, sE * invM * (ext5Out w 0 r - expO)]
  fma0 ++ fma1 ++ fma2 ++ invBool ++ invZeroD

end Ext5Chip

/-- Read a `GoldilocksExt5` element from 5 base-field coordinates of a base-field macro-row. -/
@[inline] def ext5OfCoords (f : Fin 5 → Goldilocks) : GoldilocksExt5 :=
  ⟨f 0, f 1, f 2, f 3, f 4⟩

/-- The `12` `TAG_EXT5_BUS` interactions emitted by an `Ext5ArithChip` macro-row
(`m = ±bus_en[k]` strictly degree 1 since `bus_en[k] * (1 - s_E) = 0` forces `bus_en[k] = 0`
outside `s_E = 1`!): for each bank `k ∈ {0, 1, 2}`, `+bus_en[k]` on `a_k, b_k, d_k` and
`-bus_en[k]` on `out_k`. -/
def ext5BusInteractions (betaBus : GoldilocksExt5) (w : MacroRow GoldilocksExt5) :
    List (BusInteraction GoldilocksExt5) :=
  (List.finRange 3).flatMap fun k =>
    let mPos := ext5BusEn w k
    let mNeg := mPos.neg
    let fpA   := busFingerprint betaBus tagExt5Bus
      [ext5TagA w k, ext5A w k 0, ext5A w k 1, ext5A w k 2, ext5A w k 3, ext5A w k 4]
    let fpB   := busFingerprint betaBus tagExt5Bus
      [ext5TagB w k, ext5B w k 0, ext5B w k 1, ext5B w k 2, ext5B w k 3, ext5B w k 4]
    let fpD   := busFingerprint betaBus tagExt5Bus
      [ext5TagD w k, ext5D w k 0, ext5D w k 1, ext5D w k 2, ext5D w k 3, ext5D w k 4]
    let fpOut := busFingerprint betaBus tagExt5Bus
      [ext5TagOut w k, ext5Out w k 0, ext5Out w k 1, ext5Out w k 2, ext5Out w k 3, ext5Out w k 4]
    [ ⟨mPos, fpA⟩, ⟨mPos, fpB⟩, ⟨mPos, fpD⟩, ⟨mNeg, fpOut⟩ ]

/-- The `6` pairs of `TAG_EXT5_BUS` LogUp leaves (slots `0..5` of `s_E = 1`'s `16`-leaf layout,
`whir-d2-interface-spec.md` §2.2): `12` interactions (`2`/leaf, strictly `deg_W(N) ≤ 2, deg_W(D) ≤ 2`
before `s_E` multiplexing). -/
def ext5BusLeaves (alphaLu betaBus : GoldilocksExt5) (w : MacroRow GoldilocksExt5) :
    Array (GoldilocksExt5 × GoldilocksExt5) :=
  let m0 := ext5BusEn w 0
  let m1 := ext5BusEn w 1
  let m2 := ext5BusEn w 2
  let fpA (k : Fin 3) := busFingerprint betaBus tagExt5Bus
    [ext5TagA w k, ext5A w k 0, ext5A w k 1, ext5A w k 2, ext5A w k 3, ext5A w k 4]
  let fpB (k : Fin 3) := busFingerprint betaBus tagExt5Bus
    [ext5TagB w k, ext5B w k 0, ext5B w k 1, ext5B w k 2, ext5B w k 3, ext5B w k 4]
  let fpD (k : Fin 3) := busFingerprint betaBus tagExt5Bus
    [ext5TagD w k, ext5D w k 0, ext5D w k 1, ext5D w k 2, ext5D w k 3, ext5D w k 4]
  let fpO (k : Fin 3) := busFingerprint betaBus tagExt5Bus
    [ext5TagOut w k, ext5Out w k 0, ext5Out w k 1, ext5Out w k 2, ext5Out w k 3, ext5Out w k 4]
  #[ leafOfTwo alphaLu ⟨m0, fpA 0⟩ ⟨m0, fpB 0⟩,
     leafOfTwo alphaLu ⟨m0, fpD 0⟩ ⟨m0.neg, fpO 0⟩,
     leafOfTwo alphaLu ⟨m1, fpA 1⟩ ⟨m1, fpB 1⟩,
     leafOfTwo alphaLu ⟨m1, fpD 1⟩ ⟨m1.neg, fpO 1⟩,
     leafOfTwo alphaLu ⟨m2, fpA 2⟩ ⟨m2, fpB 2⟩,
     leafOfTwo alphaLu ⟨m2, fpD 2⟩ ⟨m2.neg, fpO 2⟩ ]

/-! ## 4. 14-Mul Split-Karatsuba `quintMul` (`Ext5[Y] / (Y^5 - 3)`), Inversion & `< p` Range Check -/

/-- A 5-coordinate element of `Ext5[Y] / (Y^5 - 3)` used by Protocol `v7` OOD LogUp constraints. -/
structure QuintExt5 (EF : Type) where
  c0 : EF
  c1 : EF
  c2 : EF
  c3 : EF
  c4 : EF
  deriving DecidableEq, Repr, Inhabited

/-- 14-multiplication split-Karatsuba product in `EF[Y] / (Y^5 - 3)`
(`whir-d2-interface-spec.md` §2.1 item 4, matching `BatchVerifierV7.lean::quint_mul` identically):
computes `(p0, p1, p01, q0, q1, q2, q01, q02, q12, r0, r1, r01, r02, r12)` in exactly
`14` `EF` multiplications (`5` `Ext5ArithChip` macro-rows). -/
def quintMul {EF : Type} [FieldOps EF] (a b : QuintExt5 EF) : QuintExt5 EF :=
  let p0  := a.c0 * b.c0
  let p1  := a.c1 * b.c1
  let p01 := (a.c0 + a.c1) * (b.c0 + b.c1) - p0 - p1
  let q0  := a.c2 * b.c2
  let q1  := a.c3 * b.c3
  let q2  := a.c4 * b.c4
  let q01 := (a.c2 + a.c3) * (b.c2 + b.c3) - q0 - q1
  let q02 := (a.c2 + a.c4) * (b.c2 + b.c4) - q0 - q2
  let q12 := (a.c3 + a.c4) * (b.c3 + b.c4) - q1 - q2
  let s0  := a.c0 + a.c2
  let s1  := a.c1 + a.c3
  let s2  := a.c4
  let t0  := b.c0 + b.c2
  let t1  := b.c1 + b.c3
  let t2  := b.c4
  let r0  := s0 * t0
  let r1  := s1 * t1
  let r01 := (s0 + s1) * (t0 + t1) - r0 - r1
  let r02 := (s0 + s2) * (t0 + t2) - r0 - q2
  let r12 := (s1 + s2) * (t1 + t2) - r1 - q2
  let m0  := r0 - p0 - q0
  let m1  := r01 - p01 - q01
  let m2  := (r02 + r1) - p1 - (q02 + q1)
  let m3  := r12 - q12
  let c0  := p0
  let c1  := p01
  let c2  := p1 + m0
  let c3  := m1
  let c4  := m2 + q0
  let c5  := m3 + q01
  let c6  := q02 + q1
  let c7  := q12
  let c8  := q2
  let w3 : EF := threeF
  ⟨c0 + w3 * c5, c1 + w3 * c6, c2 + w3 * c7, c3 + w3 * c8, c4⟩

/-- Direct schoolbook product in `EF[Y] / (Y^5 - 3)` for reference comparison. -/
def quintMulDirect {EF : Type} [FieldOps EF] (a b : QuintExt5 EF) : QuintExt5 EF :=
  let w3 : EF := threeF
  let d0 := a.c0 * b.c0 + w3 * (a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1)
  let d1 := a.c0 * b.c1 + a.c1 * b.c0 + w3 * (a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2)
  let d2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + w3 * (a.c3 * b.c4 + a.c4 * b.c3)
  let d3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + w3 * (a.c4 * b.c4)
  let d4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  ⟨d0, d1, d2, d3, d4⟩

/-- Single `Ext5ArithChip` FMA op-slot specification `(a, b, d, out)` checking `out = a * b + d`. -/
structure Ext5FmaSlot (EF : Type) where
  a   : EF
  b   : EF
  d   : EF
  out : EF
  deriving DecidableEq, Repr, Inhabited

/-- The exact 14 `Ext5FmaSlot` operations realizing `quintMul a b` across 5 `Ext5ArithChip`
macro-rows (`whir-d2-interface-spec.md` §2.1 item 4). -/
def quintMulFmaSlots {EF : Type} [FieldOps EF] (a b : QuintExt5 EF) : Array (Ext5FmaSlot EF) :=
  let p0  := a.c0 * b.c0
  let p1  := a.c1 * b.c1
  let p01 := (a.c0 + a.c1) * (b.c0 + b.c1) - p0 - p1
  let q0  := a.c2 * b.c2
  let q1  := a.c3 * b.c3
  let q2  := a.c4 * b.c4
  let q01 := (a.c2 + a.c3) * (b.c2 + b.c3) - q0 - q1
  let q02 := (a.c2 + a.c4) * (b.c2 + b.c4) - q0 - q2
  let q12 := (a.c3 + a.c4) * (b.c3 + b.c4) - q1 - q2
  let s0  := a.c0 + a.c2
  let s1  := a.c1 + a.c3
  let s2  := a.c4
  let t0  := b.c0 + b.c2
  let t1  := b.c1 + b.c3
  let t2  := b.c4
  let r0  := s0 * t0
  let r1  := s1 * t1
  let r01 := (s0 + s1) * (t0 + t1) - r0 - r1
  let r02 := (s0 + s2) * (t0 + t2) - r0 - q2
  let r12 := (s1 + s2) * (t1 + t2) - r1 - q2
  #[ ⟨a.c0, b.c0, 0, p0⟩,
     ⟨a.c1, b.c1, 0, p1⟩,
     ⟨a.c0 + a.c1, b.c0 + b.c1, -(p0 + p1), p01⟩,
     ⟨a.c2, b.c2, 0, q0⟩,
     ⟨a.c3, b.c3, 0, q1⟩,
     ⟨a.c4, b.c4, 0, q2⟩,
     ⟨a.c2 + a.c3, b.c2 + b.c3, -(q0 + q1), q01⟩,
     ⟨a.c2 + a.c4, b.c2 + b.c4, -(q0 + q2), q02⟩,
     ⟨a.c3 + a.c4, b.c3 + b.c4, -(q1 + q2), q12⟩,
     ⟨s0, t0, 0, r0⟩,
     ⟨s1, t1, 0, r1⟩,
     ⟨s0 + s1, t0 + t1, -(r0 + r1), r01⟩,
     ⟨s0 + s2, t0 + t2, -(r0 + q2), r02⟩,
     ⟨s1 + s2, t1 + t2, -(r1 + q2), r12⟩ ]

/-- Constant `2^32 - 1 = 0xFFFF_FFFF` in `Goldilocks`. -/
def mask32Goldilocks : Goldilocks := Goldilocks.ofNat 0xFFFFFFFF

/-- Canonical Goldilocks `< p` check polynomial (`whir-d2-interface-spec.md` §2.1 item 6,
degree `3`): `lo32 * (1 - ((2^32 - 1) - hi32) * inv_diff) = 0`. -/
@[inline] def canonGoldilocksResidual {EF : Type} [FieldOps EF]
    (mask32 lo32 hi32 invDiff : EF) : EF :=
  lo32 * ((1 : EF) - (mask32 - hi32) * invDiff)

/-- Witnessed inversion FMA slot (`a * b + 0 = 1`, `whir-d2-interface-spec.md` §2.1 item 5). -/
@[inline] def invFmaSlot {EF : Type} [FieldOps EF] (a b : EF) : Ext5FmaSlot EF :=
  ⟨a, b, 0, 1⟩

/-- Witnessed 2-slot FMA realization of the canonical Goldilocks `< p` check:
slot 0 computes `tmp = invDiff * ((2^32 - 1) - hi32) + (-1)`,
slot 1 (chained `a_1 = out_0`) enforces `tmp * lo32 + 0 = 0`. -/
def canonGoldilocksFmaSlots {EF : Type} [FieldOps EF]
    (mask32 lo32 hi32 invDiff : EF) : Ext5FmaSlot EF × Ext5FmaSlot EF :=
  let tmp := invDiff * (mask32 - hi32) - (1 : EF)
  (⟨invDiff, mask32 - hi32, -(1 : EF), tmp⟩, ⟨tmp, lo32, 0, 0⟩)

/-- Helper loop for `foldResiduals` (structurally recursive on `List` for clean `rfl` proofs). -/
def foldResidualsGo {EF : Type} [FieldOps EF] (zeta : EF) : List EF → EF → EF → EF
  | [], acc, _ => acc
  | r :: rs, acc, zPow => foldResidualsGo zeta rs (acc + zPow * r) (zPow * zeta)

/-- Fold a list of constraint residuals with powers of `zeta`: `∑_i zeta^i * res[i]`. -/
def foldResiduals {EF : Type} [FieldOps EF] (zeta : EF) (res : List EF) : EF :=
  foldResidualsGo zeta res 0 1

end Cryptix.CertiWHIR.Ext5Air
