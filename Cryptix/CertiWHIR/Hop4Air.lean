import Cryptix.CertiWHIR.Verify
import Cryptix.CertiWHIR.VerifyZk
import Cryptix.CertiWHIR.Ext5Air
import Cryptix.CertiWHIR.Blake2b512Air

/-!
# Executable Bound `Hop 4` Verifier (`WHIR-in-WHIR`, Option A `m_4 = 23`, Transparent & ZK)

Pure Mathlib-free executable verifier implementing `whir-d2-interface-spec.md` §4, §5, & §8
(Option A `m_4 = 23` locked in `#1295` + finalized `WhirVerAir` §8.5 in `#1298`):

1. **Certified Option A (`m_4 = 23`) `WHIR-in-WHIR` Parameter Presets & Envelope Caps:**
   - `Hop 3` tiers (`flags` bits `1..2`): `S ≤ 8` (`m=27`), `S = 1` (`m=24, b0=8`), `S ≤ 5` (`m=26`).
   - `Hop 4` locked production presets (`m_4 = 23, C = 20, k = 3, s = 1, fln = 8, ood = 2, R = 5`):
     * `v7-J` ZK (`F9 05`, `b0 = 8, qpow = 32`, `q = [65, 49, 41, 35, 32]`, `~525.9 KiB < 560,000 B`),
     * `CDHZ25` ZK (`F9 05`, `b0 = 8, qpow = 34`, `q = [65, 49, 41, 36, 32]`, `~527.5 KiB < 560,000 B`),
     * `v7-J` Transparent (`F9 04`, `b0 = 9, qpow = 28`, `q = [58, 46, 39, 34, 31]`, `~449.2 KiB < 512,000 B`),
     * `CDHZ25` Transparent (`F9 04`, `b0 = 9, qpow = 28`, `q = [60, 47, 40, 35, 32]`, `~460.3 KiB < 512,000 B`).
   - All 4 presets kernel-certified via `WhirParamCert.checkOK = true := by decide +kernel` at `(7/8)/2^259`.
   - Strict mode-aware envelope caps: `< 512,000 B` (`< 500 KiB`) for `F9 04` Transparent,
     `< 560,000 B` (`< 550 KiB`) for `F9 05` ZK.
2. **Canonical Public Statement Binding & `u32`-Limb `TAG_PUB_IO`:**
   - `hop3VkDigest64 = WHIR_TX_INIT("ix/whir/hop3vk/v2\0" || hop3Params.encodeSeedHeader || innerVkDigest64)`
   - `hop4aVkDigest64 = WHIR_TX_INIT("ix/whir/hop4avk/v2\0" || hop4aParams.encodeSeedHeader || innerVkDigest64 || hop3VkDigest64)`
   - Direct (`viaM24Bridge = false`): `208 B` (`"ix/whir/hop4/v2\0" || innerVk || claim || hop3Vk`, `TAG_PUB_IO(0..11)`).
   - Bridged (`viaM24Bridge = true`): `272 B` (`"ix/whir/hop4/v2\0" || innerVk || claim || hop3Vk || hop4aVk`, `TAG_PUB_IO(0..15)`).
   - Each `Digest64` encodes as `4` `TAG_PUB_IO` tuples of `4` exact `u32` limbs (zero Goldilocks
     `< p` wraparound collision); GKR layer-0 enforces `v_num_0 = pub_rat * v_den_0`.
3. **Shared `4`-Ary GKR + `4`-Row Banked AIR + Degree-2 Shift-Batching Engine (reused by `Hop3Air`):**
   - `root_0`-first commitment absorbed before sampling `(α_lu, β_bus)`.
   - `4`-ary (with top binary layer when `L_gkr = m + 2` is odd, as at `m_4 = 23` where `L_gkr = 25`)
     transparent & ZK GKR Rational LogUp.
   - Degree-5 outer `4`-row banked AIR + `16`-leaf LogUp sumcheck (`80` cur + `40` shift = `120` `Ext5`s,
     incl. P0-1 predecessor selector shifts `s_g_prev[0..4]` & `s_b_init_prev[0..4]`).
   - Degree-2 shift-batching sumcheck (`4` groups `w_A, w_B, w_S, w_C` via `eq_π_a/b/c/d`) into ONE WHIR opening.
4. **Exact WHIR PCS Verification:**
   - Transparent (`F9 04`): calls unmodified `Cryptix.CertiWHIR.verifyTransparentMultiWith` and checks
     `whirRoot0 == outer.root0`.
   - Hiding ZK (`F9 05`): calls `verifyWhirZkWithWeightWith` (matching `zook.rs::verify_whir_zk_with_weight`
     bit-for-bit, with `ExtraMaskOpening` authenticating all `2 * numGkrLayers + 4` mask linear
     functionals inside `g_ext` committed in `root_0`) and checks `whirRoot0 == outer.root0`.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Hop4Air

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR
open Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.Blake2b512Air

/-! ## 1. Option A (`m_4 = 23`) Parameter Presets, Kernel Certificates & `WhirEnvelopeHeaderV2` -/

/-- Strict production `< 550 KiB` envelope cap for hiding ZK (`F9 05`) envelopes (`bs.size < 560_000`,
strictly `<`, Option A `#1295`). -/
def hop4MaxEnvelopeBytes : Nat := 560000

/-- Strict production `< 500 KiB` envelope cap for transparent (`F9 04`) envelopes (`bs.size < 512_000`,
strictly `<`, preserved under Option A `#1295`). -/
def hop4MaxTransparentEnvelopeBytes : Nat := 512000

/-- Mode-specific strict envelope byte cap (`< 512_000` for `.transparent`, `< 560_000` for `.zk`). -/
@[inline] def hop4MaxBytesForMode : WhirMode → Nat
  | .transparent => hop4MaxTransparentEnvelopeBytes
  | .zk          => hop4MaxEnvelopeBytes

/-- `WhirEnvelopeHeaderV2` fixed header length in bytes (`whir-d2-interface-spec.md` §5). -/
def hop4EnvelopeHeaderBytes : Nat := 141

/-- `Hop 4` security preset tag (`[5]` in `WhirEnvelopeHeaderV2`). -/
inductive Hop4Preset where
  | v7J    -- `1`: `v7-J` dyadic Johnson
  | cdhz25 -- `2`: `CDHZ25` 128-bit PQ QROM
  deriving DecidableEq, Repr, Inhabited

def Hop4Preset.toUInt8 : Hop4Preset → UInt8
  | .v7J => 1
  | .cdhz25 => 2

def Hop4Preset.ofUInt8? : UInt8 → Option Hop4Preset
  | 1 => some .v7J
  | 2 => some .cdhz25
  | _ => none

/-- `Hop 3` inner WHIR shard-capacity tier (`flags` bits `1..2` in `WhirEnvelopeHeaderV2`). -/
inductive Hop3Tier where
  | s8 -- `0`: `S ≤ 8` general (`m = 27`)
  | s1 -- `1`: `S = 1` fast (`m = 24`)
  | s5 -- `2`: `S ≤ 5` Init/Mathlib (`m = 26`)
  deriving DecidableEq, Repr, Inhabited

def Hop3Tier.toBits : Hop3Tier → Nat
  | .s8 => 0
  | .s1 => 1
  | .s5 => 2

def Hop3Tier.ofBits? : Nat → Option Hop3Tier
  | 0 => some .s8
  | 1 => some .s1
  | 2 => some .s5
  | _ => none

/-- Certified transparent `Hop 3` `WhirParams` per tier (`whir-d2-interface-spec.md` §0 & `#1276` Path I):
- `.s1` (`S = 1`): kernel-certified `hop3V7J1ShB8Params` (`m=24, b0=8, fln=9, qpow=32, q=[65,49,41,35,32]`)
- `.s5` (`S ≤ 5`): `m=26, b0=5, fln=8, qpow=28, q=[101,69,54,44,38,33]`
- `.s8` (`S ≤ 8`): `m=27, b0=5, fln=9, qpow=28, q=[103,70,54,45,38,34]`. -/
def hop3TierParams : Hop3Tier → WhirParams
  | .s1 =>
    { logNumRows := 24, numCols := 20, logBlowup0 := 8, foldingFactor := 3, domainShrink := 1,
      logFinalPolyLen := 9, oodSamples := 2, queryPowBits := 32, zkSaltBytes := 0,
      queries := [65, 49, 41, 35, 32], mode := .transparent, capHeight := 0 }
  | .s5 =>
    { logNumRows := 26, numCols := 20, logBlowup0 := 5, foldingFactor := 3, domainShrink := 1,
      logFinalPolyLen := 8, oodSamples := 2, queryPowBits := 28, zkSaltBytes := 0,
      queries := [101, 69, 54, 44, 38, 33], mode := .transparent, capHeight := 0 }
  | .s8 =>
    { logNumRows := 27, numCols := 20, logBlowup0 := 5, foldingFactor := 3, domainShrink := 1,
      logFinalPolyLen := 9, oodSamples := 2, queryPowBits := 28, zkSaltBytes := 0,
      queries := [103, 70, 54, 45, 38, 34], mode := .transparent, capHeight := 0 }

/-- Certified Path I `Hop 4a` `m = 24` transparent bridge `WhirParams` (`#1276` / `#1282`,
`< 500 KiB` = `482.92 KiB` `v7-J` / `491.48 KiB` `CDHZ25`):
`m = 24, C = 20, b0 = 8, k = 3, s = 1, fln = 9, ood = 2, qpow = 32, R = 5, d0 = 32`. -/
def hop4M24TransParams : Hop4Preset → WhirParams
  | .v7J =>
    { logNumRows := 24, numCols := 20, logBlowup0 := 8, foldingFactor := 3, domainShrink := 1,
      logFinalPolyLen := 9, oodSamples := 2, queryPowBits := 32, zkSaltBytes := 0,
      queries := [65, 49, 41, 35, 32], mode := .transparent, capHeight := 0 }
  | .cdhz25 =>
    { logNumRows := 24, numCols := 20, logBlowup0 := 8, foldingFactor := 3, domainShrink := 1,
      logFinalPolyLen := 9, oodSamples := 2, queryPowBits := 32, zkSaltBytes := 0,
      queries := [66, 50, 42, 36, 33], mode := .transparent, capHeight := 0 }

/-- Certified Option A (`m_4 = 23`, `#1295` / `#1298`) production `Hop 4` `WhirParams`
(delegating directly to the kernel-certified `Cryptix.CertiWHIR.Params` definitions!):
- `.v7J, .zk`: `hop4V7JM23ZkParams` (`~526.2 KiB < 560,000 B`)
- `.cdhz25, .zk`: `hop4Cdhz25M23ZkParams` (`~527.8 KiB < 560,000 B`)
- `.v7J, .transparent`: `hop4V7JM23TransParams` (`~449.5 KiB < 512,000 B`)
- `.cdhz25, .transparent`: `hop4Cdhz25M23TransParams` (`~460.6 KiB < 512,000 B`). -/
def hop4ProdParams : Hop4Preset → WhirMode → WhirParams
  | .v7J, .zk          => Cryptix.CertiWHIR.hop4V7JM23ZkParams
  | .cdhz25, .zk       => Cryptix.CertiWHIR.hop4Cdhz25M23ZkParams
  | .v7J, .transparent => Cryptix.CertiWHIR.hop4V7JM23TransParams
  | .cdhz25, .transparent => Cryptix.CertiWHIR.hop4Cdhz25M23TransParams

/-- Canonical `Hop 3` verifying-key digest derived deterministically from `(hop3Params, innerVkDigest64)`
(`whir-d2-interface-spec.md` §4.1):
`WHIR_TX_INIT("ix/whir/hop3vk/v2\0" || hop3Params.encodeSeedHeader || innerVkDigest64)`. -/
def hop3VkDigest64With (H : WhirHashOracle) (hop3Params : WhirParams)
    (innerVkDigest64 : Digest64) : Digest64 :=
  let pre := "ix/whir/hop3vk/v2\x00".toUTF8 ++ hop3Params.encodeSeedHeader ++ innerVkDigest64.toBytes
  H.hashBytes .whirTranscriptInit pre

/-- Concrete `BLAKE2b-512` `hop3VkDigest64`. -/
def hop3VkDigest64 (hop3Params : WhirParams) (innerVkDigest64 : Digest64) : Digest64 :=
  hop3VkDigest64With blake2bWhirOracle hop3Params innerVkDigest64

/-- Canonical Path I `Hop 4a` verifying-key digest (`whir-d2-interface-spec.md` §8.1 & `#1278`),
matching `EnvelopeV2.lean::deriveHop4aVkDigest64` bit-for-bit:
`WHIR_TX_INIT("ix/whir/hop4avk/v2\0" || (hop4M24TransParams preset).encodeSeedHeader || innerVkDigest64 || hop3VkDigest64)`. -/
def hop4aVkDigest64With (H : WhirHashOracle) (preset : Hop4Preset)
    (innerVkDigest64 hop3VkDigest64 : Digest64) : Digest64 :=
  let pre := "ix/whir/hop4avk/v2\x00".toUTF8 ++
    (hop4M24TransParams preset).encodeSeedHeader ++
    innerVkDigest64.toBytes ++
    hop3VkDigest64.toBytes
  H.hashBytes .whirTranscriptInit pre

/-- Concrete `BLAKE2b-512` `hop4aVkDigest64`. -/
def hop4aVkDigest64 (preset : Hop4Preset)
    (innerVkDigest64 hop3VkDigest64 : Digest64) : Digest64 :=
  hop4aVkDigest64With blake2bWhirOracle preset innerVkDigest64 hop3VkDigest64

/-- Canonical `208`-byte (direct) or `272`-byte (bridged `Hop 4b`) `Hop 4` public statement
preimage (`whir-d2-interface-spec.md` §4.1 & §8.1, matching `hop4_whir_ver_air.rs::encode_pub_io_bytes_opt`):
- `hop4aVk? = none`: `"ix/whir/hop4/v2\0" (16 B) || innerVkDigest64 || claimDigest64 || hop3VkDigest64` (`208 B`)
- `hop4aVk? = some h4a`: appends `|| hop4aVkDigest64` (`272 B`). -/
def hop4PubIoBytesOpt (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64)
    (hop4aVkDigest64? : Option Digest64 := none) : ByteArray :=
  let base :=
    "ix/whir/hop4/v2\x00".toUTF8 ++
      innerVkDigest64.toBytes ++
      claimDigest64.toBytes ++
      hop3VkDigest64.toBytes
  match hop4aVkDigest64? with
  | none => base
  | some h4a => base ++ h4a.toBytes

/-- Canonical `208`-byte direct `Hop 4` public statement preimage (`whir-d2-interface-spec.md` §4.1):
`"ix/whir/hop4/v2\0" (16 B) || innerVkDigest64 (64 B) || claimDigest64 (64 B) || hop3VkDigest64 (64 B)`. -/
def hop4PubIoBytes (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64) : ByteArray :=
  hop4PubIoBytesOpt innerVkDigest64 claimDigest64 hop3VkDigest64 none

/-- Encode a `Digest64` (`8` `UInt64`s) into `4` `TAG_PUB_IO` tuples of `4` exact `u32` limbs
(`(io_idx, lo0, hi0, lo1, hi1)` for `k = 0..3`, ZERO Goldilocks `< p` wraparound collision). -/
def digest64PubIoTuples (baseIdx : Nat) (d : Digest64) : Array (List GoldilocksExt5) :=
  let ws : Array UInt64 := #[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]
  Array.ofFn (n := 4) fun k =>
    let a := ws[2 * k.val]!
    let b := ws[2 * k.val + 1]!
    let lo0 := ext5OfNat (a.toNat % 2 ^ 32)
    let hi0 := ext5OfNat (a.toNat / 2 ^ 32)
    let lo1 := ext5OfNat (b.toNat % 2 ^ 32)
    let hi1 := ext5OfNat (b.toNat / 2 ^ 32)
    [ext5OfNat (baseIdx + k.val), lo0, hi0, lo1, hi1]

/-- All `12` `TAG_PUB_IO` tuples (`io_idx = 0..11`) bound by `Hop 4`
(`0..3`: `innerVkDigest64`, `4..7`: `claimDigest64`, `8..11`: `hop3VkDigest64`). -/
def hop4PubIoTuples (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64) :
    Array (List GoldilocksExt5) :=
  digest64PubIoTuples 0 innerVkDigest64 ++
  digest64PubIoTuples 4 claimDigest64 ++
  digest64PubIoTuples 8 hop3VkDigest64

/-- Compute the verifier-side public LogUp rational boundary sum
`pub_rat = ∑_{t ∈ tuples} 1 / (alphaLu - fp(tagPubIo, t))` (`whir-d2-interface-spec.md` §3.2).
Fails closed (`none`) if any denominator vanishes. -/
def computePubRat (alphaLu betaBus : GoldilocksExt5)
    (tuples : Array (List GoldilocksExt5)) : Option GoldilocksExt5 := do
  let mut acc := GoldilocksExt5.zero
  for t in tuples do
    let fp := busFingerprint betaBus tagPubIo t
    let den := alphaLu.sub fp
    if den == GoldilocksExt5.zero then
      failure
    acc := acc.add den.inv
  some acc

/-- One verifier-known signed boundary term `(mult, tag, vals)` entering GKR layer-0
`pub_rat = ∑ mult_i / (α - fp(tag_i, vals_i))` (`whir-d2-interface-spec.md` §7.5). -/
structure SignedPubEntry where
  mult : Int
  tag  : Nat
  vals : List GoldilocksExt5
  deriving DecidableEq, Repr, Inhabited

/-- Embed a signed integer `m : Int` into `GoldilocksExt5`. -/
@[inline] def ext5OfInt (m : Int) : GoldilocksExt5 :=
  if m ≥ 0 then ext5OfNat m.toNat else (ext5OfNat (-m).toNat).neg

/-- Compute the verifier-side signed boundary rational sum
`pub_rat = ∑_{e ∈ entries} e.mult / (alphaLu - fp(e.tag, e.vals))`
(`whir-d2-interface-spec.md` §7.5 & `gadgets.rs::compute_pub_io_rational_sum`).
Fails closed (`none`) if any nonzero-multiplicity denominator vanishes. -/
def computeSignedPubRat (alphaLu betaBus : GoldilocksExt5)
    (entries : Array SignedPubEntry) : Option GoldilocksExt5 := do
  let mut acc := GoldilocksExt5.zero
  for e in entries do
    if e.mult != 0 then
      let fp := busFingerprint betaBus e.tag e.vals
      let den := alphaLu.sub fp
      if den == GoldilocksExt5.zero then
        failure
      acc := acc.add ((ext5OfInt e.mult).mul den.inv)
  some acc

/-- Pinned Micro-VM program commitment & geometry entering `pub_rat` (`§7.5`). -/
structure CoreProgramConfig where
  progRomDigest64 : Digest64
  romLen          : Nat
  memSize         : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Validate `CoreProgramConfig` geometry (`8 ∣ romLen`, `8 ≤ romLen < 0xFFFF`, `1 ≤ memSize ≤ 65536`). -/
def CoreProgramConfig.isValid (cfg : CoreProgramConfig) : Bool :=
  cfg.romLen >= 8 && cfg.romLen % 8 == 0 && cfg.romLen < pcHaltSentinel &&
  cfg.memSize >= 1 && cfg.memSize <= 65536

/-- Encode a `Digest64` as `4` `+1` `TAG_PUB_IO` signed boundary entries starting at `baseIdx`. -/
def digest64SignedPubEntries (baseIdx : Nat) (d : Digest64) : Array SignedPubEntry :=
  (digest64PubIoTuples baseIdx d).map fun vals =>
    { mult := 1, tag := tagPubIo, vals }

/-- Mandatory `CoreChipAir` v2 Micro-VM boundary entries (`whir-d2-interface-spec.md` §7.5 + `#1241`):
- `+1 TAG_PUB_IO(romIoBaseFixed + 0..3)`: pinned `cfg.progRomDigest64`
- `+1 TAG_PUB_IO(romIoBaseFixed + 4, romLen / 8 - 1, 0, 0, 0)`: exact ROM block count
- `-1 TAG_CPU_EXEC(0, 0, 0..0)` & `+1 TAG_CPU_EXEC(0, 0xFFFF, 0..0)`
- `-1 TAG_ROM_CHAIN(0)` & `+1 TAG_ROM_CHAIN(romLen)`
- `-1 TAG_MEM_INIT(0)` & `+1 TAG_MEM_INIT(memSize)`. -/
def microVmBoundaryEntries (cfg : CoreProgramConfig) : Array SignedPubEntry :=
  let z := GoldilocksExt5.zero
  let romDig := digest64SignedPubEntries romIoBaseFixed cfg.progRomDigest64
  let blkLast := ext5OfNat (cfg.romLen / 8 - 1)
  let romMeta : SignedPubEntry :=
    { mult := 1, tag := tagPubIo, vals := [ext5OfNat (romIoBaseFixed + 4), blkLast, z, z, z] }
  let cpuInit : SignedPubEntry :=
    { mult := -1, tag := tagCpuExec, vals := [z, z, z, z, z, z, z, z, z, z, z] }
  let cpuHalt : SignedPubEntry :=
    { mult := 1, tag := tagCpuExec,
      vals := [z, ext5OfNat pcHaltSentinel, z, z, z, z, z, z, z, z, z] }
  let romStart : SignedPubEntry := { mult := -1, tag := tagRomChain, vals := [z] }
  let romEnd : SignedPubEntry := { mult := 1, tag := tagRomChain, vals := [ext5OfNat cfg.romLen] }
  let memStart : SignedPubEntry := { mult := -1, tag := tagMemInit, vals := [z] }
  let memEnd : SignedPubEntry := { mult := 1, tag := tagMemInit, vals := [ext5OfNat cfg.memSize] }
  romDig ++ #[romMeta, cpuInit, cpuHalt, romStart, romEnd, memStart, memEnd]

/-- All `23` signed boundary entries bound by `Hop 4` `CoreChipAir` v2:
`12` statement `TAG_PUB_IO` tuples (`0..3` `innerVk`, `4..7` `claim`, `8..11` `hop3Vk`) +
`11` Micro-VM boundary entries (`progRomDigest64` at `0x10000..0x10004`, CPU/ROM/MEM chains). -/
def hop4SignedPubEntries (cfg : CoreProgramConfig)
    (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64) : Array SignedPubEntry :=
  digest64SignedPubEntries 0 innerVkDigest64 ++
  digest64SignedPubEntries 4 claimDigest64 ++
  digest64SignedPubEntries 8 hop3VkDigest64 ++
  microVmBoundaryEntries cfg

/-- Parsed `141`-byte `WhirEnvelopeHeader` v2 (`whir-d2-interface-spec.md` §5 & §8.1). -/
structure WhirEnvelopeHeaderV2 where
  mode            : WhirMode
  preset          : Hop4Preset
  logN            : Nat
  queryPowBits    : Nat
  numCols         : Nat
  fixedOuterShape : Bool
  hop3Tier        : Hop3Tier
  viaM24Bridge    : Bool := false
  saltBytes       : Nat
  innerVkDigest64 : Digest64
  claimDigest64   : Digest64
  deriving DecidableEq, Repr, Inhabited

/-- Select locked Option A (`m_4 = 23`) / Path I (`Hop 4a` `m = 24`) `WhirParams` for a decoded
`WhirEnvelopeHeaderV2`: `hop4M24TransParams` when transparent `logN = 24`, else `hop4ProdParams` (`m_4 = 23`). -/
def hop4ParamsForHeader (hdr : WhirEnvelopeHeaderV2) : WhirParams :=
  if hdr.mode == .transparent && hdr.logN == 24 then
    hop4M24TransParams hdr.preset
  else
    hop4ProdParams hdr.preset hdr.mode

/-- Effective previous-hop VK (`hop4aVkDigest64` when `viaM24Bridge = true`, else `hop3VkDigest64`). -/
def effectivePrevVkDigest64With (H : WhirHashOracle) (hdr : WhirEnvelopeHeaderV2) : Digest64 :=
  let hop3Vk := hop3VkDigest64With H (hop3TierParams hdr.hop3Tier) hdr.innerVkDigest64
  if hdr.viaM24Bridge then
    hop4aVkDigest64With H hdr.preset hdr.innerVkDigest64 hop3Vk
  else
    hop3Vk

/-- Optional `hop4aVkDigest64` bound on `TAG_PUB_IO(12..15)` when `viaM24Bridge = true` (`§8.1`/`§8.6`). -/
def hop4aVkOptForHeaderWith (H : WhirHashOracle) (hdr : WhirEnvelopeHeaderV2) : Option Digest64 :=
  if hdr.viaM24Bridge then
    let hop3Vk := hop3VkDigest64With H (hop3TierParams hdr.hop3Tier) hdr.innerVkDigest64
    some (hop4aVkDigest64With H hdr.preset hdr.innerVkDigest64 hop3Vk)
  else
    none

/-- Parse a little-endian `Digest64` at byte offset `off`. -/
def readDigest64At (bs : ByteArray) (off : Nat) : Option Digest64 :=
  if off + 64 > bs.size then none
  else
    let rd := fun k : Nat =>
      let b := off + 8 * k
      let b0 := (bs.get! b).toUInt64
      let b1 := (bs.get! (b + 1)).toUInt64
      let b2 := (bs.get! (b + 2)).toUInt64
      let b3 := (bs.get! (b + 3)).toUInt64
      let b4 := (bs.get! (b + 4)).toUInt64
      let b5 := (bs.get! (b + 5)).toUInt64
      let b6 := (bs.get! (b + 6)).toUInt64
      let b7 := (bs.get! (b + 7)).toUInt64
      b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
        (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)
    some ⟨rd 0, rd 1, rd 2, rd 3, rd 4, rd 5, rd 6, rd 7⟩

/-- Decode and validate the `141`-byte `WhirEnvelopeHeader` v2 (`whir-d2-interface-spec.md` §5 & §8.1),
strictly rejecting `v1` stubs (`envelopeVersion != 2`), retired prefixes, invalid `flags`, and
(when `enforceSizeCap = true`) any envelope violating its mode cap
(`< 512,000 B` for `.transparent`, `< 560,000 B` for `.zk`). -/
def decodeWhirEnvelopeV2 (bs : ByteArray) (enforceSizeCap : Bool := true) :
    Option (WhirEnvelopeHeaderV2 × ByteArray) :=
  if bs.size < hop4EnvelopeHeaderBytes then
    none
  else if enforceSizeCap && bs.size >= hop4MaxEnvelopeBytes then
    none
  else
    let b0 := bs.get! 0
    let b1 := bs.get! 1
    let b2 := bs.get! 2
    let b3 := bs.get! 3
    if b0 != 0xF9 || b2 != 0x00 || b3 != 0x06 then
      none
    else
      let mode? : Option WhirMode :=
        if b1 == 0x04 then some WhirMode.transparent
        else if b1 == 0x05 then some WhirMode.zk
        else none
      match mode? with
      | none => none
      | some mode =>
        if enforceSizeCap && bs.size >= hop4MaxBytesForMode mode then
          none
        else
          let extDeg := (bs.get! 4).toNat
          if extDeg != 5 then
            none
          else
            match Hop4Preset.ofUInt8? (bs.get! 5) with
            | none => none
            | some preset =>
              let logN := (bs.get! 6).toNat + 256 * (bs.get! 7).toNat
              let queryPowBits := (bs.get! 8).toNat
              let numCols := (bs.get! 9).toNat
              let flags := (bs.get! 10).toNat
              let envVer := (bs.get! 11).toNat
              let saltBytes := (bs.get! 12).toNat
              -- Strictly reject v1 unbound PCS-only stubs fail-closed!
              if envVer != 2 then
                none
              -- Bits 4..7 of `flags` must be 0 (`flags` bit 3 = `viaM24Bridge`, `§8.1`)
              else if flags >= 16 then
                none
              else
                let fixedOuterShape := (flags % 2) == 1
                let viaM24Bridge := (flags / 8) == 1
                match Hop3Tier.ofBits? ((flags / 2) % 4) with
                | none => none
                | some hop3Tier =>
                  let modeOk : Bool :=
                    match mode with
                    | .transparent => saltBytes == 0 && !viaM24Bridge
                    | .zk => fixedOuterShape && saltBytes == 64
                  if !modeOk then
                    none
                  else
                    match readDigest64At bs 13, readDigest64At bs 77 with
                    | some innerVk, some claim =>
                      let hdr : WhirEnvelopeHeaderV2 := {
                        mode, preset, logN, queryPowBits, numCols, fixedOuterShape,
                        hop3Tier, viaM24Bridge, saltBytes, innerVkDigest64 := innerVk,
                        claimDigest64 := claim
                      }
                      some (hdr, bs.extract hop4EnvelopeHeaderBytes bs.size)
                    | _, _ => none

/-- Unpack `(airSection, whirBody)` from a length-prefixed inner envelope
`header4 (4 B) || air_len_u32_le (4 B) || air_section[4..] || whir_body[4..]`,
matching `hop4_air.rs::unpack_hop4_envelope` byte-for-byte. -/
def unpackAirEnvelope (envelope : ByteArray) (expectedMode : WhirMode) :
    Option (ByteArray × ByteArray) := do
  if envelope.size < 8 then
    failure
  let hdr := envelope.extract 0 4
  if hdr != expectedMode.headerPrefix then
    failure
  let airLen :=
    (envelope.get! 4).toNat +
    256 * (envelope.get! 5).toNat +
    65536 * (envelope.get! 6).toNat +
    16777216 * (envelope.get! 7).toNat
  if airLen < 4 then
    failure
  let airBodyLen := airLen - 4
  if envelope.size < 8 + airBodyLen then
    failure
  let air := hdr ++ envelope.extract 8 (8 + airBodyLen)
  let whir := hdr ++ envelope.extract (8 + airBodyLen) envelope.size
  some (air, whir)

/-- Extract the leading `root_0 : Digest64` from a WHIR proof body (`[4..68]`). -/
def extractWhirRoot0 (whirBody : ByteArray) : Option Digest64 := do
  let (_, cur0) ← TwoCursor.init whirBody
  let (_, root0) ← cur0.readFrontDigest64
  some root0

/-! ## 2. Transcript, Generic Degree-`d` Sumcheck & `4`-Ary GKR Primitives -/

/-- Initialize the `air_section` Fiat-Shamir challenger bound to `(p, pubIoBytes)` under
`whirTranscriptInit` (`whir-d2-interface-spec.md` §4.3). -/
def initAirChallengerWith (H : WhirHashOracle) (p : WhirParams)
    (pubIoBytes : ByteArray) : V7Challenger :=
  let bs := p.encodeSeedHeader ++ pubIoBytes
  let seed := pushDigest64 ByteArray.empty (H.hashBytes .whirTranscriptInit bs)
  chInitWith H seed .whirAbsorb .whirSqueeze

/-- Returns `true` iff `x ∈ GoldilocksExt5` lies in the prime base field `Fp` (`c1..c4 == 0`). -/
@[inline] def isBaseFieldExt5 (x : GoldilocksExt5) : Bool :=
  x.c1 == Goldilocks.zero && x.c2 == Goldilocks.zero &&
  x.c3 == Goldilocks.zero && x.c4 == Goldilocks.zero

/-- Observe a slice of `GoldilocksExt5` elements under `Blake2bDomain.whirSumcheck`. -/
def observeExt5SliceWith (H : WhirHashOracle) (ch : V7Challenger)
    (xs : Array GoldilocksExt5) : V7Challenger :=
  let payload := xs.foldl (fun acc x => GoldilocksExt5.pushBytes acc x) ByteArray.empty
  observeTaggedWith H ch .whirSumcheck payload

/-- Evaluate `c_0 + c_1 x + ... + c_d x^d` via Horner's rule (`sumcheck.rs::eval_poly_coeffs`). -/
def evalPolyHorner (coeffs : Array GoldilocksExt5) (x : GoldilocksExt5) : GoldilocksExt5 :=
  Id.run do
    let mut acc := GoldilocksExt5.zero
    for i in [0:coeffs.size] do
      let idx := coeffs.size - 1 - i
      acc := (acc.mul x).add coeffs[idx]!
    return acc

/-- Read and verify one generic degree-`deg` (`deg ≥ 2`) sumcheck round polynomial (omitting `c_1`),
reconstructing `c_1 = claim - 2 * c_0 - ∑_{e≥2} c_e`, observing the transmitted `deg` coefficients
under `.whirSumcheck`, squeezing `alpha`, and returning `(cur', ch', alpha, q(alpha))`.
Matches `sumcheck.rs::recv_sumcheck_poly` byte-for-byte. -/
def recvSumcheckPolyWith (H : WhirHashOracle) (deg : Nat) (claim : GoldilocksExt5)
    (cur : TwoCursor) (ch : V7Challenger) :
    Option (TwoCursor × V7Challenger × GoldilocksExt5 × GoldilocksExt5) := do
  if deg < 2 then failure
  let mut c := cur
  let mut coeffs := Array.replicate (deg + 1) GoldilocksExt5.zero
  let mut payload := ByteArray.empty
  let mut hiSum := GoldilocksExt5.zero
  for i in [0:deg + 1] do
    if i != 1 then
      let (c1, ci) ← c.readFrontExt5
      c := c1
      coeffs := coeffs.set! i ci
      payload := GoldilocksExt5.pushBytes payload ci
      if i >= 2 then
        hiSum := hiSum.add ci
  let c0 := coeffs[0]!
  let c1 := (claim.sub (c0.add c0)).sub hiSum
  coeffs := coeffs.set! 1 c1
  let ch1 := observeTaggedWith H ch .whirSumcheck payload
  let (ch2, alpha) ← sampleChallengeExt5With H ch1
  let nextClaim := evalPolyHorner coeffs alpha
  some (c, ch2, alpha, nextClaim)

/-- Binary GKR fractional-addition gate `(n0*d1 + n1*d0) + lam * (d0*d1)` (for odd `L_gkr` top layer). -/
@[inline] def gate2Ary (n0 n1 d0 d1 lam : GoldilocksExt5) : GoldilocksExt5 :=
  ((n0.mul d1).add (n1.mul d0)).add (lam.mul (d0.mul d1))

/-- Descriptor for one GKR layer (`arity = 1` binary deg-3 or `arity = 2` `4`-ary deg-5). -/
structure GkrLayerSpec where
  /-- Number of hypercube address bits at the parent layer (`l_k`). -/
  bitDepth : Nat
  /-- Bits folded in this layer (`1` for binary, `2` for `4`-ary). -/
  arity    : Nat
  /-- Sumcheck polynomial degree (`3` for binary, `5` for `4`-ary). -/
  deg      : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Structurally recursive helper building `k` `4`-ary GKR layers starting at `bitDepth = l`. -/
def gkrLayerSchedule4Ary : Nat → Nat → Array GkrLayerSpec → Array GkrLayerSpec
  | 0, _, acc => acc
  | k + 1, l, acc =>
    gkrLayerSchedule4Ary k (l + 2) (acc.push { bitDepth := l, arity := 2, deg := 5 })

/-- Canonical GKR layer schedule for `L_gkr = m + 2` leaf bits (`whir-d2-interface-spec.md` §4.3):
- If `L_gkr` is even: `L_gkr / 2` `4`-ary layers (`l = 0, 2, ..., L_gkr - 2`).
- If `L_gkr` is odd: 1 top binary layer (`l = 0, arity = 1, deg = 3`) followed by
  `(L_gkr - 1) / 2` `4`-ary layers (`l = 1, 3, ..., L_gkr - 2`). -/
def gkrLayerSchedule (lGkr : Nat) : Array GkrLayerSpec :=
  if lGkr % 2 == 1 then
    gkrLayerSchedule4Ary (lGkr / 2) 1 #[{ bitDepth := 0, arity := 1, deg := 3 }]
  else
    gkrLayerSchedule4Ary (lGkr / 2) 0 #[]

/-- Transparent `4`-ary (and top-binary if `L_gkr` odd) GKR Rational LogUp verifier with
`TAG_PUB_IO` layer-0 boundary `v_num_0 = pub_rat * v_den_0` (`whir-d2-interface-spec.md` §3.2 & §4.3). -/
def verifyGkrLogupTransparentWith (H : WhirHashOracle) (lGkr : Nat) (pubRat : GoldilocksExt5)
    (cur : TwoCursor) (ch : V7Challenger) :
    Option (TwoCursor × V7Challenger × Array GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) := do
  let (cur1, den0) ← cur.readFrontExt5
  if den0 == GoldilocksExt5.zero then
    failure
  let mut c := cur1
  let mut t := observeTaggedWith H ch .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty den0)
  let mut rCur : Array GoldilocksExt5 := #[]
  let mut vNum := pubRat.mul den0
  let mut vDen := den0
  let layers := gkrLayerSchedule lGkr
  for spec in layers do
    let (t1, lam) ← sampleChallengeExt5With H t
    t := t1
    let mut claim := vNum.add (lam.mul vDen)
    let mut uL := Array.mkEmpty spec.bitDepth
    for _ in [0:spec.bitDepth] do
      let (c', t', alpha, nextClaim) ← recvSumcheckPolyWith H spec.deg claim c t
      c := c'
      t := t'
      claim := nextClaim
      uL := uL.push alpha
    let eqV ←
      if spec.bitDepth == 0 then some GoldilocksExt5.one
      else eqEval rCur uL
    if spec.arity == 1 then
      let mut quad := Array.mkEmpty 4
      for _ in [0:4] do
        let (c', v) ← c.readFrontExt5
        c := c'
        quad := quad.push v
      t := observeExt5SliceWith H t quad
      let (n0, n1, d0, d1) := (quad[0]!, quad[1]!, quad[2]!, quad[3]!)
      let expected := eqV.mul (gate2Ary n0 n1 d0 d1 lam)
      if expected != claim then failure
      let (t2, b0) ← sampleChallengeExt5With H t
      t := t2
      rCur := #[b0] ++ uL
      vNum := foldPair b0 n0 n1
      vDen := foldPair b0 d0 d1
    else
      let mut oct := Array.mkEmpty 8
      for _ in [0:8] do
        let (c', v) ← c.readFrontExt5
        c := c'
        oct := oct.push v
      t := observeExt5SliceWith H t oct
      let (n0, n1, n2, n3) := (oct[0]!, oct[1]!, oct[2]!, oct[3]!)
      let (d0, d1, d2, d3) := (oct[4]!, oct[5]!, oct[6]!, oct[7]!)
      let expected := eqV.mul (gate4Ary n0 n1 n2 n3 d0 d1 d2 d3 lam)
      if expected != claim then failure
      let (t2, b0) ← sampleChallengeExt5With H t
      let (t3, b1) ← sampleChallengeExt5With H t2
      t := t3
      rCur := #[b0, b1] ++ uL
      vNum := foldQuad n0 n1 n2 n3 b0 b1
      vDen := foldQuad d0 d1 d2 d3 b0 b1
  some (c, t, rCur, vNum, vDen)

/-! ## 3. ZK-GKR Mask Layout (`g_ext` MSB Slots) & ZK-GKR Verifier -/

/-- Recorded mask linear-functional evaluations for one ZK-GKR layer `k`. -/
structure GkrZkLayerRecord where
  spec    : GkrLayerSpec
  rCur    : Array GoldilocksExt5
  yCur    : GoldilocksExt5
  lam     : GoldilocksExt5
  offset  : GoldilocksExt5
  uL      : Array GoldilocksExt5
  yNext   : GoldilocksExt5
  gEval   : GoldilocksExt5
  deriving DecidableEq, Repr, Inhabited

/-- Deterministic slot allocation inside the MSB half `g_ext[N .. N + totalSlots]`
for `4`-ary (and optional top-binary) GKR `L_gkr = m + 2`, degree-5 outer AIR (`m - 1` vars),
and degree-2 shift-batching (`m + 1` vars) (`whir-d2-interface-spec.md` §4.3):
- `[0]`: `r_{d,0}` (`1` slot)
- Per GKR layer `k`: `2 * 2^{arity_k}` child randomizers + `1 + deg_k * (l_k + 1)` ZOOK mask `G_k`
- `airPolyOff`: `1 + 5 * (m - 1)` ZOOK mask `g_air`
- `shPolyOff`: `1 + 2 * (m + 1)` ZOOK mask `g_sh`.
At `m = 22` (`12` `4`-ary layers): `totalSlots = 982`. -/
structure Hop4ZkMaskLayout where
  m            : Nat
  layers       : Array GkrLayerSpec
  childRandOff : Array Nat
  gkrPolyOff   : Array Nat
  airPolyOff   : Nat
  shPolyOff    : Nat
  totalSlots   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Construct the deterministic `Hop4ZkMaskLayout` for `logNumRows = m` (`m ≥ 2`). -/
def Hop4ZkMaskLayout.build (m : Nat) : Hop4ZkMaskLayout :=
  let layers := gkrLayerSchedule (m + 2)
  let (off1, childOffs) :=
    layers.foldl (fun (st : Nat × Array Nat) spec =>
      (st.1 + 2 * (2 ^ spec.arity), st.2.push st.1)) (1, #[])
  let (off2, polyOffs) :=
    layers.foldl (fun (st : Nat × Array Nat) spec =>
      (st.1 + 1 + spec.deg * (spec.bitDepth + 1), st.2.push st.1)) (off1, #[])
  let airOff := off2
  let airVars := if m >= 1 then m - 1 else 1
  let shOff := airOff + 1 + 5 * airVars
  let total := shOff + 1 + 2 * (m + 1)
  {
    m := m
    layers := layers
    childRandOff := childOffs
    gkrPolyOff := polyOffs
    airPolyOff := airOff
    shPolyOff := shOff
    totalSlots := total
  }

/-- Validate `Hop 4` ZK parameter & blinding budgets (`whir-d2-interface-spec.md` §4.3 &
`hop4_air.rs::validate_hop4_zk_layout`):
1. `p.mode == .zk && p.zkSaltBytes == 64 && p.shapeValid && p.numCols == 20 && p.logNumRows >= 2`,
2. Combined Round-0 + OOD + `ExtraMaskOpening` + MSB slot budget:
   `q_0 * 2^k + 5 * (ood + 2) + totalSlots ≤ 2^m`,
3. Terminal residual mixing bound: `2^(numRounds * k) > totalSlots`. -/
def validateHop4ZkLayout (p : WhirParams) : Option Hop4ZkMaskLayout := do
  if p.mode != .zk || p.zkSaltBytes != 64 || !p.shapeValid || p.numCols != 20 || p.logNumRows < 2 then
    failure
  let layout := Hop4ZkMaskLayout.build p.logNumRows
  let n := 2 ^ p.logNumRows
  let q0 := p.queries.headD 0
  let r0Budget := q0 * (2 ^ p.foldingFactor) + 5 * (p.oodSamples + 2) + layout.totalSlots
  if layout.totalSlots > n || r0Budget > n then
    failure
  let foldBits := p.numRounds * p.foldingFactor
  if foldBits >= 128 || 2 ^ foldBits <= layout.totalSlots then
    failure
  some layout

/-- ZK `4`-ary (and top-binary if `L_gkr` odd) GKR Rational LogUp verifier with `TAG_PUB_IO`
layer-0 boundary `v_num_0 = pub_rat * v_den_0` (`whir-d2-interface-spec.md` §3.2 & §4.3). -/
def verifyGkrLogupZkWith (H : WhirHashOracle) (lGkr : Nat)
    (alphaLu pubRat : GoldilocksExt5) (cur : TwoCursor) (ch : V7Challenger) :
    Option (TwoCursor × V7Challenger × Array GoldilocksExt5 × GoldilocksExt5 ×
      GoldilocksExt5 × GoldilocksExt5 × Array GkrZkLayerRecord) := do
  if isBaseFieldExt5 alphaLu then
    failure
  let (t0, y0) ← sampleChallengeExt5With H ch
  if y0 == GoldilocksExt5.one then
    failure
  let (c0, vDen0) ← cur.readFrontExt5
  let mut c := c0
  let mut t := observeTaggedWith H t0 .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty vDen0)
  let mut rCur : Array GoldilocksExt5 := #[]
  let mut yCur := y0
  let mut vNum := pubRat.mul vDen0
  let mut vDen := vDen0
  let layers := gkrLayerSchedule lGkr
  let mut records := Array.mkEmpty layers.size
  for spec in layers do
    let (t1, lam) ← sampleChallengeExt5With H t
    let (c1, offsetK) ← c.readFrontExt5
    c := c1
    t := observeTaggedWith H t1 .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty offsetK)
    let mut claim := (vNum.add (lam.mul vDen)).add offsetK
    let mut uL := Array.mkEmpty spec.bitDepth
    for _ in [0:spec.bitDepth] do
      let (c', t', alpha, nextClaim) ← recvSumcheckPolyWith H spec.deg claim c t
      c := c'
      t := t'
      claim := nextClaim
      uL := uL.push alpha
    -- Extra blinding variable `y` round
    let (c2, t2, yNext, claimEnd) ← recvSumcheckPolyWith H spec.deg claim c t
    if yNext == GoldilocksExt5.one then
      failure
    c := c2
    t := t2
    let eqV ←
      if spec.bitDepth == 0 then some GoldilocksExt5.one
      else eqEval rCur uL
    let scale := (GoldilocksExt5.one.sub yCur).mul (eqV.mul (GoldilocksExt5.one.sub yNext))
    if spec.arity == 1 then
      let mut quad := Array.mkEmpty 4
      for _ in [0:4] do
        let (c', v) ← c.readFrontExt5
        c := c'
        quad := quad.push v
      t := observeExt5SliceWith H t quad
      let (hn0, hn1, hd0, hd1) := (quad[0]!, quad[1]!, quad[2]!, quad[3]!)
      let gateEnd := scale.mul (gate2Ary hn0 hn1 hd0 hd1 lam)
      let gEval := claimEnd.sub gateEnd
      records := records.push {
        spec, rCur, yCur, lam, offset := offsetK, uL, yNext, gEval
      }
      let (t3, b0) ← sampleChallengeExt5With H t
      t := t3
      rCur := #[b0] ++ uL
      yCur := yNext
      vNum := foldPair b0 hn0 hn1
      vDen := foldPair b0 hd0 hd1
    else
      let mut oct := Array.mkEmpty 8
      for _ in [0:8] do
        let (c', v) ← c.readFrontExt5
        c := c'
        oct := oct.push v
      t := observeExt5SliceWith H t oct
      let (hn0, hn1, hn2, hn3) := (oct[0]!, oct[1]!, oct[2]!, oct[3]!)
      let (hd0, hd1, hd2, hd3) := (oct[4]!, oct[5]!, oct[6]!, oct[7]!)
      let gateEnd := scale.mul (gate4Ary hn0 hn1 hn2 hn3 hd0 hd1 hd2 hd3 lam)
      let gEval := claimEnd.sub gateEnd
      records := records.push {
        spec, rCur, yCur, lam, offset := offsetK, uL, yNext, gEval
      }
      let (t3, b0) ← sampleChallengeExt5With H t
      let (t4, b1) ← sampleChallengeExt5With H t3
      t := t4
      rCur := #[b0, b1] ++ uL
      yCur := yNext
      vNum := foldQuad hn0 hn1 hn2 hn3 b0 b1
      vDen := foldQuad hd0 hd1 hd2 hd3 b0 b1
  some (c, t, rCur, yCur, vNum, vDen, records)

/-- Accumulate `scale * G.hypercube_sum()` linear weights for a degree-`deg` ZOOK mask over
`numVars` variables starting at slot `polyOff`. -/
def addZookSumWeights (wSlots : Array GoldilocksExt5) (polyOff numVars deg : Nat)
    (scale : GoldilocksExt5) : Array GoldilocksExt5 :=
  if numVars == 0 then
    wSlots.set! polyOff (wSlots[polyOff]!.add scale)
  else
    Id.run do
      let twoM := ext5OfNat (2 ^ numVars)
      let twoM1 := ext5OfNat (2 ^ (numVars - 1))
      let mut ws := wSlots.set! polyOff (wSlots[polyOff]!.add (scale.mul twoM))
      let s1 := scale.mul twoM1
      let count := deg * numVars
      for i in [1:count + 1] do
        ws := ws.set! (polyOff + i) (ws[polyOff + i]!.add s1)
      return ws

/-- Accumulate `scale * G(point)` linear weights for a degree-`deg` ZOOK mask at `polyOff`. -/
def addZookEvalWeights (wSlots : Array GoldilocksExt5) (polyOff deg : Nat)
    (point : Array GoldilocksExt5) (scale : GoldilocksExt5) : Array GoldilocksExt5 :=
  Id.run do
    let mut ws := wSlots.set! polyOff (wSlots[polyOff]!.add scale)
    for j in [0:point.size] do
      let pj := point[j]!
      let mut zp := pj
      for e in [0:deg] do
        let idx := polyOff + 1 + deg * j + e
        ws := ws.set! idx (ws[idx]!.add (scale.mul zp))
        zp := zp.mul pj
    return ws

/-- Accumulate `scale * y * (lamNum * R_num(r) + lamDen * R_den(r))` spillover weights for
layer `k` (`k = 0` uses `r_{d,0}` with `pubRat` boundary; `k > 0` folds child randomizers of layer `k - 1`). -/
def addGkrSpillWeights (wSlots : Array GoldilocksExt5) (layout : Hop4ZkMaskLayout)
    (k : Nat) (pubRat : GoldilocksExt5) (rCur : Array GoldilocksExt5)
    (yCur lamNum lamDen scale : GoldilocksExt5) : Array GoldilocksExt5 :=
  if k == 0 then
    -- `v_num_0 = pubRat * v_den_0`, so `spill_0 = y_0 * (lamNum * pubRat + lamDen) * r_{d,0}`
    let coeff := scale.mul (yCur.mul ((lamNum.mul pubRat).add lamDen))
    wSlots.set! 0 (wSlots[0]!.add coeff)
  else
    let prevSpec := layout.layers[k - 1]!
    let off := layout.childRandOff[k - 1]!
    let sy := scale.mul yCur
    if prevSpec.arity == 1 then
      let b0 := rCur[0]!
      let omb0 := GoldilocksExt5.one.sub b0
      let ws := wSlots.set! off (wSlots[off]!.add (sy.mul (lamNum.mul omb0)))
      let ws := ws.set! (off + 1) (ws[off + 1]!.add (sy.mul (lamNum.mul b0)))
      let ws := ws.set! (off + 2) (ws[off + 2]!.add (sy.mul (lamDen.mul omb0)))
      ws.set! (off + 3) (ws[off + 3]!.add (sy.mul (lamDen.mul b0)))
    else
      let b0 := rCur[0]!
      let b1 := rCur[1]!
      let omb0 := GoldilocksExt5.one.sub b0
      let omb1 := GoldilocksExt5.one.sub b1
      let w0 := omb0.mul omb1
      let w1 := b0.mul omb1
      let w2 := omb0.mul b1
      let w3 := b0.mul b1
      let ws := wSlots.set! off (wSlots[off]!.add (sy.mul (lamNum.mul w0)))
      let ws := ws.set! (off + 1) (ws[off + 1]!.add (sy.mul (lamNum.mul w1)))
      let ws := ws.set! (off + 2) (ws[off + 2]!.add (sy.mul (lamNum.mul w2)))
      let ws := ws.set! (off + 3) (ws[off + 3]!.add (sy.mul (lamNum.mul w3)))
      let ws := ws.set! (off + 4) (ws[off + 4]!.add (sy.mul (lamDen.mul w0)))
      let ws := ws.set! (off + 5) (ws[off + 5]!.add (sy.mul (lamDen.mul w1)))
      let ws := ws.set! (off + 6) (ws[off + 6]!.add (sy.mul (lamDen.mul w2)))
      ws.set! (off + 7) (ws[off + 7]!.add (sy.mul (lamDen.mul w3)))

/-- Batch all `2 * numGkrLayers + 4` mask linear functionals (`offset_k, g_eval_k`,
`offset_air, mask_eval_air`, `offset_sh, mask_eval_sh`) under powers of `eta` into ONE
`(msbWeights, maskComb)` functional on `g_ext[N .. N + totalSlots]` (`whir-d2-interface-spec.md` §4.3). -/
def buildHop4ZkMaskBatch (layout : Hop4ZkMaskLayout) (pubRat : GoldilocksExt5)
    (records : Array GkrZkLayerRecord) (rLu : Array GoldilocksExt5) (yFinal : GoldilocksExt5)
    (lamNum lamDen offsetAir : GoldilocksExt5) (zAirExt : Array GoldilocksExt5)
    (maskEvalAir offsetSh : GoldilocksExt5) (zShExt : Array GoldilocksExt5)
    (maskEvalSh eta : GoldilocksExt5) : Array GoldilocksExt5 × GoldilocksExt5 :=
  Id.run do
    let mut wSlots := Array.replicate layout.totalSlots GoldilocksExt5.zero
    let mut maskComb := GoldilocksExt5.zero
    let mut etaPow := GoldilocksExt5.one
    -- 1. All GKR layers `k = 0..numGkrLayers-1`
    for k in [0:records.size] do
      let rRec := records[k]!
      let polyOff := layout.gkrPolyOff[k]!
      wSlots := addZookSumWeights wSlots polyOff (rRec.spec.bitDepth + 1) rRec.spec.deg etaPow
      wSlots := addGkrSpillWeights wSlots layout k pubRat rRec.rCur rRec.yCur
        GoldilocksExt5.one rRec.lam etaPow.neg
      maskComb := maskComb.add (etaPow.mul rRec.offset)
      etaPow := etaPow.mul eta
      let ptK := rRec.uL.push rRec.yNext
      wSlots := addZookEvalWeights wSlots polyOff rRec.spec.deg ptK etaPow
      maskComb := maskComb.add (etaPow.mul rRec.gEval)
      etaPow := etaPow.mul eta
    -- 2. Outer degree-5 AIR sumcheck (`offset_air`, `mask_eval_air`)
    wSlots := addZookSumWeights wSlots layout.airPolyOff (layout.m - 1) 5 etaPow
    wSlots := addGkrSpillWeights wSlots layout records.size pubRat rLu yFinal
      lamNum lamDen etaPow.neg
    maskComb := maskComb.add (etaPow.mul offsetAir)
    etaPow := etaPow.mul eta
    wSlots := addZookEvalWeights wSlots layout.airPolyOff 5 zAirExt etaPow
    maskComb := maskComb.add (etaPow.mul maskEvalAir)
    etaPow := etaPow.mul eta
    -- 3. Degree-2 shift-batching sumcheck (`offset_sh`, `mask_eval_sh`, zero spill!)
    wSlots := addZookSumWeights wSlots layout.shPolyOff (layout.m + 1) 2 etaPow
    maskComb := maskComb.add (etaPow.mul offsetSh)
    etaPow := etaPow.mul eta
    wSlots := addZookEvalWeights wSlots layout.shPolyOff 2 zShExt etaPow
    maskComb := maskComb.add (etaPow.mul maskEvalSh)
    return (wSlots, maskComb)

/-! ## 4. `CoreChipAir` v2 Algebraic Constraints (`§7.1`–`§7.4`, P0-1/P2-1), `16`-Leaf LogUp & Shift-Batching -/

section CoreChipConstraints

variable {EF : Type} [FieldOps EF]

/-- Flat `CoreChipAir` v2 `s_T` sub-selector helpers (`W[3][3..15]`, using `selTCore` per Helium QC P2-1):
`0=s_CpuAlu, 1=s_CpuMemExt, 2=s_CpuIo, 3=s_Rom, 4=s_Mem, 5..8=s_M0..3, 9=d_merkle, 10=d_pack, 11=d_chain, 12=d_pub`. -/
@[inline] def selCpuAlu (w : MacroRow EF) : EF := selTCore w * selTSub w ⟨0, by decide⟩
@[inline] def selCpuMemExt (w : MacroRow EF) : EF := selTCore w * selTSub w ⟨1, by decide⟩
@[inline] def selCpuIo (w : MacroRow EF) : EF := selTCore w * selTSub w ⟨2, by decide⟩
@[inline] def selRom (w : MacroRow EF) : EF := selTCore w * selTSub w ⟨3, by decide⟩
@[inline] def selMem (w : MacroRow EF) : EF := selTCore w * selTSub w ⟨4, by decide⟩
@[inline] def selDMerkle (w : MacroRow EF) : EF := selTCore w * selTSub w ⟨9, by decide⟩
@[inline] def selDPack (w : MacroRow EF) : EF := selTCore w * selTSub w ⟨10, by decide⟩
@[inline] def selDChain (w : MacroRow EF) : EF := selTCore w * selTSub w ⟨11, by decide⟩
@[inline] def selDPub (w : MacroRow EF) : EF := selTCore w * selTSub w ⟨12, by decide⟩

/-- Shared `s_CPU` header constraint (`W[1][0..19]` across `s_CpuAlu | s_CpuMemExt | s_CpuIo`):
`step = step_b0 + 256*step_b1 + 65536*step_b2` (with `step_b[0..2]` checked in `ByteXorLut` → `step < 2^24`). -/
def cpuSharedResiduals (w : MacroRow EF) : List EF :=
  let sCpu := selTSub w ⟨0, by decide⟩ + selTSub w ⟨1, by decide⟩ + selTSub w ⟨2, by decide⟩
  let selCpu := selTCore w * sCpu
  let step := w 1 0
  let stepB0 := w 1 12
  let stepB1 := w 1 13
  let stepB2 := w 1 14
  [ selCpu * (step - (stepB0 + fieldOfNat 256 * stepB1 + fieldOfNat 65536 * stepB2)) ]

/-- `s_CpuAlu` (`W[3][3] = 1`, `op = 0..9`) algebraic residuals (all `deg_W ≤ 4`, matching `gadgets.rs:765-862`). -/
def cpuAluResiduals (w : MacroRow EF) : List EF :=
  let selAlu := selCpuAlu w
  let step := w 1 0
  let pc := w 1 1
  let r : Fin 4 → EF := fun k => w 1 ⟨2 + k.val, by omega⟩
  let pcNext := w 1 6
  let rNext : Fin 4 → EF := fun k => w 1 ⟨7 + k.val, by omega⟩
  let stepNext := w 1 11
  let op := w 1 15
  let a0 := w 1 16
  let a1 := w 1 17
  let a2 := w 1 18
  let imm := w 1 19
  let eCur : Fin 5 → EF := fun k => w 0 ⟨k.val, by omega⟩
  let eNext : Fin 5 → EF := fun k => w 0 ⟨5 + k.val, by omega⟩
  let aluOh : Fin 10 → EF := fun k => w 0 ⟨10 + k.val, by omega⟩
  let oh : Fin 4 → EF := fun k => w 2 ⟨k.val, by omega⟩
  let vSel := w 2 4
  let eqF := w 2 5
  let invDiff := w 2 6
  let wBpc := w 2 7
  let prod := w 2 8
  let linRes := w 2 9
  let jmpTgt := w 2 10
  let r3Jmp := w 2 11
  let movR : Fin 4 → EF := fun k => w 2 ⟨12 + k.val, by omega⟩
  let aluOhBools := (List.finRange 10).map fun k => selAlu * aluOh k * (aluOh k - 1)
  let aluOhSum :=
    aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 4 +
    aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8 + aluOh 9
  let aluOpVal :=
    aluOh 1 + fieldOfNat 2 * aluOh 2 + fieldOfNat 3 * aluOh 3 + fieldOfNat 4 * aluOh 4 +
    fieldOfNat 5 * aluOh 5 + fieldOfNat 6 * aluOh 6 + fieldOfNat 7 * aluOh 7 +
    fieldOfNat 8 * aluOh 8 + fieldOfNat 9 * aluOh 9
  let ohRes := (List.finRange 4).flatMap fun k =>
    [ selAlu * oh k * (oh k - 1),
      selAlu * oh k * (vSel - r k),
      selAlu * (movR k - (oh k * r 0 + ((1 : EF) - oh k) * r k)) ]
  let ohSum := oh 0 + oh 1 + oh 2 + oh 3
  let coreAux :=
    [ selAlu * (aluOhSum - 1),
      selAlu * (op - aluOpVal),
      selAlu * (ohSum - 1),
      selAlu * (a0 - (oh 1 + fieldOfNat 2 * oh 2 + fieldOfNat 3 * oh 3)),
      selAlu * eqF * (eqF - 1),
      selAlu * eqF * (r 0 - vSel),
      selAlu * (((1 : EF) - eqF) - (r 0 - vSel) * invDiff),
      selAlu * (wBpc - (eqF * imm + ((1 : EF) - eqF) * (pc + 1))),
      selAlu * (prod - r 0 * vSel),
      selAlu * (linRes - (a1 * r 0 + a2 * vSel + imm)),
      selAlu * (jmpTgt - (((1 : EF) - a2) * imm + a2 * r 3)),
      selAlu * (r3Jmp - (((1 : EF) - a1) * r 3 + a1 * (pc + 1))) ]
  let keepR0 := aluOh 4 + aluOh 5 + aluOh 6 + aluOh 8
  let keepR12 := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 6 + aluOh 7 + aluOh 8
  let keepR3 := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 4 + aluOh 5 + aluOh 7 + aluOh 8
  let keepE := (1 : EF) - aluOh 8 - aluOh 9
  let pcInc := aluOh 0 + aluOh 1 + aluOh 2 + aluOh 3 + aluOh 7 + aluOh 8
  let keepERes := (List.finRange 5).map fun k => selAlu * keepE * (eNext k - eCur k)
  let movRes := (List.finRange 4).map fun k => selAlu * aluOh 3 * (rNext k - movR k)
  let haltRRes := (List.finRange 4).map fun k => selAlu * aluOh 9 * rNext k
  let haltERes := (List.finRange 5).map fun k => selAlu * aluOh 9 * eNext k
  let transRes :=
    [ selAlu * keepR0 * (rNext 0 - r 0),
      selAlu * keepR12 * (rNext 1 - r 1),
      selAlu * keepR12 * (rNext 2 - r 2),
      selAlu * keepR3 * (rNext 3 - r 3),
      selAlu * pcInc * (pcNext - (pc + 1)),
      selAlu * ((1 : EF) - aluOh 9) * (stepNext - (step + 1)),
      selAlu * aluOh 0 * (rNext 0 - linRes),
      selAlu * aluOh 1 * (rNext 0 - (r 0 - vSel + imm)),
      selAlu * aluOh 2 * (rNext 0 - (prod + imm)),
      selAlu * aluOh 4 * (pcNext - wBpc),
      selAlu * aluOh 5 * (pcNext - (imm + pc + 1 - wBpc)),
      selAlu * aluOh 6 * (pcNext - jmpTgt),
      selAlu * aluOh 6 * (rNext 3 - r3Jmp),
      selAlu * aluOh 9 * (r 0 - 1),
      selAlu * aluOh 9 * (pcNext - fieldOfNat pcHaltSentinel),
      selAlu * aluOh 9 * stepNext ]
  aluOhBools ++ ohRes ++ coreAux ++ keepERes ++ movRes ++ haltRRes ++ haltERes ++ transRes

/-- `s_CpuMemExt` (`W[3][4] = 1`, `op = 10..17`, inline Bank-0 `Ext5` FMA + `5`-`Fp` `TAG_MEM`)
algebraic residuals (all `deg_W ≤ 4`, matching `gadgets.rs:864-936`). -/
def cpuMemExtResiduals (w : MacroRow EF) : List EF :=
  let selMe := selCpuMemExt w
  let step := w 1 0
  let pc := w 1 1
  let r0 := w 1 2
  let r1 := w 1 3
  let r2 := w 1 4
  let r3 := w 1 5
  let pcNext := w 1 6
  let rNext0 := w 1 7
  let rNext1 := w 1 8
  let rNext2 := w 1 9
  let rNext3 := w 1 10
  let stepNext := w 1 11
  let op := w 1 15
  let a0 := w 1 16
  let a1 := w 1 17
  let fa : Fin 5 → EF := fun k => w 0 ⟨k.val, by omega⟩
  let fb : Fin 5 → EF := fun k => w 0 ⟨5 + k.val, by omega⟩
  let fd : Fin 5 → EF := fun k => w 0 ⟨10 + k.val, by omega⟩
  let fo : Fin 5 → EF := fun k => w 0 ⟨15 + k.val, by omega⟩
  let meECur : Fin 5 → EF := fun k => w 2 ⟨k.val, by omega⟩
  let memPrevTs := w 2 5
  let dtB0 := w 2 6
  let dtB1 := w 2 7
  let dtB2 := w 2 8
  let meOh : Fin 8 → EF := fun k => w 2 ⟨9 + k.val, by omega⟩
  let limbOh : Fin 5 → EF := fun k =>
    match k.val with
    | 0 => w 2 17
    | 1 => w 2 18
    | 2 => w 2 19
    | 3 => w 3 1
    | _ => w 3 2
  let eSel := w 3 0
  let fmaRes := ext5FmaBankResiduals selMe fa fb fd fo
  let baseRes :=
    [ selMe * (pcNext - (pc + 1)),
      selMe * (stepNext - (step + 1)),
      selMe * (rNext1 - r1),
      selMe * (rNext2 - r2),
      selMe * (rNext3 - r3),
      selMe * a1 * (a1 - 1) ]
  let meOhBools := (List.finRange 8).map fun k => selMe * meOh k * (meOh k - 1)
  let meOhSum :=
    meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4 + meOh 5 + meOh 6 + meOh 7
  let meOpVal :=
    fieldOfNat 10 + meOh 1 + fieldOfNat 2 * meOh 2 + fieldOfNat 3 * meOh 3 +
    fieldOfNat 4 * meOh 4 + fieldOfNat 5 * meOh 5 + fieldOfNat 6 * meOh 6 +
    fieldOfNat 7 * meOh 7
  let limbRes := (List.finRange 5).flatMap fun k =>
    [ selMe * limbOh k * (limbOh k - 1),
      selMe * limbOh k * (eSel - meECur k) ]
  let limbSum := limbOh 0 + limbOh 1 + limbOh 2 + limbOh 3 + limbOh 4
  let limbIdx :=
    limbOh 1 + fieldOfNat 2 * limbOh 2 + fieldOfNat 3 * limbOh 3 + fieldOfNat 4 * limbOh 4
  let cMemEn := meOh 0 + meOh 1 + meOh 2 + meOh 3 + meOh 4
  let meKeepR0 := (1 : EF) - meOh 0 - meOh 7
  let ctrlRes :=
    [ selMe * (meOhSum - 1),
      selMe * (op - meOpVal),
      selMe * (limbSum - 1),
      selMe * (a0 - limbIdx),
      selMe * cMemEn *
        ((step - memPrevTs) - (dtB0 + fieldOfNat 256 * dtB1 + fieldOfNat 65536 * dtB2)),
      selMe * meKeepR0 * (rNext0 - r0),
      selMe * meOh 0 * (rNext0 - fb 0),
      selMe * meOh 7 * (rNext0 - eSel) ]
  let faZero := meOh 0 + meOh 1 + meOh 7
  let faE := meOh 2 + meOh 5 + meOh 6
  let fdE := meOh 1 + meOh 3 + meOh 4 + meOh 7
  let fdZero := meOh 2 + meOh 5
  let bindRes := (List.finRange 5).flatMap fun k =>
    let k0One : EF := if k.val == 0 then 1 else 0
    let k0Neg : EF := if k.val == 0 then -(1 : EF) else 0
    let k0R0 : EF := if k.val == 0 then r0 else 0
    let k1A1 : EF := if k.val == 1 then a1 else 0
    [ selMe * faZero * fa k,
      selMe * faE * (fa k - meECur k),
      selMe * meOh 3 * (fa k - k0One),
      selMe * meOh 4 * (fa k - k0Neg),
      selMe * meOh 5 * (fb k - k0R0),
      selMe * meOh 6 * (fb k - k1A1),
      selMe * meOh 7 * fb k,
      selMe * meOh 0 * (fd k - fb k),
      selMe * fdE * (fd k - meECur k),
      selMe * fdZero * fd k,
      selMe * meOh 6 * (fd k - k0R0) ]
  fmaRes ++ baseRes ++ meOhBools ++ limbRes ++ ctrlRes ++ bindRes

/-- `s_CpuIo` (`W[3][5] = 1`, `op = 18..25`) algebraic residuals (all `deg_W ≤ 4`, matching `gadgets.rs:938-958`). -/
def cpuIoResiduals (w : MacroRow EF) : List EF :=
  let selIo := selCpuIo w
  let step := w 1 0
  let pc := w 1 1
  let r0 := w 1 2
  let r1 := w 1 3
  let r2 := w 1 4
  let r3 := w 1 5
  let pcNext := w 1 6
  let rNext0 := w 1 7
  let rNext1 := w 1 8
  let rNext2 := w 1 9
  let rNext3 := w 1 10
  let stepNext := w 1 11
  let op := w 1 15
  let ioOh : Fin 8 → EF := fun k => w 2 ⟨k.val, by omega⟩
  let ioBools := (List.finRange 8).map fun k => selIo * ioOh k * (ioOh k - 1)
  let ioSum :=
    ioOh 0 + ioOh 1 + ioOh 2 + ioOh 3 + ioOh 4 + ioOh 5 + ioOh 6 + ioOh 7
  let ioOpVal :=
    fieldOfNat 18 + ioOh 1 + fieldOfNat 2 * ioOh 2 + fieldOfNat 3 * ioOh 3 +
    fieldOfNat 4 * ioOh 4 + fieldOfNat 5 * ioOh 5 + fieldOfNat 6 * ioOh 6 +
    fieldOfNat 7 * ioOh 7
  let keepR01 := ioOh 1 + ioOh 2 + ioOh 3 + ioOh 4 + ioOh 5
  let keepR23 := keepR01 + ioOh 7
  ioBools ++
    [ selIo * (ioSum - 1),
      selIo * (op - ioOpVal),
      selIo * (pcNext - (pc + 1)),
      selIo * (stepNext - (step + 1)),
      selIo * keepR01 * (rNext0 - r0),
      selIo * keepR01 * (rNext1 - r1),
      selIo * keepR23 * (rNext2 - r2),
      selIo * keepR23 * (rNext3 - r3) ]

/-- `s_Rom` (`W[3][6] = 1`) algebraic residuals (`pc < 2^16`, `slot ∈ 0..7`, canonical `< p` `imm`,
matching `gadgets.rs:960-980`). -/
def sRomResiduals (w : MacroRow EF) : List EF :=
  let selR := selRom w
  let romPc := w 0 0
  let romPcB0 := w 0 1
  let romPcB1 := w 0 2
  let romBlk := w 0 4
  let romSlot := w 0 5
  let sb0 := w 0 6
  let sb1 := w 0 7
  let sb2 := w 0 8
  let ib : Fin 8 → EF := fun j => w 1 ⟨j.val, by omega⟩
  let immLo := lo32 ib
  let immHi := hi32 ib
  let invD := w 1 8
  let chk := w 1 9
  let maxU32 : EF := fieldOfNat 0xFFFFFFFF
  [ selR * (romPc - (romPcB0 + fieldOfNat 256 * romPcB1)),
    selR * (romPc - (fieldOfNat 8 * romBlk + romSlot)),
    selR * sb0 * (sb0 - 1),
    selR * sb1 * (sb1 - 1),
    selR * sb2 * (sb2 - 1),
    selR * (romSlot - (sb0 + fieldOfNat 2 * sb1 + fieldOfNat 4 * sb2)),
    selR * ((maxU32 - immHi) * invD - chk),
    selR * immLo * ((1 : EF) - chk) ]

/-- `s_Mem` (`W[3][7] = 1`) algebraic residuals parameterized by effective selector `selM`. -/
def sMemResidualsWith (selM : EF) (w : MacroRow EF) : List EF :=
  let mAddr := w 0 0
  let mAb0 := w 0 1
  let mAb1 := w 0 2
  let mFts := w 0 3
  let mFb0 := w 0 4
  let mFb1 := w 0 5
  let mFb2 := w 0 6
  [ selM * (mAddr - (mAb0 + fieldOfNat 256 * mAb1)),
    selM * (mFts - (mFb0 + fieldOfNat 256 * mFb1 + fieldOfNat 65536 * mFb2)) ]

/-- `CoreChipAir` v2 `s_Mem` (`W[3][7] = 1`) algebraic residuals (`addr < 2^16`, `final_ts < 2^24`, matching `gadgets.rs:982-992`). -/
def sMemResiduals (w : MacroRow EF) : List EF :=
  sMemResidualsWith (selMem w) w

/-- `d_merkle` (`W[3][12] = 1`) algebraic residuals (`is_v7 ∈ {0, 1}`). -/
def dMerkleResiduals (w : MacroRow EF) : List EF :=
  let isV7 := w 2 3
  [ selDMerkle w * isV7 * (isV7 - 1) ]

/-- `d_pack` (`W[3][13] = 1`, `mode ∈ 0..4`) algebraic residuals parameterized by effective selector `selDp`. -/
def dPackResidualsWith (selDp inv2 inv256 : EF) (w : MacroRow EF) : List EF :=
  let b0 : Fin 8 → EF := fun j => w 0 ⟨j.val, by omega⟩
  let b1 : Fin 8 → EF := fun j => w 0 ⟨8 + j.val, by omega⟩
  let lo0 := lo32 b0
  let hi0 := hi32 b0
  let lo1 := lo32 b1
  let hi1 := hi32 b1
  let two32 : EF := fieldOfNat (2 ^ 32)
  let maxU32 : EF := fieldOfNat 0xFFFFFFFF
  let w0 := lo0 + two32 * hi0
  let w1 := lo1 + two32 * hi1
  let inv0 := w 1 0
  let chk0 := w 1 1
  let inv1 := w 1 2
  let chk1 := w 1 3
  let bit0 := w 1 4
  let q0 := w 1 5
  let mode := w 1 6
  let in0 := w 1 8
  let in1 := w 1 9
  let extra := w 1 10
  let moh : Fin 5 → EF := fun k => w 2 ⟨k.val, by omega⟩
  let pairId := w 2 5
  let out0 := w 2 6
  let out1 := w 2 7
  let mohBools := (List.finRange 5).map fun k => selDp * moh k * (moh k - 1)
  let mohSum := moh 0 + moh 1 + moh 2 + moh 3 + moh 4
  let mohVal := moh 1 + fieldOfNat 2 * moh 2 + fieldOfNat 3 * moh 3 + fieldOfNat 4 * moh 4
  let canon0 := moh 0 + moh 1 + moh 2 + moh 3
  mohBools ++
    [ selDp * (mohSum - 1),
      selDp * (mode - mohVal),
      selDp * ((maxU32 - hi0) * inv0 - chk0),
      selDp * lo0 * (canon0 - chk0),
      selDp * ((maxU32 - hi1) * inv1 - chk1),
      selDp * lo1 * (moh 0 - chk1),
      selDp * bit0 * (bit0 - 1),
      selDp * moh 3 * (b0 0 - (fieldOfNat 2 * q0 + bit0)),
      selDp * canon0 * (in0 - w0),
      selDp * moh 0 * (in1 - w1),
      selDp * (moh 1 + moh 2 + moh 3) * in1,
      selDp * canon0 * extra,
      selDp * moh 0 * (out0 - pairId),
      selDp * moh 0 * out1,
      selDp * moh 1 * (out0 - lo0),
      selDp * moh 1 * (out1 - hi0),
      selDp * moh 2 * (out0 - b0 0),
      selDp * moh 2 * (out1 - (w0 - b0 0) * inv256),
      selDp * moh 3 * (out0 - bit0),
      selDp * moh 3 * (out1 - (w0 - bit0) * inv2),
      selDp * moh 4 * (in0 - lo0),
      selDp * moh 4 * (in1 - hi0),
      selDp * moh 4 * (out0 - lo1),
      selDp * moh 4 * (out1 - hi1),
      selDp * moh 4 * (extra - pairId) ]

/-- `CoreChipAir` v2 `d_pack` (`W[3][13] = 1`, `mode ∈ 0..4`) algebraic residuals (matching `gadgets.rs:996-1052`). -/
def dPackResiduals (inv2 inv256 : EF) (w : MacroRow EF) : List EF :=
  dPackResidualsWith (selDPack w) inv2 inv256 w

/-- `d_chain` (`W[3][14] = 1`) algebraic residuals parameterized by effective selector `selDc`. -/
def dChainResidualsWith (selDc : EF) (w : MacroRow EF) : List EF :=
  let tLo := w 2 0
  let f0 := w 2 1
  let hPrev := w 2 3
  let isFirst := w 2 4
  let hasStateMsg := w 2 5
  let isRomBlk := w 2 6
  let hasB2In := w 2 7
  let domId := w 2 8
  let romBlkIdx := w 2 12
  let romIsLast := w 2 13
  let isRomFirst := w 2 14
  let domOrHPrev := w 2 15
  let flagBools :=
    [f0, isFirst, hasStateMsg, isRomBlk, hasB2In, romIsLast, isRomFirst].map fun fl =>
      selDc * fl * (fl - 1)
  let logicRes :=
    [ selDc * hasB2In * hasStateMsg,
      selDc * ((1 : EF) - hasB2In) * isFirst,
      selDc * ((1 : EF) - hasB2In) * isRomBlk,
      selDc * isRomFirst * ((1 : EF) - isRomBlk),
      selDc * isRomFirst * ((1 : EF) - isFirst),
      selDc * (isRomBlk - isRomFirst) * isFirst,
      selDc * ((1 : EF) - isRomBlk) * romBlkIdx,
      selDc * isFirst * romBlkIdx,
      selDc * isRomBlk * (tLo - fieldOfNat 128 * (romBlkIdx + 1)),
      selDc * isRomBlk * (f0 - romIsLast),
      selDc * isRomBlk * domId,
      selDc * isFirst * (domOrHPrev - domId),
      selDc * ((1 : EF) - isFirst) * (domOrHPrev - hPrev) ]
  let h0FixedRes := (List.finRange 6).flatMap fun k =>
    let wk := blake2bFixedH0Word k
    let hLo := w 0 ⟨2 * k.val, by omega⟩
    let hHi := w 0 ⟨2 * k.val + 1, by omega⟩
    [ selDc * isFirst * (hLo - fieldOfNat (wk.toNat % 2 ^ 32)),
      selDc * isFirst * (hHi - fieldOfNat (wk.toNat / 2 ^ 32)) ]
  flagBools ++ logicRes ++ h0FixedRes

/-- `CoreChipAir` v2 `d_chain` (`W[3][14] = 1`) algebraic residuals (`is_rom_blk = 1` ROM hash-chain OR
RPC `TAG_B2_CALL` / `TAG_PACK_CALL(mode=5)`, matching `gadgets.rs:1054-1114`). -/
def dChainResiduals (w : MacroRow EF) : List EF :=
  dChainResidualsWith (selDChain w) w

/-- Complete list of ALL `CoreChipAir` v2 algebraic residuals for one macro-row
(P0-1 predecessor-row-type constraints + P2-1 dead `s_E` removed and `W[3][18]` pinned to `0`;
strict witness degree `≤ 4` → outer sumcheck degree `≤ 5`, matching `gadgets.rs`!). -/
def coreChipV2Residuals (inv2_32 inv2 inv256 : EF) (xHi : Array EF)
    (w : MacroRow EF) (sIn : ShiftIn EF) : List EF :=
  coreBlake2bAirResiduals inv2_32 xHi w sIn ++
  cpuSharedResiduals w ++
  cpuAluResiduals w ++
  cpuMemExtResiduals w ++
  cpuIoResiduals w ++
  sRomResiduals w ++
  sMemResiduals w ++
  dMerkleResiduals w ++
  dPackResiduals inv2 inv256 w ++
  dChainResiduals w

end CoreChipConstraints

/-! ### Exact `CoreChipAir` v2 `16`-Leaf LogUp Packers (`§7.2`–`§7.4` + `#1238` + `#1241`) -/

/-- Shared 3 leaves `j = 0..2` of all `s_CPU` rows (`TAG_CPU_EXEC`, `TAG_ROM`, `step_b[0..2]` `TAG_XOR`). -/
def cpuSharedLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (eCur eNext : Fin 5 → GoldilocksExt5) :
    Array (GoldilocksExt5 × GoldilocksExt5) :=
  let step := w 1 0
  let pc := w 1 1
  let r0 := w 1 2
  let r1 := w 1 3
  let r2 := w 1 4
  let r3 := w 1 5
  let pcNext := w 1 6
  let rn0 := w 1 7
  let rn1 := w 1 8
  let rn2 := w 1 9
  let rn3 := w 1 10
  let stepNext := w 1 11
  let sb0 := w 1 12
  let sb1 := w 1 13
  let sb2 := w 1 14
  let op := w 1 15
  let a0 := w 1 16
  let a1 := w 1 17
  let a2 := w 1 18
  let imm := w 1 19
  let iCur : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagCpuExec
      [step, pc, r0, r1, r2, r3, eCur 0, eCur 1, eCur 2, eCur 3, eCur 4]⟩
  let iNxt : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagCpuExec
      [stepNext, pcNext, rn0, rn1, rn2, rn3, eNext 0, eNext 1, eNext 2, eNext 3, eNext 4]⟩
  let iRom : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagRom [pc, op, a0, a1, a2, imm]⟩
  let iSb0 : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [sb0, GoldilocksExt5.zero, sb0]⟩
  let iSb1 : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [sb1, GoldilocksExt5.zero, sb1]⟩
  let iSb2 : BusInteraction GoldilocksExt5 :=
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [sb2, GoldilocksExt5.zero, sb2]⟩
  #[leafOfTwo alphaLu iCur iNxt, leafOfTwo alphaLu iRom iSb0, leafOfTwo alphaLu iSb1 iSb2]

/-- `s_CpuAlu` (`W[3][3] = 1`) 16 LogUp leaves (`j = 0..2` shared, `j = 3..15` empty). -/
def cpuAluLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  cpuSharedLeaves alphaLu betaBus w
    (fun k => w 0 ⟨k.val, by omega⟩) (fun k => w 0 ⟨5 + k.val, by omega⟩) ++
  Array.replicate 13 emptyLeaf

/-- `s_CpuMemExt` (`W[3][4] = 1`) 16 LogUp leaves (`j = 0..2` shared, `j = 3..6` `TAG_MEM` & `dt_b`). -/
def cpuMemExtLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let step := w 1 0
  let r1 := w 1 3
  let imm := w 1 19
  let fb : Fin 5 → GoldilocksExt5 := fun k => w 0 ⟨5 + k.val, by omega⟩
  let fo : Fin 5 → GoldilocksExt5 := fun k => w 0 ⟨15 + k.val, by omega⟩
  let ec : Fin 5 → GoldilocksExt5 := fun k => w 2 ⟨k.val, by omega⟩
  let prevTs := w 2 5
  let dtB0 := w 2 6
  let dtB1 := w 2 7
  let dtB2 := w 2 8
  let meOh : Fin 8 → GoldilocksExt5 := fun k => w 2 ⟨9 + k.val, by omega⟩
  let cMemEn := (((meOh 0).add (meOh 1)).add (meOh 2)).add ((meOh 3).add (meOh 4))
  let cMemWr := meOh 1
  let addr := r1.add imm
  let tsNew := step.add GoldilocksExt5.one
  let iOld : BusInteraction GoldilocksExt5 :=
    ⟨cMemEn.neg, busFingerprint betaBus tagMem [addr, prevTs, fb 0, fb 1, fb 2, fb 3, fb 4]⟩
  let iLd : BusInteraction GoldilocksExt5 :=
    ⟨cMemEn.sub cMemWr, busFingerprint betaBus tagMem [addr, tsNew, fb 0, fb 1, fb 2, fb 3, fb 4]⟩
  let iSt : BusInteraction GoldilocksExt5 :=
    ⟨cMemWr, busFingerprint betaBus tagMem [addr, tsNew, ec 0, ec 1, ec 2, ec 3, ec 4]⟩
  let iDb0 : BusInteraction GoldilocksExt5 :=
    ⟨cMemEn, busFingerprint betaBus tagXor [dtB0, GoldilocksExt5.zero, dtB0]⟩
  let iDb1 : BusInteraction GoldilocksExt5 :=
    ⟨cMemEn, busFingerprint betaBus tagXor [dtB1, GoldilocksExt5.zero, dtB1]⟩
  let iDb2 : BusInteraction GoldilocksExt5 :=
    ⟨cMemEn, busFingerprint betaBus tagXor [dtB2, GoldilocksExt5.zero, dtB2]⟩
  cpuSharedLeaves alphaLu betaBus w ec fo ++
  #[leafOfOne alphaLu iOld, leafOfTwo alphaLu iLd iSt,
    leafOfTwo alphaLu iDb0 iDb1, leafOfOne alphaLu iDb2] ++
  Array.replicate 9 emptyLeaf

/-- `s_CpuIo` (`W[3][5] = 1`) 16 LogUp leaves (`j = 0..2` shared, `j = 3..10` single RPC calls). -/
def cpuIoLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let step := w 1 0
  let r0 := w 1 2
  let r1 := w 1 3
  let r2 := w 1 4
  let r3 := w 1 5
  let rn0 := w 1 7
  let rn1 := w 1 8
  let rn2 := w 1 9
  let rn3 := w 1 10
  let a1 := w 1 17
  let imm := w 1 19
  let ec : Fin 5 → GoldilocksExt5 := fun k => w 0 ⟨k.val, by omega⟩
  let ioOh : Fin 8 → GoldilocksExt5 := fun k => w 2 ⟨k.val, by omega⟩
  let l3 := leafOfOne alphaLu ⟨ioOh 0, busFingerprint betaBus tagPubIo [r1.add imm, rn0, rn1, rn2, rn3]⟩
  let l4 := leafOfOne alphaLu ⟨ioOh 1, busFingerprint betaBus tagB2Call [step, r0, r1, r2, a1, r3]⟩
  let l5 := leafOfOne alphaLu ⟨ioOh 2, busFingerprint betaBus tagB2MerkleCall [step, r0, r1, r2, a1]⟩
  let l6 := leafOfOne alphaLu ⟨ioOh 3, busFingerprint betaBus tagPackCall [step, z, r1, r2, r0, z, z]⟩
  let l7 := leafOfOne alphaLu ⟨ioOh 4, busFingerprint betaBus tagPackCall [step, ext5OfNat 4, r0, r1, r2, r3, ec 0]⟩
  let l8 := leafOfOne alphaLu ⟨ioOh 5, busFingerprint betaBus tagPackCall [step, ext5OfNat 5, r0, r1, z, z, z]⟩
  let l9 := leafOfOne alphaLu ⟨ioOh 6, busFingerprint betaBus tagB2Out [r0, a1, rn0, rn1, rn2, rn3]⟩
  let l10 := leafOfOne alphaLu ⟨ioOh 7, busFingerprint betaBus tagPackCall [step, a1, r0, z, rn0, rn1, z]⟩
  cpuSharedLeaves alphaLu betaBus w ec ec ++
  #[l3, l4, l5, l6, l7, l8, l9, l10] ++
  Array.replicate 5 emptyLeaf

/-- `s_Rom` (`W[3][6] = 1`) 16 LogUp leaves (`14` `TAG_XOR`, `TAG_ROM_CHAIN`, `TAG_ROM_BLK_AUTH`,
`-4 TAG_U64_PACK`, `-mult_rom TAG_ROM`, matching `gadgets.rs:1559-1607`). -/
def sRomLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let romPc := w 0 0
  let romHBlk := w 0 3
  let romBlk := w 0 4
  let romSlot := w 0 5
  let romOp := w 0 9
  let romA0 := w 0 10
  let romA1 := w 0 11
  let romA2 := w 0 12
  let multRom := w 0 13
  let ib : Fin 8 → GoldilocksExt5 := fun j => w 1 ⟨j.val, by omega⟩
  let xorBytes : Array GoldilocksExt5 :=
    #[w 0 1, w 0 2, romOp, romA0, romA1, romA2,
      ib 0, ib 1, ib 2, ib 3, ib 4, ib 5, ib 6, ib 7]
  let xorPairs := Array.ofFn (n := 7) fun s =>
    let b0 := xorBytes[2 * s.val]!
    let b1 := xorBytes[2 * s.val + 1]!
    leafOfTwo alphaLu
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [b0, z, b0]⟩
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [b1, z, b1]⟩
  let l7 := leafOfTwo alphaLu
    ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagRomChain [romPc]⟩
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagRomChain [romPc.add GoldilocksExt5.one]⟩
  let l8 := leafOfOne alphaLu
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagRomBlkAuth [romHBlk, romBlk]⟩
  let w0Lo := ((romOp.add ((ext5OfNat 256).mul romA0)).add
    ((ext5OfNat 65536).mul romA1)).add ((ext5OfNat 16777216).mul romA2)
  let immLo := lo32 ib
  let immHi := hi32 ib
  let immVal := immLo.add ((ext5OfNat (2 ^ 32)).mul immHi)
  let pairId := ((ext5OfNat 8).mul romHBlk).add romSlot
  let l9 := leafOfOne alphaLu
    ⟨(ext5OfNat 4).neg, busFingerprint betaBus tagU64Pack [pairId, w0Lo, romPc, immLo, immHi]⟩
  let l10 := leafOfOne alphaLu
    ⟨multRom.neg, busFingerprint betaBus tagRom [romPc, romOp, romA0, romA1, romA2, immVal]⟩
  xorPairs ++ #[l7, l8, l9, l10] ++ Array.replicate 5 emptyLeaf

/-- `s_Mem` (`W[3][7] = 1`) 16 LogUp leaves (`TAG_MEM_INIT`, `TAG_MEM` init/drain, `5` `TAG_XOR`). -/
def sMemLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let addr := w 0 0
  let ab0 := w 0 1
  let ab1 := w 0 2
  let fts := w 0 3
  let fb0 := w 0 4
  let fb1 := w 0 5
  let fb2 := w 0 6
  let l0 := leafOfTwo alphaLu
    ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagMemInit [addr]⟩
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagMemInit [addr.add GoldilocksExt5.one]⟩
  let l1 := leafOfTwo alphaLu
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagMem [addr, z, z, z, z, z, z]⟩
    ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagMem
      [addr, fts, w 0 7, w 0 8, w 0 9, w 0 10, w 0 11]⟩
  let l2 := leafOfTwo alphaLu
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [ab0, z, ab0]⟩
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [ab1, z, ab1]⟩
  let l3 := leafOfTwo alphaLu
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [fb0, z, fb0]⟩
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [fb1, z, fb1]⟩
  let l4 := leafOfOne alphaLu
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [fb2, z, fb2]⟩
  #[l0, l1, l2, l3, l4] ++ Array.replicate 11 emptyLeaf

/-- `d_merkle` (`W[3][12] = 1`) 16 LogUp leaves (RPC-authorized `-1 TAG_B2_MERKLE_CALL`,
matching `gadgets.rs:1715-1778`). -/
def dMerkleLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let hLeft := w 2 0
  let hRight := w 2 1
  let hNode := w 2 2
  let isV7 := w 2 3
  let callId := w 2 4
  let omV7 := GoldilocksExt5.one.sub isV7
  let h0Whir := digest64Words (blake2bDomainH0 5)
  let h0V7 := digest64Words (blake2bDomainH0 11)
  let pLeft := Array.ofFn (n := 2) fun s =>
    let l0 := 2 * s.val
    let l1 := 2 * s.val + 1
    let i0 : BusInteraction GoldilocksExt5 :=
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagB2Out
        [hLeft, ext5OfNat l0, w 0 ⟨l0, by omega⟩, w 0 ⟨8 + l0, by omega⟩,
         w 0 ⟨4 + l0, by omega⟩, w 0 ⟨12 + l0, by omega⟩]⟩
    let i1 : BusInteraction GoldilocksExt5 :=
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagB2Out
        [hLeft, ext5OfNat l1, w 0 ⟨l1, by omega⟩, w 0 ⟨8 + l1, by omega⟩,
         w 0 ⟨4 + l1, by omega⟩, w 0 ⟨12 + l1, by omega⟩]⟩
    leafOfTwo alphaLu i0 i1
  let pRight := Array.ofFn (n := 2) fun s =>
    let l0 := 2 * s.val
    let l1 := 2 * s.val + 1
    let i0 : BusInteraction GoldilocksExt5 :=
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagB2Out
        [hRight, ext5OfNat l0, w 1 ⟨l0, by omega⟩, w 1 ⟨8 + l0, by omega⟩,
         w 1 ⟨4 + l0, by omega⟩, w 1 ⟨12 + l0, by omega⟩]⟩
    let i1 : BusInteraction GoldilocksExt5 :=
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagB2Out
        [hRight, ext5OfNat l1, w 1 ⟨l1, by omega⟩, w 1 ⟨8 + l1, by omega⟩,
         w 1 ⟨4 + l1, by omega⟩, w 1 ⟨12 + l1, by omega⟩]⟩
    leafOfTwo alphaLu i0 i1
  let t128 := ext5OfNat 128
  let pIn := Array.ofFn (n := 4) fun l =>
    let wWhir0 := h0Whir[l.val]!
    let wV70 := h0V7[l.val]!
    let wWhir4 := h0Whir[4 + l.val]!
    let wV74 := h0V7[4 + l.val]!
    let lo0 := (omV7.mul (ext5OfNat (wWhir0.toNat % 2 ^ 32))).add
      (isV7.mul (ext5OfNat (wV70.toNat % 2 ^ 32)))
    let hi0 := (omV7.mul (ext5OfNat (wWhir0.toNat / 2 ^ 32))).add
      (isV7.mul (ext5OfNat (wV70.toNat / 2 ^ 32)))
    let lo4 := (omV7.mul (ext5OfNat (wWhir4.toNat % 2 ^ 32))).add
      (isV7.mul (ext5OfNat (wV74.toNat % 2 ^ 32)))
    let hi4 := (omV7.mul (ext5OfNat (wWhir4.toNat / 2 ^ 32))).add
      (isV7.mul (ext5OfNat (wV74.toNat / 2 ^ 32)))
    leafOfTwo alphaLu
      ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagB2In
        [hNode, ext5OfNat l.val, GoldilocksExt5.zero, lo0, hi0, t128, GoldilocksExt5.one]⟩
      ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagB2In
        [hNode, ext5OfNat l.val, GoldilocksExt5.one, lo4, hi4, t128, GoldilocksExt5.one]⟩
  let neg4 := (ext5OfNat 4).neg
  let pbase := (ext5OfNat 8).mul hNode
  let pMsgL := Array.ofFn (n := 2) fun s =>
    let p0 := 2 * s.val
    let p1 := 2 * s.val + 1
    leafOfTwo alphaLu
      ⟨neg4, busFingerprint betaBus tagU64Pack
        [pbase.add (ext5OfNat p0), w 0 ⟨2 * p0, by omega⟩, w 0 ⟨8 + 2 * p0, by omega⟩,
         w 0 ⟨2 * p0 + 1, by omega⟩, w 0 ⟨8 + 2 * p0 + 1, by omega⟩]⟩
      ⟨neg4, busFingerprint betaBus tagU64Pack
        [pbase.add (ext5OfNat p1), w 0 ⟨2 * p1, by omega⟩, w 0 ⟨8 + 2 * p1, by omega⟩,
         w 0 ⟨2 * p1 + 1, by omega⟩, w 0 ⟨8 + 2 * p1 + 1, by omega⟩]⟩
  let pMsgR := Array.ofFn (n := 2) fun s =>
    let p0 := 2 * s.val
    let p1 := 2 * s.val + 1
    leafOfTwo alphaLu
      ⟨neg4, busFingerprint betaBus tagU64Pack
        [pbase.add (ext5OfNat (4 + p0)), w 1 ⟨2 * p0, by omega⟩, w 1 ⟨8 + 2 * p0, by omega⟩,
         w 1 ⟨2 * p0 + 1, by omega⟩, w 1 ⟨8 + 2 * p0 + 1, by omega⟩]⟩
      ⟨neg4, busFingerprint betaBus tagU64Pack
        [pbase.add (ext5OfNat (4 + p1)), w 1 ⟨2 * p1, by omega⟩, w 1 ⟨8 + 2 * p1, by omega⟩,
         w 1 ⟨2 * p1 + 1, by omega⟩, w 1 ⟨8 + 2 * p1 + 1, by omega⟩]⟩
  let l12 := leafOfOne alphaLu
    ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagB2MerkleCall [callId, hNode, hLeft, hRight, isV7]⟩
  pLeft ++ pRight ++ pIn ++ pMsgL ++ pMsgR ++ #[l12] ++ Array.replicate 3 emptyLeaf

/-- `d_pack` (`W[3][13] = 1`) 16 LogUp leaves (RPC-authorized `-1 TAG_PACK_CALL(mode = 0..4)`,
matching `gadgets.rs:1780-1825`). -/
def dPackLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let xorPairs := Array.ofFn (n := 8) fun s =>
    let b0 := w 0 ⟨2 * s.val, by omega⟩
    let b1 := w 0 ⟨2 * s.val + 1, by omega⟩
    leafOfTwo alphaLu
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [b0, z, b0]⟩
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [b1, z, b1]⟩
  let b0 : Fin 8 → GoldilocksExt5 := fun j => w 0 ⟨j.val, by omega⟩
  let b1 : Fin 8 → GoldilocksExt5 := fun j => w 0 ⟨8 + j.val, by omega⟩
  let lo0 := lo32 b0
  let hi0 := hi32 b0
  let lo1 := lo32 b1
  let hi1 := hi32 b1
  let q0 := w 1 5
  let mode := w 1 6
  let callId := w 1 7
  let in0 := w 1 8
  let in1 := w 1 9
  let extra := w 1 10
  let moh0 := w 2 0
  let moh3 := w 2 3
  let moh4 := w 2 4
  let pairId := w 2 5
  let out0 := w 2 6
  let out1 := w 2 7
  let packMult := ((ext5OfNat 4).neg).mul (moh0.add moh4)
  let l12 := leafOfOne alphaLu
    ⟨packMult, busFingerprint betaBus tagU64Pack [pairId, lo0, hi0, lo1, hi1]⟩
  let c128 := ext5OfNat 128
  let l13 := leafOfOne alphaLu
    ⟨moh3, busFingerprint betaBus tagXor [q0, c128, q0.add c128]⟩
  let l15 := leafOfOne alphaLu
    ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagPackCall
      [callId, mode, in0, in1, out0, out1, extra]⟩
  xorPairs ++ Array.replicate 4 emptyLeaf ++ #[l12, l13, emptyLeaf, l15]

/-- `d_chain` (`W[3][14] = 1`) 16 LogUp leaves (ROM hash-chain with 3-arg `TAG_ROM_HASH_CHAIN` `#1238`
OR RPC `TAG_B2_CALL` / `TAG_PACK_CALL(mode=5)`, matching `gadgets.rs:1827-1873`). -/
def dChainLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let tLo := w 2 0
  let f0 := w 2 1
  let hCur := w 2 2
  let hPrev := w 2 3
  let isFirst := w 2 4
  let hasStateMsg := w 2 5
  let isRomBlk := w 2 6
  let hasB2In := w 2 7
  let domId := w 2 8
  let hState := w 2 9
  let msgPairBase := w 2 10
  let callId := w 2 11
  let romBlkIdx := w 2 12
  let isRomFirst := w 2 14
  let domOrHPrev := w 2 15
  let pIn := Array.ofFn (n := 4) fun l =>
    leafOfTwo alphaLu
      ⟨hasB2In.neg, busFingerprint betaBus tagB2In
        [hCur, ext5OfNat l.val, z, w 0 ⟨2 * l.val, by omega⟩, w 0 ⟨2 * l.val + 1, by omega⟩, tLo, f0]⟩
      ⟨hasB2In.neg, busFingerprint betaBus tagB2In
        [hCur, ext5OfNat l.val, GoldilocksExt5.one,
         w 0 ⟨2 * (4 + l.val), by omega⟩, w 0 ⟨2 * (4 + l.val) + 1, by omega⟩, tLo, f0]⟩
  let hasPrevOut := hasB2In.sub isFirst
  let pPrev := Array.ofFn (n := 2) fun s =>
    let l0 := 2 * s.val
    let l1 := 2 * s.val + 1
    leafOfTwo alphaLu
      ⟨hasPrevOut, busFingerprint betaBus tagB2Out
        [hPrev, ext5OfNat l0, w 0 ⟨2 * l0, by omega⟩, w 0 ⟨2 * l0 + 1, by omega⟩,
         w 0 ⟨2 * (4 + l0), by omega⟩, w 0 ⟨2 * (4 + l0) + 1, by omega⟩]⟩
      ⟨hasPrevOut, busFingerprint betaBus tagB2Out
        [hPrev, ext5OfNat l1, w 0 ⟨2 * l1, by omega⟩, w 0 ⟨2 * l1 + 1, by omega⟩,
         w 0 ⟨2 * (4 + l1), by omega⟩, w 0 ⟨2 * (4 + l1) + 1, by omega⟩]⟩
  let l6 := leafOfOne alphaLu
    ⟨isFirst, busFingerprint betaBus tagV7Circ [z, domId, w 0 12, w 0 13, w 0 14, w 0 15]⟩
  let romCont := isRomBlk.sub isRomFirst
  let l7 := leafOfTwo alphaLu
    ⟨isRomBlk.neg, busFingerprint betaBus tagRomHashChain [hCur, romBlkIdx, f0]⟩
    ⟨romCont, busFingerprint betaBus tagRomHashChain [hPrev, romBlkIdx.sub GoldilocksExt5.one, z]⟩
  let pStOut := Array.ofFn (n := 2) fun s =>
    let l0 := 2 * s.val
    let l1 := 2 * s.val + 1
    leafOfTwo alphaLu
      ⟨hasStateMsg, busFingerprint betaBus tagB2Out
        [hState, ext5OfNat l0, w 1 ⟨2 * l0, by omega⟩, w 1 ⟨2 * l0 + 1, by omega⟩,
         w 1 ⟨2 * (4 + l0), by omega⟩, w 1 ⟨2 * (4 + l0) + 1, by omega⟩]⟩
      ⟨hasStateMsg, busFingerprint betaBus tagB2Out
        [hState, ext5OfNat l1, w 1 ⟨2 * l1, by omega⟩, w 1 ⟨2 * l1 + 1, by omega⟩,
         w 1 ⟨2 * (4 + l1), by omega⟩, w 1 ⟨2 * (4 + l1) + 1, by omega⟩]⟩
  let stMult := ((ext5OfNat 4).neg).mul hasStateMsg
  let pStPack := Array.ofFn (n := 4) fun p =>
    leafOfOne alphaLu
      ⟨stMult, busFingerprint betaBus tagU64Pack
        [msgPairBase.add (ext5OfNat p.val),
         w 1 ⟨4 * p.val, by omega⟩, w 1 ⟨4 * p.val + 1, by omega⟩,
         w 1 ⟨4 * p.val + 2, by omega⟩, w 1 ⟨4 * p.val + 3, by omega⟩]⟩
  let l14 := leafOfTwo alphaLu
    ⟨(hasB2In.sub isRomBlk).neg, busFingerprint betaBus tagB2Call
      [callId, hCur, tLo, f0, isFirst, domOrHPrev]⟩
    ⟨hasStateMsg.neg, busFingerprint betaBus tagPackCall
      [callId, ext5OfNat 5, msgPairBase, hState, z, z, z]⟩
  let l15 := leafOfOne alphaLu
    ⟨((ext5OfNat 8).neg).mul isRomBlk, busFingerprint betaBus tagRomBlkAuth [hCur, romBlkIdx]⟩
  pIn ++ pPrev ++ #[l6, l7] ++ pStOut ++ pStPack ++ #[l14, l15]

/-- `d_pub` (`W[3][15] = 1`) 16 LogUp leaves: RESTRICTED EXCLUSIVELY to `progRomDigest64`
at fixed `romIoBaseFixed = 0x10000..0x10004` (`#1241`) and 3-arg `TAG_ROM_HASH_CHAIN(h_last, blk_last, 1)`
(`#1238`)! Physically incapable of emitting any statement `TAG_PUB_IO(0..11)`! -/
def dPubLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let romBase := ext5OfNat romIoBaseFixed
  let hLast := w 2 1
  let blkLast := w 2 2
  let pPub := Array.ofFn (n := 2) fun s =>
    let k0 := 2 * s.val
    let k1 := 2 * s.val + 1
    leafOfTwo alphaLu
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagPubIo
        [romBase.add (ext5OfNat k0), w 0 ⟨4 * k0, by omega⟩, w 0 ⟨4 * k0 + 1, by omega⟩,
         w 0 ⟨4 * k0 + 2, by omega⟩, w 0 ⟨4 * k0 + 3, by omega⟩]⟩
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagPubIo
        [romBase.add (ext5OfNat k1), w 0 ⟨4 * k1, by omega⟩, w 0 ⟨4 * k1 + 1, by omega⟩,
         w 0 ⟨4 * k1 + 2, by omega⟩, w 0 ⟨4 * k1 + 3, by omega⟩]⟩
  let pOut := Array.ofFn (n := 2) fun s =>
    let l0 := 2 * s.val
    let l1 := 2 * s.val + 1
    leafOfTwo alphaLu
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagB2Out
        [hLast, ext5OfNat l0, w 0 ⟨2 * l0, by omega⟩, w 0 ⟨2 * l0 + 1, by omega⟩,
         w 0 ⟨2 * (4 + l0), by omega⟩, w 0 ⟨2 * (4 + l0) + 1, by omega⟩]⟩
      ⟨GoldilocksExt5.one, busFingerprint betaBus tagB2Out
        [hLast, ext5OfNat l1, w 0 ⟨2 * l1, by omega⟩, w 0 ⟨2 * l1 + 1, by omega⟩,
         w 0 ⟨2 * (4 + l1), by omega⟩, w 0 ⟨2 * (4 + l1) + 1, by omega⟩]⟩
  let l4 := leafOfTwo alphaLu
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagPubIo
      [romBase.add (ext5OfNat 4), blkLast, z, z, z]⟩
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagRomHashChain
      [hLast, blkLast, GoldilocksExt5.one]⟩
  pPub ++ pOut ++ #[l4] ++ Array.replicate 11 emptyLeaf

/-- Evaluate the combined degree `≤ 4` `CoreChipAir` v2 algebraic constraint residual at
`(xHi, w, sIn)` folded under powers of `zeta`. -/
def evalCoreBankedAirResidual (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5)
    (zeta : GoldilocksExt5) : GoldilocksExt5 :=
  foldResiduals zeta (coreChipV2Residuals inv2_32Ext5 inv2Ext5 inv256Ext5 xHi w sIn)

/-- Evaluate all 16 selector-multiplexed `CoreChipAir` v2 LogUp leaves `(N_j, D_j)` across all
17 mutually exclusive modes (`s_G`, `s_B_init`, `s_B_fin`, `s_Lut`, `s_CpuAlu`, `s_CpuMemExt`,
`s_CpuIo`, `s_Rom`, `s_Mem`, `s_M0..s_M3`, `d_merkle`, `d_pack`, `d_chain`, `d_pub`; dead `s_E` &
`ConstExt5Lut(8)` REMOVED per Helium QC P2-1!) and fold them bilinearly at `rSlot[0..4]`. -/
def evalCore16LogupLeaves (alphaLu betaBus : GoldilocksExt5)
    (xHi rSlot : Array GoldilocksExt5) (w : MacroRow GoldilocksExt5)
    (sIn : ShiftIn GoldilocksExt5) : Option (GoldilocksExt5 × GoldilocksExt5) := do
  if rSlot.size != 4 then failure
  let sG := selG w
  let sBI := selBInit w
  let sBF := selBFin w
  let sT := selTCore w
  let sLut := sT.mul (selSubLut w)
  let sAlu := sT.mul (selTSub w ⟨0, by decide⟩)
  let sMe := sT.mul (selTSub w ⟨1, by decide⟩)
  let sIo := sT.mul (selTSub w ⟨2, by decide⟩)
  let sR := sT.mul (selTSub w ⟨3, by decide⟩)
  let sM := sT.mul (selTSub w ⟨4, by decide⟩)
  let sM0 := sT.mul (selTSub w ⟨5, by decide⟩)
  let sM1 := sT.mul (selTSub w ⟨6, by decide⟩)
  let sM2 := sT.mul (selTSub w ⟨7, by decide⟩)
  let sM3 := sT.mul (selTSub w ⟨8, by decide⟩)
  let sDm := sT.mul (selTSub w ⟨9, by decide⟩)
  let sDp := sT.mul (selTSub w ⟨10, by decide⟩)
  let sDc := sT.mul (selTSub w ⟨11, by decide⟩)
  let sDu := sT.mul (selTSub w ⟨12, by decide⟩)
  let lG := gCallLeaves alphaLu betaBus xHi w sIn
  let lBI := b2InitLeaves alphaLu betaBus xHi w
  let lBF := b2FinLeaves alphaLu betaBus xHi w sIn
  let lLut := tableLeaves alphaLu betaBus xHi w
  let lAlu := cpuAluLeaves alphaLu betaBus w
  let lMe := cpuMemExtLeaves alphaLu betaBus w
  let lIo := cpuIoLeaves alphaLu betaBus w
  let lR := sRomLeaves alphaLu betaBus w
  let lM := sMemLeaves alphaLu betaBus w
  let lM0 := msgScheduleLeaves ⟨0, by decide⟩ alphaLu betaBus w
  let lM1 := msgScheduleLeaves ⟨1, by decide⟩ alphaLu betaBus w
  let lM2 := msgScheduleLeaves ⟨2, by decide⟩ alphaLu betaBus w
  let lM3 := msgScheduleLeaves ⟨3, by decide⟩ alphaLu betaBus w
  let lDm := dMerkleLeaves alphaLu betaBus w
  let lDp := dPackLeaves alphaLu betaBus w
  let lDc := dChainLeaves alphaLu betaBus w
  let lDu := dPubLeaves alphaLu betaBus w
  let modes : Array (GoldilocksExt5 × Array (GoldilocksExt5 × GoldilocksExt5)) := #[
    (sG, lG), (sBI, lBI), (sBF, lBF), (sLut, lLut),
    (sAlu, lAlu), (sMe, lMe), (sIo, lIo), (sR, lR), (sM, lM),
    (sM0, lM0), (sM1, lM1), (sM2, lM2), (sM3, lM3),
    (sDm, lDm), (sDp, lDp), (sDc, lDc), (sDu, lDu)
  ]
  let mut nums := Array.mkEmpty 16
  let mut dens := Array.mkEmpty 16
  for j in [0:16] do
    let mut accN := GoldilocksExt5.zero
    let mut accD := GoldilocksExt5.zero
    for (sel, arr) in modes do
      let (nj, dj) := arr[j]!
      accN := accN.add (sel.mul nj)
      accD := accD.add (sel.mul dj)
    nums := nums.push accN
    dens := dens.push accD
  let nVal ← mleEval nums rSlot
  let dVal ← mleEval dens rSlot
  some (nVal, dVal)

/-- Evaluate the four degree-2 shift-batching column-group weights `(w_A, w_B, w_S, w_C)`
at `xWhir` (`xWhir.size == m`, `zHi.size == m - 2`, `whir-d2-interface-spec.md` §4.3 Step 5 + P0-1):
- `w_A(x)` (`cols 0..7`): `base + muA * bank2 * eq_π_a + muB * bank3 * eq_π_b`
- `w_B(x)` (`cols 8..15`): `base + muC * bank2 * eq_π_c + muD * bank3 * eq_π_d`
- `w_S(x)` (`cols 16..17`, `s_G, s_B_init`): `base + bank3 * (muA * eq_π_a + muB * eq_π_b + muC * eq_π_c + muD * eq_π_d)`
- `w_C(x)` (`cols 18..19`): `base`. -/
def evalShiftBatchWeights (z0 z1 muA muB muC muD : GoldilocksExt5)
    (zHi xWhir : Array GoldilocksExt5) :
    Option (GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5) := do
  if xWhir.size < 2 || zHi.size + 2 != xWhir.size then failure
  let b0 := xWhir[0]!
  let b1 := xWhir[1]!
  let xHi := xWhir.extract 2 xWhir.size
  let eqBankCur := (eqBit z0 b0).mul (eqBit z1 b1)
  let eqBank2 := (GoldilocksExt5.one.sub b0).mul b1 -- bank `(0, 1)` = Bank 2
  let eqBank3 := b0.mul b1                           -- bank `(1, 1)` = Bank 3
  let eqCur ← eqEval zHi xHi
  let baseW := eqBankCur.mul eqCur
  let pa := eqPiA zHi xHi
  let pb := eqPiB zHi xHi
  let pc := eqPiC zHi xHi
  let pd := eqPiD zHi xHi
  let wA := (baseW.add (muA.mul (eqBank2.mul pa))).add (muB.mul (eqBank3.mul pb))
  let wB := (baseW.add (muC.mul (eqBank2.mul pc))).add (muD.mul (eqBank3.mul pd))
  let selShift := ((muA.mul pa).add (muB.mul pb)).add ((muC.mul pc).add (muD.mul pd))
  let wS := baseW.add (eqBank3.mul selShift)
  some (wA, wB, wS, baseW)

/-- Compute the claimed shift-batching initial sum from `(W_cur, W_shift[40])` and
`(z0, z1, muA, muB, muC, muD, gammaSh)` (`whir-d2-interface-spec.md` §4.3 Step 5 + P0-1). -/
def shiftBatchInitialClaim (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5)
    (z0 z1 muA muB muC muD gammaSh : GoldilocksExt5) : GoldilocksExt5 :=
  Id.run do
    let gammas := powersExt5 gammaSh 20
    let mut acc := GoldilocksExt5.zero
    -- Current banked evaluations folded at `(z0, z1)` across all 20 columns
    for cf in List.finRange 20 do
      let folded := foldQuad (w 0 cf) (w 1 cf) (w 2 cf) (w 3 cf) z0 z1
      acc := acc.add (gammas[cf.val]!.mul folded)
    -- Shifted byte evaluations (`a_in, b_in` on cols 0..7; `c_in, d_in` on cols 8..15)
    for jf in List.finRange 8 do
      let gA := gammas[jf.val]!
      let gB := gammas[8 + jf.val]!
      acc := acc.add (gA.mul ((muA.mul (sIn.aIn jf)).add (muB.mul (sIn.bIn jf))))
      acc := acc.add (gB.mul ((muC.mul (sIn.cIn jf)).add (muD.mul (sIn.dIn jf))))
    -- P0-1 shifted selector evaluations (`s_g_prev[0..4]` on col 16, `s_b_init_prev[0..4]` on col 17)
    let sgShift :=
      ((muA.mul (sIn.sGPrev 0)).add (muB.mul (sIn.sGPrev 1))).add
      ((muC.mul (sIn.sGPrev 2)).add (muD.mul (sIn.sGPrev 3)))
    let sbiShift :=
      ((muA.mul (sIn.sBInitPrev 0)).add (muB.mul (sIn.sBInitPrev 1))).add
      ((muC.mul (sIn.sBInitPrev 2)).add (muD.mul (sIn.sBInitPrev 3)))
    acc := acc.add (gammas[16]!.mul sgShift)
    acc := acc.add (gammas[17]!.mul sbiShift)
    return acc

/-- Combine 20 column targets with the 4 shift-batching weights `(wA, wB, wS, wC)` and `gammaSh`
(`sumA` cols `0..8`, `sumB` cols `8..16`, `sumS` cols `16..18`, `sumC` cols `18..20`). -/
def evalShiftBatchTarget (wA wB wS wC gammaSh : GoldilocksExt5)
    (targets : Array GoldilocksExt5) : Option GoldilocksExt5 := do
  if targets.size != 20 then failure
  let gammas := powersExt5 gammaSh 20
  let mut sumA := GoldilocksExt5.zero
  let mut sumB := GoldilocksExt5.zero
  let mut sumS := GoldilocksExt5.zero
  let mut sumC := GoldilocksExt5.zero
  for c in [0:8] do
    sumA := sumA.add (gammas[c]!.mul targets[c]!)
  for c in [8:16] do
    sumB := sumB.add (gammas[c]!.mul targets[c]!)
  for c in [16:18] do
    sumS := sumS.add (gammas[c]!.mul targets[c]!)
  for c in [18:20] do
    sumC := sumC.add (gammas[c]!.mul targets[c]!)
  some (((wA.mul sumA).add (wB.mul sumB)).add ((wS.mul sumS).add (wC.mul sumC)))

/-! ## 5. Complete Transparent & ZK `air_section` Verifiers (Shared by `Hop 3` & `Hop 4`) -/

/-- Verified output of a transparent `air_section` (`F9 04`), feeding into `verifyTransparentMultiWith`. -/
structure OuterAirTransparentResult where
  root0   : Digest64
  zWhir   : Array GoldilocksExt5
  targets : Array GoldilocksExt5
  deriving DecidableEq, Repr, Inhabited

/-- Generic transparent `air_section` (`F9 04`) verifier parameterized by the AIR constraint
evaluator `evalAir` and 16-leaf LogUp evaluator `evalLeaves` (shared identically between
`§7 CoreChipAir` v2 and `§8 WhirVerAir`). -/
def verifyAirSectionTransparentWithSpec (H : WhirHashOracle)
    (evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5)
    (evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5))
    (p : WhirParams) (pubIoBytes : ByteArray) (signedPubEntries : Array SignedPubEntry)
    (airBytes : ByteArray) : Option OuterAirTransparentResult := do
  if p.mode != .transparent || p.numCols != 20 || p.logNumRows < 2 then failure
  let (mode, cur0) ← TwoCursor.init airBytes
  if mode != .transparent then failure
  let ch0 := initAirChallengerWith H p pubIoBytes
  -- Step 1: Commit `root_0` FIRST
  let (cur1, root0) ← cur0.readFrontDigest64
  let ch1 := ch0.observeDigest64 root0
  -- Step 2: Sample LogUp bus challenges `(alphaLu, betaBus)` & compute signed `pub_rat`
  let (ch2, alphaLu) ← sampleChallengeExt5With H ch1
  let (ch3, betaBus) ← sampleChallengeExt5With H ch2
  let pubRat ← computeSignedPubRat alphaLu betaBus signedPubEntries
  -- Step 3: `4`-ary GKR Rational LogUp over `L_gkr = m + 2` bits
  let (cur2, ch4, rLu, vNum, vDen) ←
    verifyGkrLogupTransparentWith H (p.logNumRows + 2) pubRat cur1 ch3
  if rLu.size != p.logNumRows + 2 then failure
  let rSlot := rLu.extract 0 4
  let rHiLu := rLu.extract 4 rLu.size
  -- Step 4: Outer degree-5 `4`-row banked AIR + `16`-leaf LogUp sumcheck (`m - 2` rounds)
  let mHi := p.logNumRows - 2
  let mut t := ch4
  let mut tauHi := Array.mkEmpty mHi
  for _ in [0:mHi] do
    let (t', ti) ← sampleChallengeExt5With H t
    t := t'
    tauHi := tauHi.push ti
  let (t1, zeta) ← sampleChallengeExt5With H t
  let (t2, lamNum) ← sampleChallengeExt5With H t1
  let (t3, lamDen) ← sampleChallengeExt5With H t2
  let mut claimAir := (lamNum.mul vNum).add (lamDen.mul vDen)
  let mut c := cur2
  t := t3
  let mut zHi := Array.mkEmpty mHi
  for _ in [0:mHi] do
    let (c', t', alpha, nextClaim) ← recvSumcheckPolyWith H 5 claimAir c t
    c := c'
    t := t'
    claimAir := nextClaim
    zHi := zHi.push alpha
  -- Read `80` banked evals `W_cur` + `40` shifted evals `W_shift` (`120` `Ext5`s, P0-1)
  let mut w120 := Array.mkEmpty 120
  for _ in [0:120] do
    let (c', v) ← c.readFrontExt5
    c := c'
    w120 := w120.push v
  t := observeExt5SliceWith H t w120
  let wCur ← macroRowOfArray (w120.extract 0 80)
  let wShift ← shiftInOfArray (w120.extract 80 120)
  let eqTauZ ← eqEval tauHi zHi
  let eqRluZ ← eqEval rHiLu zHi
  let airVal := evalAir zHi wCur wShift zeta
  let (luNum, luDen) ← evalLeaves alphaLu betaBus zHi rSlot wCur wShift
  let expectedAir := (eqTauZ.mul airVal).add
    (eqRluZ.mul ((lamNum.mul luNum).add (lamDen.mul luDen)))
  if expectedAir != claimAir then failure
  -- Step 5: Degree-2 shift-batching sumcheck (`m` rounds, 4 groups `[w_A, w_B, w_S, w_C]`)
  let (t4, z0) ← sampleChallengeExt5With H t
  let (t5, z1) ← sampleChallengeExt5With H t4
  let (t6, muA) ← sampleChallengeExt5With H t5
  let (t7, muB) ← sampleChallengeExt5With H t6
  let (t8, muC) ← sampleChallengeExt5With H t7
  let (t9, muD) ← sampleChallengeExt5With H t8
  let (t10, gammaSh) ← sampleChallengeExt5With H t9
  let mut claimSh := shiftBatchInitialClaim wCur wShift z0 z1 muA muB muC muD gammaSh
  t := t10
  let mut zWhir := Array.mkEmpty p.logNumRows
  for _ in [0:p.logNumRows] do
    let (c', t', alpha, nextClaim) ← recvSumcheckPolyWith H 2 claimSh c t
    c := c'
    t := t'
    claimSh := nextClaim
    zWhir := zWhir.push alpha
  let mut targets := Array.mkEmpty 20
  for _ in [0:20] do
    let (c', v) ← c.readFrontExt5
    c := c'
    targets := targets.push v
  let _tEnd := observeExt5SliceWith H t targets
  if !c.finish then failure
  let (wA, wB, wS, wC) ← evalShiftBatchWeights z0 z1 muA muB muC muD zHi zWhir
  let expectedSh ← evalShiftBatchTarget wA wB wS wC gammaSh targets
  if expectedSh != claimSh then failure
  some { root0, zWhir, targets }

/-- Verify a transparent `CoreChipAir` v2 `air_section` (`F9 04`) bound to
`(p, pubIoBytes, signedPubEntries)` (`whir-d2-interface-spec.md` §4.3 & §7.5). -/
def verifyAirSectionTransparentWith (H : WhirHashOracle)
    (p : WhirParams) (pubIoBytes : ByteArray) (signedPubEntries : Array SignedPubEntry)
    (airBytes : ByteArray) : Option OuterAirTransparentResult :=
  verifyAirSectionTransparentWithSpec H evalCoreBankedAirResidual evalCore16LogupLeaves
    p pubIoBytes signedPubEntries airBytes

/-- Verified output of a ZK `air_section` (`F9 05`), feeding into `verifyWhirZkWithWeightWith`. -/
structure OuterAirZkResult where
  root0      : Digest64
  zWhir      : Array GoldilocksExt5
  targetsExt : Array GoldilocksExt5
  extraMask  : ExtraMaskOpening
  deriving DecidableEq, Repr, Inhabited

/-- Generic hiding ZK `air_section` (`F9 05`) verifier parameterized by `(evalAir, evalLeaves)`
(shared identically between `§7 CoreChipAir` v2 and `§8 WhirVerAir`). -/
def verifyAirSectionZkWithSpec (H : WhirHashOracle)
    (evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5)
    (evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5))
    (p : WhirParams) (layout : Hop4ZkMaskLayout) (pubIoBytes : ByteArray)
    (signedPubEntries : Array SignedPubEntry) (airBytes : ByteArray) :
    Option OuterAirZkResult := do
  if p.mode != .zk || p.numCols != 20 || p.logNumRows < 2 then failure
  let (mode, cur0) ← TwoCursor.init airBytes
  if mode != .zk then failure
  let ch0 := initAirChallengerWith H p pubIoBytes
  -- Step 1: Commit `root_0` FIRST
  let (cur1, root0) ← cur0.readFrontDigest64
  let ch1 := ch0.observeDigest64 root0
  -- Step 2: Sample LogUp bus challenges `(alphaLu, betaBus)` & compute signed `pub_rat`
  let (ch2, alphaLu) ← sampleChallengeExt5With H ch1
  let (ch3, betaBus) ← sampleChallengeExt5With H ch2
  let pubRat ← computeSignedPubRat alphaLu betaBus signedPubEntries
  -- Step 3: ZK `4`-ary GKR Rational LogUp over `L_gkr = m + 2` bits
  let (cur2, ch4, rLu, yFinal, vNum, vDen, gkrRecords) ←
    verifyGkrLogupZkWith H (p.logNumRows + 2) alphaLu pubRat cur1 ch3
  if rLu.size != p.logNumRows + 2 then failure
  let rSlot := rLu.extract 0 4
  let rHiLu := rLu.extract 4 rLu.size
  -- Step 4: ZK outer degree-5 `4`-row banked AIR + `16`-leaf LogUp sumcheck (`m - 1` rounds)
  let mHi := p.logNumRows - 2
  let mut t := ch4
  let mut tauHi := Array.mkEmpty mHi
  for _ in [0:mHi] do
    let (t', ti) ← sampleChallengeExt5With H t
    t := t'
    tauHi := tauHi.push ti
  let (t1, zeta) ← sampleChallengeExt5With H t
  let (t2, lamNum) ← sampleChallengeExt5With H t1
  let (t3, lamDen) ← sampleChallengeExt5With H t2
  let (c0, offsetAir) ← cur2.readFrontExt5
  t := observeTaggedWith H t3 .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty offsetAir)
  let mut claimAir := ((lamNum.mul vNum).add (lamDen.mul vDen)).add offsetAir
  let mut c := c0
  let mut zHi := Array.mkEmpty mHi
  for _ in [0:mHi] do
    let (c', t', alpha, nextClaim) ← recvSumcheckPolyWith H 5 claimAir c t
    c := c'
    t := t'
    claimAir := nextClaim
    zHi := zHi.push alpha
  -- Extra MSB variable `x_m` round (`z_m ≠ 1`)
  let (c1, t4, zM, claimAirEnd) ← recvSumcheckPolyWith H 5 claimAir c t
  if zM == GoldilocksExt5.one then failure
  c := c1
  t := t4
  -- Read `80` MSB-blinded `W_cur` + `40` MSB-blinded `W_shift` (`120` `Ext5`s, P0-1)
  let mut w120 := Array.mkEmpty 120
  for _ in [0:120] do
    let (c', v) ← c.readFrontExt5
    c := c'
    w120 := w120.push v
  t := observeExt5SliceWith H t w120
  let wCur ← macroRowOfArray (w120.extract 0 80)
  let wShift ← shiftInOfArray (w120.extract 80 120)
  let eqTauZ ← eqEval tauHi zHi
  let eqRluZ ← eqEval rHiLu zHi
  let airVal := evalAir zHi wCur wShift zeta
  let (luNum, luDen) ← evalLeaves alphaLu betaBus zHi rSlot wCur wShift
  let expectedAirNoMask := (GoldilocksExt5.one.sub zM).mul
    ((eqTauZ.mul airVal).add
      (((GoldilocksExt5.one.sub yFinal).mul eqRluZ).mul
        ((lamNum.mul luNum).add (lamDen.mul luDen))))
  let maskEvalAir := claimAirEnd.sub expectedAirNoMask
  let zAirExt := zHi.push zM
  -- Step 5: ZK degree-2 shift-batching sumcheck over `(x_0..x_{m-1}, x_m)` (`m + 1` rounds, 4 groups)
  let (t5, z0) ← sampleChallengeExt5With H t
  let (t6, z1) ← sampleChallengeExt5With H t5
  let (t7, muA) ← sampleChallengeExt5With H t6
  let (t8, muB) ← sampleChallengeExt5With H t7
  let (t9, muC) ← sampleChallengeExt5With H t8
  let (t10, muD) ← sampleChallengeExt5With H t9
  let (t11, gammaSh) ← sampleChallengeExt5With H t10
  let (c2, offsetSh) ← c.readFrontExt5
  c := c2
  t := observeTaggedWith H t11 .whirSumcheck (GoldilocksExt5.pushBytes ByteArray.empty offsetSh)
  let rawShClaim := shiftBatchInitialClaim wCur wShift z0 z1 muA muB muC muD gammaSh
  let mut claimSh := rawShClaim.add offsetSh
  let mut zWhir := Array.mkEmpty p.logNumRows
  for _ in [0:p.logNumRows] do
    let (c', t', alpha, nextClaim) ← recvSumcheckPolyWith H 2 claimSh c t
    c := c'
    t := t'
    claimSh := nextClaim
    zWhir := zWhir.push alpha
  let (c3, t12, zMSh, claimShEnd) ← recvSumcheckPolyWith H 2 claimSh c t
  if zMSh == GoldilocksExt5.one then failure
  c := c3
  t := t12
  let mut targetsExt := Array.mkEmpty 20
  for _ in [0:20] do
    let (c', v) ← c.readFrontExt5
    c := c'
    targetsExt := targetsExt.push v
  t := observeExt5SliceWith H t targetsExt
  let (wA, wB, wS, wC) ← evalShiftBatchWeights z0 z1 muA muB muC muD zHi zWhir
  let rawShTarget ← evalShiftBatchTarget wA wB wS wC gammaSh targetsExt
  let eqZm := eqBit zM zMSh
  let maskEvalSh := claimShEnd.sub (eqZm.mul rawShTarget)
  let zShExt := zWhir.push zMSh
  -- Batch ALL `2 * numGkrLayers + 4` mask linear functionals under `eta`
  let (t13, eta) ← sampleChallengeExt5With H t
  let (msbWeights, maskComb) := buildHop4ZkMaskBatch layout pubRat gkrRecords rLu yFinal
    lamNum lamDen offsetAir zAirExt maskEvalAir offsetSh zShExt maskEvalSh eta
  let mut rDots := Array.mkEmpty 20
  for _ in [0:20] do
    let (c', v) ← c.readFrontExt5
    c := c'
    rDots := rDots.push v
  let _tEnd := observeExt5SliceWith H t13 rDots
  if !c.finish then failure
  some {
    root0, zWhir, targetsExt
    extraMask := { msbCoord := zMSh, msbWeights, rDots, maskEval := maskComb }
  }

/-- Verify a hiding ZK `CoreChipAir` v2 `air_section` (`F9 05`) bound to
`(p, pubIoBytes, signedPubEntries)` (`whir-d2-interface-spec.md` §4.3 & §7.5). -/
def verifyAirSectionZkWith (H : WhirHashOracle)
    (p : WhirParams) (layout : Hop4ZkMaskLayout) (pubIoBytes : ByteArray)
    (signedPubEntries : Array SignedPubEntry) (airBytes : ByteArray) :
    Option OuterAirZkResult :=
  verifyAirSectionZkWithSpec H evalCoreBankedAirResidual evalCore16LogupLeaves
    p layout pubIoBytes signedPubEntries airBytes

/-! ## 6. Pure Mathlib-Free Executable `MicroVm` (`op = 0..25`), `VmAsm`, and `progVerifyWhirCore` -/

-- Frozen `s_CPU` opcodes (`whir-d2-interface-spec.md` §7.3 & `micro_vm.rs:24-53`).
def opAddLin        : Nat := 0
def opSub           : Nat := 1
def opMul           : Nat := 2
def opMovFromR0     : Nat := 3
def opBeq           : Nat := 4
def opBne           : Nat := 5
def opJmpJalJr      : Nat := 6
def opReadWitScalar : Nat := 7
def opReadWitExt5   : Nat := 8
def opHaltAccept    : Nat := 9
def opLoadMem       : Nat := 10
def opStoreMem      : Nat := 11
def opExt5MulMem    : Nat := 12
def opExt5AddMem    : Nat := 13
def opExt5SubMem    : Nat := 14
def opExt5MulR0     : Nat := 15
def opExt5MulXAddR0 : Nat := 16
def opExt5GetLimb   : Nat := 17
def opReadPubIo     : Nat := 18
def opB2CompressInit : Nat := 19
def opB2MerkleNode  : Nat := 20
def opB2FeedValPair : Nat := 21
def opB2FeedU32Pair : Nat := 22
def opB2FeedState   : Nat := 23
def opB2ReadOutLane : Nat := 24
def opSplitU64      : Nat := 25

def splitModeU32    : Nat := 1
def splitModeByte   : Nat := 2
def splitModeBit    : Nat := 3

/-- One 16-byte `CoreChipAir` v2 Micro-VM instruction `(op, a0, a1, a2, imm)`. -/
structure VmInstr where
  op  : Nat
  a0  : Nat := 0
  a1  : Nat := 0
  a2  : Nat := 0
  imm : Goldilocks := Goldilocks.zero
  deriving DecidableEq, Repr, Inhabited

/-- Canonical `NOP` instruction (`r0 := r0 + 0`). -/
def VmInstr.nop : VmInstr := { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := Goldilocks.zero }

/-- Encode one ROM instruction `(pc, ins)` into its exact 16-byte little-endian canonical layout
(`w0_lo = op | a0<<8 | a1<<16 | a2<<24`, `w0_hi = pc`, `w1 = imm.toNat`),
matching `micro_vm.rs::encode_rom_entry_16b` bit-for-bit. -/
def encodeRomEntry16B (pc : Nat) (ins : VmInstr) : ByteArray :=
  let w0Lo : UInt64 :=
    (ins.op % 256).toUInt64 |||
    ((ins.a0 % 256).toUInt64 <<< 8) |||
    ((ins.a1 % 256).toUInt64 <<< 16) |||
    ((ins.a2 % 256).toUInt64 <<< 24)
  let w0 : UInt64 := w0Lo ||| (((pc % 2 ^ 32).toUInt64) <<< (32 : UInt64))
  let w1 : UInt64 := ins.imm.toNat.toUInt64
  pushU64LE (pushU64LE ByteArray.empty w0) w1

/-- Encode a full program ROM (`8 ∣ prog.size`) as `16 * prog.size` canonical bytes. -/
def encodeRomBytes (prog : Array VmInstr) : ByteArray :=
  Id.run do
    let mut bs := ByteArray.empty
    for pc in [0:prog.size] do
      bs := bs ++ encodeRomEntry16B pc prog[pc]!
    return bs

/-- Pad an instruction array with `NOP` to a positive multiple of `8` (`128`-byte `BLAKE2b` blocks). -/
def padRomTo8 (prog : Array VmInstr) : Array VmInstr :=
  let rem := prog.size % 8
  let pad := if prog.size == 0 then 8 else if rem == 0 then 0 else 8 - rem
  prog ++ Array.replicate pad VmInstr.nop

/-- Canonical `progRomDigest64 = WHIR_TX_INIT(encodeRomBytes prog)` (`whir-d2-interface-spec.md` §7.4). -/
def progRomDigest64With (H : WhirHashOracle) (prog : Array VmInstr) : Digest64 :=
  H.hashBytes .whirTranscriptInit (encodeRomBytes prog)

/-- Concrete `BLAKE2b-512` `progRomDigest64`. -/
def progRomDigest64 (prog : Array VmInstr) : Digest64 :=
  progRomDigest64With blake2bWhirOracle prog

/-- Public I/O lookup map (`io_idx ↦ (v0, v1, v2, v3)`) read by `OP_READ_PUB_IO`. -/
abbrev PubIoMap := Nat → Option (Goldilocks × Goldilocks × Goldilocks × Goldilocks)

/-- Extract the 4 `u32` limbs `(lo0, hi0, lo1, hi1)` of `Digest64` word-pair `k ∈ 0..3`. -/
def digest64PairLimbs (d : Digest64) (k : Nat) :
    Goldilocks × Goldilocks × Goldilocks × Goldilocks :=
  let ws := digest64Words d
  let a := ws.getD (2 * k) 0
  let b := ws.getD (2 * k + 1) 0
  (Goldilocks.ofNat (a.toNat % 2 ^ 32),
   Goldilocks.ofNat (a.toNat / 2 ^ 32),
   Goldilocks.ofNat (b.toNat % 2 ^ 32),
   Goldilocks.ofNat (b.toNat / 2 ^ 32))

/-- Extract the 4 `u32` limbs `(lo0, hi0, lo4, hi4)` of `Digest64` lane `l ∈ 0..3`
(matching `TAG_B2_OUT(h, l, lo0, hi0, lo4, hi4)`). -/
def digest64LaneLimbs (d : Digest64) (l : Nat) :
    Goldilocks × Goldilocks × Goldilocks × Goldilocks :=
  let ws := digest64Words d
  let a := ws.getD l 0
  let b := ws.getD (4 + l) 0
  (Goldilocks.ofNat (a.toNat % 2 ^ 32),
   Goldilocks.ofNat (a.toNat / 2 ^ 32),
   Goldilocks.ofNat (b.toNat % 2 ^ 32),
   Goldilocks.ofNat (b.toNat / 2 ^ 32))

/-- Construct the canonical `Hop 4` / `Hop 4b` `PubIoMap`:
- `0..3`: `innerVk`, `4..7`: `claim`, `8..11`: `hop3Vk`,
- `12..15`: `hop4aVk` when `hop4aVk? = some hop4aVk` (`viaM24Bridge = true`). -/
def hop4PubIoMapOpt (innerVk claim hop3Vk : Digest64) (hop4aVk? : Option Digest64 := none) :
    PubIoMap := fun idx =>
  if idx < 4 then some (digest64PairLimbs innerVk idx)
  else if idx < 8 then some (digest64PairLimbs claim (idx - 4))
  else if idx < 12 then some (digest64PairLimbs hop3Vk (idx - 8))
  else if idx < 16 then
    match hop4aVk? with
    | some hop4aVk => some (digest64PairLimbs hop4aVk (idx - 12))
    | none => none
  else none

/-- Construct the canonical direct `Hop 4` `PubIoMap` (`0..3`: `innerVk`, `4..7`: `claim`, `8..11`: `hop3Vk`). -/
def hop4PubIoMap (innerVk claim hop3Vk : Digest64) : PubIoMap :=
  hop4PubIoMapOpt innerVk claim hop3Vk none

/-- Non-deterministic witness & coprocessor oracle tape for `MicroVm`.
Every `packTable` / `b2Table` entry read by `B2_COMPRESS_INIT` / `B2_MERKLE_NODE` /
`B2_FEED_*` / `B2_READ_OUT_LANE` is algebraically verified in `vmStep` against RFC 7693
`BLAKE2b.compress`, matching `CoreChipAir` v2's unordered `TAG_U64_PACK` / `TAG_B2_OUT` buses! -/
structure VmTape where
  witScalar : Nat → Goldilocks
  witExt5   : Nat → GoldilocksExt5
  packTable : Nat → UInt64 × UInt64
  b2Table   : Nat → Digest64

/-- Architectural state of the `CoreChipAir` v2 Micro-VM (`step, pc, r0..r3, E, mem`). -/
structure VmState where
  step : Nat
  pc   : Nat
  r0   : Goldilocks
  r1   : Goldilocks
  r2   : Goldilocks
  r3   : Goldilocks
  e    : GoldilocksExt5
  mem  : Nat → GoldilocksExt5

/-- Initial Micro-VM state `(step = 0, pc = 0, r = 0, E = 0, mem = 0)`. -/
def VmState.init : VmState :=
  { step := 0, pc := 0,
    r0 := Goldilocks.zero, r1 := Goldilocks.zero,
    r2 := Goldilocks.zero, r3 := Goldilocks.zero,
    e := GoldilocksExt5.zero,
    mem := fun _ => GoldilocksExt5.zero }

/-- Read register `idx ∈ 0..3` from `VmState`. -/
@[inline] def VmState.getReg (st : VmState) : Nat → Goldilocks
  | 0 => st.r0
  | 1 => st.r1
  | 2 => st.r2
  | _ => st.r3

/-- Write register `idx ∈ 0..3` in `VmState`. -/
@[inline] def VmState.setReg (st : VmState) (idx : Nat) (v : Goldilocks) : VmState :=
  match idx with
  | 0 => { st with r0 := v }
  | 1 => { st with r1 := v }
  | 2 => { st with r2 := v }
  | _ => { st with r3 := v }

/-- Read limb `idx ∈ 0..4` of `GoldilocksExt5`. -/
@[inline] def ext5GetLimb (e : GoldilocksExt5) : Nat → Goldilocks
  | 0 => e.c0
  | 1 => e.c1
  | 2 => e.c2
  | 3 => e.c3
  | _ => e.c4

/-- Assemble a 16-word `Blake2b.Block` from `8` consecutive pairs in `packTable` starting at `8 * h`. -/
def packTableBlock (packTable : Nat → UInt64 × UInt64) (h : Nat) : Blake2b.Block :=
  let p := fun k : Nat => packTable (8 * h + k)
  ⟨(p 0).1, (p 0).2, (p 1).1, (p 1).2, (p 2).1, (p 2).2, (p 3).1, (p 3).2,
   (p 4).1, (p 4).2, (p 5).1, (p 5).2, (p 6).1, (p 6).2, (p 7).1, (p 7).2⟩

/-- Single-step executable semantics of all 26 `CoreChipAir` v2 Micro-VM opcodes (`op = 0..25`).
Returns `some (Sum.inl accepted)` on `HALT_ACCEPT` (`accepted = (st.r0 == 1)`),
`some (Sum.inr st')` on a valid transition, or `none` on any illegal opcode / failed check. -/
def vmStep (pubIo : PubIoMap) (memSize : Nat) (tape : VmTape)
    (ins : VmInstr) (st : VmState) : Option (Sum Bool VmState) :=
  if st.step >= 2 ^ 24 then none
  else
  let stInc := { st with step := st.step + 1, pc := st.pc + 1 }
  match ins.op with
  | 0 => -- `OP_ADD_LIN`: `r0' = a1*r0 + a2*r[a0] + imm`
    if ins.a0 >= 4 then none
    else
      let v := st.getReg ins.a0
      let res := ((Goldilocks.ofNat ins.a1).mul st.r0).add
        (((Goldilocks.ofNat ins.a2).mul v).add ins.imm)
      some (Sum.inr { stInc with r0 := res })
  | 1 => -- `OP_SUB`: `r0' = r0 - r[a0] + imm`
    if ins.a0 >= 4 then none
    else
      let res := (st.r0.sub (st.getReg ins.a0)).add ins.imm
      some (Sum.inr { stInc with r0 := res })
  | 2 => -- `OP_MUL`: `r0' = r0 * r[a0] + imm`
    if ins.a0 >= 4 then none
    else
      let res := (st.r0.mul (st.getReg ins.a0)).add ins.imm
      some (Sum.inr { stInc with r0 := res })
  | 3 => -- `OP_MOV_FROM_R0`: `r[a0]' = r0`
    if ins.a0 >= 4 then none
    else some (Sum.inr (stInc.setReg ins.a0 st.r0))
  | 4 => -- `OP_BEQ`: `pc' = if r0 == r[a0] then imm else pc + 1`
    if ins.a0 >= 4 then none
    else
      let pc' := if st.r0 == st.getReg ins.a0 then ins.imm.toNat else st.pc + 1
      some (Sum.inr { stInc with pc := pc' })
  | 5 => -- `OP_BNE`: `pc' = if r0 != r[a0] then imm else pc + 1`
    if ins.a0 >= 4 then none
    else
      let pc' := if st.r0 != st.getReg ins.a0 then ins.imm.toNat else st.pc + 1
      some (Sum.inr { stInc with pc := pc' })
  | 6 => -- `OP_JMP_JAL_JR`: `pc' = if a2==1 then r3 else imm; r3' = if a1==1 then pc+1 else r3`
    if ins.a0 >= 4 || ins.a1 >= 2 || ins.a2 >= 2 then none
    else
      let pc' := if ins.a2 == 1 then st.r3.toNat else ins.imm.toNat
      let r3' := if ins.a1 == 1 then Goldilocks.ofNat (st.pc + 1) else st.r3
      some (Sum.inr { stInc with pc := pc', r3 := r3' })
  | 7 => -- `OP_READ_WIT_SCALAR`
    if ins.a0 >= 4 then none
    else some (Sum.inr { stInc with r0 := tape.witScalar st.step })
  | 8 => -- `OP_READ_WIT_EXT5`
    if ins.a0 >= 4 then none
    else some (Sum.inr { stInc with e := tape.witExt5 st.step })
  | 9 => -- `OP_HALT_ACCEPT`
    if ins.a0 >= 4 then none
    else some (Sum.inl (st.r0 == Goldilocks.one))
  | 10 => -- `OP_LOAD_MEM`: `E' = mem[r1 + imm]; r0' = E'.c0`
    if ins.a0 >= 5 || ins.a1 >= 2 then none
    else
      let addr := (st.r1.add ins.imm).toNat
      if addr >= memSize then none
      else
        let v := st.mem addr
        some (Sum.inr { stInc with e := v, r0 := v.c0 })
  | 11 => -- `OP_STORE_MEM`: `mem[r1 + imm] := E`
    if ins.a0 >= 5 || ins.a1 >= 2 then none
    else
      let addr := (st.r1.add ins.imm).toNat
      if addr >= memSize then none
      else
        let mem' := fun a => if a == addr then st.e else st.mem a
        some (Sum.inr { stInc with mem := mem' })
  | 12 => -- `OP_EXT5_MUL_MEM`: `E' = E * mem[r1 + imm]`
    if ins.a0 >= 5 || ins.a1 >= 2 then none
    else
      let addr := (st.r1.add ins.imm).toNat
      if addr >= memSize then none
      else some (Sum.inr { stInc with e := st.e.mul (st.mem addr) })
  | 13 => -- `OP_EXT5_ADD_MEM`: `E' = E + mem[r1 + imm]`
    if ins.a0 >= 5 || ins.a1 >= 2 then none
    else
      let addr := (st.r1.add ins.imm).toNat
      if addr >= memSize then none
      else some (Sum.inr { stInc with e := st.e.add (st.mem addr) })
  | 14 => -- `OP_EXT5_SUB_MEM`: `E' = E - mem[r1 + imm]`
    if ins.a0 >= 5 || ins.a1 >= 2 then none
    else
      let addr := (st.r1.add ins.imm).toNat
      if addr >= memSize then none
      else some (Sum.inr { stInc with e := st.e.sub (st.mem addr) })
  | 15 => -- `OP_EXT5_MUL_R0`: `E' = E * embed(r0)`
    if ins.a0 >= 5 || ins.a1 >= 2 then none
    else some (Sum.inr { stInc with e := st.e.mul (GoldilocksExt5.embed st.r0) })
  | 16 => -- `OP_EXT5_MUL_X_ADD_R0`: `E' = E * (a1 * X) + embed(r0)`
    if ins.a0 >= 5 || ins.a1 >= 2 then none
    else
      let fb : GoldilocksExt5 :=
        ⟨Goldilocks.zero, Goldilocks.ofNat ins.a1, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩
      some (Sum.inr { stInc with e := (st.e.mul fb).add (GoldilocksExt5.embed st.r0) })
  | 17 => -- `OP_EXT5_GET_LIMB`: `r0' = E[a0]`
    if ins.a0 >= 5 || ins.a1 >= 2 then none
    else some (Sum.inr { stInc with r0 := ext5GetLimb st.e ins.a0 })
  | 18 => -- `OP_READ_PUB_IO`: `(r0' .. r3') = pubIo(r1 + imm)`
    let ioIdx := (st.r1.add ins.imm).toNat
    match pubIo ioIdx with
    | none => none
    | some (v0, v1, v2, v3) =>
      some (Sum.inr { stInc with r0 := v0, r1 := v1, r2 := v2, r3 := v3 })
  | 19 => -- `OP_B2_COMPRESS_INIT`: `(r0=h_cur, r1=t_lo, r2=f0, a1=is_first, r3=dom_or_hprev)`
    if ins.a1 >= 2 || st.r1.toNat >= 2 ^ 32 || st.r2.toNat >= 2 then none
    else if ins.a1 == 1 && st.r3.toNat >= numBlake2bDomains then none
    else
      let hIn :=
        if ins.a1 == 1 then blake2bDomainH0 st.r3.toNat
        else tape.b2Table st.r3.toNat
      let blk := packTableBlock tape.packTable st.r0.toNat
      let out := Blake2b.compress hIn blk st.r1.toNat.toUInt64 0 (st.r2 == Goldilocks.one)
      if tape.b2Table st.r0.toNat == out then some (Sum.inr stInc) else none
  | 20 => -- `OP_B2_MERKLE_NODE`: `(r0=h_node, r1=h_left, r2=h_right, a1=is_v7)`
    if ins.a1 >= 2 then none
    else
      let dom := if ins.a1 == 0 then Blake2bDomain.whirNode else Blake2bDomain.v7MerkleCompress
      let out := dom.compressPair (tape.b2Table st.r1.toNat) (tape.b2Table st.r2.toNat)
      if tape.b2Table st.r0.toNat == out then some (Sum.inr stInc) else none
  | 21 => -- `OP_B2_FEED_VAL_PAIR`: `(r0=pair_id, r1=w0, r2=w1)`
    if tape.packTable st.r0.toNat == (st.r1.toNat.toUInt64, st.r2.toNat.toUInt64) then
      some (Sum.inr stInc)
    else none
  | 22 => -- `OP_B2_FEED_U32_PAIR`: `(r0=lo0, r1=hi0, r2=lo1, r3=hi1, e.c0=pair_id)`
    if st.r0.toNat >= 2 ^ 32 || st.r1.toNat >= 2 ^ 32 ||
        st.r2.toNat >= 2 ^ 32 || st.r3.toNat >= 2 ^ 32 then none
    else
      let w0 := st.r0.toNat.toUInt64 ||| (st.r1.toNat.toUInt64 <<< 32)
      let w1 := st.r2.toNat.toUInt64 ||| (st.r3.toNat.toUInt64 <<< 32)
      if tape.packTable st.e.c0.toNat == (w0, w1) then some (Sum.inr stInc) else none
  | 23 => -- `OP_B2_FEED_STATE`: `(r0=msg_pair_base, r1=h_state)`
    let base := st.r0.toNat
    let d := tape.b2Table st.r1.toNat
    if tape.packTable base == (d.w0, d.w1) &&
        tape.packTable (base + 1) == (d.w2, d.w3) &&
        tape.packTable (base + 2) == (d.w4, d.w5) &&
        tape.packTable (base + 3) == (d.w6, d.w7) then
      some (Sum.inr stInc)
    else none
  | 24 => -- `OP_B2_READ_OUT_LANE`: `(r0=h_comp, a1=lane < 4) -> (r0'..r3')`
    if ins.a1 >= 4 then none
    else
      let (v0, v1, v2, v3) := digest64LaneLimbs (tape.b2Table st.r0.toNat) ins.a1
      some (Sum.inr { stInc with r0 := v0, r1 := v1, r2 := v2, r3 := v3 })
  | 25 => -- `OP_SPLIT_U64`: `(r0=x, a1 ∈ {1=u32, 2=byte, 3=bit}) -> (r0', r1')`
    let x := st.r0.toNat
    match ins.a1 with
    | 1 => some (Sum.inr { stInc with r0 := Goldilocks.ofNat (x % 2 ^ 32), r1 := Goldilocks.ofNat (x / 2 ^ 32) })
    | 2 => some (Sum.inr { stInc with r0 := Goldilocks.ofNat (x % 256), r1 := Goldilocks.ofNat (x / 256) })
    | 3 => some (Sum.inr { stInc with r0 := Goldilocks.ofNat (x % 2), r1 := Goldilocks.ofNat (x / 2) })
    | _ => none
  | _ => none

/-- Fuel-bounded Micro-VM interpreter. -/
def runMicroVmFuel (prog : Array VmInstr) (pubIo : PubIoMap) (memSize : Nat) (tape : VmTape) :
    Nat → VmState → Option Bool
  | 0, _ => none
  | fuel + 1, st =>
    match prog[st.pc]? with
    | none => none
    | some ins =>
      match vmStep pubIo memSize tape ins st with
      | none => none
      | some (Sum.inl accepted) => some accepted
      | some (Sum.inr st') => runMicroVmFuel prog pubIo memSize tape fuel st'

/-- Execute `prog` from `VmState.init` for at most `maxSteps` steps. -/
def runMicroVm (prog : Array VmInstr) (pubIo : PubIoMap) (memSize maxSteps : Nat)
    (tape : VmTape) : Option Bool :=
  runMicroVmFuel prog pubIo memSize tape maxSteps VmState.init

/-! ### Compositional `VmAsm` Gadgets & Concrete `progVerifyWhirCore` (`op = 0..25`) -/

/-- Pure instruction-list helpers for assembling concrete certified Micro-VM programs. -/
def insMovi (v : Goldilocks) : VmInstr := { op := opAddLin, a0 := 0, a1 := 0, a2 := 0, imm := v }
def insMoviNat (n : Nat) : VmInstr := insMovi (Goldilocks.ofNat n)
def insMovFromR0 (dst : Nat) : VmInstr := { op := opMovFromR0, a0 := dst }
def insMovToR0 (src : Nat) : VmInstr := { op := opAddLin, a0 := src, a1 := 0, a2 := 1 }
def insStoreR0 (addr : Nat) : List VmInstr :=
  [ { op := opExt5MulXAddR0, a0 := 0, a1 := 0 },
    insMoviNat 0, insMovFromR0 1,
    { op := opStoreMem, imm := Goldilocks.ofNat addr } ]
def insLoadToR0 (addr : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1, { op := opLoadMem, imm := Goldilocks.ofNat addr } ]
def insStoreExt5 (addr : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1, { op := opStoreMem, imm := Goldilocks.ofNat addr } ]
def insLoadExt5 (addr : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1, { op := opLoadMem, imm := Goldilocks.ofNat addr } ]

/-- Exact zero-clobber gadget: reads `READ_PUB_IO(ioIdx)` into `(r0, r1, r2, r3)`, packs them
in reverse into `E = [r3, r2, r1, r0, 0]`, stores `E` at scratch `500`, and unpacks the 4
scalar limbs into RAM `[dst, dst+1, dst+2, dst+3]` (`dst = r0, dst+1 = r1, dst+2 = r2, dst+3 = r3`). -/
def asmReadPubQuad (ioIdx dst : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1,
    { op := opReadPubIo, imm := Goldilocks.ofNat ioIdx },
    -- Pack `r0, r1, r2, r3` into `E = [r3, r2, r1, r0, 0]` (never clobbering unread regs!):
    { op := opExt5MulXAddR0, a1 := 0 },                 -- E = [r0, 0, 0, 0, 0]
    insMovToR0 1, { op := opExt5MulXAddR0, a1 := 1 },   -- E = [r1, r0, 0, 0, 0]
    insMovToR0 2, { op := opExt5MulXAddR0, a1 := 1 },   -- E = [r2, r1, r0, 0, 0]
    insMovToR0 3, { op := opExt5MulXAddR0, a1 := 1 },   -- E = [r3, r2, r1, r0, 0]
    insMoviNat 0, insMovFromR0 1,
    { op := opStoreMem, imm := Goldilocks.ofNat 500 },  -- mem[500] = [r3, r2, r1, r0, 0]
    -- Unpack limb 3 (`r0`) -> `dst`, limb 2 (`r1`) -> `dst+1`, limb 1 (`r2`) -> `dst+2`, limb 0 (`r3`) -> `dst+3`
    { op := opLoadMem, imm := Goldilocks.ofNat 500 }, { op := opExt5GetLimb, a0 := 3 },
    { op := opExt5MulXAddR0, a1 := 0 }, { op := opStoreMem, imm := Goldilocks.ofNat dst },
    { op := opLoadMem, imm := Goldilocks.ofNat 500 }, { op := opExt5GetLimb, a0 := 2 },
    { op := opExt5MulXAddR0, a1 := 0 }, { op := opStoreMem, imm := Goldilocks.ofNat (dst + 1) },
    { op := opLoadMem, imm := Goldilocks.ofNat 500 }, { op := opExt5GetLimb, a0 := 1 },
    { op := opExt5MulXAddR0, a1 := 0 }, { op := opStoreMem, imm := Goldilocks.ofNat (dst + 2) },
    { op := opLoadMem, imm := Goldilocks.ofNat 500 }, { op := opExt5GetLimb, a0 := 0 },
    { op := opExt5MulXAddR0, a1 := 0 }, { op := opStoreMem, imm := Goldilocks.ofNat (dst + 3) } ]

/-- Read a `Digest64` (`4` consecutive `TAG_PUB_IO` slots) into `16` consecutive RAM slots
`[ramBase .. ramBase + 15]` (`[lo0, hi0, lo1, hi1, ..., lo7, hi7]`). -/
def asmReadPubDigest (ioBase ramBase : Nat) : List VmInstr :=
  (List.range 4).flatMap fun k => asmReadPubQuad (ioBase + k) (ramBase + 4 * k)

/-- Split `u32` limb at RAM `srcAddr` into `4` canonical bytes at RAM `[dstBase .. dstBase + 3]`
via `OP_SPLIT_U64(splitModeByte)`. -/
def asmSplitU32ToBytes (srcAddr dstBase : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1,
    { op := opLoadMem, imm := Goldilocks.ofNat srcAddr }, -- r0 = v
    { op := opSplitU64, a1 := splitModeByte },            -- r0 = b0, r1 = v / 256
    { op := opExt5MulXAddR0, a1 := 0 },                   -- E = [b0, 0, ...]
    insMovToR0 1, insMovFromR0 2,                         -- r2 = v / 256
    insMoviNat 0, insMovFromR0 1,
    { op := opStoreMem, imm := Goldilocks.ofNat dstBase }, -- mem[dstBase] = b0
    insMovToR0 2,
    { op := opSplitU64, a1 := splitModeByte },            -- r0 = b1, r1 = v / 65536
    { op := opExt5MulXAddR0, a1 := 0 },
    insMovToR0 1, insMovFromR0 2,                         -- r2 = v / 65536
    insMoviNat 0, insMovFromR0 1,
    { op := opStoreMem, imm := Goldilocks.ofNat (dstBase + 1) }, -- mem[dstBase+1] = b1
    insMovToR0 2,
    { op := opSplitU64, a1 := splitModeByte },            -- r0 = b2, r1 = b3 = v / 2^24
    { op := opExt5MulXAddR0, a1 := 0 },
    insMovToR0 1, insMovFromR0 2,                         -- r2 = b3
    insMoviNat 0, insMovFromR0 1,
    { op := opStoreMem, imm := Goldilocks.ofNat (dstBase + 2) }, -- mem[dstBase+2] = b2
    insMovToR0 2,
    { op := opExt5MulXAddR0, a1 := 0 },
    { op := opStoreMem, imm := Goldilocks.ofNat (dstBase + 3) } ] -- mem[dstBase+3] = b3

/-- Load a single byte of `(pre0 ++ innerVkBytes ++ zeros)` at absolute byte index `byteIdx`
into `r0` (given `innerVkBytes[0..63]` stored at RAM `[64..127]`, assuming `r1 == 0`). -/
def asmLoadMsgByte (pre0 : ByteArray) (byteIdx : Nat) : List VmInstr :=
  if byteIdx < pre0.size then
    [ insMoviNat (pre0.get! byteIdx).toNat ]
  else if byteIdx < pre0.size + 64 then
    [ { op := opLoadMem, imm := Goldilocks.ofNat (64 + (byteIdx - pre0.size)) } ]
  else
    [ insMoviNat 0 ]

/-- Assemble one little-endian `u32` word from bytes `[off..off+3]` of `(pre0 ++ innerVkBytes ++ zeros)`
and store it at RAM `dstAddr` (maintains `r1 == 0`). -/
def asmBuildU32 (pre0 : ByteArray) (off dstAddr : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1 ] ++
  asmLoadMsgByte pre0 (off + 3) ++
  [ insMovFromR0 2 ] ++                                   -- r2 = b3
  asmLoadMsgByte pre0 (off + 2) ++
  [ insMovFromR0 3, insMoviNat 256, { op := opMul, a0 := 2 },
    { op := opAddLin, a0 := 3, a1 := 1, a2 := 1 },        -- r0 = 256*b3 + b2
    insMovFromR0 2 ] ++                                   -- r2 = 256*b3 + b2
  asmLoadMsgByte pre0 (off + 1) ++
  [ insMovFromR0 3, insMoviNat 256, { op := opMul, a0 := 2 },
    { op := opAddLin, a0 := 3, a1 := 1, a2 := 1 },        -- r0 = 256*(256*b3+b2) + b1
    insMovFromR0 2 ] ++
  asmLoadMsgByte pre0 off ++
  [ insMovFromR0 3, insMoviNat 256, { op := opMul, a0 := 2 },
    { op := opAddLin, a0 := 3, a1 := 1, a2 := 1 },        -- r0 = lo32(b0,b1,b2,b3)
    { op := opExt5MulXAddR0, a1 := 0 },
    { op := opStoreMem, imm := Goldilocks.ofNat dstAddr } ]

/-- Exact zero-clobber `B2_FEED_U32_PAIR` from RAM `[ramBase..ramBase+3]` (`lo0, hi0, lo1, hi1`):
packs `[pairId, lo0, hi0, 0, 0]` at scratch `500`, loads `hi1 -> r3`, `lo1 -> r2`, reloads
`E = mem[500]`, extracts `hi0 -> r1` and `lo0 -> r0` via `OP_EXT5_GET_LIMB` (preserving
`E.c0 = pairId`), then invokes `OP_B2_FEED_U32_PAIR`! -/
def asmFeedU32PairRam (pairId ramBase : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1,
    { op := opLoadMem, imm := Goldilocks.ofNat (ramBase + 1) }, insMovFromR0 3, -- r3 = hi0
    { op := opLoadMem, imm := Goldilocks.ofNat ramBase }, insMovFromR0 2,       -- r2 = lo0
    insMovToR0 3, { op := opExt5MulXAddR0, a1 := 0 },                           -- E = [hi0, 0, 0, 0, 0]
    insMovToR0 2, { op := opExt5MulXAddR0, a1 := 1 },                           -- E = [lo0, hi0, 0, 0, 0]
    insMoviNat pairId, { op := opExt5MulXAddR0, a1 := 1 },                      -- E = [pairId, lo0, hi0, 0, 0]
    { op := opStoreMem, imm := Goldilocks.ofNat 500 },
    { op := opLoadMem, imm := Goldilocks.ofNat (ramBase + 3) }, insMovFromR0 3, -- r3 = hi1
    { op := opLoadMem, imm := Goldilocks.ofNat (ramBase + 2) }, insMovFromR0 2, -- r2 = lo1
    { op := opLoadMem, imm := Goldilocks.ofNat 500 },                           -- E = [pairId, lo0, hi0, 0, 0]
    { op := opExt5GetLimb, a0 := 2 }, insMovFromR0 1,                           -- r1 = hi0
    { op := opExt5GetLimb, a0 := 1 },                                           -- r0 = lo0 (E.c0 = pairId!)
    { op := opB2FeedU32Pair } ]

/-- Feed one full 128-byte `BLAKE2b` block (`bytes[blkOff..blkOff+127]` of `pre0 ++ innerVkBytes ++ zeros`)
into compression handle `hComp` (`pair_ids = 8*hComp + 0..7`) using RAM scratch `[200..231]`,
then invoke `OP_B2_COMPRESS_INIT(hComp, tLo, f0, isFirst, domOrHPrev)`. -/
def asmHashBlock (pre0 : ByteArray) (blkOff hComp tLo f0 isFirst domOrHPrev : Nat) :
    List VmInstr :=
  let build32 := (List.range 32).flatMap fun w =>
    asmBuildU32 pre0 (blkOff + 4 * w) (200 + w)
  let feed8 := (List.range 8).flatMap fun p =>
    asmFeedU32PairRam (8 * hComp + p) (200 + 4 * p)
  build32 ++ feed8 ++
    [ insMoviNat domOrHPrev, insMovFromR0 3,
      insMoviNat f0, insMovFromR0 2,
      insMoviNat tLo, insMovFromR0 1,
      insMoviNat hComp,
      { op := opB2CompressInit, a1 := isFirst } ]

/-- Assert that `BLAKE2b` output of handle `hComp` equals the 16 `u32` limbs stored at RAM
`[expectedRamBase..expectedRamBase+15]` (`[lo0, hi0, lo1, hi1, ..., lo7, hi7]`), jumping to
`failPc` on ANY limb mismatch! -/
def asmAssertB2OutEqRam (hComp expectedRamBase failPc : Nat) : List VmInstr :=
  (List.range 4).flatMap fun l =>
    -- `B2_READ_OUT_LANE(hComp, l)` writes `(lo[l], hi[l], lo[4+l], hi[4+l])` into `(r0, r1, r2, r3)`.
    -- Pack `(r0..r3)` into `E = [r3, r2, r1, r0, 0]` and store at scratch `500`, then compare each limb!
    [ insMoviNat hComp,
      { op := opB2ReadOutLane, a1 := l },
      { op := opExt5MulXAddR0, a1 := 0 },
      insMovToR0 1, { op := opExt5MulXAddR0, a1 := 1 },
      insMovToR0 2, { op := opExt5MulXAddR0, a1 := 1 },
      insMovToR0 3, { op := opExt5MulXAddR0, a1 := 1 },
      insMoviNat 0, insMovFromR0 1,
      { op := opStoreMem, imm := Goldilocks.ofNat 500 },
      -- Limb 3 = `lo[l]` vs `expectedRamBase + 2*l`
      { op := opLoadMem, imm := Goldilocks.ofNat (expectedRamBase + 2 * l) }, insMovFromR0 2,
      { op := opLoadMem, imm := Goldilocks.ofNat 500 }, { op := opExt5GetLimb, a0 := 3 },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
      -- Limb 2 = `hi[l]` vs `expectedRamBase + 2*l + 1`
      { op := opLoadMem, imm := Goldilocks.ofNat (expectedRamBase + 2 * l + 1) }, insMovFromR0 2,
      { op := opLoadMem, imm := Goldilocks.ofNat 500 }, { op := opExt5GetLimb, a0 := 2 },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
      -- Limb 1 = `lo[4+l]` vs `expectedRamBase + 8 + 2*l`
      { op := opLoadMem, imm := Goldilocks.ofNat (expectedRamBase + 8 + 2 * l) }, insMovFromR0 2,
      { op := opLoadMem, imm := Goldilocks.ofNat 500 }, { op := opExt5GetLimb, a0 := 1 },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
      -- Limb 0 = `hi[4+l]` vs `expectedRamBase + 8 + 2*l + 1`
      { op := opLoadMem, imm := Goldilocks.ofNat (expectedRamBase + 8 + 2 * l + 1) }, insMovFromR0 2,
      { op := opLoadMem, imm := Goldilocks.ofNat 500 }, { op := opExt5GetLimb, a0 := 0 },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ]

/-- Assert `E == 0` (all 5 `Goldilocks` coordinates equal `0`), jumping to `failPc` otherwise. -/
def asmAssertExt5Zero (failPc : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 2 ] ++
  (List.range 5).flatMap fun k =>
    [ { op := opExt5GetLimb, a0 := k },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ]

/-- Assert `E == [1, 0, 0, 0, 0]` (`GoldilocksExt5.one`), jumping to `failPc` otherwise. -/
def asmAssertExt5One (failPc : Nat) : List VmInstr :=
  [ insMoviNat 1, insMovFromR0 2,
    { op := opExt5GetLimb, a0 := 0 },
    { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc },
    insMoviNat 0, insMovFromR0 2 ] ++
  (List.range 4).flatMap fun k =>
    [ { op := opExt5GetLimb, a0 := k + 1 },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ]

/-- Read 3 `GoldilocksExt5` witness values `(a, b, c)` into RAM `[sA, sB, sC]` and assert
`a * b == c` in `GoldilocksExt5`, jumping to `failPc` on mismatch. -/
def asmCheckExt5Mul (sA sB sC failPc : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1,
    { op := opReadWitExt5 }, { op := opStoreMem, imm := Goldilocks.ofNat sA },
    { op := opReadWitExt5 }, { op := opStoreMem, imm := Goldilocks.ofNat sB },
    { op := opReadWitExt5 }, { op := opStoreMem, imm := Goldilocks.ofNat sC },
    { op := opLoadMem, imm := Goldilocks.ofNat sA },
    { op := opExt5MulMem, imm := Goldilocks.ofNat sB },
    { op := opExt5SubMem, imm := Goldilocks.ofNat sC } ] ++
  asmAssertExt5Zero failPc

/-- RAM size used by `progVerifyWhirCore` (`512` 5-`Fp` cells, `< 65536`). -/
def hop4CoreMemSize : Nat := 512

/-- Concrete executable `CoreChipAir` v2 `Hop 4` verification ROM (`op = 0..25`, `8 ∣ L`, `< 65535`):
1. Reads ALL `12` statement `TAG_PUB_IO` tuples (`0..3`: `innerVk`, `4..7`: `claim`, `8..11`: `hop3Vk`)
   into RAM `[0..47]`.
2. Splits `innerVk`'s 16 `u32` limbs into 64 exact bytes at RAM `[64..127]` via `OP_SPLIT_U64(byte)`.
3. Computes exact 2-block RFC 7693 `BLAKE2b-512` `WHIR_TX_INIT("ix/whir/hop3vk/v2\0" ||
   hop3Params.encodeSeedHeader || innerVk)` in-circuit via `B2_FEED_U32_PAIR` + `B2_COMPRESS_INIT`
   and asserts ALL 16 `u32` output limbs equal `hop3Vk` via `B2_READ_OUT_LANE`!
4. Verifies `v_den_0 ≠ 0` (`v_den_0 * v_den_inv == 1`), GKR root boundary `v_num_0 == pub_rat * v_den_0`,
   and terminal WHIR polynomial equation `claimFin == termW * resEval` in `GoldilocksExt5`!
5. Halts with `r0 = 1` (`OP_HALT_ACCEPT`), trapping any check failure to `failTrap` (`r0 = 0`). -/
def progVerifyWhirCore (hop3Params : WhirParams) : Array VmInstr :=
  let pre0 := "ix/whir/hop3vk/v2\x00".toUTF8 ++ hop3Params.encodeSeedHeader
  let totalLen := pre0.size + 64
  let body (failPc : Nat) : List VmInstr :=
    -- 1. Read `innerVk` (`0..3`), `claim` (`4..7`), `hop3Vk` (`8..11`) into RAM `0..47`
    asmReadPubDigest 0 0 ++
    asmReadPubDigest 4 16 ++
    asmReadPubDigest 8 32 ++
    -- 2. Split `innerVk` (`16` `u32` limbs at RAM `0..15`) into `64` bytes at RAM `64..127`
    ((List.range 16).flatMap fun j => asmSplitU32ToBytes j (64 + 4 * j)) ++
    -- 3. Compute exact 2-block `WHIR_TX_INIT` `hop3VkDigest64(hop3Params, innerVk)` in-circuit!
    asmHashBlock pre0 0 100 128 0 1 0 ++
    asmHashBlock pre0 128 101 totalLen 1 0 100 ++
    -- 4. Assert `b2Out(101) == hop3Vk` (`RAM[32..47]`)
    asmAssertB2OutEqRam 101 32 failPc ++
    -- 5. Verify GKR root `v_den_0 ≠ 0` & `v_num_0 == pub_rat * v_den_0` and WHIR `claimFin == termW * resEval`
    [ insMoviNat 0, insMovFromR0 1,
      { op := opReadWitExt5 }, { op := opStoreMem, imm := Goldilocks.ofNat 300 }, -- v_den_0
      { op := opReadWitExt5 }, { op := opStoreMem, imm := Goldilocks.ofNat 301 }, -- v_den_inv
      { op := opLoadMem, imm := Goldilocks.ofNat 300 },
      { op := opExt5MulMem, imm := Goldilocks.ofNat 301 } ] ++
    asmAssertExt5One failPc ++
    [ insMoviNat 0, insMovFromR0 1,
      { op := opReadWitExt5 }, { op := opStoreMem, imm := Goldilocks.ofNat 302 }, -- pub_rat
      { op := opReadWitExt5 }, { op := opStoreMem, imm := Goldilocks.ofNat 303 }, -- v_num_0
      { op := opLoadMem, imm := Goldilocks.ofNat 302 },
      { op := opExt5MulMem, imm := Goldilocks.ofNat 300 },
      { op := opExt5SubMem, imm := Goldilocks.ofNat 303 } ] ++
    asmAssertExt5Zero failPc ++
    asmCheckExt5Mul 304 305 306 failPc ++
    -- 6. Accept (`r0 = 1; HALT_ACCEPT`)
    [ insMoviNat 1, { op := opHaltAccept } ]
  let failPc := (body 0).length
  let full := body failPc ++ [ insMoviNat 0, { op := opHaltAccept } ]
  padRomTo8 full.toArray

/-- Default `CoreProgramConfig` for `progVerifyWhirCore hop3Params`. -/
def hop4CoreProgramConfigWith (H : WhirHashOracle) (hop3Params : WhirParams) : CoreProgramConfig :=
  let prog := progVerifyWhirCore hop3Params
  { progRomDigest64 := progRomDigest64With H prog
    romLen := prog.size
    memSize := hop4CoreMemSize }

/-! ## 7. Top-Level Executable Bound `Hop 4` Verifiers (`CoreChipAir` v2) -/

/-- Oracle-parameterized executable transparent `Hop 4` verifier (`F9 04`) for an arbitrary
pinned `CoreProgramConfig` `cfg` (supporting both `progVerifyWhirCore` and Rust `PROG_VERIFY_WHIR`)
bound to `(innerVkDigest64, claimDigest64, hop3VkDigest64)`:
1. Validates `p` and `cfg.isValid`.
2. Unpacks `(airSection, whirBody)` from `innerEnvelope`.
3. Verifies `CoreChipAir` v2 `airSection` (`root_0`-first + `4`-ary GKR with signed `pub_rat`
   binding statement digests + `progRomDigest64` + CPU/ROM/MEM chains + deg-5 banked AIR +
   deg-2 shift-batching).
4. Verifies `whirBody` via **unmodified** `Cryptix.CertiWHIR.verifyTransparentMultiWith`.
5. Checks `extractWhirRoot0 whirBody == some outer.root0`. -/
def verifyBoundHop4TransparentForProgWith (H : WhirHashOracle) (cfg : CoreProgramConfig)
    (p : WhirParams) (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  let run : Option Unit := do
    if p.mode != .transparent || !p.shapeValid || p.numCols != 20 || !cfg.isValid then failure
    let (airSection, whirBody) ← unpackAirEnvelope innerEnvelope .transparent
    let pubIo := hop4PubIoBytes innerVkDigest64 claimDigest64 hop3VkDigest64
    let pubEntries := hop4SignedPubEntries cfg innerVkDigest64 claimDigest64 hop3VkDigest64
    let outer ← verifyAirSectionTransparentWith H p pubIo pubEntries airSection
    let whirRoot0 ← extractWhirRoot0 whirBody
    if whirRoot0 != outer.root0 then failure
    if !(verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody) then failure
    some ()
  run.isSome

/-- Default transparent `Hop 4` verifier (`CoreChipAir` v2 `progVerifyWhirCore (hop3TierParams .s8)`). -/
def verifyBoundHop4CoreTransparentWith (H : WhirHashOracle) (p : WhirParams)
    (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop4TransparentForProgWith H
    (hop4CoreProgramConfigWith H (hop3TierParams .s8))
    p innerVkDigest64 claimDigest64 hop3VkDigest64 innerEnvelope

/-- Oracle-parameterized executable hiding ZK `Hop 4` verifier (`F9 05`) for an arbitrary
pinned `CoreProgramConfig` `cfg` bound to `(innerVkDigest64, claimDigest64, hop3VkDigest64)`:
1. Validates `Hop4ZkMaskLayout` and `cfg.isValid`.
2. Unpacks `(airSection, whirBody)` from `innerEnvelope`.
3. Verifies ZK `CoreChipAir` v2 `airSection` (`root_0`-first + `4`-ary ZK-GKR with signed `pub_rat`
   + deg-5 banked AIR + deg-2 shift-batching).
4. Verifies `whirBody` via `verifyWhirZkWithWeightWith` with `some outer.extraMask`.
5. Checks `whirRoot0 == outer.root0`. -/
def verifyBoundHop4ZkForProgWith (H : WhirHashOracle) (cfg : CoreProgramConfig)
    (p : WhirParams) (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  let run : Option Unit := do
    if !cfg.isValid then failure
    let layout ← validateHop4ZkLayout p
    let (airSection, whirBody) ← unpackAirEnvelope innerEnvelope .zk
    let pubIo := hop4PubIoBytes innerVkDigest64 claimDigest64 hop3VkDigest64
    let pubEntries := hop4SignedPubEntries cfg innerVkDigest64 claimDigest64 hop3VkDigest64
    let outer ← verifyAirSectionZkWith H p layout pubIo pubEntries airSection
    let (whirRoot0, _) ←
      verifyWhirZkWithWeightWith H p outer.zWhir outer.targetsExt (some outer.extraMask) whirBody
    if whirRoot0 != outer.root0 then failure
    some ()
  run.isSome

/-- Default hiding ZK `Hop 4` verifier (`CoreChipAir` v2 `progVerifyWhirCore (hop3TierParams .s8)`). -/
def verifyBoundHop4CoreZkWith (H : WhirHashOracle) (p : WhirParams)
    (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop4ZkForProgWith H
    (hop4CoreProgramConfigWith H (hop3TierParams .s8))
    p innerVkDigest64 claimDigest64 hop3VkDigest64 innerEnvelope

/-- Full `141`-byte `WhirEnvelopeHeaderV2` production verifier parameterized by per-tier
`CoreProgramConfig` (`< 512_000 B`, `envelopeVersion = 2`, recomputing `hop3VkDigest64` from
`(hdr.hop3Tier, expectedInnerVk)` and checking exact equality with `(expectedInnerVk, expectedClaim)`). -/
def verifyBoundHop4EnvelopeForProgWith (H : WhirHashOracle)
    (cfgOfTier : Hop3Tier → CoreProgramConfig)
    (expectedInnerVk expectedClaim : Digest64) (envelope : ByteArray) : Bool :=
  let run : Option Unit := do
    let (hdr, innerBody) ← decodeWhirEnvelopeV2 envelope true
    if hdr.innerVkDigest64 != expectedInnerVk || hdr.claimDigest64 != expectedClaim then
      failure
    let p := hop4ProdParams hdr.preset hdr.mode
    if hdr.logN != p.logNumRows || hdr.queryPowBits != p.queryPowBits ||
        hdr.numCols != p.numCols || hdr.saltBytes != p.zkSaltBytes then
      failure
    let hop3Params := hop3TierParams hdr.hop3Tier
    let hop3Vk := hop3VkDigest64With H hop3Params expectedInnerVk
    let cfg := cfgOfTier hdr.hop3Tier
    let ok := match hdr.mode with
      | .transparent =>
        verifyBoundHop4TransparentForProgWith H cfg p expectedInnerVk expectedClaim hop3Vk innerBody
      | .zk =>
        verifyBoundHop4ZkForProgWith H cfg p expectedInnerVk expectedClaim hop3Vk innerBody
    if !ok then failure
    some ()
  run.isSome

/-- Default full `141`-byte `WhirEnvelopeHeaderV2` production verifier. -/
def verifyBoundHop4EnvelopeWith (H : WhirHashOracle)
    (expectedInnerVk expectedClaim : Digest64) (envelope : ByteArray) : Bool :=
  verifyBoundHop4EnvelopeForProgWith H
    (fun tier => hop4CoreProgramConfigWith H (hop3TierParams tier))
    expectedInnerVk expectedClaim envelope

/-- Concrete `BLAKE2b-512` full `141`-byte `WhirEnvelopeHeaderV2` production verifier (`CoreChipAir` v2). -/
def verifyBoundHop4CoreEnvelope (expectedInnerVk expectedClaim : Digest64)
    (envelope : ByteArray) : Bool :=
  verifyBoundHop4EnvelopeWith blake2bWhirOracle expectedInnerVk expectedClaim envelope

/-! ## 8. `WhirVerAir` (`§8`, Option A `#1295` + `#1298` FINALIZED): Zero-ROM Hardwired FSM for `Hop 4` & `Hop 4a`

Byte-for-byte Mathlib-free formalization of finalized `whir-prover/src/whir_ver_air.rs` (`C = 20`,
`4`-row LSB-banked, `16` leaves/macro-row `4`-ary GKR, strict witness degree `≤ 4` → outer
sumcheck degree `≤ 5`, ZERO extra proof bytes):
- **Reused 100% bit-identically from `§1`/`§7`:** `Blake2b512Chip` (`s_G, s_B_init, s_B_fin` + P0-1
  `w_shift[32..40]`), `MsgSchedule` (`s_M0..s_M3`), `ByteXorLut(2^16)`, `Carry4Lut(81)`,
  `DomH0Lut(32)` (`ConstExt5Lut(8)` REMOVED per P0-2!), `s_Mem`, `d_pack`, `d_chain`, and `d_pub`
  (plus upgraded `DOM_WHIR_NODE`-only `whirVerDMerkle` supporting `mode ∈ {0, 1, 2}` with `m1 * m2 = 0`!).
- **Zero CPU ROM (`PhaseProgLut(2048)` in `s_Lut` leaf `j = 12`):** `eq_11(xHi[0..11])` emitting
  `TAG_PHASE_CFG(st, op, p0, p1, p2, nxt)` paired with `TAG_XOR(12)`, padding `d ≥ table.size`
  to `(st = d, op = 0, p0 = 0, p1 = 0, p2 = 0, nxt = d + 1)`.
- **Authenticated Straight-Line SSA `Ext5` Circuit (`s_DagAuth` `W[3][6]` + `s_E` `W[3][18]`):**
  `inv_mode = W[3][15]`, `TAG_DAG_OP`, `is_const ∈ {0, 1}` domain-separated via `b[15] = 255`
  vs `b[15] < 128` bound into `innerDagDigest64` (`d_chain` + `d_pub` at `ROM_IO_BASE = 0x10000`).
- **4 Flat `s_T` FSM Row Types (`W[3][2..5]`):** `s_FsmMathA` (`op = 0..6`), `s_FsmMerkle`
  (`op = 12..18`), `s_FsmMathB` (`op = 7..11`), `s_FsmCh` (`op = 19..38`). -/

/-- Size of virtual constant table `PhaseProgLut` (`2^11 = 2048 ≤ 4096`, `eq_11(xHi[0..11])`). -/
def phaseLutSize : Nat := 2048

-- Frozen `WhirVerAir` flat 1-cycle opcodes (`0..38`, matching finalized `whir_ver_air.rs:62-108` `#1298`).
-- `s_FsmMathA` (`W[3][2] = 1`): `0..6` (`addr = p0 + p1 * a0`)
def opMLoadE         : Nat := 0
def opMLoadY         : Nat := 1
def opMStoreE        : Nat := 2
def opMLoadA0        : Nat := 3
def opMLinMem        : Nat := 4
def opMStoreImm      : Nat := 5
def opMRegLin        : Nat := 6
-- `s_FsmMathB` (`W[3][4] = 1`): `7..11`
def opMHorner        : Nat := 7
def opMFoldPair      : Nat := 8
def opMPwTerm        : Nat := 9
def opMYSq           : Nat := 10
def opMBrEq          : Nat := 11
-- `s_FsmMerkle` (`W[3][3] = 1`): `12..18` (`addr = p0 + p1 * a0`)
def opMrkLeafR0Even  : Nat := 12
def opMrkLeafR0Odd   : Nat := 13
def opMrkAssertE0    : Nat := 14
def opMMulMem        : Nat := 15
def opMrkInv         : Nat := 16
def opFsmHaltAccept  : Nat := 17
def opFsmRetA0       : Nat := 18
-- `s_FsmCh` (`W[3][5] = 1`): `19..38`
def opChPubIo        : Nat := 19
def opChB2Call       : Nat := 20
def opChStoreA0      : Nat := 21
def opChB2ReadOut    : Nat := 22
def opChPackValPair  : Nat := 23
def opChPackU32Pair  : Nat := 24
def opChSplitU64     : Nat := 25
def opChMrkMergeInt  : Nat := 26
def opChMrkMergeSib0 : Nat := 27
def opChMrkMergeSib1 : Nat := 28
def opChMrkMarkNode  : Nat := 29
def opChDagPush      : Nat := 30
def opChDagPop       : Nat := 31
def opChERotate      : Nat := 32
def opChMovIdx       : Nat := 33
def opChMovJ         : Nat := 34
def opChMovA1        : Nat := 35
def opChWitA0        : Nat := 36
def opChSetE0        : Nat := 37
def opChGetE0        : Nat := 38

/-- Scalar register selector indices for `opMRegLin` (`0..3`). -/
def regIdx : Nat := 0
def regJ   : Nat := 1
def regA0  : Nat := 2
def regA1  : Nat := 3

/-- One declarative entry `(op, p0, p1, p2, nxt)` in virtual constant table `PhaseProgLut(2048)`. -/
structure PhaseEntry where
  op  : Nat
  p0  : Goldilocks := Goldilocks.zero
  p1  : Goldilocks := Goldilocks.zero
  p2  : Goldilocks := Goldilocks.zero
  nxt : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Construct a `PhaseEntry` from small `Nat` parameters. -/
def PhaseEntry.ofNat (op p0 p1 p2 nxt : Nat) : PhaseEntry :=
  { op, p0 := Goldilocks.ofNat p0, p1 := Goldilocks.ofNat p1, p2 := Goldilocks.ofNat p2, nxt }

/-- Multilinear `PhaseProgLut(2048)` tuple `(st, op, p0, p1, p2, nxt)` evaluated from
`xHi[0..11]` (`eq_11`), matching `whir_ver_air.rs::phase_prog_lut_tuple` bit-for-bit.
Entries `d ≥ table.size` carry `(st = d, op = 0, p0 = 0, p1 = 0, p2 = 0, nxt = d + 1)`
which marches strictly to dead-end `st = 2048 != 0xFFFF`. -/
def phaseProgLutTuple {EF : Type} [FieldOps EF] (xHi : Array EF) (table : Array PhaseEntry) :
    EF × EF × EF × EF × EF × EF :=
  let len := min table.size phaseLutSize
  let eq11 : Array EF := Id.run do
    let mut eq := Array.replicate phaseLutSize (1 : EF)
    let mut curLen := 1
    for bit in [0:11] do
      let r := xHi.getD bit (0 : EF)
      let omr := (1 : EF) - r
      let stride := 1 <<< bit
      let nextLen := min (curLen + stride) len
      for rev in [0:curLen] do
        let i := curLen - 1 - rev
        let v := eq.getD i (0 : EF)
        let hi := i + stride
        if hi < nextLen then
          let vr := v * r
          eq := eq.set! hi vr
          eq := eq.set! i (v - vr)
        else
          eq := eq.set! i (v * omr)
      curLen := nextLen
    return eq
  Id.run do
    let mut stLin : EF := 0
    for bit in [0:11] do
      let r := xHi.getD bit (0 : EF)
      stLin := stLin + r * fieldOfNat (1 <<< bit)
    let mut o1 : EF := 0
    let mut o2 : EF := 0
    let mut o3 : EF := 0
    let mut o4 : EF := 0
    let mut dnxt : EF := 0
    for d in [0:len] do
      let w := eq11.getD d (0 : EF)
      let e := table.getD d default
      o1 := o1 + w * fieldOfNat e.op
      o2 := o2 + w * fieldOfNat e.p0.toNat
      o3 := o3 + w * fieldOfNat e.p1.toNat
      o4 := o4 + w * fieldOfNat e.p2.toNat
      let seqNxt := d + 1
      if e.nxt != seqNxt then
        let delta := (Goldilocks.ofNat e.nxt).sub (Goldilocks.ofNat seqNxt)
        dnxt := dnxt + w * fieldOfNat delta.toNat
    return (stLin, o1, o2, o3, o4, stLin + (1 : EF) + dnxt)

/-- Pinned `WhirVerAir` (`§8`) verifier configuration entering `pub_rat` and `PhaseProgLut(2048)`. -/
structure WhirVerConfig where
  innerDagDigest64 : Digest64
  dagLen           : Nat
  memSize          : Nat
  phaseTable       : Array PhaseEntry
  deriving DecidableEq, Repr, Inhabited

/-- Validate `WhirVerConfig` geometry (`8 ∣ dagLen`, `8 ≤ dagLen < 0xFFFF`, `1 ≤ memSize ≤ 65536`,
`1 ≤ phaseTable.size ≤ 2048`). -/
def WhirVerConfig.isValid (cfg : WhirVerConfig) : Bool :=
  cfg.dagLen >= 8 && cfg.dagLen % 8 == 0 && cfg.dagLen < fsmHaltSentinel &&
  cfg.memSize >= 1 && cfg.memSize <= 65536 &&
  cfg.phaseTable.size >= 1 && cfg.phaseTable.size <= phaseLutSize

/-- Mandatory `WhirVerAir` (`§8.6`) boundary tuples entering `pub_rat`,
matching `whir_ver_air.rs::whir_ver_boundary_tuples` bit-for-bit:
- `+1 TAG_PUB_IO(0x10000..0x10003)`: pinned `cfg.innerDagDigest64`
- `+1 TAG_PUB_IO(0x10004, dagLen / 8 - 1, 0, 0, 0)`: exact `s_DagAuth` block count
- `-1 TAG_FSM_EXEC(0, 0, 0..0)` & `+1 TAG_FSM_EXEC(0, 0xFFFF, 0..0)` (`16` payload fields)
- `-1 TAG_ROM_CHAIN(0)` & `+1 TAG_ROM_CHAIN(dagLen)`
- `-1 TAG_MEM_INIT(0)` & `+1 TAG_MEM_INIT(memSize)`. -/
def whirVerBoundaryEntries (cfg : WhirVerConfig) : Array SignedPubEntry :=
  let z := GoldilocksExt5.zero
  let dagDig := digest64SignedPubEntries romIoBaseFixed cfg.innerDagDigest64
  let blkLast := ext5OfNat (cfg.dagLen / 8 - 1)
  let dagMeta : SignedPubEntry :=
    { mult := 1, tag := tagPubIo, vals := [ext5OfNat (romIoBaseFixed + 4), blkLast, z, z, z] }
  let fsmInit : SignedPubEntry :=
    { mult := -1, tag := tagFsmExec, vals := List.replicate 16 z }
  let fsmHalt : SignedPubEntry :=
    { mult := 1, tag := tagFsmExec,
      vals := z :: ext5OfNat fsmHaltSentinel :: List.replicate 14 z }
  let romStart : SignedPubEntry := { mult := -1, tag := tagRomChain, vals := [z] }
  let romEnd : SignedPubEntry := { mult := 1, tag := tagRomChain, vals := [ext5OfNat cfg.dagLen] }
  let memStart : SignedPubEntry := { mult := -1, tag := tagMemInit, vals := [z] }
  let memEnd : SignedPubEntry := { mult := 1, tag := tagMemInit, vals := [ext5OfNat cfg.memSize] }
  dagDig ++ #[dagMeta, fsmInit, fsmHalt, romStart, romEnd, memStart, memEnd]

/-- Signed boundary entries bound by `Hop 4` / `Hop 4a` / `Hop 4b` `WhirVerAir` (`§8.6`):
- Direct (`hop4aVk? = none`, `23` entries): `TAG_PUB_IO(0..11)` (`innerVk`, `claim`, `hop3Vk`) + `11` boundary entries.
- Bridged (`hop4aVk? = some h4a`, `27` entries): adds `TAG_PUB_IO(12..15)` (`hop4aVk`). -/
def hop4WhirVerSignedPubEntriesOpt (cfg : WhirVerConfig)
    (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64)
    (hop4aVkDigest64? : Option Digest64 := none) : Array SignedPubEntry :=
  let stmt :=
    digest64SignedPubEntries 0 innerVkDigest64 ++
    digest64SignedPubEntries 4 claimDigest64 ++
    digest64SignedPubEntries 8 hop3VkDigest64 ++
    match hop4aVkDigest64? with
    | none => #[]
    | some h4a => digest64SignedPubEntries 12 h4a
  stmt ++ whirVerBoundaryEntries cfg

/-- Direct `23` signed boundary entries bound by `Hop 4` / `Hop 4a` `WhirVerAir` (`§8.6`). -/
def hop4WhirVerSignedPubEntries (cfg : WhirVerConfig)
    (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64) : Array SignedPubEntry :=
  hop4WhirVerSignedPubEntriesOpt cfg innerVkDigest64 claimDigest64 hop3VkDigest64 none

section WhirVerConstraints

variable {EF : Type} [FieldOps EF]

/-- Effective `WhirVerAir` `s_T` sub-row selectors `s_T * sub_k` (`W[3][2..15]`). -/
@[inline] def selFsmMathA (w : MacroRow EF) : EF := selT w * selWhirVerSub w ⟨0, by decide⟩
@[inline] def selFsmMerkle (w : MacroRow EF) : EF := selT w * selWhirVerSub w ⟨1, by decide⟩
@[inline] def selFsmMathB (w : MacroRow EF) : EF := selT w * selWhirVerSub w ⟨2, by decide⟩
@[inline] def selFsmCh (w : MacroRow EF) : EF := selT w * selWhirVerSub w ⟨3, by decide⟩
@[inline] def selDagAuth (w : MacroRow EF) : EF := selT w * selWhirVerSub w ⟨4, by decide⟩
@[inline] def selWhirVerLutFull (w : MacroRow EF) : EF := selT w * selWhirVerLut w

/-- `WhirVerAir` `s_Lut` `Carry4Lut` Boolean constraints (`W[1][0..7] ∈ {0, 1}` under `selWhirVerLutFull`). -/
def whirVerCarry4TableResiduals (w : MacroRow EF) : List EF :=
  let sLut := selWhirVerLutFull w
  (List.finRange 8).map fun k =>
    let bk := w 1 ⟨k.val, by omega⟩
    sLut * bk * (bk - 1)

/-- Shared `WhirVerAir` FSM header & unconditional Bank-0 `Ext5` FMA constraints across
`s_FsmMathA | s_FsmMerkle | s_FsmMathB | s_FsmCh` (`whir_ver_air.rs` lines 482–495). -/
def whirVerFsmSharedResiduals (w : MacroRow EF) : List EF :=
  let sMa := selWhirVerSub w ⟨0, by decide⟩
  let sMk := selWhirVerSub w ⟨1, by decide⟩
  let sMb := selWhirVerSub w ⟨2, by decide⟩
  let sCh := selWhirVerSub w ⟨3, by decide⟩
  let selFsm := selT w * (sMa + sMk + sMb + sCh)
  let step := w 1 0
  let stepDecomp :=
    selFsm * (step - (w 1 14 + fieldOfNat 256 * w 1 15 + fieldOfNat 65536 * w 1 16))
  let selFmaRow := selT w * (sMa + sMk + sMb)
  let fmaRes := ext5FmaBankResiduals selFmaRow
    (fun k => w 0 ⟨k.val, by omega⟩)
    (fun k => w 0 ⟨5 + k.val, by omega⟩)
    (fun k => w 0 ⟨10 + k.val, by omega⟩)
    (fun k => w 0 ⟨15 + k.val, by omega⟩)
  stepDecomp :: fmaRes

/-- `s_FsmMathA` (`W[3][2] = 1`, `op = 0..6`) algebraic constraints
(exact 1-to-1 match to finalized `whir_ver_air.rs` lines 497–565 `#1298`). -/
def fsmMathAResiduals (w : MacroRow EF) : List EF :=
  let selMa := selFsmMathA w
  let step := w 1 0
  let idx := w 1 3
  let j := w 1 4
  let a0 := w 1 5
  let a1 := w 1 6
  let stepN := w 1 7
  let stN := w 1 8
  let idxN := w 1 10
  let jN := w 1 11
  let a0N := w 1 12
  let a1N := w 1 13
  let op := w 1 17
  let p0 := w 1 18
  let p1 := w 1 19
  let p2 := w 3 0
  let nxt := w 3 1
  let eCur : Fin 5 → EF := fun k => w 2 ⟨k.val, by omega⟩
  let memPrevTs := w 2 10
  let dtB0 := w 2 11
  let dtB1 := w 2 12
  let dtB2 := w 2 13
  let fa : Fin 5 → EF := fun k => w 0 ⟨k.val, by omega⟩
  let fb : Fin 5 → EF := fun k => w 0 ⟨5 + k.val, by omega⟩
  let fd : Fin 5 → EF := fun k => w 0 ⟨10 + k.val, by omega⟩
  let fo : Fin 5 → EF := fun k => w 0 ⟨15 + k.val, by omega⟩
  let oh : Fin 7 → EF := fun k =>
    match k.val with
    | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
    | 4 => w 2 18 | 5 => w 2 19 | _ => w 1 2
  let ohBools := (List.finRange 7).map fun k => selMa * oh k * (oh k - 1)
  let ohSum := oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6
  let opVal := oh 1 + fieldOfNat 2 * oh 2 + fieldOfNat 3 * oh 3 +
    fieldOfNat 4 * oh 4 + fieldOfNat 5 * oh 5 + fieldOfNat 6 * oh 6
  let memEn := (1 : EF) - oh 6
  let keepA0 := oh 0 + oh 1 + oh 2 + oh 4 + oh 5
  let faZero := oh 0 + oh 1 + oh 2 + oh 3 + oh 5
  let fdE := oh 2 + oh 4
  let fdFb := oh 0 + oh 1
  let hdrRes :=
    [ selMa * (ohSum - 1),
      selMa * (op - opVal),
      selMa * (stepN - (step + 1)),
      selMa * (stN - nxt),
      selMa * (idxN - idx),
      selMa * (jN - j),
      selMa * (a1N - a1),
      selMa * memEn * ((step - memPrevTs) - (dtB0 + fieldOfNat 256 * dtB1 + fieldOfNat 65536 * dtB2)),
      selMa * keepA0 * (a0N - a0),
      selMa * oh 3 * (a0N - fb 0) ]
  let fmaWire := (List.finRange 5).flatMap fun k =>
    let p2K : EF := if k.val == 0 then p2 else (0 : EF)
    [ selMa * faZero * fa k,
      selMa * oh 4 * (fa k - p2K),
      selMa * fdFb * (fd k - fb k),
      selMa * fdE * (fd k - eCur k),
      selMa * oh 3 * fd k,
      selMa * oh 5 * (fd k - p2K) ]
  let roh : Fin 4 → EF := fun k =>
    match k.val with | 0 => fa 1 | 1 => fa 2 | 2 => fa 3 | _ => w 1 9
  let regs4 : Fin 4 → EF := fun k =>
    match k.val with | 0 => idx | 1 => j | 2 => a0 | _ => a1
  let rohRes := (List.finRange 4).flatMap fun k =>
    [ selMa * roh k * (roh k - 1),
      selMa * roh k * (fb 0 - regs4 k) ]
  let rSum := roh 0 + roh 1 + roh 2 + roh 3
  let regLinTail :=
    [ selMa * (rSum - oh 6),
      selMa * oh 6 * (p0 - (roh 1 + fieldOfNat 2 * roh 2 + fieldOfNat 3 * roh 3)),
      selMa * oh 6 * (fa 0 - p1),
      selMa * oh 6 * (fd 0 - (a0 + p2)),
      selMa * oh 6 * fb 1,
      selMa * oh 6 * fb 2,
      selMa * oh 6 * fb 3,
      selMa * oh 6 * fb 4,
      selMa * oh 6 * (a0N - fo 0) ]
  ohBools ++ hdrRes ++ fmaWire ++ rohRes ++ regLinTail

/-- `s_FsmMathB` (`W[3][4] = 1`, `op = 7..11`) algebraic constraints
(exact 1-to-1 match to finalized `whir_ver_air.rs` lines 567–643 `#1298`). -/
def fsmMathBResiduals (w : MacroRow EF) : List EF :=
  let selMb := selFsmMathB w
  let step := w 1 0
  let st := w 1 1
  let idx := w 1 3
  let j := w 1 4
  let a0 := w 1 5
  let a1 := w 1 6
  let stepN := w 1 7
  let stN := w 1 8
  let idxN := w 1 10
  let jN := w 1 11
  let a0N := w 1 12
  let a1N := w 1 13
  let op := w 1 17
  let p1 := w 1 19
  let p2 := w 3 0
  let nxt := w 3 1
  let eCur : Fin 5 → EF := fun k => w 2 ⟨k.val, by omega⟩
  let yCur : Fin 5 → EF := fun k => w 2 ⟨5 + k.val, by omega⟩
  let memPrevTs := w 2 10
  let dtB0 := w 2 11
  let dtB1 := w 2 12
  let dtB2 := w 2 13
  let fa : Fin 5 → EF := fun k => w 0 ⟨k.val, by omega⟩
  let fb : Fin 5 → EF := fun k => w 0 ⟨5 + k.val, by omega⟩
  let fd : Fin 5 → EF := fun k => w 0 ⟨10 + k.val, by omega⟩
  let fo : Fin 5 → EF := fun k => w 0 ⟨15 + k.val, by omega⟩
  let oh : Fin 7 → EF := fun k =>
    match k.val with
    | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
    | 4 => w 2 18 | 5 => w 1 2  | _ => w 1 9
  let invJ := w 2 19
  let ohBools := (List.finRange 7).map fun k => selMb * oh k * (oh k - 1)
  let ohSum := oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6
  let isHorner := oh 0 + oh 1
  let isBrEq := oh 5 + oh 6
  let opVal := fieldOfNat opMHorner * isHorner + fieldOfNat opMFoldPair * oh 2 +
    fieldOfNat opMPwTerm * oh 3 + fieldOfNat opMYSq * oh 4 + fieldOfNat opMBrEq * isBrEq
  let memEn := isHorner + oh 2 + oh 3
  let hdrRes :=
    [ selMb * (ohSum - 1),
      selMb * (op - opVal),
      selMb * (stepN - (step + 1)),
      selMb * (idxN - idx),
      selMb * ((1 : EF) - oh 3) * (a0N - a0),
      selMb * oh 3 * a0N,
      selMb * (a1N - a1),
      selMb * (j * invJ - oh 0),
      selMb * oh 1 * j,
      selMb * oh 0 * (stN - st),
      selMb * oh 5 * (stN - p2),
      selMb * ((1 : EF) - oh 0 - oh 5) * (stN - nxt),
      selMb * oh 0 * (jN - (j - 1)),
      selMb * oh 1 * jN,
      selMb * oh 3 * (jN - (j + 1)),
      selMb * ((1 : EF) - isHorner - oh 3) * (jN - j),
      selMb * memEn * ((step - memPrevTs) - (dtB0 + fieldOfNat 256 * dtB1 + fieldOfNat 65536 * dtB2)),
      selMb * oh 5 * (a0 - p1),
      selMb * oh 6 * (fa 0 - (a0 - p1)),
      selMb * oh 6 * (fo 0 - 1) ]
  let fmaWire := (List.finRange 5).flatMap fun k =>
    let oneK : EF := if k.val == 0 then (1 : EF) else (0 : EF)
    let base :=
      [ selMb * isHorner * (fa k - eCur k),
        selMb * isHorner * (fb k - yCur k),
        selMb * oh 2 * (fb k - yCur k),
        selMb * oh 2 * (fd k - eCur k),
        selMb * oh 3 * (fb k - (yCur k - oneK)),
        selMb * oh 3 * (fd k - oneK),
        selMb * oh 4 * (fa k - yCur k),
        selMb * oh 4 * (fb k - yCur k),
        selMb * oh 4 * fd k,
        selMb * oh 5 * fa k,
        selMb * oh 5 * fb k,
        selMb * oh 5 * fd k,
        selMb * oh 6 * fd k ]
    if k.val > 0 then base ++ [selMb * oh 6 * fa k, selMb * oh 6 * fb k] else base
  ohBools ++ hdrRes ++ fmaWire

/-- `s_FsmMerkle` (`W[3][3] = 1`, `op = 12..18`) algebraic constraints
(exact 1-to-1 match to finalized `whir_ver_air.rs` lines 645–705 `#1298`). -/
def fsmMerkleResiduals (w : MacroRow EF) : List EF :=
  let selMk := selFsmMerkle w
  let step := w 1 0
  let idx := w 1 3
  let j := w 1 4
  let a0 := w 1 5
  let a1 := w 1 6
  let stepN := w 1 7
  let stN := w 1 8
  let idxN := w 1 10
  let jN := w 1 11
  let a0N := w 1 12
  let a1N := w 1 13
  let op := w 1 17
  let nxt := w 3 1
  let eCur : Fin 5 → EF := fun k => w 2 ⟨k.val, by omega⟩
  let yCur : Fin 5 → EF := fun k => w 2 ⟨5 + k.val, by omega⟩
  let memPrevTs := w 2 10
  let dtB0 := w 2 11
  let dtB1 := w 2 12
  let dtB2 := w 2 13
  let fa : Fin 5 → EF := fun k => w 0 ⟨k.val, by omega⟩
  let fb : Fin 5 → EF := fun k => w 0 ⟨5 + k.val, by omega⟩
  let fd : Fin 5 → EF := fun k => w 0 ⟨10 + k.val, by omega⟩
  let fo : Fin 5 → EF := fun k => w 0 ⟨15 + k.val, by omega⟩
  let oh : Fin 7 → EF := fun k =>
    match k.val with
    | 0 => w 2 14 | 1 => w 2 15 | 2 => w 2 16 | 3 => w 2 17
    | 4 => w 2 18 | 5 => w 1 2  | _ => w 1 9
  let aux := w 2 19
  let ohBools := (List.finRange 7).map fun k => selMk * oh k * (oh k - 1)
  let ohSum := oh 0 + oh 1 + oh 2 + oh 3 + oh 4 + oh 5 + oh 6
  let opVal := fieldOfNat opMrkLeafR0Even * oh 0 + fieldOfNat opMrkLeafR0Odd * oh 1 +
    fieldOfNat opMrkAssertE0 * oh 2 + fieldOfNat opMMulMem * oh 3 +
    fieldOfNat opMrkInv * oh 4 + fieldOfNat opFsmHaltAccept * oh 5 +
    fieldOfNat opFsmRetA0 * oh 6
  let isR0 := oh 0 + oh 1
  let memEn := isR0 + oh 3 + oh 4
  let notHalt := (1 : EF) - oh 5
  let stNxt := notHalt - oh 6
  let keepA0 := oh 2 + oh 3 + oh 4 + oh 6
  let zeroFaFb := oh 2 + oh 5 + oh 6
  let zeroFd := oh 3 + oh 4 + oh 5 + oh 6
  let hdrRes :=
    [ selMk * (ohSum - 1),
      selMk * (op - opVal),
      selMk * memEn * ((step - memPrevTs) - (dtB0 + fieldOfNat 256 * dtB1 + fieldOfNat 65536 * dtB2)),
      selMk * notHalt * (stepN - (step + 1)),
      selMk * notHalt * (idxN - idx),
      selMk * stNxt * (stN - nxt),
      selMk * oh 6 * (stN - a0),
      selMk * isR0 * (jN - (j + 1)),
      selMk * (notHalt - isR0) * (jN - j),
      selMk * isR0 * (a0N - (a0 + 1)),
      selMk * keepA0 * (a0N - a0),
      selMk * oh 0 * (a1N - aux),
      selMk * (notHalt - oh 0) * (a1N - a1) ]
  let fmaWire := (List.finRange 5).flatMap fun k =>
    let oneK : EF := if k.val == 0 then (1 : EF) else (0 : EF)
    let auxK : EF := if k.val == 0 then aux else (0 : EF)
    [ selMk * isR0 * (fa k - yCur k),
      selMk * isR0 * (fb k - auxK),
      selMk * oh 3 * (fa k - eCur k),
      selMk * oh 2 * (fd k - eCur k),
      selMk * oh 2 * fo k,
      selMk * oh 4 * (fo k - oneK),
      selMk * zeroFaFb * fa k,
      selMk * zeroFaFb * fb k,
      selMk * zeroFd * fd k ]
  let haltRes :=
    [ selMk * oh 5 * (a0 - 1),
      selMk * oh 5 * stepN,
      selMk * oh 5 * (stN - fieldOfNat fsmHaltSentinel),
      selMk * oh 5 * idxN,
      selMk * oh 5 * jN,
      selMk * oh 5 * a0N,
      selMk * oh 5 * a1N ]
  ohBools ++ hdrRes ++ fmaWire ++ haltRes

/-- `s_FsmCh` one-hot selector accessor (`20` opcodes `19..38`). -/
@[inline] def fsmChOh (w : MacroRow EF) (k : Fin 20) : EF :=
  if h6 : k.val < 6 then w 2 ⟨14 + k.val, by omega⟩
  else if h18 : k.val < 18 then w 0 ⟨8 + (k.val - 6), by omega⟩
  else if k.val == 18 then w 1 2
  else w 1 9

/-- `s_FsmCh` (`W[3][5] = 1`, `op = 19..38`, NO Bank-0 FMA) algebraic constraints
(exact 1-to-1 match to finalized `whir_ver_air.rs` lines 707–786 `#1298`). -/
def fsmChResiduals (w : MacroRow EF) : List EF :=
  let selCh := selFsmCh w
  let step := w 1 0
  let idx := w 1 3
  let j := w 1 4
  let a0 := w 1 5
  let a1 := w 1 6
  let stepN := w 1 7
  let stN := w 1 8
  let idxN := w 1 10
  let jN := w 1 11
  let a0N := w 1 12
  let a1N := w 1 13
  let op := w 1 17
  let p2 := w 3 0
  let nxt := w 3 1
  let e0 := w 2 0
  let memPrevTs := w 2 10
  let dtB0 := w 2 11
  let dtB1 := w 2 12
  let dtB2 := w 2 13
  let oh := fsmChOh w
  let ohBools := (List.finRange 20).map fun k => selCh * oh k * (oh k - 1)
  let ohSum := (List.finRange 20).foldl (fun acc k => acc + oh k) (0 : EF)
  let opVal := (List.finRange 20).foldl
    (fun acc k => acc + fieldOfNat (opChPubIo + k.val) * oh k) (0 : EF)
  let chMrg := oh ⟨7, by decide⟩ + oh ⟨9, by decide⟩
  let a0Inc1 := oh ⟨4, by decide⟩ + oh ⟨5, by decide⟩
  let a0FromE0 := oh ⟨13, by decide⟩ + oh ⟨19, by decide⟩
  let keepA0 := (1 : EF) - oh ⟨2, by decide⟩ - a0Inc1 - oh ⟨6, by decide⟩ - chMrg -
    oh ⟨10, by decide⟩ - a0FromE0 - oh ⟨17, by decide⟩
  let chMemEn := oh ⟨2, by decide⟩ + oh ⟨10, by decide⟩
  ohBools ++
    [ selCh * (ohSum - 1),
      selCh * (op - opVal),
      selCh * (stepN - (step + 1)),
      selCh * (stN - nxt),
      selCh * ((1 : EF) - oh ⟨14, by decide⟩ - chMrg) * (idxN - idx),
      selCh * oh ⟨14, by decide⟩ * (idxN - a0),
      selCh * chMrg * (idxN - (idx + 1)),
      selCh * ((1 : EF) - oh ⟨7, by decide⟩ - oh ⟨15, by decide⟩) * (jN - j),
      selCh * oh ⟨7, by decide⟩ * (jN - (j - 1)),
      selCh * oh ⟨15, by decide⟩ * (jN - a0),
      selCh * keepA0 * (a0N - a0),
      selCh * oh ⟨2, by decide⟩ * (a0N - (a0 + p2)),
      selCh * a0Inc1 * (a0N - (a0 + 1)),
      selCh * chMrg * (a0N - idx),
      selCh * oh ⟨10, by decide⟩ * (a0N - w 0 3),
      selCh * a0FromE0 * (a0N - e0),
      selCh * ((1 : EF) - oh ⟨6, by decide⟩ - oh ⟨10, by decide⟩ - oh ⟨16, by decide⟩) * (a1N - a1),
      selCh * oh ⟨10, by decide⟩ * (a1N - (w 0 2 + 1)),
      selCh * oh ⟨16, by decide⟩ * (a1N - a0),
      selCh * chMemEn *
        ((step - memPrevTs) - (dtB0 + fieldOfNat 256 * dtB1 + fieldOfNat 65536 * dtB2)),
      selCh * oh ⟨2, by decide⟩ * w 0 5,
      selCh * oh ⟨2, by decide⟩ * w 0 6,
      selCh * oh ⟨10, by decide⟩ * (w 0 0 - 1) ]

/-- `WhirVerAir` `d_merkle` (`W[3][12] = 1`) algebraic residuals (`whir_ver_air.rs:826-832`):
`m1` (right sib), `m2` (left sib), `m1 * m2 == 0` (`DOM_WHIR_NODE` only, `mode = m1 + 2*m2 ∈ {0,1,2}`). -/
def whirVerDMerkleResiduals (w : MacroRow EF) : List EF :=
  let selDm := selT w * selWhirVerSub w ⟨10, by decide⟩
  let m1 := w 2 3
  let m2 := w 2 5
  [ selDm * m1 * (m1 - 1),
    selDm * m2 * (m2 - 1),
    selDm * m1 * m2 ]

/-- `s_DagAuth` (`W[3][6] = 1`) algebraic constraints (`whir_ver_air.rs` lines 788–816):
authenticated straight-line SSA FMA/Inv + `< p`-checked base-field const list with
domain-separated `is_const ∈ {0, 1}` bound into hashed `b[15]` (`255` vs `< 128`). -/
def sDagAuthResiduals (w : MacroRow EF) : List EF :=
  let selDag := selDagAuth w
  let dagIdx := w 0 0
  let ib0 := w 0 1
  let ib1 := w 0 2
  let dagBlk := w 0 4
  let dagSlot := w 0 5
  let sb0 := w 0 6
  let sb1 := w 0 7
  let sb2 := w 0 8
  let isConst := w 0 9
  let multC := w 0 10
  let invD := w 0 11
  let chk := w 0 12
  let dbLo : Fin 8 → EF := fun k => w 1 ⟨k.val, by omega⟩
  let cLo := lo32 dbLo
  let cHi := hi32 dbLo
  let maxU32 : EF := fieldOfNat 0xFFFFFFFF
  [ selDag * (dagIdx - (ib0 + fieldOfNat 256 * ib1)),
    selDag * (dagIdx - (fieldOfNat 8 * dagBlk + dagSlot)),
    selDag * sb0 * (sb0 - 1),
    selDag * sb1 * (sb1 - 1),
    selDag * sb2 * (sb2 - 1),
    selDag * (dagSlot - (sb0 + fieldOfNat 2 * sb1 + fieldOfNat 4 * sb2)),
    selDag * isConst * (isConst - 1),
    selDag * ((1 : EF) - isConst) * multC,
    selDag * isConst * (w 1 15 - fieldOfNat 255),
    selDag * ((maxU32 - cHi) * invD - chk),
    selDag * cLo * (isConst - chk) ]

/-- Complete list of ALL `WhirVerAir` (`§8`) algebraic residuals for one macro-row
(exact 1-to-1 match to finalized `whir_ver_air.rs::eval_whir_ver_air_constraints_gen` incl. P0-1,
strict witness degree `≤ 4` → outer sumcheck degree `≤ 5` on all spatial & ZK rounds!). -/
def whirVerAirResiduals (inv2_32 inv2 inv256 : EF) (xHi : Array EF)
    (w : MacroRow EF) (sIn : ShiftIn EF) : List EF :=
  globalSelectorResiduals w ++
  whirVerSubSelectorResiduals w ++
  gCallResiduals inv2_32 w sIn ++
  b2BoundaryResiduals xHi w ++
  b2FinPredResiduals w sIn ++
  ext5DagResiduals w ++
  whirVerCarry4TableResiduals w ++
  whirVerFsmSharedResiduals w ++
  fsmMathAResiduals w ++
  fsmMathBResiduals w ++
  fsmMerkleResiduals w ++
  fsmChResiduals w ++
  sDagAuthResiduals w ++
  sMemResidualsWith (selT w * selWhirVerSub w ⟨5, by decide⟩) w ++
  whirVerDMerkleResiduals w ++
  dPackResidualsWith (selT w * selWhirVerSub w ⟨11, by decide⟩) inv2 inv256 w ++
  dChainResidualsWith (selT w * selWhirVerSub w ⟨12, by decide⟩) w

end WhirVerConstraints

/-! ### Exact `WhirVerAir` (`§8`) `16`-Leaf LogUp Packers (Match `whir_ver_air.rs:864-2137`) -/

/-- `WhirVerAir` `s_E = 1` 16 LogUp leaves (`whir_ver_air.rs` lines 1072–1128):
- `inv_mode = W[3][15]`, `norm = 1 - inv_mode`
- Bank 0 (`j = 0, 1, 6`): FMA when `inv_mode = 0`, inversion (`a_0 * b_0 = 1`, output `b_0` on `to_0`,
  `TAG_DAG_OP(ta_0, 0, 0xFFFF, to_0)`) when `inv_mode = 1`
- Banks 1..2 (`j = 2..5, 7..8`): active ONLY when `inv_mode = 0` (`mult = norm`)
- `j = 9..15`: `(0, 1)`. -/
def ext5DagLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let invM := ext5InvMode w
  let norm := GoldilocksExt5.one.sub invM
  let bank0 : Array (GoldilocksExt5 × GoldilocksExt5) :=
    let outMult := w 3 0
    let ta := w 3 3; let tb := w 3 6; let td := w 3 9; let to_ := w 3 12
    let fpA := busFingerprint betaBus tagExt5Bus [ta, w 0 0, w 0 1, w 0 2, w 0 3, w 0 4]
    let fpB := busFingerprint betaBus tagExt5Bus [tb, w 0 5, w 0 6, w 0 7, w 0 8, w 0 9]
    let fpD := busFingerprint betaBus tagExt5Bus [td, w 0 10, w 0 11, w 0 12, w 0 13, w 0 14]
    let ov (r : Fin 5) :=
      (norm.mul (w 0 ⟨15 + r.val, by omega⟩)).add (invM.mul (w 0 ⟨5 + r.val, by omega⟩))
    let fpO := busFingerprint betaBus tagExt5Bus [to_, ov 0, ov 1, ov 2, ov 3, ov 4]
    #[ leafOfTwo alphaLu ⟨GoldilocksExt5.one, fpA⟩ ⟨norm, fpB⟩,
       leafOfTwo alphaLu ⟨norm, fpD⟩ ⟨outMult.neg, fpO⟩ ]
  let bankK (k : Fin 2) : Array (GoldilocksExt5 × GoldilocksExt5) :=
    let bk : Fin 4 := ⟨k.val + 1, by omega⟩
    let outMult := w 3 ⟨k.val + 1, by omega⟩
    let ta := w 3 ⟨4 + k.val, by omega⟩
    let tb := w 3 ⟨7 + k.val, by omega⟩
    let td := w 3 ⟨10 + k.val, by omega⟩
    let to_ := w 3 ⟨13 + k.val, by omega⟩
    let fpA := busFingerprint betaBus tagExt5Bus [ta, w bk 0, w bk 1, w bk 2, w bk 3, w bk 4]
    let fpB := busFingerprint betaBus tagExt5Bus [tb, w bk 5, w bk 6, w bk 7, w bk 8, w bk 9]
    let fpD := busFingerprint betaBus tagExt5Bus [td, w bk 10, w bk 11, w bk 12, w bk 13, w bk 14]
    let fpO := busFingerprint betaBus tagExt5Bus [to_, w bk 15, w bk 16, w bk 17, w bk 18, w bk 19]
    #[ leafOfTwo alphaLu ⟨norm, fpA⟩ ⟨norm, fpB⟩,
       leafOfTwo alphaLu ⟨norm, fpD⟩ ⟨(norm.mul outMult).neg, fpO⟩ ]
  let tdOp0 := (norm.mul (w 3 9)).add (invM.mul (ext5OfNat dagInvSentinel))
  let tbOp0 := norm.mul (w 3 6)
  let l6 := leafOfOne alphaLu
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagDagOp [w 3 3, tbOp0, tdOp0, w 3 12]⟩
  let l7 := leafOfOne alphaLu
    ⟨norm, busFingerprint betaBus tagDagOp [w 3 4, w 3 7, w 3 10, w 3 13]⟩
  let l8 := leafOfOne alphaLu
    ⟨norm, busFingerprint betaBus tagDagOp [w 3 5, w 3 8, w 3 11, w 3 14]⟩
  bank0 ++ bankK 0 ++ bankK 1 ++ #[l6, l7, l8] ++ Array.replicate 7 emptyLeaf

/-- `WhirVerAir` `s_Lut` 16 LogUp leaves (`whir_ver_air.rs` lines 1130–1182):
identical to `tableLeaves` EXCEPT leaf `j = 12` pairs `-w[0][12] TAG_XOR(12)` with
`-w[1][11] TAG_PHASE_CFG(phaseProgLutTuple xHi phaseTable)`. -/
def whirVerTableLeaves (alphaLu betaBus : GoldilocksExt5) (xHi : Array GoldilocksExt5)
    (phaseTable : Array PhaseEntry) (w : MacroRow GoldilocksExt5) :
    Array (GoldilocksExt5 × GoldilocksExt5) :=
  let base := tableLeaves alphaLu betaBus xHi w
  let (u12, v12, w12) := xorLutTriple xHi ⟨12, by decide⟩
  let iXor12 : BusInteraction GoldilocksExt5 :=
    ⟨(w 0 12).neg, busFingerprint betaBus tagXor [u12, v12, w12]⟩
  let (pSt, pOp, pP0, pP1, pP2, pNxt) := phaseProgLutTuple xHi phaseTable
  let iPh : BusInteraction GoldilocksExt5 :=
    ⟨(w 1 11).neg, busFingerprint betaBus tagPhaseCfg [pSt, pOp, pP0, pP1, pP2, pNxt]⟩
  base.set! 12 (leafOfTwo alphaLu iXor12 iPh)

/-- Shared 4 leaves `j = 0..3` of all 4 `WhirVerAir` FSM row types (`TAG_FSM_EXEC` cur/next,
`TAG_PHASE_CFG`, `step_b[0..2]` `TAG_XOR`, matching `whir_ver_air.rs:1203-1244`). -/
def fsmHeaderLeaves (alphaLu betaBus : GoldilocksExt5) (w : MacroRow GoldilocksExt5)
    (eNext yNext : Fin 5 → GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let l0 := leafOfOne alphaLu ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagFsmExec
    [w 1 0, w 1 1, w 1 3, w 1 4, w 1 5, w 1 6,
     w 2 0, w 2 1, w 2 2, w 2 3, w 2 4, w 2 5, w 2 6, w 2 7, w 2 8, w 2 9]⟩
  let l1 := leafOfOne alphaLu ⟨GoldilocksExt5.one, busFingerprint betaBus tagFsmExec
    [w 1 7, w 1 8, w 1 10, w 1 11, w 1 12, w 1 13,
     eNext 0, eNext 1, eNext 2, eNext 3, eNext 4,
     yNext 0, yNext 1, yNext 2, yNext 3, yNext 4]⟩
  let l2 := leafOfTwo alphaLu
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagPhaseCfg [w 1 1, w 1 17, w 1 18, w 1 19, w 3 0, w 3 1]⟩
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [w 1 14, z, w 1 14]⟩
  let l3 := leafOfTwo alphaLu
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [w 1 15, z, w 1 15]⟩
    ⟨GoldilocksExt5.one, busFingerprint betaBus tagXor [w 1 16, z, w 1 16]⟩
  #[l0, l1, l2, l3]

/-- `s_FsmMathA` (`W[3][2] = 1`) 16 LogUp leaves (`whir_ver_air.rs` lines 1327–1363 `#1298`). -/
def fsmMathALeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let one := GoldilocksExt5.one
  let maWrY := w 2 15
  let maWrMem := (w 2 16).add (w 2 19) -- `OP_M_STORE_E` + `OP_M_STORE_IMM` (both write `fo`!)
  let maLoadA0 := w 2 17
  let maRegLin := w 1 2
  let memEn := one.sub maRegLin
  let keepE := ((maWrY.add maLoadA0).add (w 2 19)).add maRegLin
  let en : Fin 5 → GoldilocksExt5 := fun k =>
    ((one.sub keepE).mul (w 0 ⟨15 + k.val, by omega⟩)).add (keepE.mul (w 2 ⟨k.val, by omega⟩))
  let yn : Fin 5 → GoldilocksExt5 := fun k =>
    (maWrY.mul (w 0 ⟨15 + k.val, by omega⟩)).add ((one.sub maWrY).mul (w 2 ⟨5 + k.val, by omega⟩))
  let addr := (w 1 18).add ((w 1 19).mul (w 1 5))
  let l4 := leafOfOne alphaLu ⟨memEn.neg, busFingerprint betaBus tagMem
    [addr, w 2 10, w 0 5, w 0 6, w 0 7, w 0 8, w 0 9]⟩
  let mnew (k : Fin 5) :=
    (maWrMem.mul (w 0 ⟨15 + k.val, by omega⟩)).add ((one.sub maWrMem).mul (w 0 ⟨5 + k.val, by omega⟩))
  let l5 := leafOfOne alphaLu ⟨memEn, busFingerprint betaBus tagMem
    [addr, (w 1 0).add one, mnew 0, mnew 1, mnew 2, mnew 3, mnew 4]⟩
  let l6 := leafOfTwo alphaLu
    ⟨memEn, busFingerprint betaBus tagXor [w 2 11, z, w 2 11]⟩
    ⟨memEn, busFingerprint betaBus tagXor [w 2 12, z, w 2 12]⟩
  let l7 := leafOfOne alphaLu ⟨memEn, busFingerprint betaBus tagXor [w 2 13, z, w 2 13]⟩
  fsmHeaderLeaves alphaLu betaBus w en yn ++ #[l4, l5, l6, l7] ++ Array.replicate 8 emptyLeaf

/-- `s_FsmMathB` (`W[3][4] = 1`) 16 LogUp leaves (`whir_ver_air.rs` lines 1365–1405 `#1298`). -/
def fsmMathBLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let one := GoldilocksExt5.one
  let isHorner := (w 2 14).add (w 2 15)
  let isFold := w 2 16
  let isPw := w 2 17
  let isYSq := w 2 18
  let isBrEq := (w 1 2).add (w 1 9)
  let memEn := (isHorner.add isFold).add isPw
  let keepE := isYSq.add isBrEq
  let en : Fin 5 → GoldilocksExt5 := fun k =>
    ((one.sub keepE).mul (w 0 ⟨15 + k.val, by omega⟩)).add (keepE.mul (w 2 ⟨k.val, by omega⟩))
  let yn : Fin 5 → GoldilocksExt5 := fun k =>
    (isYSq.mul (w 0 ⟨15 + k.val, by omega⟩)).add ((one.sub isYSq).mul (w 2 ⟨5 + k.val, by omega⟩))
  let addr := ((w 1 18).add ((isHorner.add isPw).mul (w 1 4))).add (isFold.mul (w 1 5))
  let mold (k : Fin 5) :=
    ((isHorner.mul (w 0 ⟨10 + k.val, by omega⟩)).add
      (isFold.mul ((w 0 ⟨k.val, by omega⟩).add (w 2 ⟨k.val, by omega⟩)))).add
      (isPw.mul (w 0 ⟨k.val, by omega⟩))
  let l4 := leafOfOne alphaLu ⟨memEn.neg, busFingerprint betaBus tagMem
    [addr, w 2 10, mold 0, mold 1, mold 2, mold 3, mold 4]⟩
  let l5 := leafOfOne alphaLu ⟨memEn, busFingerprint betaBus tagMem
    [addr, (w 1 0).add one, mold 0, mold 1, mold 2, mold 3, mold 4]⟩
  let l6 := leafOfTwo alphaLu
    ⟨memEn, busFingerprint betaBus tagXor [w 2 11, z, w 2 11]⟩
    ⟨memEn, busFingerprint betaBus tagXor [w 2 12, z, w 2 12]⟩
  let l7 := leafOfOne alphaLu ⟨memEn, busFingerprint betaBus tagXor [w 2 13, z, w 2 13]⟩
  fsmHeaderLeaves alphaLu betaBus w en yn ++ #[l4, l5, l6, l7] ++ Array.replicate 8 emptyLeaf

/-- `s_FsmMerkle` (`W[3][3] = 1`) 16 LogUp leaves (`whir_ver_air.rs` lines 1407–1460 `#1298`). -/
def fsmMerkleLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let one := GoldilocksExt5.one
  let mkR0e := w 2 14
  let mkR0o := w 2 15
  let mkAe0 := w 2 16
  let mkMul := w 2 17
  let mkInv := w 2 18
  let mkHalt := w 1 2
  let mkRet := w 1 9
  let aux := w 2 19
  let isR0 := mkR0e.add mkR0o
  let memEn := (isR0.add mkMul).add mkInv
  let keepEBase := ((mkR0e.add mkR0o).add mkAe0).add mkRet
  let en : Fin 5 → GoldilocksExt5 := fun k =>
    let addOne := if k.val == 0 then mkR0o else z
    (((keepEBase.mul (w 2 ⟨k.val, by omega⟩)).add addOne).add
      (mkMul.mul (w 0 ⟨15 + k.val, by omega⟩))).add
      (mkInv.mul (w 0 ⟨k.val, by omega⟩))
  let yn : Fin 5 → GoldilocksExt5 := fun k =>
    (one.sub mkHalt).mul (w 2 ⟨5 + k.val, by omega⟩)
  let addr := (w 1 18).add ((w 1 19).mul (w 1 5))
  let mold (k : Fin 5) :=
    (isR0.mul (w 0 ⟨10 + k.val, by omega⟩)).add ((mkMul.add mkInv).mul (w 0 ⟨5 + k.val, by omega⟩))
  let mnew (k : Fin 5) :=
    (isR0.mul (w 0 ⟨15 + k.val, by omega⟩)).add ((mkMul.add mkInv).mul (w 0 ⟨5 + k.val, by omega⟩))
  let l4 := leafOfOne alphaLu ⟨memEn.neg, busFingerprint betaBus tagMem
    [addr, w 2 10, mold 0, mold 1, mold 2, mold 3, mold 4]⟩
  let l5 := leafOfOne alphaLu ⟨memEn, busFingerprint betaBus tagMem
    [addr, (w 1 0).add one, mnew 0, mnew 1, mnew 2, mnew 3, mnew 4]⟩
  let l6 := leafOfTwo alphaLu
    ⟨memEn, busFingerprint betaBus tagXor [w 2 11, z, w 2 11]⟩
    ⟨memEn, busFingerprint betaBus tagXor [w 2 12, z, w 2 12]⟩
  let l7 := leafOfOne alphaLu ⟨memEn, busFingerprint betaBus tagXor [w 2 13, z, w 2 13]⟩
  let fourStep := (ext5OfNat 4).mul (w 1 0)
  let l8 := leafOfOne alphaLu ⟨mkR0o, busFingerprint betaBus tagPackCall
    [fourStep, z, w 1 6, aux, w 2 0, z, z]⟩
  fsmHeaderLeaves alphaLu betaBus w en yn ++ #[l4, l5, l6, l7, l8] ++ Array.replicate 7 emptyLeaf

/-- `s_FsmCh` (`W[3][5] = 1`) 16 LogUp leaves (`whir_ver_air.rs` lines 1462–1628 `#1298`). -/
def fsmChLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let one := GoldilocksExt5.one
  let oh := fsmChOh w
  let eB04 := (oh ⟨0, by decide⟩).add (oh ⟨3, by decide⟩)
  let eMrg := (oh ⟨7, by decide⟩).add (oh ⟨9, by decide⟩)
  let eMrk := oh ⟨10, by decide⟩
  let ePop := oh ⟨12, by decide⟩
  let eRot := oh ⟨13, by decide⟩
  let eSet0 := oh ⟨18, by decide⟩
  let eKeep := (((((one.sub eB04).sub eMrg).sub eMrk).sub ePop).sub eRot).sub eSet0
  let en : Fin 5 → GoldilocksExt5 := fun k =>
    match k.val with
    | 0 => (((((eKeep.mul (w 2 0)).add ((eB04.add ePop).mul (w 0 0))).add eMrg).add
             (eMrk.mul (w 0 1))).add (eRot.mul (w 2 1))).add (eSet0.mul (w 1 5))
    | 1 => (((((eKeep.mul (w 2 1)).add ((eB04.add ePop).mul (w 0 1))).add
             (eMrg.mul (w 2 5))).add (eMrk.mul ((w 0 2).add one))).add (eRot.mul (w 2 2)))
    | 2 => (((((eKeep.mul (w 2 2)).add ((eB04.add ePop).mul (w 0 2))).add
             ((oh ⟨7, by decide⟩).mul (w 2 2))).add ((oh ⟨9, by decide⟩).mul (w 2 1))).add
             (eMrk.mul (w 0 3))).add (eRot.mul (w 2 3))
    | 3 => (((((eKeep.mul (w 2 3)).add ((eB04.add ePop).mul (w 0 3))).add
             ((oh ⟨7, by decide⟩).mul (w 2 3))).add
             (((oh ⟨9, by decide⟩).mul ((w 2 2).sub (w 1 19))).mul inv2Ext5)).add
             (eMrk.mul (w 0 4))).add (eRot.mul (w 2 4))
    | _ => ((eKeep.mul (w 2 4)).add (ePop.mul (w 0 4))).add (eRot.mul (w 1 5))
  let yn : Fin 5 → GoldilocksExt5 := fun k =>
    if k.val == 0 then (w 2 5).add ((ext5OfNat 26).mul eMrg)
    else w 2 ⟨5 + k.val, by omega⟩
  let chMemEn := (oh ⟨2, by decide⟩).add eMrk
  let addr := ((w 1 18).add (w 0 5)).add ((ext5OfNat 256).mul (w 0 6))
  let l4 := leafOfOne alphaLu ⟨chMemEn.neg, busFingerprint betaBus tagMem
    [addr, w 2 10, w 0 0, w 0 1, w 0 2, w 0 3, w 0 4]⟩
  let l5 := leafOfOne alphaLu ⟨chMemEn, busFingerprint betaBus tagMem
    [addr, (w 1 0).add one,
     (oh ⟨2, by decide⟩).mul ((w 1 5).add (w 3 0)),
     eMrk.mul (w 0 1), eMrk.mul (w 0 2), eMrk.mul (w 0 3), eMrk.mul (w 0 4)]⟩
  let l6 := leafOfTwo alphaLu
    ⟨chMemEn, busFingerprint betaBus tagXor [w 2 11, z, w 2 11]⟩
    ⟨chMemEn, busFingerprint betaBus tagXor [w 2 12, z, w 2 12]⟩
  let l7 := leafOfTwo alphaLu
    ⟨chMemEn, busFingerprint betaBus tagXor [w 2 13, z, w 2 13]⟩
    ⟨eMrk, busFingerprint betaBus tagXor [w 0 5, z, w 0 5]⟩
  let fourStep := (ext5OfNat 4).mul (w 1 0)
  let p0PlusJ := (w 1 18).add (w 1 4)
  let l8 := leafOfTwo alphaLu
    ⟨oh ⟨0, by decide⟩, busFingerprint betaBus tagPubIo [p0PlusJ, w 0 0, w 0 1, w 0 2, w 0 3]⟩
    ⟨oh ⟨3, by decide⟩, busFingerprint betaBus tagB2Out [w 1 5, w 1 4, w 0 0, w 0 1, w 0 2, w 0 3]⟩
  let l9 := leafOfTwo alphaLu
    ⟨oh ⟨1, by decide⟩, busFingerprint betaBus tagB2Call
      [fourStep, w 1 5, (w 1 18).add (w 1 6), w 1 19, w 3 0, w 2 0]⟩
    ⟨oh ⟨7, by decide⟩, busFingerprint betaBus tagB2MerkleCall
      [fourStep, w 2 5, w 2 0, w 2 1, z]⟩
  let l10 := leafOfOne alphaLu
    ⟨oh ⟨4, by decide⟩, busFingerprint betaBus tagPackCall
      [fourStep, z, w 1 6, w 2 0, w 1 5, z, z]⟩
  let l11 := leafOfTwo alphaLu
    ⟨oh ⟨5, by decide⟩, busFingerprint betaBus tagPackCall
      [fourStep, ext5OfNat 4, w 2 0, w 2 1, w 2 2, w 2 3, w 1 5]⟩
    ⟨oh ⟨6, by decide⟩, busFingerprint betaBus tagPackCall
      [fourStep, w 1 18, w 1 5, z, w 1 12, w 1 13, z]⟩
  let isSib := (oh ⟨8, by decide⟩).add (oh ⟨9, by decide⟩)
  let pbSib := (((ext5OfNat 8).mul (w 2 5)).add (w 1 18)).add ((ext5OfNat 2).mul (oh ⟨9, by decide⟩))
  let l12 := leafOfTwo alphaLu
    ⟨isSib, busFingerprint betaBus tagPackCall [fourStep, ext5OfNat 4, w 0 0, w 0 1, w 0 2, w 0 3, pbSib]⟩
    ⟨isSib, busFingerprint betaBus tagPackCall
      [fourStep.add one, ext5OfNat 4, w 0 4, w 0 5, w 0 6, w 0 7, pbSib.add one]⟩
  let l13 := leafOfOne alphaLu
    ⟨oh ⟨9, by decide⟩, busFingerprint betaBus tagB2MerkleCall
      [fourStep.add (ext5OfNat 2), w 2 5, w 2 0, w 2 0, one.add (w 1 19)]⟩
  let l14 := leafOfOne alphaLu
    ⟨((oh ⟨11, by decide⟩).mul (w 3 0)).neg, busFingerprint betaBus tagExt5Bus
      [p0PlusJ, w 2 0, w 2 1, w 2 2, w 2 3, w 2 4]⟩
  let l15 := leafOfTwo alphaLu
    ⟨oh ⟨12, by decide⟩, busFingerprint betaBus tagExt5Bus
      [p0PlusJ, w 0 0, w 0 1, w 0 2, w 0 3, w 0 4]⟩
    ⟨eMrk, busFingerprint betaBus tagXor [w 0 6, ext5OfNat 240, (w 0 6).add (ext5OfNat 240)]⟩
  fsmHeaderLeaves alphaLu betaBus w en yn ++ #[l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15]

/-- `WhirVerAir` `d_merkle` (`W[3][12] = 1`) 16 LogUp leaves (`whir_ver_air.rs:1840-1960`):
`DOM_WHIR_NODE` only, `m1 = w 2 3` (right sib), `m2 = w 2 5` (left sib), `mode = m1 + 2 * m2`. -/
def whirVerDMerkleLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let hLeft := w 2 0
  let hRight := w 2 1
  let hNode := w 2 2
  let dmM1 := w 2 3
  let callId := w 2 4
  let dmM2 := w 2 5
  let useL := GoldilocksExt5.one.sub dmM2
  let useR := GoldilocksExt5.one.sub dmM1
  let h0Whir := digest64Words (blake2bDomainH0 5)
  let pLeft := Array.ofFn (n := 2) fun s =>
    let l0 := 2 * s.val
    let l1 := 2 * s.val + 1
    leafOfTwo alphaLu
      ⟨useL, busFingerprint betaBus tagB2Out
        [hLeft, ext5OfNat l0, w 0 ⟨l0, by omega⟩, w 0 ⟨8 + l0, by omega⟩,
         w 0 ⟨4 + l0, by omega⟩, w 0 ⟨12 + l0, by omega⟩]⟩
      ⟨useL, busFingerprint betaBus tagB2Out
        [hLeft, ext5OfNat l1, w 0 ⟨l1, by omega⟩, w 0 ⟨8 + l1, by omega⟩,
         w 0 ⟨4 + l1, by omega⟩, w 0 ⟨12 + l1, by omega⟩]⟩
  let pRight := Array.ofFn (n := 2) fun s =>
    let l0 := 2 * s.val
    let l1 := 2 * s.val + 1
    leafOfTwo alphaLu
      ⟨useR, busFingerprint betaBus tagB2Out
        [hRight, ext5OfNat l0, w 1 ⟨l0, by omega⟩, w 1 ⟨8 + l0, by omega⟩,
         w 1 ⟨4 + l0, by omega⟩, w 1 ⟨12 + l0, by omega⟩]⟩
      ⟨useR, busFingerprint betaBus tagB2Out
        [hRight, ext5OfNat l1, w 1 ⟨l1, by omega⟩, w 1 ⟨8 + l1, by omega⟩,
         w 1 ⟨4 + l1, by omega⟩, w 1 ⟨12 + l1, by omega⟩]⟩
  let t128 := ext5OfNat 128
  let pIn := Array.ofFn (n := 4) fun l =>
    let wWhir0 := h0Whir[l.val]!
    let wWhir4 := h0Whir[4 + l.val]!
    let lo0 := ext5OfNat (wWhir0.toNat % 2 ^ 32)
    let hi0 := ext5OfNat (wWhir0.toNat / 2 ^ 32)
    let lo4 := ext5OfNat (wWhir4.toNat % 2 ^ 32)
    let hi4 := ext5OfNat (wWhir4.toNat / 2 ^ 32)
    leafOfTwo alphaLu
      ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagB2In
        [hNode, ext5OfNat l.val, GoldilocksExt5.zero, lo0, hi0, t128, GoldilocksExt5.one]⟩
      ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagB2In
        [hNode, ext5OfNat l.val, GoldilocksExt5.one, lo4, hi4, t128, GoldilocksExt5.one]⟩
  let neg4L := ((ext5OfNat 4).neg).mul useL
  let neg4R := ((ext5OfNat 4).neg).mul useR
  let pbase := (ext5OfNat 8).mul hNode
  let pMsgL := Array.ofFn (n := 2) fun s =>
    let p0 := 2 * s.val
    let p1 := 2 * s.val + 1
    leafOfTwo alphaLu
      ⟨neg4L, busFingerprint betaBus tagU64Pack
        [pbase.add (ext5OfNat p0), w 0 ⟨2 * p0, by omega⟩, w 0 ⟨8 + 2 * p0, by omega⟩,
         w 0 ⟨2 * p0 + 1, by omega⟩, w 0 ⟨8 + 2 * p0 + 1, by omega⟩]⟩
      ⟨neg4L, busFingerprint betaBus tagU64Pack
        [pbase.add (ext5OfNat p1), w 0 ⟨2 * p1, by omega⟩, w 0 ⟨8 + 2 * p1, by omega⟩,
         w 0 ⟨2 * p1 + 1, by omega⟩, w 0 ⟨8 + 2 * p1 + 1, by omega⟩]⟩
  let pMsgR := Array.ofFn (n := 2) fun s =>
    let p0 := 2 * s.val
    let p1 := 2 * s.val + 1
    leafOfTwo alphaLu
      ⟨neg4R, busFingerprint betaBus tagU64Pack
        [pbase.add (ext5OfNat (4 + p0)), w 1 ⟨2 * p0, by omega⟩, w 1 ⟨8 + 2 * p0, by omega⟩,
         w 1 ⟨2 * p0 + 1, by omega⟩, w 1 ⟨8 + 2 * p0 + 1, by omega⟩]⟩
      ⟨neg4R, busFingerprint betaBus tagU64Pack
        [pbase.add (ext5OfNat (4 + p1)), w 1 ⟨2 * p1, by omega⟩, w 1 ⟨8 + 2 * p1, by omega⟩,
         w 1 ⟨2 * p1 + 1, by omega⟩, w 1 ⟨8 + 2 * p1 + 1, by omega⟩]⟩
  let dmMode := dmM1.add ((ext5OfNat 2).mul dmM2)
  let l12 := leafOfOne alphaLu
    ⟨GoldilocksExt5.one.neg, busFingerprint betaBus tagB2MerkleCall [callId, hNode, hLeft, hRight, dmMode]⟩
  pLeft ++ pRight ++ pIn ++ pMsgL ++ pMsgR ++ #[l12] ++ Array.replicate 3 emptyLeaf

/-- `s_DagAuth` (`W[3][6] = 1`) 16 LogUp leaves (`whir_ver_air.rs` lines 1588–1657). -/
def sDagAuthLeaves (alphaLu betaBus : GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) : Array (GoldilocksExt5 × GoldilocksExt5) :=
  let z := GoldilocksExt5.zero
  let one := GoldilocksExt5.one
  let dagIdx := w 0 0
  let dagHBlk := w 0 3
  let dagBlk := w 0 4
  let dagSlot := w 0 5
  let isConst := w 0 9
  let multC := w 0 10
  let notC := one.sub isConst
  let xorPairs := Array.ofFn (n := 8) fun s =>
    let b0 := w 1 ⟨2 * s.val, by omega⟩
    let b1 := w 1 ⟨2 * s.val + 1, by omega⟩
    leafOfTwo alphaLu
      ⟨one, busFingerprint betaBus tagXor [b0, z, b0]⟩
      ⟨one, busFingerprint betaBus tagXor [b1, z, b1]⟩
  let l8 := leafOfTwo alphaLu
    ⟨one, busFingerprint betaBus tagXor [w 0 1, z, w 0 1]⟩
    ⟨one, busFingerprint betaBus tagXor [w 0 2, z, w 0 2]⟩
  let l9 := leafOfTwo alphaLu
    ⟨one.neg, busFingerprint betaBus tagRomChain [dagIdx]⟩
    ⟨one, busFingerprint betaBus tagRomChain [dagIdx.add one]⟩
  let dbLo : Fin 8 → GoldilocksExt5 := fun k => w 1 ⟨k.val, by omega⟩
  let dbHi : Fin 8 → GoldilocksExt5 := fun k => w 1 ⟨8 + k.val, by omega⟩
  let w0Lo := lo32 dbLo
  let w0Hi := hi32 dbLo
  let w1Lo := lo32 dbHi
  let w1Hi := hi32 dbHi
  let l10 := leafOfTwo alphaLu
    ⟨one, busFingerprint betaBus tagRomBlkAuth [dagHBlk, dagBlk]⟩
    ⟨(ext5OfNat 4).neg, busFingerprint betaBus tagU64Pack
      [((ext5OfNat 8).mul dagHBlk).add dagSlot, w0Lo, w0Hi, w1Lo, w1Hi]⟩
  let u16At (i : Nat) (hi : i + 1 < 16) : GoldilocksExt5 :=
    (w 1 ⟨i, by omega⟩).add ((ext5OfNat 256).mul (w 1 ⟨i + 1, by omega⟩))
  let ta0 := u16At 0 (by decide); let tb0 := u16At 2 (by decide)
  let td0 := u16At 4 (by decide); let to0 := u16At 6 (by decide)
  let ta1 := u16At 8 (by decide); let tb1 := u16At 10 (by decide)
  let td1 := u16At 12 (by decide); let to1 := u16At 14 (by decide)
  let l11 := leafOfOne alphaLu ⟨notC.neg, busFingerprint betaBus tagDagOp [ta0, tb0, td0, to0]⟩
  let l12 := leafOfOne alphaLu ⟨notC.neg, busFingerprint betaBus tagDagOp [ta1, tb1, td1, to1]⟩
  let l13 := leafOfOne alphaLu
    ⟨notC, busFingerprint betaBus tagXor [w 1 15, ext5OfNat 128, (w 1 15).add (ext5OfNat 128)]⟩
  let cVal := w0Lo.add ((ext5OfNat (2 ^ 32)).mul w0Hi)
  let l14 := leafOfOne alphaLu ⟨multC.neg, busFingerprint betaBus tagExt5Bus [ta1, cVal, z, z, z, z]⟩
  xorPairs ++ #[l8, l9, l10, l11, l12, l13, l14, emptyLeaf]

/-- Evaluate the combined degree `≤ 4` `WhirVerAir` (`§8`) algebraic constraint residual at
`(xHi, w, sIn)` folded under powers of `zeta`. -/
def evalWhirVerBankedAirResidual (xHi : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5)
    (zeta : GoldilocksExt5) : GoldilocksExt5 :=
  foldResiduals zeta (whirVerAirResiduals inv2_32Ext5 inv2Ext5 inv256Ext5 xHi w sIn)

/-- Evaluate all 16 selector-multiplexed `WhirVerAir` (`§8`) LogUp leaves `(N_j, D_j)` across all
19 mutually exclusive modes (`s_G`, `s_B_init`, `s_B_fin`, `s_E`, `s_Lut`, `s_FsmMathA`,
`s_FsmMerkle`, `s_FsmMathB`, `s_FsmCh`, `s_DagAuth`, `s_Mem`, `s_M0..s_M3`, `d_merkle`, `d_pack`,
`d_chain`, `d_pub`) and fold bilinearly at `rSlot[0..4]`. -/
def evalWhirVer16LogupLeaves (phaseTable : Array PhaseEntry)
    (alphaLu betaBus : GoldilocksExt5) (xHi rSlot : Array GoldilocksExt5)
    (w : MacroRow GoldilocksExt5) (sIn : ShiftIn GoldilocksExt5) :
    Option (GoldilocksExt5 × GoldilocksExt5) := do
  if rSlot.size != 4 then failure
  let sG := selG w
  let sBI := selBInit w
  let sE := selE w
  let sBF := selBFin w
  let sT := selT w
  let sLut := sT.mul (selWhirVerLut w)
  let sMa := sT.mul (selWhirVerSub w ⟨0, by decide⟩)
  let sMk := sT.mul (selWhirVerSub w ⟨1, by decide⟩)
  let sMb := sT.mul (selWhirVerSub w ⟨2, by decide⟩)
  let sCh := sT.mul (selWhirVerSub w ⟨3, by decide⟩)
  let sDag := sT.mul (selWhirVerSub w ⟨4, by decide⟩)
  let sM := sT.mul (selWhirVerSub w ⟨5, by decide⟩)
  let sM0 := sT.mul (selWhirVerSub w ⟨6, by decide⟩)
  let sM1 := sT.mul (selWhirVerSub w ⟨7, by decide⟩)
  let sM2 := sT.mul (selWhirVerSub w ⟨8, by decide⟩)
  let sM3 := sT.mul (selWhirVerSub w ⟨9, by decide⟩)
  let sDm := sT.mul (selWhirVerSub w ⟨10, by decide⟩)
  let sDp := sT.mul (selWhirVerSub w ⟨11, by decide⟩)
  let sDc := sT.mul (selWhirVerSub w ⟨12, by decide⟩)
  let sDu := sT.mul (selWhirVerSub w ⟨13, by decide⟩)
  let modes : Array (GoldilocksExt5 × Array (GoldilocksExt5 × GoldilocksExt5)) := #[
    (sG, gCallLeaves alphaLu betaBus xHi w sIn),
    (sBI, b2InitLeaves alphaLu betaBus xHi w),
    (sBF, b2FinLeaves alphaLu betaBus xHi w sIn),
    (sE, ext5DagLeaves alphaLu betaBus w),
    (sLut, whirVerTableLeaves alphaLu betaBus xHi phaseTable w),
    (sMa, fsmMathALeaves alphaLu betaBus w),
    (sMk, fsmMerkleLeaves alphaLu betaBus w),
    (sMb, fsmMathBLeaves alphaLu betaBus w),
    (sCh, fsmChLeaves alphaLu betaBus w),
    (sDag, sDagAuthLeaves alphaLu betaBus w),
    (sM, sMemLeaves alphaLu betaBus w),
    (sM0, msgScheduleLeaves ⟨0, by decide⟩ alphaLu betaBus w),
    (sM1, msgScheduleLeaves ⟨1, by decide⟩ alphaLu betaBus w),
    (sM2, msgScheduleLeaves ⟨2, by decide⟩ alphaLu betaBus w),
    (sM3, msgScheduleLeaves ⟨3, by decide⟩ alphaLu betaBus w),
    (sDm, whirVerDMerkleLeaves alphaLu betaBus w),
    (sDp, dPackLeaves alphaLu betaBus w),
    (sDc, dChainLeaves alphaLu betaBus w),
    (sDu, dPubLeaves alphaLu betaBus w)
  ]
  let mut nums := Array.mkEmpty 16
  let mut dens := Array.mkEmpty 16
  for j in [0:16] do
    let mut accN := GoldilocksExt5.zero
    let mut accD := GoldilocksExt5.zero
    for (sel, arr) in modes do
      let (nj, dj) := arr[j]!
      accN := accN.add (sel.mul nj)
      accD := accD.add (sel.mul dj)
    nums := nums.push accN
    dens := dens.push accD
  let nVal ← mleEval nums rSlot
  let dVal ← mleEval dens rSlot
  some (nVal, dVal)

/-- Verify a transparent `WhirVerAir` (`§8`) `air_section` (`F9 04`). -/
def verifyWhirVerAirSectionTransparentWith (H : WhirHashOracle)
    (phaseTable : Array PhaseEntry) (p : WhirParams)
    (pubIoBytes : ByteArray) (signedPubEntries : Array SignedPubEntry)
    (airBytes : ByteArray) : Option OuterAirTransparentResult :=
  verifyAirSectionTransparentWithSpec H evalWhirVerBankedAirResidual
    (evalWhirVer16LogupLeaves phaseTable) p pubIoBytes signedPubEntries airBytes

/-- Verify a hiding ZK `WhirVerAir` (`§8`) `air_section` (`F9 05`). -/
def verifyWhirVerAirSectionZkWith (H : WhirHashOracle)
    (phaseTable : Array PhaseEntry) (p : WhirParams) (layout : Hop4ZkMaskLayout)
    (pubIoBytes : ByteArray) (signedPubEntries : Array SignedPubEntry)
    (airBytes : ByteArray) : Option OuterAirZkResult :=
  verifyAirSectionZkWithSpec H evalWhirVerBankedAirResidual
    (evalWhirVer16LogupLeaves phaseTable) p layout pubIoBytes signedPubEntries airBytes

/-! ### Executable `WhirVerDag` & `WhirVerFsm` (`op = 0..38`, Match `whir_ver_air.rs:2253-3809`) -/

/-- One gate in a straight-line SSA `WhirVerDag` (`td = 0xFFFF` denotes `reg[ta] * reg[to] = 1`). -/
structure DagGate where
  ta : Nat
  tb : Nat
  td : Nat
  to_ : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One 16-byte authenticated `s_DagAuth` entry: `2` SSA gates OR `1` `< p` base-field const. -/
inductive DagEntry where
  | ops   (g0 g1 : DagGate)
  | const (reg : Nat) (val : Goldilocks)
  deriving DecidableEq, Repr, Inhabited

/-- Encode a `u16` little-endian into a `ByteArray`. -/
@[inline] def pushU16LE (bs : ByteArray) (v : Nat) : ByteArray :=
  (bs.push (v % 256).toUInt8).push ((v / 256) % 256).toUInt8

/-- Encode one `DagEntry` into its exact 16-byte canonical wire format
(matching `whir_ver_air.rs::DagEntry::encode_16b` bit-for-bit). -/
def encodeDagEntry16B : DagEntry → ByteArray
  | .ops g0 g1 =>
    let bs := pushU16LE (pushU16LE (pushU16LE (pushU16LE ByteArray.empty g0.ta) g0.tb) g0.td) g0.to_
    pushU16LE (pushU16LE (pushU16LE (pushU16LE bs g1.ta) g1.tb) g1.td) g1.to_
  | .const reg val =>
    let bs := pushU64LE ByteArray.empty val.toNat.toUInt64
    let bs := pushU16LE bs reg
    ((((bs.push 0).push 0).push 0).push 0).push 0 |>.push 0xFF

/-- Pad a `DagEntry` array to a positive multiple of `8` (`128`-byte `BLAKE2b` blocks). -/
def padDagTo8 (entries : Array DagEntry) : Array DagEntry :=
  let rem := entries.size % 8
  let pad := if entries.size == 0 then 8 else if rem == 0 then 0 else 8 - rem
  entries ++ Array.replicate pad (.const 0 Goldilocks.zero)

/-- Encode a full `s_DagAuth` table as `16 * entries.size` canonical bytes. -/
def encodeDagBytes (entries : Array DagEntry) : ByteArray :=
  Id.run do
    let mut bs := ByteArray.empty
    for i in [0:entries.size] do
      bs := bs ++ encodeDagEntry16B entries[i]!
    return bs

/-- Canonical `innerDagDigest64 = WHIR_TX_INIT(encodeDagBytes entries)` (`§8.4`). -/
def dagDigest64With (H : WhirHashOracle) (entries : Array DagEntry) : Digest64 :=
  H.hashBytes .whirTranscriptInit (encodeDagBytes entries)

/-- Non-deterministic witness & coprocessor oracle tape for `WhirVerFsm` (`op = 0..38`). -/
structure FsmTape where
  witScalar  : Nat → Goldilocks
  witSib     : Nat → Fin 8 → Goldilocks
  packTable  : Nat → UInt64 × UInt64
  b2Table    : Nat → Digest64
  dagRegs    : Nat → GoldilocksExt5
  invWit     : Nat → GoldilocksExt5

/-- Architectural state of `WhirVerFsm` (`step, st, idx, j, a0, a1, E, Y, mem`). -/
structure FsmState where
  step : Nat
  st   : Nat
  idx  : Goldilocks
  j    : Goldilocks
  a0   : Goldilocks
  a1   : Goldilocks
  e    : GoldilocksExt5
  y    : GoldilocksExt5
  mem  : Nat → GoldilocksExt5

/-- Initial `WhirVerFsm` state `(step = 0, st = 0, idx = j = a0 = a1 = 0, E = Y = 0, mem = 0)`. -/
def FsmState.init : FsmState :=
  { step := 0, st := 0,
    idx := Goldilocks.zero, j := Goldilocks.zero,
    a0 := Goldilocks.zero, a1 := Goldilocks.zero,
    e := GoldilocksExt5.zero, y := GoldilocksExt5.zero,
    mem := fun _ => GoldilocksExt5.zero }

/-- Reassemble a 64-byte `Digest64` (`8` `UInt64` words) from `4` consecutive `packTable` pairs. -/
def packTableDigest (packTable : Nat → UInt64 × UInt64) (pairBase : Nat) : Digest64 :=
  let (w0, w1) := packTable pairBase
  let (w2, w3) := packTable (pairBase + 1)
  let (w4, w5) := packTable (pairBase + 2)
  let (w6, w7) := packTable (pairBase + 3)
  ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩

/-- Single-step semantics of `WhirVerFsm` (`op = 0..38`, matching finalized `whir_ver_air.rs::run_whir_ver_fsm`
1-to-1 `#1298`). Returns `some (Sum.inl true)` on `OP_FSM_HALT_ACCEPT` with `a0 == 1`, `some (Sum.inr st')`
on valid step, or `none` on any failure/bounds violation. -/
def fsmStep (pubIo : PubIoMap) (memSize : Nat) (tape : FsmTape)
    (entry : PhaseEntry) (s : FsmState) : Option (Sum Bool FsmState) :=
  if s.step ≥ 2 ^ 24 then none
  else
    let nextStep := s.step + 1
    let op := entry.op
    let mk (st' : Nat) (idx' j' a0' a1' : Goldilocks) (e' y' : GoldilocksExt5)
        (mem' : Nat → GoldilocksExt5 := s.mem) : Option (Sum Bool FsmState) :=
      some (Sum.inr { step := nextStep, st := st', idx := idx', j := j', a0 := a0', a1 := a1',
                      e := e', y := y', mem := mem' })
    let addrScaled := (entry.p0.add (entry.p1.mul s.a0)).toNat
    if op == opMLoadE then
      if addrScaled ≥ memSize then none else mk entry.nxt s.idx s.j s.a0 s.a1 (s.mem addrScaled) s.y
    else if op == opMLoadY then
      if addrScaled ≥ memSize then none else mk entry.nxt s.idx s.j s.a0 s.a1 s.e (s.mem addrScaled)
    else if op == opMStoreE then
      if addrScaled ≥ memSize then none
      else mk entry.nxt s.idx s.j s.a0 s.a1 s.e s.y (fun a => if a == addrScaled then s.e else s.mem a)
    else if op == opMLoadA0 then
      if addrScaled ≥ memSize then none else mk entry.nxt s.idx s.j (s.mem addrScaled).c0 s.a1 s.e s.y
    else if op == opMLinMem then
      if addrScaled ≥ memSize then none
      else mk entry.nxt s.idx s.j s.a0 s.a1
        (s.e.add ((GoldilocksExt5.embed entry.p2).mul (s.mem addrScaled))) s.y
    else if op == opMStoreImm then
      if addrScaled ≥ memSize then none
      else
        let vImm := GoldilocksExt5.embed entry.p2
        mk entry.nxt s.idx s.j s.a0 s.a1 s.e s.y (fun a => if a == addrScaled then vImm else s.mem a)
    else if op == opMRegLin then
      let rSel := entry.p0.toNat
      if rSel ≥ 4 then none
      else
        let vSel := match rSel with | 0 => s.idx | 1 => s.j | 2 => s.a0 | _ => s.a1
        let a0' := (s.a0.add entry.p2).add (entry.p1.mul vSel)
        mk entry.nxt s.idx s.j a0' s.a1 s.e s.y
    else if op == opMHorner then
      let addr := (entry.p0.add s.j).toNat
      if addr ≥ memSize then none
      else
        let e' := (s.e.mul s.y).add (s.mem addr)
        if s.j == Goldilocks.zero then mk entry.nxt s.idx Goldilocks.zero s.a0 s.a1 e' s.y
        else mk s.st s.idx (s.j.sub Goldilocks.one) s.a0 s.a1 e' s.y
    else if op == opMFoldPair then
      let addr := (entry.p0.add s.a0).toNat
      if addr ≥ memSize then none
      else
        let e' := (((s.mem addr).sub s.e).mul s.y).add s.e
        mk entry.nxt s.idx s.j s.a0 s.a1 e' s.y
    else if op == opMPwTerm then
      let addr := (entry.p0.add s.j).toNat
      if addr ≥ memSize then none
      else
        let e' := ((s.mem addr).mul (s.y.sub GoldilocksExt5.one)).add GoldilocksExt5.one
        mk entry.nxt s.idx (s.j.add Goldilocks.one) Goldilocks.zero s.a1 e' s.y
    else if op == opMYSq then
      mk entry.nxt s.idx s.j s.a0 s.a1 s.e (s.y.mul s.y)
    else if op == opMBrEq then
      if s.a0 == entry.p1 then mk entry.p2.toNat s.idx s.j s.a0 s.a1 s.e s.y
      else mk entry.nxt s.idx s.j s.a0 s.a1 s.e s.y
    else if op == opMrkLeafR0Even then
      let v := tape.witScalar s.step
      if addrScaled ≥ memSize then none
      else
        let mv := (s.y.mul (GoldilocksExt5.embed v)).add (s.mem addrScaled)
        mk entry.nxt s.idx (s.j.add Goldilocks.one) (s.a0.add Goldilocks.one) v s.e s.y
          (fun a => if a == addrScaled then mv else s.mem a)
    else if op == opMrkLeafR0Odd then
      let v := tape.witScalar s.step
      if addrScaled ≥ memSize then none
      else if tape.packTable s.e.c0.toNat != (s.a1.toNat.toUInt64, v.toNat.toUInt64) then none
      else
        let mv := (s.y.mul (GoldilocksExt5.embed v)).add (s.mem addrScaled)
        let e' : GoldilocksExt5 := ⟨s.e.c0.add Goldilocks.one, s.e.c1, s.e.c2, s.e.c3, s.e.c4⟩
        mk entry.nxt s.idx (s.j.add Goldilocks.one) (s.a0.add Goldilocks.one) s.a1 e' s.y
          (fun a => if a == addrScaled then mv else s.mem a)
    else if op == opMrkAssertE0 then
      if s.e == GoldilocksExt5.zero then mk entry.nxt s.idx s.j s.a0 s.a1 s.e s.y else none
    else if op == opMMulMem then
      if addrScaled ≥ memSize then none else mk entry.nxt s.idx s.j s.a0 s.a1 (s.e.mul (s.mem addrScaled)) s.y
    else if op == opMrkInv then
      if addrScaled ≥ memSize then none
      else
        let invV := tape.invWit s.step
        if invV.mul (s.mem addrScaled) == GoldilocksExt5.one then
          mk entry.nxt s.idx s.j s.a0 s.a1 invV s.y
        else none
    else if op == opFsmHaltAccept then
      if s.a0 == Goldilocks.one then some (Sum.inl true) else none
    else if op == opFsmRetA0 then
      mk s.a0.toNat s.idx s.j s.a0 s.a1 s.e s.y
    else if op == opChPubIo then
      match pubIo (entry.p0.add s.j).toNat with
      | none => none
      | some (b0, b1, b2, b3) =>
        mk entry.nxt s.idx s.j s.a0 s.a1 ⟨b0, b1, b2, b3, Goldilocks.zero⟩ s.y
    else if op == opChB2Call then
      let tLo := (entry.p0.add s.a1).toNat
      let f0 := entry.p1.toNat
      let isFirst := entry.p2.toNat
      if f0 ≥ 2 || isFirst ≥ 2 || tLo ≥ 2 ^ 32 then none
      else if isFirst == 1 && s.e.c0.toNat ≥ numBlake2bDomains then none
      else
        let hIn := if isFirst == 1 then blake2bDomainH0 s.e.c0.toNat else tape.b2Table s.e.c0.toNat
        let blk := packTableBlock tape.packTable s.a0.toNat
        if tape.b2Table s.a0.toNat == Blake2b.compress hIn blk tLo.toUInt64 0 (f0 == 1) then
          mk entry.nxt s.idx s.j s.a0 s.a1 s.e s.y
        else none
    else if op == opChStoreA0 then
      let addr := entry.p0.toNat
      if addr ≥ memSize then none
      else
        let vNew := s.a0.add entry.p2
        let cell := GoldilocksExt5.embed vNew
        mk entry.nxt s.idx s.j vNew s.a1 s.e s.y (fun a => if a == addr then cell else s.mem a)
    else if op == opChB2ReadOut then
      let lane := s.j.toNat
      if lane ≥ 4 then none
      else
        let (b0, b1, b2, b3) := digest64LaneLimbs (tape.b2Table s.a0.toNat) lane
        mk entry.nxt s.idx s.j s.a0 s.a1 ⟨b0, b1, b2, b3, Goldilocks.zero⟩ s.y
    else if op == opChPackValPair then
      if tape.packTable s.a0.toNat == (s.a1.toNat.toUInt64, s.e.c0.toNat.toUInt64) then
        mk entry.nxt s.idx s.j (s.a0.add Goldilocks.one) s.a1 s.e s.y
      else none
    else if op == opChPackU32Pair then
      let lo0 := s.e.c0.toNat; let hi0 := s.e.c1.toNat
      let lo1 := s.e.c2.toNat; let hi1 := s.e.c3.toNat
      if lo0 ≥ 2 ^ 32 || hi0 ≥ 2 ^ 32 || lo1 ≥ 2 ^ 32 || hi1 ≥ 2 ^ 32 then none
      else
        let w0 := lo0.toUInt64 ||| (hi0.toUInt64 <<< 32)
        let w1 := lo1.toUInt64 ||| (hi1.toUInt64 <<< 32)
        if tape.packTable s.a0.toNat == (w0, w1) then
          mk entry.nxt s.idx s.j (s.a0.add Goldilocks.one) s.a1 s.e s.y
        else none
    else if op == opChSplitU64 then
      let mode := entry.p0.toNat
      let x := s.a0.toNat
      if mode == splitModeU32 then
        mk entry.nxt s.idx s.j (Goldilocks.ofNat (x % 2 ^ 32)) (Goldilocks.ofNat (x / 2 ^ 32)) s.e s.y
      else if mode == splitModeByte then
        mk entry.nxt s.idx s.j (Goldilocks.ofNat (x % 256)) (Goldilocks.ofNat (x / 256)) s.e s.y
      else if mode == splitModeBit then
        mk entry.nxt s.idx s.j (Goldilocks.ofNat (x % 2)) (Goldilocks.ofNat (x / 2)) s.e s.y
      else none
    else if op == opChMrkMergeInt then
      let hNode := s.y.c0.toNat
      let exp := Blake2bDomain.whirNode.compressPair
        (tape.b2Table s.e.c0.toNat) (tape.b2Table s.e.c1.toNat)
      if tape.b2Table hNode == exp then
        let y' : GoldilocksExt5 := ⟨s.y.c0.add (Goldilocks.ofNat 26), s.y.c1, s.y.c2, s.y.c3, s.y.c4⟩
        mk entry.nxt (s.idx.add Goldilocks.one) (s.j.sub Goldilocks.one) s.idx s.a1
          ⟨Goldilocks.one, s.y.c0, s.e.c2, s.e.c3, Goldilocks.zero⟩ y'
      else none
    else if op == opChMrkMergeSib0 then
      let b := tape.witSib s.step
      if (b 0).toNat ≥ 2 ^ 32 || (b 1).toNat ≥ 2 ^ 32 || (b 2).toNat ≥ 2 ^ 32 || (b 3).toNat ≥ 2 ^ 32 ||
         (b 4).toNat ≥ 2 ^ 32 || (b 5).toNat ≥ 2 ^ 32 || (b 6).toNat ≥ 2 ^ 32 || (b 7).toNat ≥ 2 ^ 32 then none
      else
        let pb := ((Goldilocks.ofNat 8).mul s.y.c0 |>.add entry.p0).toNat
        let w0 := (b 0).toNat.toUInt64 ||| ((b 1).toNat.toUInt64 <<< 32)
        let w1 := (b 2).toNat.toUInt64 ||| ((b 3).toNat.toUInt64 <<< 32)
        let w2 := (b 4).toNat.toUInt64 ||| ((b 5).toNat.toUInt64 <<< 32)
        let w3 := (b 6).toNat.toUInt64 ||| ((b 7).toNat.toUInt64 <<< 32)
        if tape.packTable pb == (w0, w1) && tape.packTable (pb + 1) == (w2, w3) then
          mk entry.nxt s.idx s.j s.a0 s.a1 s.e s.y
        else none
    else if op == opChMrkMergeSib1 then
      let b := tape.witSib s.step
      let bitU := entry.p1.toNat
      if bitU ≥ 2 ||
         (b 0).toNat ≥ 2 ^ 32 || (b 1).toNat ≥ 2 ^ 32 || (b 2).toNat ≥ 2 ^ 32 || (b 3).toNat ≥ 2 ^ 32 ||
         (b 4).toNat ≥ 2 ^ 32 || (b 5).toNat ≥ 2 ^ 32 || (b 6).toNat ≥ 2 ^ 32 || (b 7).toNat ≥ 2 ^ 32 then none
      else
        let hNode := s.y.c0.toNat
        let pb := (((Goldilocks.ofNat 8).mul s.y.c0).add entry.p0 |>.add (Goldilocks.ofNat 2)).toNat
        let w0 := (b 0).toNat.toUInt64 ||| ((b 1).toNat.toUInt64 <<< 32)
        let w1 := (b 2).toNat.toUInt64 ||| ((b 3).toNat.toUInt64 <<< 32)
        let w2 := (b 4).toNat.toUInt64 ||| ((b 5).toNat.toUInt64 <<< 32)
        let w3 := (b 6).toNat.toUInt64 ||| ((b 7).toNat.toUInt64 <<< 32)
        let child := tape.b2Table s.e.c0.toNat
        let sibOff := if bitU == 0 then 4 else 0
        let sib := packTableDigest tape.packTable (8 * hNode + sibOff)
        let (leftD, rightD) := if bitU == 0 then (child, sib) else (sib, child)
        let exp := Blake2bDomain.whirNode.compressPair leftD rightD
        if tape.packTable pb == (w0, w1) && tape.packTable (pb + 1) == (w2, w3) &&
           tape.b2Table hNode == exp then
          let parIdx := (s.e.c2.sub entry.p1).mul inv2Base
          let y' : GoldilocksExt5 := ⟨s.y.c0.add (Goldilocks.ofNat 26), s.y.c1, s.y.c2, s.y.c3, s.y.c4⟩
          mk entry.nxt (s.idx.add Goldilocks.one) s.j s.idx s.a1
            ⟨Goldilocks.one, s.y.c0, s.e.c1, parIdx, Goldilocks.zero⟩ y'
        else none
    else if op == opChMrkMarkNode then
      let sV := tape.witScalar s.step
      let addr := (entry.p0.add sV).toNat
      if sV.toNat ≥ 4096 || addr ≥ memSize then none
      else
        let mv := s.mem addr
        if mv.c0 != Goldilocks.one then none
        else
          let mv' : GoldilocksExt5 := ⟨Goldilocks.zero, mv.c1, mv.c2, mv.c3, mv.c4⟩
          mk entry.nxt s.idx s.j mv.c3 (mv.c2.add Goldilocks.one)
            ⟨mv.c1, mv.c2.add Goldilocks.one, mv.c3, mv.c4, Goldilocks.zero⟩ s.y
            (fun a => if a == addr then mv' else s.mem a)
    else if op == opChDagPush then
      let regId := (entry.p0.add s.j).toNat
      if tape.dagRegs regId == s.e then mk entry.nxt s.idx s.j s.a0 s.a1 s.e s.y else none
    else if op == opChDagPop then
      let regId := (entry.p0.add s.j).toNat
      mk entry.nxt s.idx s.j s.a0 s.a1 (tape.dagRegs regId) s.y
    else if op == opChERotate then
      mk entry.nxt s.idx s.j s.e.c0 s.a1 ⟨s.e.c1, s.e.c2, s.e.c3, s.e.c4, s.a0⟩ s.y
    else if op == opChMovIdx then
      mk entry.nxt s.a0 s.j s.a0 s.a1 s.e s.y
    else if op == opChMovJ then
      mk entry.nxt s.idx s.a0 s.a0 s.a1 s.e s.y
    else if op == opChMovA1 then
      mk entry.nxt s.idx s.j s.a0 s.a0 s.e s.y
    else if op == opChWitA0 then
      mk entry.nxt s.idx s.j (tape.witScalar s.step) s.a1 s.e s.y
    else if op == opChSetE0 then
      mk entry.nxt s.idx s.j s.a0 s.a1
        ⟨s.a0, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero, Goldilocks.zero⟩ s.y
    else if op == opChGetE0 then
      mk entry.nxt s.idx s.j s.e.c0 s.a1 s.e s.y
    else none

/-- Fuel-bounded `WhirVerFsm` execution loop (`some true` iff `OP_FSM_HALT_ACCEPT` with `a0 = 1`). -/
def runWhirVerFsmFuel (table : Array PhaseEntry) (pubIo : PubIoMap) (memSize : Nat)
    (tape : FsmTape) : Nat → FsmState → Option Bool
  | 0, _ => none
  | fuel + 1, s =>
    match table[s.st]? with
    | none => none
    | some entry =>
      match fsmStep pubIo memSize tape entry s with
      | none => none
      | some (Sum.inl ok) => some ok
      | some (Sum.inr s') => runWhirVerFsmFuel table pubIo memSize tape fuel s'

/-- Execute `WhirVerFsm` from `FsmState.init` for at most `maxSteps` steps. -/
def runWhirVerFsm (table : Array PhaseEntry) (pubIo : PubIoMap) (memSize maxSteps : Nat)
    (tape : FsmTape) : Option Bool :=
  runWhirVerFsmFuel table pubIo memSize tape maxSteps FsmState.init

/-- Canonical straight-line SSA `WhirVerDag` verifying a `GoldilocksExt5` product and inverse
(`reg[19] = reg[16] * reg[17] + 0`, `reg[16] * reg[20] = 1`; all register IDs `≥ 16` matching
`dag_reg::PUB_INNER_VK = 16`, Helium QC P0-2), padded to `8` entries (`1` `BLAKE2b` block). -/
def defaultWhirVerDag : Array DagEntry :=
  padDagTo8 #[
    .const 26 Goldilocks.zero,
    .ops { ta := 16, tb := 17, td := 26, to_ := 19 }
         { ta := 16, tb := 0, td := dagInvSentinel, to_ := 20 }
  ]

/-- Minimal default `WhirVerAir` phase table (`PhaseProgLut(1024)`) checking statement `PUB_IO(0..11)`
and halting cleanly (`OP_FSM_HALT_ACCEPT`). -/
def defaultWhirVerPhaseTable : Array PhaseEntry :=
  #[ PhaseEntry.ofNat opChPubIo 0 0 0 1,
     PhaseEntry.ofNat opMRegLin regA0 0 1 2,
     PhaseEntry.ofNat opFsmHaltAccept 0 0 0 0 ]

/-- Default `WhirVerConfig` pinned to `defaultWhirVerDag` and `defaultWhirVerPhaseTable`. -/
def defaultWhirVerConfigWith (H : WhirHashOracle) : WhirVerConfig :=
  { innerDagDigest64 := dagDigest64With H defaultWhirVerDag
    dagLen := defaultWhirVerDag.size
    memSize := 256
    phaseTable := defaultWhirVerPhaseTable }

/-! ## 9. Top-Level Option A / Path I `WhirVerAir` Bound `Hop 4` / `Hop 4a` / `Hop 4b` Verifiers (`#1295` / `#1298`) -/

/-- Oracle-parameterized transparent `WhirVerAir` (`§8`) `Hop 4` / `Hop 4a` verifier (`F9 04`)
bound to `(innerVkDigest64, claimDigest64, hop3VkDigest64[, hop4aVkDigest64])`. -/
def verifyBoundHop4TransparentForWhirVerWith (H : WhirHashOracle) (cfg : WhirVerConfig)
    (p : WhirParams) (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64)
    (innerEnvelope : ByteArray) (hop4aVkDigest64? : Option Digest64 := none) : Bool :=
  let run : Option Unit := do
    if p.mode != .transparent || !p.shapeValid || p.numCols != 20 || !cfg.isValid then failure
    let (airSection, whirBody) ← unpackAirEnvelope innerEnvelope .transparent
    let pubIo := hop4PubIoBytesOpt innerVkDigest64 claimDigest64 hop3VkDigest64 hop4aVkDigest64?
    let pubEntries :=
      hop4WhirVerSignedPubEntriesOpt cfg innerVkDigest64 claimDigest64 hop3VkDigest64 hop4aVkDigest64?
    let outer ← verifyWhirVerAirSectionTransparentWith H cfg.phaseTable p pubIo pubEntries airSection
    let whirRoot0 ← extractWhirRoot0 whirBody
    if whirRoot0 != outer.root0 then failure
    if !(verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody) then failure
    some ()
  run.isSome

/-- Oracle-parameterized hiding ZK `WhirVerAir` (`§8`) `Hop 4` / `Hop 4b` verifier (`F9 05`)
bound to `(innerVkDigest64, claimDigest64, hop3VkDigest64[, hop4aVkDigest64])`. -/
def verifyBoundHop4ZkForWhirVerWith (H : WhirHashOracle) (cfg : WhirVerConfig)
    (p : WhirParams) (innerVkDigest64 claimDigest64 hop3VkDigest64 : Digest64)
    (innerEnvelope : ByteArray) (hop4aVkDigest64? : Option Digest64 := none) : Bool :=
  let run : Option Unit := do
    if !cfg.isValid then failure
    let layout ← validateHop4ZkLayout p
    let (airSection, whirBody) ← unpackAirEnvelope innerEnvelope .zk
    let pubIo := hop4PubIoBytesOpt innerVkDigest64 claimDigest64 hop3VkDigest64 hop4aVkDigest64?
    let pubEntries :=
      hop4WhirVerSignedPubEntriesOpt cfg innerVkDigest64 claimDigest64 hop3VkDigest64 hop4aVkDigest64?
    let outer ← verifyWhirVerAirSectionZkWith H cfg.phaseTable p layout pubIo pubEntries airSection
    let (whirRoot0, _) ←
      verifyWhirZkWithWeightWith H p outer.zWhir outer.targetsExt (some outer.extraMask) whirBody
    if whirRoot0 != outer.root0 then failure
    some ()
  run.isSome

/-- Full `141`-byte `WhirEnvelopeHeaderV2` Option A (`m_4 = 23`, `#1295` / `#1298`) `WhirVerAir`
production verifier supporting BOTH direct `Hop 3 → Hop 4` (`viaM24Bridge = false`, `208 B`
`TAG_PUB_IO(0..11)`) AND 2-hop bridged `Hop 3 → Hop 4a (m=24 trans) → Hop 4b (m_4=23 ZK)`
(`viaM24Bridge = true`, `272 B` `TAG_PUB_IO(0..15)` pinning BOTH `hop3VkDigest64` and
`hop4aVkDigest64`), enforcing strict `< 512,000 B` (Transparent) / `< 560,000 B` (ZK)! -/
def verifyBoundHop4EnvelopeForWhirVerWith (H : WhirHashOracle)
    (cfgOfHeader : WhirEnvelopeHeaderV2 → WhirVerConfig)
    (expectedInnerVk expectedClaim : Digest64) (envelope : ByteArray) : Bool :=
  let run : Option Unit := do
    let (hdr, innerBody) ← decodeWhirEnvelopeV2 envelope true
    if hdr.innerVkDigest64 != expectedInnerVk || hdr.claimDigest64 != expectedClaim then
      failure
    let p := hop4ParamsForHeader hdr
    if hdr.logN != p.logNumRows || hdr.queryPowBits != p.queryPowBits ||
        hdr.numCols != p.numCols || hdr.saltBytes != p.zkSaltBytes then
      failure
    let hop3Vk := hop3VkDigest64With H (hop3TierParams hdr.hop3Tier) expectedInnerVk
    let hop4aVk? := hop4aVkOptForHeaderWith H hdr
    let cfg := cfgOfHeader hdr
    let ok := match hdr.mode with
      | .transparent =>
        verifyBoundHop4TransparentForWhirVerWith H cfg p expectedInnerVk expectedClaim hop3Vk innerBody hop4aVk?
      | .zk =>
        verifyBoundHop4ZkForWhirVerWith H cfg p expectedInnerVk expectedClaim hop3Vk innerBody hop4aVk?
    if !ok then failure
    some ()
  run.isSome

/-- Default oracle-parameterized Path I (`§8 WhirVerAir`) transparent `Hop 4` / `Hop 4a` verifier (`F9 04`). -/
def verifyBoundHop4TransparentWith (H : WhirHashOracle) (p : WhirParams)
    (innerVkDigest64 claimDigest64 prevVkDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop4TransparentForWhirVerWith H (defaultWhirVerConfigWith H)
    p innerVkDigest64 claimDigest64 prevVkDigest64 innerEnvelope

/-- Concrete `BLAKE2b-512` Path I (`§8 WhirVerAir`) transparent `Hop 4` / `Hop 4a` verifier (`F9 04`),
matching W4 `BoundVerifier.lean`'s exact drop-in `BoundHop4Backend.verifyTransparent` signature. -/
def verifyBoundHop4Transparent (p : WhirParams)
    (innerVkDigest64 claimDigest64 prevVkDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop4TransparentWith blake2bWhirOracle p
    innerVkDigest64 claimDigest64 prevVkDigest64 innerEnvelope

/-- Default oracle-parameterized Path I (`§8 WhirVerAir`) hiding ZK `Hop 4` / `Hop 4b` verifier (`F9 05`). -/
def verifyBoundHop4ZkWith (H : WhirHashOracle) (p : WhirParams)
    (innerVkDigest64 claimDigest64 prevVkDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop4ZkForWhirVerWith H (defaultWhirVerConfigWith H)
    p innerVkDigest64 claimDigest64 prevVkDigest64 innerEnvelope

/-- Concrete `BLAKE2b-512` Path I (`§8 WhirVerAir`) hiding ZK `Hop 4` / `Hop 4b` verifier (`F9 05`),
matching W4 `BoundVerifier.lean`'s exact drop-in `BoundHop4Backend.verifyZk` signature. -/
def verifyBoundHop4Zk (p : WhirParams)
    (innerVkDigest64 claimDigest64 prevVkDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop4ZkWith blake2bWhirOracle p
    innerVkDigest64 claimDigest64 prevVkDigest64 innerEnvelope

/-- Concrete `BLAKE2b-512` Path I (`§8 WhirVerAir`) full `141`-byte `WhirEnvelopeHeaderV2` verifier. -/
def verifyBoundHop4Envelope (expectedInnerVk expectedClaim : Digest64)
    (envelope : ByteArray) : Bool :=
  verifyBoundHop4EnvelopeForWhirVerWith blake2bWhirOracle
    (fun _ => defaultWhirVerConfigWith blake2bWhirOracle)
    expectedInnerVk expectedClaim envelope

end Cryptix.CertiWHIR.Hop4Air
