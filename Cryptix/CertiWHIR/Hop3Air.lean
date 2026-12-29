import Cryptix.CertiWHIR.Hop4Air
import Cryptix.CertiFRI.Stark.Pinned
import Cryptix.CertiFRI.P3.Wire
import Cryptix.Merkle.Blake2b8Way

/-!
# Executable Bound `Hop 3` Verifier (Fixed-VK `BatchVerifierV7`, `S ≤ 8` Shards)

Pure Mathlib-free executable verifier implementing `whir-d2-interface-spec.md` §3 & §4.3:

1. **Pinned `aggregation-v7{,-a,-c}` Verifying Keys (`ix-0.6/tools/formal-aiur.keys`):**
   - `aggregation-v7`   `*-vk64`: `c9aca6259c10e98f...4b5b413ac6af14c`
   - `aggregation-v7-a` `*-vk64`: `59d5ea6b6985ffc0...a3f1b6ac9f79080`
   - `aggregation-v7-c` `*-vk64`: `bb5ea18beda5e2de...2c31b769d7e1cbe`
   Zero dynamic `SystemDeserializeV7` or `RomAdmissionV7`!
2. **`Hop 3` Public Statement Binding & `S ≤ 8` Shard Slot Layout:**
   - `hop3PubIoBytes = "ix/whir/hop3/v2\0" (16 B) || innerVkDigest64 (64 B) || claimDigest64 (64 B)` (`144 B`)
   - `8` `TAG_PUB_IO` tuples (`io_idx = 0..3` `innerVkDigest64`, `io_idx = 4..7` `claimDigest64`)
     using exact `u32` limbs (zero Goldilocks `< p` wraparound collision).
   - `S_MAX = 8` monotone shard activation flags (`active[0] = 1`, `active[s+1] ≤ active[s]`),
     strict `CDHZ25` 128-bit PQ FRI floor (`meetsCdhz25FloorHop3`), and cross-shard LogUp closure
     `messages_acc + ∑_{s=0}^{S-1} residual[s] = 0`.
3. **Pure-Lean `BatchVerifierV7` Target Definition (Matching `PureVerifierV7.lean`):**
   - Exports `v7BatchChallenger`, `v7BatchInit`, `v7BatchClaims`, `v7ClaimDigest64`, and
     `verifyBatchV7Core` directly over `Cryptix.CertiFRI.Stark.verifyBatchPinned` with
     `v7InputMmcs` / `v7FriMmcs` so `Hop3AirSound.lean` refines directly to the exact
     `BatchVerifierV7` / `PureVerifierV7` verification equations!
4. **Top-Level Executable Bound `Hop 3` Transparent Verifier (`F9 04`):**
   - `verifyBoundHop3TransparentWith` / `verifyBoundHop3Transparent` + pinned-VK wrapper
     `verifyBoundHop3PinnedWith` / `verifyBoundHop3Pinned`, calling unmodified
     `Cryptix.CertiWHIR.verifyTransparentMultiWith` with `root_0`-first binding.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Hop3Air

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Cryptix.Merkle.Blake2b8Way
open Cryptix.CertiWHIR
open Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.Blake2b512Air
open Cryptix.CertiWHIR.Hop4Air

/-! ## 1. Pinned `aggregation-v7{,-a,-c}` Verifying Keys (`whir-d2-interface-spec.md` §3.1) -/

/-- Maximum number of `aggregation-v7` shards verified in one `Hop 3` proof (`S ≤ 8`). -/
def hop3MaxShards : Nat := 8

/-- Parse one lowercase/uppercase ASCII hex nibble. -/
def hexNibble (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then 10 + (c.toNat - 'A'.toNat)
  else 0

/-- Decode a 128-char hex string into a canonical little-endian `Digest64`. -/
def digest64OfHex (hex : String) : Digest64 :=
  let cs := hex.toList.toArray
  let bs := ByteArray.mk <| Array.ofFn (n := 64) fun i =>
    let hi := hexNibble (cs.getD (2 * i.val) '0')
    let lo := hexNibble (cs.getD (2 * i.val + 1) '0')
    (16 * hi + lo).toUInt8
  (readDigest64At bs 0).getD default

/-- Pinned `aggregation-v7` `*-vk64` digest (`Blake2bDomain.v7VerifyingKey`,
from `ix-0.6/tools/formal-aiur.keys`). -/
def pinnedAggregationV7Vk64 : Digest64 :=
  digest64OfHex
    "c9aca6259c10e98f0bdc9384710bf63ee4b69bbd76301785dbcb74f51d9a5754b9a82f811d63caf6fe2d428a0cbc291b04fc44fa0fe90b11a4b5b413ac6af14c"

/-- Pinned `aggregation-v7-a` (`ix-aggr-v7-a-w2`) `*-vk64` digest
(from `ix-0.6/tools/formal-aiur.keys`). -/
def pinnedAggregationV7AVk64 : Digest64 :=
  digest64OfHex
    "59d5ea6b6985ffc03af6d6af8bc8919dc3ce41a5b0a4f28f55d63832cf01efd9f35fbb6a49b5b569ff9c4c5bea00417868651da5f3697da09a3f1b6ac9f79080"

/-- Pinned `aggregation-v7-c` (`ix-aggr-v7-c-w2`) `*-vk64` digest
(from `ix-0.6/tools/formal-aiur.keys`). -/
def pinnedAggregationV7CVk64 : Digest64 :=
  digest64OfHex
    "bb5ea18beda5e2dee4c7f4a5486d6829dceb367b4d69f0f66adc2903cdfe1c5bc240cc11442f4a83b6d2c0d438e0b5f5da945c48a306ec2d02c31b769d7e1cbe"

/-- Pinned Pure `v7` verifying-key descriptor compiled into `Hop 3`. -/
structure FixedV7VkSpec where
  name       : String
  vkDigest64 : Digest64
  maxShards  : Nat := hop3MaxShards
  deriving DecidableEq, Repr, Inhabited

/-- The three production pinned `aggregation-v7` verifying keys (`whir-d2-interface-spec.md` §3.1). -/
def pinnedAggregationVkSpecs : List FixedV7VkSpec :=
  [ { name := "aggregation-v7",   vkDigest64 := pinnedAggregationV7Vk64 },
    { name := "aggregation-v7-a", vkDigest64 := pinnedAggregationV7AVk64 },
    { name := "aggregation-v7-c", vkDigest64 := pinnedAggregationV7CVk64 } ]

/-- Returns `true` iff `vkDigest64` is one of the 3 frozen pinned `aggregation-v7{,-a,-c}` VKs. -/
def isPinnedAggregationVk (vkDigest64 : Digest64) : Bool :=
  vkDigest64 == pinnedAggregationV7Vk64 ||
  vkDigest64 == pinnedAggregationV7AVk64 ||
  vkDigest64 == pinnedAggregationV7CVk64

/-! ## 2. `Hop 3` Public Statement Binding & `S ≤ 8` Shard Algebraic Constraints (§3.2) -/

/-- Canonical `144`-byte `Hop 3` public statement preimage (`whir-d2-interface-spec.md` §3.2):
`"ix/whir/hop3/v2\0" (16 B) || innerVkDigest64 (64 B) || claimDigest64 (64 B)`. -/
def hop3PubIoBytes (innerVkDigest64 claimDigest64 : Digest64) : ByteArray :=
  "ix/whir/hop3/v2\x00".toUTF8 ++
    innerVkDigest64.toBytes ++
    claimDigest64.toBytes

/-- All `8` `TAG_PUB_IO` tuples (`io_idx = 0..7`) bound by `Hop 3`
(`0..3`: `innerVkDigest64`, `4..7`: `claimDigest64`). -/
def hop3PubIoTuples (innerVkDigest64 claimDigest64 : Digest64) :
    Array (List GoldilocksExt5) :=
  digest64PubIoTuples 0 innerVkDigest64 ++
  digest64PubIoTuples 4 claimDigest64

/-- Strict contractive `CDHZ25` 128-bit PQ floor over `(capHeight, FriParams)`,
matching `PureVerifierV7.meetsCdhz25FloorFri` and `whir-d2-interface-spec.md` §3.2 byte-for-byte
(rejects retired binary `maxLogArity = 1` fail-closed!). -/
def meetsCdhz25FloorHop3 (capHeight : Nat) (fri : FriParams) : Bool :=
  capHeight == 0 &&
  fri.commitPowBits == 0 &&
  fri.queryPowBits == 28 &&
  ((fri.logBlowup == 3 && (fri.maxLogArity == 3 || fri.maxLogArity == 4) &&
      fri.logFinalPolyLen == 8 && fri.numQueries ≥ 187) ||
   (fri.logBlowup == 4 && (fri.maxLogArity == 3 || fri.maxLogArity == 4) &&
      fri.logFinalPolyLen == 8 && fri.numQueries ≥ 142) ||
   (fri.logBlowup == 4 && fri.maxLogArity == 3 &&
      fri.logFinalPolyLen == 8 && fri.numQueries == 136))

/-- `S_MAX = 8` shard-activation monotonicity algebraic residuals (`whir-d2-interface-spec.md` §3.2):
- `active[0] - 1 = 0` (`S ≥ 1`)
- `active[s] * (active[s] - 1) = 0` for `s = 0..7` (Boolean)
- `active[s + 1] * (1 - active[s]) = 0` for `s = 0..6` (contiguous prefix `0..S-1`).
All strict degree `≤ 2`! -/
def shardActivationResiduals {EF : Type} [FieldOps EF] (active : Fin 8 → EF) : List EF :=
  let firstActive := active ⟨0, by decide⟩ - (1 : EF)
  let bools := (List.finRange 8).map fun s => active s * (active s - (1 : EF))
  let mono := (List.finRange 7).map fun s =>
    active ⟨s.val + 1, by omega⟩ * ((1 : EF) - active ⟨s.val, by omega⟩)
  firstActive :: (bools ++ mono)

/-- Cross-shard LogUp closure residual (`whir-d2-interface-spec.md` §3.2):
`messagesAcc + ∑_{s=0}^7 active[s] * residual[s] = 0`. -/
def crossShardLogupResidual {EF : Type} [FieldOps EF]
    (messagesAcc : EF) (active residual : Fin 8 → EF) : EF :=
  messagesAcc +
    active ⟨0, by decide⟩ * residual ⟨0, by decide⟩ +
    active ⟨1, by decide⟩ * residual ⟨1, by decide⟩ +
    active ⟨2, by decide⟩ * residual ⟨2, by decide⟩ +
    active ⟨3, by decide⟩ * residual ⟨3, by decide⟩ +
    active ⟨4, by decide⟩ * residual ⟨4, by decide⟩ +
    active ⟨5, by decide⟩ * residual ⟨5, by decide⟩ +
    active ⟨6, by decide⟩ * residual ⟨6, by decide⟩ +
    active ⟨7, by decide⟩ * residual ⟨7, by decide⟩

/-! ## 3. Exact `BatchVerifierV7` / `PureVerifierV7` Verification Target -/

/-- Challenger state wrapping `V7Challenger` with fail-closed rejection flag
(identical to `MultiStark.V7.PureVerifierV7.V7ChState`). -/
structure V7BatchChState where
  inner : V7Challenger
  ok    : Bool := true

/-- Pure `v7` batch challenger over `Goldilocks` / `GoldilocksExt5` / `BLAKE2b-512` `Digest64`
(identical to `MultiStark.V7.PureVerifierV7.v7Challenger`). -/
def v7BatchChallenger : Challenger V7BatchChState Goldilocks GoldilocksExt5 Digest64 where
  observe s o :=
    if !s.ok then s
    else
      match o with
      | .base a   => { s with inner := s.inner.observeBase a }
      | .ext e    => { s with inner := s.inner.observeExt5 e }
      | .digest d => { s with inner := s.inner.observeDigest64 d }
  sampleExt s :=
    if !s.ok then (0, s)
    else
      match V7Challenger.sampleExt5Aux 64 s.inner with
      | (c', some e) => (e, { inner := c', ok := true })
      | (c', none)   => (0, { inner := c', ok := false })
  sampleBits s bits :=
    if !s.ok then (0, s)
    else
      let (c', w) := s.inner.sampleBits bits
      (w.toNat, { inner := c', ok := true })
  ok s := s.ok

/-- Canonical `v7` batch seed bytes matching `PureVerifierV7.decodeV7Key` byte-for-byte. -/
def v7BatchSeedBytes (capHeight : Nat) (fri : FriParams) : ByteArray :=
  open Cryptix.CertiFRI.P3.Wire in
  "multi-stark/v7".toUTF8 ++
    ⟨(encU8 1 ++ encU64 5 ++ encU8 1 ++ encU64 3 ++ encU8 1
      ++ encU64 fri.logBlowup ++ encU64 capHeight ++ encU64 fri.logFinalPolyLen
      ++ encU64 fri.maxLogArity ++ encU64 fri.numQueries ++ encU64 fri.commitPowBits
      ++ encU64 fri.queryPowBits).toArray⟩

/-- Initialize the shared `v7` batch challenger (`[5, 1, 3, vkDigest64]`),
identical to `PureVerifierV7.v7BatchInit`. -/
def v7BatchInit (seed : ByteArray) (vkDigest64 : Digest64) : V7BatchChState :=
  let init0 : V7BatchChState :=
    { inner := V7Challenger.init seed .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch
      ok := true }
  v7BatchChallenger.observeAll init0
    [observeNat 5, observeNat 1, observeNat 3, .digest vkDigest64]

/-- Flatten all per-shard claims of a `PinnedBatchProof` in shard order
(identical to `PureVerifierV7.v7BatchClaims`). -/
def v7BatchClaims {P : Type}
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) :
    Array (Array Goldilocks) :=
  pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[]

/-- Canonical `BLAKE2b-512("ix/v7/vk/digest\0", flattened_claims)` 64-byte claim digest
(identical to `PureVerifierV7.v7ClaimDigest64`). -/
def v7ClaimDigest64 (claims : Array (Array Goldilocks)) : Digest64 :=
  let flat := claims.foldl (fun acc row => row.foldl Goldilocks.pushBytes acc) ByteArray.empty
  Blake2bDomain.v7VerifyingKey.hashBytes flat

/-- Check canonical zero PoW witnesses when `commitPowBits == 0` / `queryPowBits == 0`
(identical to `PureVerifierV7.v7PowWitnessesCanonical`). -/
def v7PowWitnessesCanonical {P : Type} (fri : FriParams)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) : Bool :=
  pb.batch.proofs.all fun p =>
    (fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0)) &&
    (fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0)

/-- Exact Pure-Lean `S ≤ 8`-shard `BatchVerifierV7` acceptance predicate over
`Cryptix.CertiFRI.Stark.verifyBatchPinned` with `v7InputMmcs` / `v7FriMmcs`
(matching `PureVerifierV7.verifyProtocolV7Bytes` for `1 ≤ S ≤ 8` and strict `CDHZ25` floor!). -/
def verifyBatchV7Core (sys : System Goldilocks Digest64)
    (innerVkDigest64 claimDigest64 : Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      v7InputMmcs.MultiProof v7FriMmcs.MultiProof) : Bool :=
  let shards := pb.batch.preamble.headers.size
  let multiArity := decide (1 < sys.fri.maxLogArity)
  let seed := v7BatchSeedBytes 0 sys.fri
  let init := v7BatchInit seed innerVkDigest64
  meetsCdhz25FloorHop3 0 sys.fri &&
  decide (0 < shards && shards ≤ hop3MaxShards) &&
  (v7ClaimDigest64 (v7BatchClaims pb) == claimDigest64) &&
  v7PowWitnessesCanonical sys.fri pb &&
  verifyBatchPinned multiArity v7InputMmcs v7FriMmcs v7BatchChallenger init sys pb

/-- All `19` signed boundary entries bound by `Hop 3` `CoreChipAir` v2:
`8` statement `TAG_PUB_IO` tuples (`0..3`: `innerVkDigest64`, `4..7`: `claimDigest64`) +
`11` Micro-VM boundary entries (`progRomDigest64` at `0x10000..0x10004`, CPU/ROM/MEM chains). -/
def hop3SignedPubEntries (cfg : CoreProgramConfig)
    (innerVkDigest64 claimDigest64 : Digest64) : Array SignedPubEntry :=
  digest64SignedPubEntries 0 innerVkDigest64 ++
  digest64SignedPubEntries 4 claimDigest64 ++
  microVmBoundaryEntries cfg

/-- Canonical `Hop 3` `PubIoMap` (`0..3`: `innerVkDigest64`, `4..7`: `claimDigest64`). -/
def hop3PubIoMap (innerVk claim : Digest64) : PubIoMap := fun idx =>
  if idx < 4 then some (digest64PairLimbs innerVk idx)
  else if idx < 8 then some (digest64PairLimbs claim (idx - 4))
  else none

/-- Metadata auxiliary arrays `(lookupPrefixLens, userMaxes)` accompanying a `System` for
recomputing the exact `PureVerifierV7.v7VkDigestPreimage` (`Blake2bDomain.v7VerifyingKey`). -/
structure V7VkDigestMeta where
  lookupPrefixLens : Array Nat
  userMaxes        : Array Nat
  deriving DecidableEq, Repr, Inhabited

/-- Encode a `Source` identically to `PureVerifierV7.sourceCode`. -/
def v7SourceCode : Source → Nat
  | .preprocessed => 0
  | .main         => 1
  | .stage2       => 2

/-- Exact `PureVerifierV7.v7VkDigestPreimage` over `Cryptix.CertiFRI.Stark.System Goldilocks Digest64`,
matching `MultiStark/Modules/V7/PureVerifierV7.lean:199-227` byte-for-byte. -/
def v7VkDigestPreimage (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta) : ByteArray :=
  open Cryptix.CertiFRI.P3.Wire in
  let v7NumPublics := 32
  let bytes : List UInt8 :=
    encU64 5 ++ encU8 1 ++ encU64 3 ++ encU64 sys.circuits.size
      ++ (sys.circuits.toList.zipIdx.flatMap fun (c, i) =>
        encU64 c.mainWidth ++ encU64 c.preprocessedWidth ++ encU64 c.preprocessedHeight
          ++ encU64 c.graph.lookups.size ++ encU64 c.stage2Width ++ encU64 v7NumPublics
          ++ encU64 c.lookupGroupSize ++ encU64 c.constraintCount ++ encU64 c.maxConstraintDegree
          ++ encU64 (vkMeta.lookupPrefixLens.getD i c.graph.nodes.size)
          ++ encU32 (vkMeta.userMaxes.getD i 0)
          ++ encU64 c.graph.nodes.size
          ++ (c.graph.nodes.toList.flatMap fun
            | .const a => encU8 0 ++ encFelt a
            | .var col => encU8 1 ++ encU8 (v7SourceCode col.source)
                ++ encU8 (if col.next then 1 else 0) ++ encU32 col.index
            | .pub idx => encU8 2 ++ encU32 idx
            | .isFirstRow => encU8 3
            | .isLastRow => encU8 4
            | .isTransition => encU8 5
            | .add a b => encU8 6 ++ encU32 a ++ encU32 b
            | .sub a b => encU8 7 ++ encU32 a ++ encU32 b
            | .mul a b => encU8 8 ++ encU32 a ++ encU32 b
            | .neg a => encU8 9 ++ encU32 a)
          ++ encU64 c.graph.zeros.size ++ encMany encU32 c.graph.zeros
          ++ encU64 c.graph.lookups.size
          ++ (c.graph.lookups.toList.flatMap fun l =>
            encU32 l.multiplicity ++ encU64 l.args.size ++ encMany encU32 l.args))
  ⟨bytes.toArray⟩

/-- Exact `BLAKE2b-512("ix/v7/vk/digest\0", v7VkDigestPreimage sys vkMeta)` verifying-key digest. -/
def v7VkDigest64 (sys : System Goldilocks Digest64) (vkMeta : V7VkDigestMeta) : Digest64 :=
  Blake2bDomain.v7VerifyingKey.hashBytes (v7VkDigestPreimage sys vkMeta)

/-! ### Concrete Executable `progVerifyBatchV7Core` (`op = 0..25`) -/

/-- Compare 16 `u32` limbs at RAM `[ramBase..ramBase+15]` against a constant `Digest64`:
jumps to `eqPc` if ALL 16 limbs match, otherwise jumps to `nextPc`! -/
def asmJumpIfRamEqDigestAt (ramBase : Nat) (d : Digest64) (eqPc nextPc : Nat) : List VmInstr :=
  ((List.range 4).flatMap fun k =>
    let (l0, h0, l1, h1) := digest64PairLimbs d k
    let base := ramBase + 4 * k
    [ insMovi l0, insMovFromR0 2,
      { op := opLoadMem, imm := Goldilocks.ofNat base },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat nextPc },
      insMovi h0, insMovFromR0 2,
      { op := opLoadMem, imm := Goldilocks.ofNat (base + 1) },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat nextPc },
      insMovi l1, insMovFromR0 2,
      { op := opLoadMem, imm := Goldilocks.ofNat (base + 2) },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat nextPc },
      insMovi h1, insMovFromR0 2,
      { op := opLoadMem, imm := Goldilocks.ofNat (base + 3) },
      { op := opBne, a0 := 2, imm := Goldilocks.ofNat nextPc } ]) ++
  [ { op := opJmpJalJr, a1 := 0, a2 := 0, imm := Goldilocks.ofNat eqPc } ]

/-- Assert scalar `r0` equals `c`, jumping to `failPc` otherwise (preserves `r1 = 0`). -/
def asmAssertR0Eq (c failPc : Nat) : List VmInstr :=
  [ insMovFromR0 2, insMoviNat c,
    { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ]

/-- Assert scalar at RAM `addr` is Boolean (`v * (v - 1) == 0`), jumping to `failPc` otherwise. -/
def asmAssertBoolRam (addr failPc : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1,
    { op := opLoadMem, imm := Goldilocks.ofNat addr },
    insMovFromR0 2,
    { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := Goldilocks.one.neg }, -- r0 = v - 1
    { op := opMul, a0 := 2 },                                                -- r0 = v * (v - 1)
    insMovFromR0 2, insMoviNat 0,
    { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ]

/-- Assert `active[s+1] * (1 - active[s]) == 0` for RAM `addrCur = active[s]`,
`addrNext = active[s+1]`, jumping to `failPc` otherwise. -/
def asmAssertMonoRam (addrCur addrNext failPc : Nat) : List VmInstr :=
  [ insMoviNat 0, insMovFromR0 1,
    { op := opLoadMem, imm := Goldilocks.ofNat addrCur },
    insMovFromR0 2,
    insMoviNat 1, { op := opSub, a0 := 2 },                                  -- r0 = 1 - active[s]
    insMovFromR0 2,
    { op := opLoadMem, imm := Goldilocks.ofNat addrNext },
    { op := opMul, a0 := 2 },                                                -- r0 = active[s+1] * (1 - active[s])
    insMovFromR0 2, insMoviNat 0,
    { op := opBne, a0 := 2, imm := Goldilocks.ofNat failPc } ]

/-- RAM size used by `progVerifyBatchV7Core` (`512` 5-`Fp` cells, `< 65536`). -/
def hop3CoreMemSize : Nat := 512

/-- Concrete executable `CoreChipAir` v2 `Hop 3` verification ROM (`op = 0..25`, `8 ∣ L`, `< 65535`):
1. Reads ALL `8` statement `TAG_PUB_IO` tuples (`0..3`: `innerVk`, `4..7`: `claim`) into RAM `[0..31]`.
2. Enforces pinned-VK admission: `innerVk ∈ {pinnedAggregationV7Vk64, pinnedAggregationV7AVk64,
   pinnedAggregationV7CVk64}` (exact 16-limb `u32` match against the 3 frozen constants in ROM;
   any other VK jumps to `failTrap`!).
3. Reads `FRI` parameters `(capHeight, commitPowBits, queryPowBits, logBlowup, maxLogArity,
   logFinalPolyLen, numQueries)` from witness scalar tape and checks the strict `CDHZ25`
   128-bit PQ floor (`capHeight == 0`, `commitPowBits == 0`, `queryPowBits == 28`,
   `logFinalPolyLen == 8`, and `(logBlowup = 3 ∧ maxLogArity ∈ {3, 4} ∧ numQueries ≥ 187)`
   or `(logBlowup = 4 ∧ maxLogArity ∈ {3, 4} ∧ numQueries ≥ 142)` or
   `(logBlowup = 4 ∧ maxLogArity = 3 ∧ numQueries = 136)` — strictly rejecting `maxLogArity = 1`!).
   For `numQueries ≥ minQ`, checks `numQueries = minQ + qDiff` with `qDiff = b0 + 256*b1`
   via `OP_SPLIT_U64(byte)` so wraparound modulo `p` is impossible!
4. Reads `8` shard activation flags `active[0..7]` into RAM `[100..107]`, asserting `active[0] == 1`,
   Booleanity, and monotone prefix `active[s+1] * (1 - active[s]) == 0` (`1 ≤ S ≤ 8`).
5. Reads `messagesAcc` and `8` shard residuals `residual[0..7]` via `OP_READ_WIT_EXT5` and checks
   exact cross-shard LogUp closure `messagesAcc + ∑_{s=0}^7 active[s] * residual[s] == 0` in `GoldilocksExt5`!
6. Halts with `r0 = 1` (`OP_HALT_ACCEPT`), trapping any check failure to `failTrap` (`r0 = 0`). -/
def progVerifyBatchV7Core : Array VmInstr :=
  -- Step 1: Read `innerVk` (`0..3`) and `claim` (`4..7`) into RAM `0..31`
  let sec1 : List VmInstr :=
    asmReadPubDigest 0 0 ++
    asmReadPubDigest 4 16 ++
    [ insMoviNat 0, insMovFromR0 1 ]
  let pcVk0 := sec1.length
  let vkBlockLen := (asmJumpIfRamEqDigestAt 0 pinnedAggregationV7Vk64 0 0).length
  let pcVk1 := pcVk0 + vkBlockLen
  let pcVk2 := pcVk1 + vkBlockLen
  let pcVkFail := pcVk2 + vkBlockLen
  let pcAfterVk := pcVkFail + 1
  -- Build post-VK sections parameterized by `failPc`
  let secFriAndShards (failPc : Nat) : List VmInstr :=
    -- Step 3: Read FRI params `(cap, cpow, qpow, lb, mla, fln, nq)` into RAM `40..46`
    -- and verify strict CDHZ25 floor (`cap=0, cpow=0, qpow=28, fln=8`, branch on `(lb, mla, nq)`)
    let readFri : List VmInstr :=
      [ insMoviNat 0, insMovFromR0 1 ] ++
      ((List.range 7).flatMap fun i =>
        [ { op := opReadWitScalar },
          { op := opExt5MulXAddR0, a1 := 0 },
          { op := opStoreMem, imm := Goldilocks.ofNat (40 + i) } ]) ++
      -- `cap == 0`, `cpow == 0`, `qpow == 28`, `fln == 8`
      [ { op := opLoadMem, imm := Goldilocks.ofNat 40 } ] ++ asmAssertR0Eq 0 failPc ++
      [ { op := opLoadMem, imm := Goldilocks.ofNat 41 } ] ++ asmAssertR0Eq 0 failPc ++
      [ { op := opLoadMem, imm := Goldilocks.ofNat 42 } ] ++ asmAssertR0Eq 28 failPc ++
      [ { op := opLoadMem, imm := Goldilocks.ofNat 45 } ] ++ asmAssertR0Eq 8 failPc ++
      -- Verify `(mla == 3 ∨ mla == 4)` via `(mla - 3) * (mla - 4) == 0`
      [ { op := opLoadMem, imm := Goldilocks.ofNat 44 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 3).neg },
        insMovFromR0 2,
        { op := opLoadMem, imm := Goldilocks.ofNat 44 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 4).neg },
        { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc ++
      -- Verify `(lb == 3 ∨ lb == 4)` via `(lb - 3) * (lb - 4) == 0`
      [ { op := opLoadMem, imm := Goldilocks.ofNat 43 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 3).neg },
        insMovFromR0 2,
        { op := opLoadMem, imm := Goldilocks.ofNat 43 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 4).neg },
        { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc ++
      -- Read witness `minQ` (stored at RAM `47`) and verify exact `(lb, mla, minQ)` table:
      --   if `lb == 3`: `minQ == 187`
      --   if `lb == 4`: `(minQ == 142) ∨ (mla == 3 ∧ minQ == 136)`
      -- Specifically: `(lb - 3) * (minQ - 142) * (minQ - 136) = 0`,
      --   `(lb - 4) * (minQ - 187) = 0`, and `(mla - 3) * (minQ - 142) * (lb - 3) = 0`,
      --   plus `nq - minQ < 2^16` via two `SPLIT_U64(byte)` checks (`q2 == 0`)!
      [ { op := opReadWitScalar },
        { op := opExt5MulXAddR0, a1 := 0 },
        { op := opStoreMem, imm := Goldilocks.ofNat 47 },
        -- Check 1: `(lb - 4) * (minQ - 187) == 0`
        { op := opLoadMem, imm := Goldilocks.ofNat 43 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 4).neg },
        insMovFromR0 2,
        { op := opLoadMem, imm := Goldilocks.ofNat 47 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 187).neg },
        { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc ++
      -- Check 2: `(lb - 3) * (minQ - 142) * (minQ - 136) == 0`
      [ { op := opLoadMem, imm := Goldilocks.ofNat 43 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 3).neg },
        insMovFromR0 2,
        { op := opLoadMem, imm := Goldilocks.ofNat 47 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 142).neg },
        { op := opMul, a0 := 2 },
        insMovFromR0 2,
        { op := opLoadMem, imm := Goldilocks.ofNat 47 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 136).neg },
        { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc ++
      -- Check 3: `(lb - 3) * (mla - 3) * (minQ - 142) == 0` (if `lb=4, mla=4`, forbids `minQ=136`)
      [ { op := opLoadMem, imm := Goldilocks.ofNat 43 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 3).neg },
        insMovFromR0 2,
        { op := opLoadMem, imm := Goldilocks.ofNat 44 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 3).neg },
        { op := opMul, a0 := 2 },
        insMovFromR0 2,
        { op := opLoadMem, imm := Goldilocks.ofNat 47 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 142).neg },
        { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc ++
      -- Check 4: `nq - minQ ∈ [0, 65535]` (two `SPLIT_U64(byte)` -> high quotient == 0!)
      -- AND if `minQ == 136`, force `nq == 136` (`(minQ - 187)*(minQ - 142)*(nq - 136) == 0`)!
      [ { op := opLoadMem, imm := Goldilocks.ofNat 47 }, insMovFromR0 2,
        { op := opLoadMem, imm := Goldilocks.ofNat 46 }, { op := opSub, a0 := 2 }, -- r0 = nq - minQ
        { op := opSplitU64, a1 := splitModeByte }, insMovToR0 1,
        { op := opSplitU64, a1 := splitModeByte }, insMovToR0 1 ] ++ asmAssertR0Eq 0 failPc ++
      [ insMoviNat 0, insMovFromR0 1,
        { op := opLoadMem, imm := Goldilocks.ofNat 47 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 187).neg },
        insMovFromR0 2,
        { op := opLoadMem, imm := Goldilocks.ofNat 47 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 142).neg },
        { op := opMul, a0 := 2 },
        insMovFromR0 2,
        { op := opLoadMem, imm := Goldilocks.ofNat 46 },
        { op := opAddLin, a0 := 0, a1 := 1, a2 := 0, imm := (Goldilocks.ofNat 136).neg },
        { op := opMul, a0 := 2 } ] ++ asmAssertR0Eq 0 failPc
    -- Step 4: Read `8` shard activation flags `active[0..7]` into RAM `100..107`
    let readActive : List VmInstr :=
      [ insMoviNat 0, insMovFromR0 1 ] ++
      ((List.range 8).flatMap fun s =>
        [ { op := opReadWitScalar },
          { op := opExt5MulXAddR0, a1 := 0 },
          { op := opStoreMem, imm := Goldilocks.ofNat (100 + s) } ]) ++
      -- `active[0] == 1`
      [ { op := opLoadMem, imm := Goldilocks.ofNat 100 } ] ++ asmAssertR0Eq 1 failPc ++
      -- `active[s] ∈ {0, 1}` for `s = 0..7`
      ((List.range 8).flatMap fun s => asmAssertBoolRam (100 + s) failPc) ++
      -- `active[s+1] * (1 - active[s]) == 0` for `s = 0..6`
      ((List.range 7).flatMap fun s => asmAssertMonoRam (100 + s) (100 + s + 1) failPc)
    -- Step 5: Read `messagesAcc` into RAM `120` and `residual[0..7]` into RAM `121..128`,
    -- accumulate `acc := messagesAcc + ∑_{s=0}^7 active[s] * residual[s]` in RAM `130`, assert `acc == 0`!
    let crossShard : List VmInstr :=
      [ insMoviNat 0, insMovFromR0 1,
        { op := opReadWitExt5 },
        { op := opStoreMem, imm := Goldilocks.ofNat 130 } ] ++
      ((List.range 8).flatMap fun s =>
        [ insMoviNat 0, insMovFromR0 1,
          { op := opLoadMem, imm := Goldilocks.ofNat (100 + s) }, -- r0 = active[s]
          { op := opReadWitExt5 },                                -- E = residual[s]
          { op := opExt5MulR0 },                                  -- E = active[s] * residual[s]
          { op := opExt5AddMem, imm := Goldilocks.ofNat 130 },    -- E = acc + active[s] * residual[s]
          { op := opStoreMem, imm := Goldilocks.ofNat 130 } ]) ++
      [ insMoviNat 0, insMovFromR0 1,
        { op := opLoadMem, imm := Goldilocks.ofNat 130 } ] ++
      asmAssertExt5Zero failPc ++
      [ insMoviNat 1, { op := opHaltAccept } ]
    readFri ++ readActive ++ crossShard
  let failPc := pcAfterVk + (secFriAndShards 0).length
  let sec2 : List VmInstr :=
    asmJumpIfRamEqDigestAt 0 pinnedAggregationV7Vk64 pcAfterVk pcVk1 ++
    asmJumpIfRamEqDigestAt 0 pinnedAggregationV7AVk64 pcAfterVk pcVk2 ++
    asmJumpIfRamEqDigestAt 0 pinnedAggregationV7CVk64 pcAfterVk pcVkFail ++
    [ { op := opJmpJalJr, a1 := 0, a2 := 0, imm := Goldilocks.ofNat failPc } ]
  let full := sec1 ++ sec2 ++ secFriAndShards failPc ++ [ insMoviNat 0, { op := opHaltAccept } ]
  padRomTo8 full.toArray

/-- Default `CoreProgramConfig` for `progVerifyBatchV7Core`. -/
def hop3CoreProgramConfigWith (H : WhirHashOracle) : CoreProgramConfig :=
  { progRomDigest64 := progRomDigest64With H progVerifyBatchV7Core
    romLen := progVerifyBatchV7Core.size
    memSize := hop3CoreMemSize }

/-! ## 4. Top-Level Executable Bound `Hop 3` Transparent Verifiers (`F9 04`, `CoreChipAir` v2) -/

/-- Oracle-parameterized executable transparent `Hop 3` verifier (`F9 04`) for an arbitrary
pinned `CoreProgramConfig` `cfg` (supporting both `progVerifyBatchV7Core` and Rust `PROG_VERIFY_BATCH_V7`)
bound to `(innerVkDigest64, claimDigest64)` (`whir-d2-interface-spec.md` §3.2, §4.3 & §7.5):
1. Validates `p` and `cfg.isValid`.
2. Unpacks `(airSection, whirBody)` from `innerEnvelope`.
3. Verifies `CoreChipAir` v2 transparent `airSection` bound to `hop3PubIoBytes` (`144 B`) &
   `hop3SignedPubEntries cfg innerVkDigest64 claimDigest64`.
4. Checks `extractWhirRoot0 whirBody == some outer.root0`.
5. Verifies `whirBody` via **unmodified** `Cryptix.CertiWHIR.verifyTransparentMultiWith`. -/
def verifyBoundHop3TransparentForProgWith (H : WhirHashOracle) (cfg : CoreProgramConfig)
    (p : WhirParams) (innerVkDigest64 claimDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  let run : Option Unit := do
    if p.mode != .transparent || !p.shapeValid || p.numCols != 20 || !cfg.isValid then failure
    let (airSection, whirBody) ← unpackAirEnvelope innerEnvelope .transparent
    let pubIo := hop3PubIoBytes innerVkDigest64 claimDigest64
    let pubEntries := hop3SignedPubEntries cfg innerVkDigest64 claimDigest64
    let outer ← verifyAirSectionTransparentWith H p pubIo pubEntries airSection
    let whirRoot0 ← extractWhirRoot0 whirBody
    if whirRoot0 != outer.root0 then failure
    if !(verifyTransparentMultiWith H p outer.zWhir outer.targets whirBody) then failure
    some ()
  run.isSome

/-- Default transparent `Hop 3` verifier using `progVerifyBatchV7Core`. -/
def verifyBoundHop3TransparentWith (H : WhirHashOracle) (p : WhirParams)
    (innerVkDigest64 claimDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop3TransparentForProgWith H (hop3CoreProgramConfigWith H) p
    innerVkDigest64 claimDigest64 innerEnvelope

/-- Concrete `BLAKE2b-512` bound transparent `Hop 3` verifier (`F9 04`). -/
def verifyBoundHop3Transparent (p : WhirParams)
    (innerVkDigest64 claimDigest64 : Digest64) (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop3TransparentWith blake2bWhirOracle p innerVkDigest64 claimDigest64 innerEnvelope

/-- Production pinned-VK `Hop 3` verifier for an arbitrary `CoreProgramConfig` `cfg`. -/
def verifyBoundHop3PinnedForProgWith (H : WhirHashOracle) (cfg : CoreProgramConfig)
    (tier : Hop3Tier) (innerVkDigest64 claimDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  isPinnedAggregationVk innerVkDigest64 &&
  verifyBoundHop3TransparentForProgWith H cfg (hop3TierParams tier)
    innerVkDigest64 claimDigest64 innerEnvelope

/-- Production pinned-VK `Hop 3` verifier: rejects any `innerVkDigest64` outside the 3 frozen
`aggregation-v7{,-a,-c}` verifying keys and verifies under `hop3TierParams tier`. -/
def verifyBoundHop3PinnedWith (H : WhirHashOracle) (tier : Hop3Tier)
    (innerVkDigest64 claimDigest64 : Digest64) (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop3PinnedForProgWith H (hop3CoreProgramConfigWith H) tier
    innerVkDigest64 claimDigest64 innerEnvelope

/-- Concrete `BLAKE2b-512` production pinned-VK `Hop 3` verifier. -/
def verifyBoundHop3Pinned (tier : Hop3Tier)
    (innerVkDigest64 claimDigest64 : Digest64) (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop3PinnedWith blake2bWhirOracle tier innerVkDigest64 claimDigest64 innerEnvelope

end Cryptix.CertiWHIR.Hop3Air
