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

/-! ### Pinned §8.7 Production `Hop 3` `PROG_VERIFY_BATCH_V7` (`cdhz25 = true`) Configuration -/

/-- Exact §8.7 pinned `progRomDigest64` for the production Rust `CoreChipAir` v2
`PROG_VERIFY_BATCH_V7` (`cdhz25 = true`, `rom_len = 23672`, `mem = 51432`, verified by
`whir-prover::option_d2_production_rom_digests_deterministic`, closing Helium QC P0-2 & P1-3):
`672221b77ef6b27f178c1a807307cd256c06340367a2da7d0670a60858ad0a70d191af11b56dd6cd92f2daaa28b6f0477a637386f7b6cd495ddfb6a2a150412f`. -/
def pinnedHop3Cdhz25RomDigest64 : Digest64 :=
  Cryptix.CertiWHIR.WhirVerTables.hop3Cdhz25ProgRomDigest64

/-- Pinned §8.7 production `CoreProgramConfig` for `Hop 3` (`PROG_VERIFY_BATCH_V7`, `cdhz25 = true`,
`romLen = 23672`, `memSize = 51432`). No toy/skeleton ROM is ever admitted in production APIs. -/
def hop3Cdhz25ProdConfig : CoreProgramConfig :=
  { progRomDigest64 := pinnedHop3Cdhz25RomDigest64
    romLen := Cryptix.CertiWHIR.WhirVerTables.hop3Cdhz25RomLen
    memSize := Cryptix.CertiWHIR.WhirVerTables.hop3Cdhz25MemSize }

/-! ## 4. Top-Level Executable Bound `Hop 3` Transparent Verifiers (`F9 04`, `CoreChipAir` v2) -/

/-- Oracle-parameterized executable transparent `Hop 3` verifier (`F9 04`) for an explicit
certified `CoreProgramConfig` `cfg` (e.g. `hop3Cdhz25ProdConfig`) bound to
`(innerVkDigest64, claimDigest64)` (`whir-d2-interface-spec.md` §3.2, §4.3, §7.5 & §8.7):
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

/-- Production transparent `Hop 3` verifier pinned to §8.7 `hop3Cdhz25ProdConfig`
(`PROG_VERIFY_BATCH_V7`, `romLen = 23672`, `memSize = 51432`, `romDigest64 = 672221b7…`). -/
def verifyBoundHop3TransparentWith (H : WhirHashOracle) (p : WhirParams)
    (innerVkDigest64 claimDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop3TransparentForProgWith H hop3Cdhz25ProdConfig p
    innerVkDigest64 claimDigest64 innerEnvelope

/-- Concrete `BLAKE2b-512` bound transparent `Hop 3` verifier (`F9 04`, pinned to §8.7 `hop3Cdhz25ProdConfig`). -/
def verifyBoundHop3Transparent (p : WhirParams)
    (innerVkDigest64 claimDigest64 : Digest64) (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop3TransparentWith blake2bWhirOracle p innerVkDigest64 claimDigest64 innerEnvelope

/-- Production pinned-VK `Hop 3` verifier for an explicit `CoreProgramConfig` `cfg`. -/
def verifyBoundHop3PinnedForProgWith (H : WhirHashOracle) (cfg : CoreProgramConfig)
    (tier : Hop3Tier) (innerVkDigest64 claimDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  isPinnedAggregationVk innerVkDigest64 &&
  verifyBoundHop3TransparentForProgWith H cfg (hop3TierParams tier)
    innerVkDigest64 claimDigest64 innerEnvelope

/-- Production pinned-VK `Hop 3` verifier: rejects any `innerVkDigest64` outside the 3 frozen
`aggregation-v7{,-a,-c}` verifying keys and verifies against §8.7 `hop3Cdhz25ProdConfig`
under `hop3TierParams tier`. -/
def verifyBoundHop3PinnedWith (H : WhirHashOracle) (tier : Hop3Tier)
    (innerVkDigest64 claimDigest64 : Digest64) (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop3PinnedForProgWith H hop3Cdhz25ProdConfig tier
    innerVkDigest64 claimDigest64 innerEnvelope

/-- Concrete `BLAKE2b-512` production pinned-VK `Hop 3` verifier. -/
def verifyBoundHop3Pinned (tier : Hop3Tier)
    (innerVkDigest64 claimDigest64 : Digest64) (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop3PinnedWith blake2bWhirOracle tier innerVkDigest64 claimDigest64 innerEnvelope

end Cryptix.CertiWHIR.Hop3Air
