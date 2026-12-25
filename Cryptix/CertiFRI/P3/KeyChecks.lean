import Cryptix.CertiFRI.MultiArityFast
import Cryptix.CertiFRI.Stark.ConstraintsPlain
import Cryptix.CertiFRI.P3.VerifyBytes
import Cryptix.CertiFRI.P3.FixedKeygen

/-!
# The checks on a key and a profile that the byte-level theorems assume

The byte-level verifiers (`Profile.verifyBytes`, `Profile.verifyBytesPinned`) run the checks of a
single batch. The soundness and knowledge theorems about them assume more, of the key, its fixed
traces and the profile: the key's wire and structural checks, the shape of the fixed traces, the
admissibility and numeric checks of the system the key describes, its lookup-channel and weight
checks, and that the profile has the parameters of one of the presets the theorems are proved at.
A checker also runs the flag and parameter checks its verifier makes on the key and the profile
before it reads a proof (`KeyChecks.pinnedGateOk`, `KeyChecks.oneShardGateOk`): the hiding and
pinning flags of the profile, and the key's FRI parameters equal to the profile's. A key that
passes a checker for a profile is therefore one the profile's verifier reads proofs for, not one
it rejects before reading any.
Each of these is a `Bool` check that whoever accepts a key for a profile runs once, before relying
on the theorems. This file bundles them, one checker per family of theorems:

| Checker | Verifier | Key |
|---|---|---|
| `Profile.keyChecksPinned` | `verifyBytesPinned` | generated from fixed traces `T`: the template `k₀` with any root |
| `Profile.keyChecksPinnedImported` | `verifyBytesPinned` | given as bytes, its root recomputed from `T` |
| `Profile.keyChecksPinnedNoFixed` | `verifyBytesPinned` | without fixed traces |
| `Profile.keyChecksOneShard` | `verifyBytes`, one shard | generated from fixed traces `T` |
| `Profile.keyChecksOneShardImported` | `verifyBytes`, one shard | given as bytes, its root recomputed from `T` |
| `Profile.keyChecksOneShardNoFixed` | `verifyBytes`, one shard | without fixed traces |

The flag `balance` adds the checks of integer lookup balance (`Model.balanceKeyOk` and the
profile's statement checks), which the theorems with integer balance assume and those with balance
in the field do not; the flag `plain` adds `Admissible.constraintsPlainOk`, which the theorems
concluding the plain statements assume. `Proofs/CryptixProofs/CertiFRI/P3/KeyChecks.lean` proves that a
checker that returns `true` gives every hypothesis of the theorems of its family, and restates the
theorems over the checkers.

The checkers do not decode or verify a batch: the verifier does that, batch by batch.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## Presets -/

/-- The parameter sets the byte-level theorems are proved at. -/
inductive Preset where
  /-- Binary folding, `logBlowup = 2`, at least `128` queries, query proof of work `20`, commit
  proof of work at most `64` (the multi-circuit profile of `v6`). -/
  | binary
  /-- `FriParams.compact400KBBalanced`. -/
  | balanced
  /-- `FriParams.ultraCompact400KBZk`, on the ordinary (non-hiding) proof shape. -/
  | ultraZk
  /-- `FriParams.compact400KBFast`. -/
  | fast
  /-- `FriParams.compact400KBBalancedLb5` (`logBlowup = 5`, `45` queries, `28`-bit query PoW). -/
  | balancedLb5
  /-- `FriParams.ultraCompact400KBZkLb5` (`logBlowup = 5`, `44` queries, `30`-bit query PoW),
  on the ordinary (non-hiding) proof shape. -/
  | ultraZkLb5
  /-- `FriParams.compact400KBFastLb5` (`logBlowup = 5`, `47` queries, `24`-bit query PoW). -/
  | fastLb5
  deriving Repr, DecidableEq, Inhabited

namespace Preset

/-- The Johnson list bound `L` of the preset's numeric checks. -/
def listBound : Preset → Nat
  | binary => 5
  | balanced => 8
  | ultraZk => 10
  | fast => 8
  | balancedLb5 => 12
  | ultraZkLb5 => 13
  | fastLb5 => 12

/-- The profile has the opening-proof parameters of the preset. -/
def friOk : Preset → Profile → Bool
  | binary, P =>
    !P.multiArity && P.fri.logBlowup == 2 && decide (128 ≤ P.fri.numQueries)
      && P.fri.queryPowBits == 20 && decide (P.fri.commitPowBits ≤ 64)
  | balanced, P => decide (P.fri = FriParams.compact400KBBalanced)
  | ultraZk, P => decide (P.fri = FriParams.ultraCompact400KBZk)
  | fast, P => decide (P.fri = FriParams.compact400KBFast)
  | balancedLb5, P => decide (P.fri = FriParams.compact400KBBalancedLb5)
  | ultraZkLb5, P => decide (P.fri = FriParams.ultraCompact400KBZkLb5)
  | fastLb5, P => decide (P.fri = FriParams.compact400KBFastLb5)

/-- The presets with theorems about the pinned verifier. -/
def pinned : Preset → Bool
  | binary | balanced | ultraZk => true
  | _ => false

end Preset

/-! ## The definitions the checks read -/

namespace KeyChecks

/-- The key template `k₀` with the single commitment root `d` to its fixed traces. -/
def keyWith (k₀ : Key) (d : Digest) : Key :=
  { k₀ with preprocessedCommit := some #[d] }

/-- **The shape check of fixed traces**, at Goldilocks: one fixed trace per circuit; a circuit has
a non-empty one exactly when it has a position under the commitment, and then it has
`preprocessedHeight` rows, a power of two whose coset, blown up, exists in the field, each of
`preprocessedWidth` entries. No circuit beyond the last has a position. -/
def fixedTraceOk {D : Type} (sys : System Goldilocks D) (T : FixedKeygen.FixedTrace Goldilocks) :
    Bool :=
  T.size == sys.circuits.size
    && decide (sys.preprocessedIndices.size ≤ sys.circuits.size)
    && (List.range sys.circuits.size).all fun ci =>
      if (sys.preprocessedIndices.getD ci none).isSome then
        (sys.circuits.getD ci default).preprocessedHeight ==
            2 ^ Nat.log2 (sys.circuits.getD ci default).preprocessedHeight
          && decide (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight +
              sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
          && (FixedKeygen.fixedRows T ci).size == (sys.circuits.getD ci default).preprocessedHeight
          && (FixedKeygen.fixedRows T ci).all fun row =>
            row.size == (sys.circuits.getD ci default).preprocessedWidth
      else (FixedKeygen.fixedRows T ci).isEmpty

/-- **The bounds of one shard**: those of `B`, with one shard, and the row budgets bounded by the
key: every circuit active once at the largest trace height `2 ^ maxLogDegree`, for the rows, and
times its number of lookups, for the lookup rows. -/
def oneShardBounds {D : Type} (sys : System Goldilocks D) (B : BatchBounds) : BatchBounds where
  shards := 1
  claims := B.claims
  messages := B.messages
  len := B.len
  rows := (sys.circuits.toList.map fun _ => 2 ^ sys.maxLogDegree).sum
  lookupRows := (sys.circuits.toList.map fun c => 2 ^ sys.maxLogDegree * c.graph.lookups.size).sum

/-- The checks of the pinned theorems on a system and a profile: the profile has the parameters of
a pinned preset, the system is admissible, passes the numeric check of the pinned verifier at the
preset's list bound and has a main column in every circuit; with `balance`, its lookups are on
the key's channels with a total weight below `p` and the profile checks statements; with `plain`,
its zeros read no stage-2 column and no public value. -/
def pinnedSysOk (P : Profile) (pre : Preset) (sys : System Goldilocks Digest)
    (balance plain : Bool) : Bool :=
  pre.pinned && pre.friOk P && sys.admissible
    && Admissible.pinningOk Goldilocks.order 3 pre.listBound P.bounds sys
    && Admissible.mainWidthOk sys
    && (!balance || (Model.balanceKeyOk Goldilocks.order P.bounds sys && P.statementChecks))
    && (!plain || Admissible.constraintsPlainOk sys)

/-- The checks of the one-shard theorems on a system and a profile: the profile has the
parameters of a preset and bounds of one shard, the system is admissible and passes the numeric
check at the preset's list bound; with `balance`, the weight check of one shard holds and the
profile checks statements; with `plain`, its zeros read no stage-2 column and no public value. -/
def oneShardSysOk (P : Profile) (pre : Preset) (sys : System Goldilocks Digest)
    (balance plain : Bool) : Bool :=
  pre.friOk P && P.bounds.shards == 1 && sys.admissible
    && Admissible.numericOk Goldilocks.order 3 pre.listBound P.bounds sys
    && (!balance
      || (Model.balanceKeyOk Goldilocks.order (oneShardBounds sys P.bounds) sys
        && P.statementChecks))
    && (!plain || Admissible.constraintsPlainOk sys)

/-- The flag and parameter checks of `Profile.verifyBytesPinned` on the pinned system `sys` of a
key: the profile is not hiding, asks for stage-1 pinning, and has the FRI parameters of the key. -/
def pinnedGateOk (P : Profile) (sys : System Goldilocks Digest) : Bool :=
  !P.zk && P.stage1Pinning && decide (sys.fri = P.fri)

/-- The flag and parameter checks of `Profile.verifyBytes` and `Profile.verifyCompactSingleBytes`
on the system `sys` of a key: the profile is neither hiding nor pinned, and has the FRI parameters
of the key. -/
def oneShardGateOk (P : Profile) (sys : System Goldilocks Digest) : Bool :=
  !P.zk && !P.stage1Pinning && decide (sys.fri = P.fri)

end KeyChecks

open KeyChecks

/-! ## The checkers -/

/-- **The checks of the pinned theorems for a key generated from fixed traces.** The template
`k₀` passes the wire checks; with the default root it passes the key checks and describes a
pinned system `sys`; the fixed traces `T` have the shape `sys` asks for; and `sys` and the profile
pass `KeyChecks.pinnedSysOk` and `KeyChecks.pinnedGateOk`. The checks do not read the root of
`k₀`. -/
def Profile.keyChecksPinned (P : Profile) (pre : Preset) (k₀ : Key)
    (T : FixedKeygen.FixedTrace Goldilocks) (balance plain : Bool) : Bool :=
  match (keyWith k₀ default).toPinnedSystem with
  | none => false
  | some sys =>
    k₀.wireOk && (keyWith k₀ default).check && fixedTraceOk sys T
      && pinnedSysOk P pre sys balance plain && pinnedGateOk P sys

/-- **The checks of the pinned theorems for a key given as bytes and its fixed traces.** The bytes
decode to a key `k` that passes the wire checks and describes a pinned system `sys`; the fixed
traces `T` have the shape `sys` asks for; the key commits to them, its commitment being the single
root recomputed from `T` (`FixedKeygen.fixedRoot`); and `sys` and the profile pass
`KeyChecks.pinnedSysOk` and `KeyChecks.pinnedGateOk`. -/
def Profile.keyChecksPinnedImported (P : Profile) (pre : Preset) (vkBytes : ByteArray)
    (T : FixedKeygen.FixedTrace Goldilocks) (balance plain : Bool) : Bool :=
  match decodeKey vkBytes with
  | none => false
  | some k =>
    match k.toPinnedSystem with
    | none => false
    | some sys =>
      k.wireOk && k.check && fixedTraceOk sys T
        && decide (k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
        && pinnedSysOk P pre sys balance plain && pinnedGateOk P sys

/-- **The checks of the pinned theorems for a key without fixed traces.** The key passes the wire
and key checks and describes a pinned system `sys` in which no circuit has a fixed trace; and
`sys` and the profile pass `KeyChecks.pinnedSysOk` and `KeyChecks.pinnedGateOk`. -/
def Profile.keyChecksPinnedNoFixed (P : Profile) (pre : Preset) (k : Key)
    (balance plain : Bool) : Bool :=
  match k.toPinnedSystem with
  | none => false
  | some sys =>
    k.wireOk && k.check && sys.preprocessedIndices.all Option.isNone
      && pinnedSysOk P pre sys balance plain && pinnedGateOk P sys

/-- **The checks of the one-shard theorems for a key generated from fixed traces.** As
`Profile.keyChecksPinned`, for a system without stage-1 pinning (`Key.toSystem`) and the checks
`KeyChecks.oneShardSysOk` and `KeyChecks.oneShardGateOk`. -/
def Profile.keyChecksOneShard (P : Profile) (pre : Preset) (k₀ : Key)
    (T : FixedKeygen.FixedTrace Goldilocks) (balance plain : Bool) : Bool :=
  match (keyWith k₀ default).toSystem with
  | none => false
  | some sys =>
    k₀.wireOk && (keyWith k₀ default).check && fixedTraceOk sys T
      && oneShardSysOk P pre sys balance plain && oneShardGateOk P sys

/-- **The checks of the one-shard theorems for a key given as bytes and its fixed traces.** As
`Profile.keyChecksPinnedImported`, for a system without stage-1 pinning (`Key.toSystem`) and the
checks `KeyChecks.oneShardSysOk` and `KeyChecks.oneShardGateOk`. -/
def Profile.keyChecksOneShardImported (P : Profile) (pre : Preset) (vkBytes : ByteArray)
    (T : FixedKeygen.FixedTrace Goldilocks) (balance plain : Bool) : Bool :=
  match decodeKey vkBytes with
  | none => false
  | some k =>
    match k.toSystem with
    | none => false
    | some sys =>
      k.wireOk && k.check && fixedTraceOk sys T
        && decide (k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
        && oneShardSysOk P pre sys balance plain && oneShardGateOk P sys

/-- **The checks of the one-shard theorems for a key without fixed traces.** As
`Profile.keyChecksPinnedNoFixed`, for a system without stage-1 pinning and the checks
`KeyChecks.oneShardSysOk` and `KeyChecks.oneShardGateOk`. -/
def Profile.keyChecksOneShardNoFixed (P : Profile) (pre : Preset) (k : Key)
    (plain : Bool) : Bool :=
  match k.toSystem with
  | none => false
  | some sys =>
    k.wireOk && k.check && sys.preprocessedIndices.all Option.isNone
      && oneShardSysOk P pre sys false plain && oneShardGateOk P sys

end Cryptix.CertiFRI.Stark
