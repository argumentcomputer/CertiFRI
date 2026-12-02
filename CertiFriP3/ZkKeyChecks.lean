import CertiFri.Stark.AdmissibleZk
import CertiFri.Stark.ConstraintsPlain
import CertiFri.Stark.Statement
import CertiFriP3.KeygenZk
import CertiFriP3.VerifyBytesZkSingle

/-!
# The checks on an imported hiding key that the imported-key theorems assume

The imported-key theorems for hiding single proofs
(`Proofs/CertiFriProofs/P3/VerifyBytesZkSingleImportedBase.lean` and their compact forms) assume,
of the hiding key bytes `vkBytes`, the fixed traces `T` and the profile, only checks that can be
run: the key decodes, fits the wire format and passes its checks, its system has a fixed trace,
`T` passes the shape check of the fixed traces of a hiding key and the key commits to the root
`KeygenZk.fixedRootZk sys T`; the system passes the admissibility and numeric checks of the hiding
theorems at the preset of the profile; for integer balance, the key check of balance for one shard
and the profile's statement checks; for plain statements, plain zeros. This file bundles them into
one checker, `Profile.zkKeyChecksSingleImported`, which whoever accepts key bytes for a profile
runs once. `Proofs/CertiFriProofs/P3/ZkKeyChecks.lean` proves that a checker that returns `true`
gives every hypothesis of the imported-key theorems.
-/

namespace CertiFri.Stark

open CertiFri.P3 CertiFri.P3.Wire

/-! ## Presets -/

/-- The parameter sets of the hiding theorems. -/
inductive HidingPreset where
  /-- `FriParams.ultraCompact400KBZk`. -/
  | ultra
  /-- `FriParams.compact400KBBalanced`. -/
  | balanced
  /-- The fast 400KB parameters: blowup `16`, up to 8-ary folding, final polynomial length `256`,
  `62` queries, a `24`-bit query proof of work (`FriParams.compact400KBFast` of the proofs
  package). -/
  | fast
  deriving Repr, DecidableEq, Inhabited

namespace HidingPreset

/-- The opening-proof parameters of the preset. -/
def fri : HidingPreset → FriParams
  | ultra => FriParams.ultraCompact400KBZk
  | balanced => FriParams.compact400KBBalanced
  | fast =>
    { logBlowup := 4, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 62,
      commitPowBits := 0, queryPowBits := 24 }

/-- The Johnson list bound `L` of the preset's numeric checks. -/
def listBound : HidingPreset → Nat
  | ultra => 10
  | balanced => 8
  | fast => 8

end HidingPreset

/-! ## The definitions the checks read -/

namespace ZkKeyChecks

/-- The system read with the blowup of the doubled coset: a hiding commitment evaluates each fixed
column on `2 ^ (k + 1 + lb)` points. -/
def zkFixedView {D : Type} (sys : System Goldilocks D) : System Goldilocks D :=
  { sys with fri := { sys.fri with logBlowup := sys.fri.logBlowup + 1 } }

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

/-- Some circuit of the system has a fixed trace. -/
def hasFixed {D : Type} (sys : System Goldilocks D) : Bool :=
  (List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome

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

/-- The key checks of an imported hiding key `k` with system `sys` and fixed traces `T`: the wire
checks, the key checks, a fixed trace, the shape of `T`, and the commitment to
the root of `T`. -/
def keyOk (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks) :
    Bool :=
  k.key.wireOk && decide (k.randomizerWidth < 65536) && decide (k.minLogDegree < 65536)
    && k.check && fixedTraceOk (zkFixedView sys) T
    && hasFixed sys && k.key.preprocessedCommit == some #[KeygenZk.fixedRootZk sys T]

/-- The checks of the hiding single-proof theorems on a key `k`, its system and a profile at the
preset `pre`: the profile has the preset's opening-proof parameters, the key a blowup of `16`, the
system folds, its lookups are plain, its fixed traces and heights pass the key checks, and it
passes the numeric check at the preset's list bound; with `balance`, the key check of integer
balance for one shard and the profile's statement checks; with `plain`, its zeros read no stage-2
column and no public value. -/
def sysOk (P : Profile) (pre : HidingPreset) (k : ZkKey) (sys : System Goldilocks Digest)
    (balance plain : Bool) : Bool :=
  decide (P.fri = pre.fri) && k.key.params.logBlowup == 4 && decide (0 < sys.fri.maxLogArity)
    && Admissible.lookupsPlainOk sys
    && Admissible.fixedOk sys && Admissible.heightOk sys
    && Admissible.numericOkZk Goldilocks.order 3 pre.listBound P.bounds sys
    && (!balance
      || (Model.balanceKeyOk Goldilocks.order (oneShardBounds sys P.bounds) sys
        && P.statementChecks))
    && (!plain || Admissible.constraintsPlainOk sys)

end ZkKeyChecks

open ZkKeyChecks

/-- **The checks of the imported-key theorems for hiding single proofs** on the key bytes
`vkBytes` and the fixed traces `T`, for the profile `P` at the preset `pre`: the key decodes,
describes a system, and passes `keyOk` and `sysOk`. -/
def Profile.zkKeyChecksSingleImported (P : Profile) (pre : HidingPreset) (vkBytes : ByteArray)
    (T : FixedKeygen.FixedTrace Goldilocks) (balance plain : Bool) : Bool :=
  match decodeZkKey vkBytes with
  | none => false
  | some k =>
    match k.toSystem with
    | none => false
    | some sys => keyOk k sys T && sysOk P pre k sys balance plain

end CertiFri.Stark
