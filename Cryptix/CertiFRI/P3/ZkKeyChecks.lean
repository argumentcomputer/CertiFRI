import Cryptix.CertiFRI.Stark.AdmissibleZk
import Cryptix.CertiFRI.Stark.ConstraintsPlain
import Cryptix.CertiFRI.Stark.Statement
import Cryptix.CertiFRI.P3.KeygenZk
import Cryptix.CertiFRI.P3.VerifyBytesZkSingle
import Cryptix.CertiFRI.P3.KeyChecks

/-!
# The checks on an imported hiding key that the imported-key theorems assume

The imported-key theorems for hiding single proofs
(`Proofs/CryptixProofs/CertiFRI/P3/VerifyBytesZkSingleImportedBase.lean` and their compact forms) assume,
of the hiding key bytes `vkBytes`, the fixed traces `T` and the profile, only checks that can be
run: the key decodes, fits the wire format and passes its checks, its system has a fixed trace,
`T` passes the shape check of the fixed traces of a hiding key and the key commits to the root
`KeygenZk.fixedRootZk sys T`; the system passes the admissibility and numeric checks of the hiding
theorems at the preset of the profile; for integer balance, the key check of balance for one shard
and the profile's statement checks; for plain statements, plain zeros; and the flag and parameter
checks the verifier makes before it reads a proof (the profile is hiding and not pinned and has
the key's FRI parameters), so that a key that passes is one the verifier reads proofs for. This file bundles them into
one checker, `Profile.zkKeyChecksSingleImported`, which whoever accepts key bytes for a profile
runs once. `Proofs/CryptixProofs/CertiFRI/P3/ZkKeyChecks.lean` proves that a checker that returns `true`
gives every hypothesis of the imported-key theorems.
-/

namespace Cryptix.CertiFRI.Stark

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## Presets -/

/-- The parameter sets of the hiding theorems. -/
inductive HidingPreset where
  /-- `FriParams.ultraCompact400KBZk`. -/
  | ultra
  /-- `FriParams.compact400KBBalanced`. -/
  | balanced
  /-- `FriParams.compact400KBFast`. -/
  | fast
  /-- `FriParams.ultraCompact400KBZkLb5` (`logBlowup = 5`, `44` queries, `30`-bit query PoW). -/
  | ultraLb5
  /-- `FriParams.compact400KBBalancedLb5` (`logBlowup = 5`, `45` queries, `28`-bit query PoW). -/
  | balancedLb5
  /-- `FriParams.compact400KBFastLb5` (`logBlowup = 5`, `47` queries, `24`-bit query PoW). -/
  | fastLb5
  deriving Repr, DecidableEq, Inhabited

namespace HidingPreset

/-- The opening-proof parameters of the preset. -/
def fri : HidingPreset → FriParams
  | ultra => FriParams.ultraCompact400KBZk
  | balanced => FriParams.compact400KBBalanced
  | fast => FriParams.compact400KBFast
  | ultraLb5 => FriParams.ultraCompact400KBZkLb5
  | balancedLb5 => FriParams.compact400KBBalancedLb5
  | fastLb5 => FriParams.compact400KBFastLb5

/-- The Johnson list bound `L` of the preset's numeric checks. -/
def listBound : HidingPreset → Nat
  | ultra => 10
  | balanced => 8
  | fast => 8
  | ultraLb5 => 13
  | balancedLb5 => 12
  | fastLb5 => 12

end HidingPreset

/-! ## The definitions the checks read -/

namespace ZkKeyChecks

/-- The system read with the blowup of the doubled coset: a hiding commitment evaluates each fixed
column on `2 ^ (k + 1 + lb)` points. -/
def zkFixedView {D : Type} (sys : System Goldilocks D) : System Goldilocks D :=
  { sys with fri := { sys.fri with logBlowup := sys.fri.logBlowup + 1 } }

/-- Some circuit of the system has a fixed trace. -/
def hasFixed {D : Type} (sys : System Goldilocks D) : Bool :=
  (List.range sys.circuits.size).any fun ci => (sys.preprocessedIndices.getD ci none).isSome

/-- The key checks of an imported hiding key `k` with system `sys` and fixed traces `T`: the wire
checks, the key checks, a fixed trace, the shape of `T`, and the commitment to
the root of `T`. -/
def keyOk (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks) :
    Bool :=
  k.key.wireOk && decide (k.randomizerWidth < 65536) && decide (k.minLogDegree < 65536)
    && k.check && KeyChecks.fixedTraceOk (zkFixedView sys) T
    && hasFixed sys && k.key.preprocessedCommit == some #[KeygenZk.fixedRootZk sys T]

/-- The checks of the hiding single-proof theorems on a key `k`, its system and a profile at the
preset `pre`: the profile has the preset's opening-proof parameters, the key has the preset's
blowup, the system folds, its lookups are plain, its fixed traces and heights pass the key checks,
and it passes the numeric check at the preset's list bound; with `balance`, the key check of
integer balance for one shard and the profile's statement checks; with `plain`, its zeros read no
stage-2 column and no public value. -/
def sysOk (P : Profile) (pre : HidingPreset) (k : ZkKey) (sys : System Goldilocks Digest)
    (balance plain : Bool) : Bool :=
  decide (P.fri = pre.fri) && k.key.params.logBlowup == pre.fri.logBlowup
    && decide (0 < sys.fri.maxLogArity)
    && Admissible.lookupsPlainOk sys
    && Admissible.fixedOk sys && Admissible.heightOk sys
    && Admissible.numericOkZk Goldilocks.order 3 pre.listBound P.bounds sys
    && (!balance
      || (Model.balanceKeyOk Goldilocks.order (KeyChecks.oneShardBounds sys P.bounds) sys
        && P.statementChecks))
    && (!plain || Admissible.constraintsPlainOk sys)

/-- The flag and parameter checks of `Profile.verifyBytesZkSingleOf` on the system `sys` of a
hiding key: the profile is hiding and not pinned, and has the FRI parameters of the key. -/
def gateOk (P : Profile) (sys : System Goldilocks Digest) : Bool :=
  P.zk && !P.stage1Pinning && decide (sys.fri = P.fri)

end ZkKeyChecks

open ZkKeyChecks

/-- **The checks of the imported-key theorems for hiding single proofs** on the key bytes
`vkBytes` and the fixed traces `T`, for the profile `P` at the preset `pre`: the key decodes,
describes a system, and passes `keyOk`, `sysOk` and the verifier's flag and parameter checks
`gateOk`. -/
def Profile.zkKeyChecksSingleImported (P : Profile) (pre : HidingPreset) (vkBytes : ByteArray)
    (T : FixedKeygen.FixedTrace Goldilocks) (balance plain : Bool) : Bool :=
  match decodeZkKey vkBytes with
  | none => false
  | some k =>
    match k.toSystem with
    | none => false
    | some sys => keyOk k sys T && sysOk P pre k sys balance plain && gateOk P sys

end Cryptix.CertiFRI.Stark
