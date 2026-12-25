import Cryptix.CertiFRI.P3.VerifyBytesZkSingle
import CryptixProofs.CertiFRI.P3.ByteZk

/-!
# Zero knowledge of hiding single proofs against the byte-level oracle

Single-proof counterpart of `P3/ByteZk.lean`. Ix ships hiding (`v6-zk`) single proofs: the bytes
`Wire.encodeZkSingle p` of one shard proof `p`, checked by `Profile.verifyBytesZkSingle`. This
file states byte-level zero knowledge for that prover, and proves the composition from the
obligations of `P3/ByteZk.lean`, which it states once for an arbitrary statement type, initial
challenger state, challenge procedure and output encoding.

## Generic obligations

* `hidingByteProveGen samp dec encView out init`: the honest byte-level hiding prover of
  `hidingByteProve` whose challenge procedure `samp s` and initial state `init s` may depend on
  the statement `s`, with output `out τ` for the transcript `τ`. `hidingByteSimCodeGen`,
  `hidingByteSimGen` are the corresponding simulator code and simulator.
* `HidingByteHvzkFromBadGen`, `BadBoundGen`, `HidingByteUnpredictableGen`: the three obligations
  of `byteLevelZk_of`, for every statement. Their relation is `Honest C t` for every statement;
  a relation that implies `Honest C t` inherits them (`lazyHvzk_mono`, `proverUnpredictable_mono`,
  `simUnpredictable_mono`).
* `byteZkGen_bound` (proved): the three obligations bound the distance between the real and
  simulated games by `byteZkLoss` for every relation that implies `Honest C t`.
* The batch prover of `P3/ByteZk.lean` is the instance at the statement type `Unit`
  (`hidingByteProve_eq_gen`, `hidingByteSim_eq_gen`), and its obligations follow from the generic
  ones (`hidingByteHvzkFromBad_of_gen`, `shippedBadBound_of_gen`,
  `hidingByteUnpredictable_of_gen`).

## The single-proof transcript

The verifier of a single proof starts from `v6ZkSingleInit key` and absorbs
`firstMessage sys p claims` before the lookup challenges: the circuit sizes, the activation
bitmap, the fixed-trace commitment, the stage-1 commitment, the log trace heights and the claims.
The stage-1 commitment is the first commitment `h₀` of the hiding protocol, so the transcript is
split around it (`observeAll_firstMessage_single`):

* `singleInit pub` absorbs the part before `h₀` (`singlePrefix`: sizes, bitmap, fixed
  commitment) into `v6ZkSingleInit pub.key`; the first round of the byte-level Fiat–Shamir prover
  absorbs the 32 bytes of `h₀`;
* the challenge procedure of round `0`, `singleSamp`, first absorbs the part after `h₀`
  (`singleSuffix`: heights and claims), then samples in the domain `v6ZkSingle`; the other rounds
  sample in the domain `v6ZkSingle` (`shippedSampWith`).

## The statement

The claims vary with the witness, so the statement is the claims (`Claims`), and the relation is
`singleRel C claimsOf`: `Honest C t` and `claimsOf t` is the statement. The key, the system, the
activation bitmap and the log trace heights are fixed with the circuit (`SinglePublic`).

* `ByteLevelZkSingle`: for every adversary with `Q1` queries before and `Q2` after the proof, the
  real and simulated games differ by at most `byteZkSingleLoss kOpen nBase nT Q1`, the loss of
  the batch statement.
* `byteLevelZkSingle_of` (proved): `ByteLevelZkSingle` from `HidingByteHvzkFromBadGen`,
  `ShippedBadBoundSingle` and `HidingByteUnpredictableGen` at the single-proof prover.

Not covered, as in `P3/ByteZk.lean`: the salted Merkle realisation of the commitments, and the
definition of `dec`, `sched`, `read`, `encView`, `toProof`, `claimsOf` from the executable
prover.
-/

namespace Cryptix.CertiFRI.P3.ByteZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open ByteOracle
open scoped Polynomial

/-! ## Monotonicity in the relation -/

section Mono

variable {X : Type*} {Y : X → Type*} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
variable {S Wt R R'' Pf : Type*} [Fintype R] [Fintype R'']

omit [∀ x, Nonempty (Y x)] in
theorem lazyHvzk_mono {Rel Rel' : S → Wt → Prop} (hRel : ∀ s w, Rel' s w → Rel s w)
    {prove : S → Wt → R → OracleComp Y Pf} {simProve : S → R'' → OracleComp Y Pf} {Q2 : ℕ}
    {ε : ℝ} (h : LazyHvzk Rel prove simProve Q2 ε) : LazyHvzk Rel' prove simProve Q2 ε := by
  intro s w hw
  exact h s w (hRel s w hw)

omit [∀ x, Nonempty (Y x)] [Fintype R''] in
theorem proverUnpredictable_mono {Rel Rel' : S → Wt → Prop}
    (hRel : ∀ s w, Rel' s w → Rel s w) {prove : S → Wt → R → OracleComp Y Pf} {δ : ℝ}
    (h : ProverUnpredictable Rel prove δ) : ProverUnpredictable Rel' prove δ := by
  intro s w hw
  exact h s w (hRel s w hw)

omit [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype R] in
theorem simUnpredictable_mono {Rel Rel' : S → Wt → Prop}
    (hRel : ∀ s w, Rel' s w → Rel s w) {sim : S → R'' → Pf × Log Y} {δ : ℝ}
    (h : SimUnpredictable Rel sim δ) : SimUnpredictable Rel' sim δ := by
  intro s w hw
  exact h s w (hRel s w hw)

end Mono

/-! ## The challenger in a given domain -/

/-- The challenge procedure of round `i` in the transcript domain `sep`: the samples `sched i`,
read as a challenge of the round. -/
def shippedSampWith (sep : DomainSep) {Ch : ℕ → Type} (sched : ℕ → List SampleKind)
    (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ) (i : ℕ) (s : ChallengerState) :
    OracleComp ByteAns (Ch i × ChallengerState) :=
  (schedO sep grindFuel (sched i) s).bind fun p => .pure (read i p.1, p.2)

theorem shippedSamp_eq_with {Ch : ℕ → Type} (sched : ℕ → List SampleKind)
    (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ) :
    shippedSamp sched read grindFuel = shippedSampWith .v6ZkBatch sched read grindFuel := rfl

/-! ## The generic byte-level hiding prover -/

section Generic

variable {d WR m k : ℕ}

/-- **The honest byte-level hiding prover, generic.** As `hidingByteProve`, with a challenge
procedure `samp s` and an initial state `init s` that depend on the statement `s`, and the
output `out τ` of the transcript `τ`. -/
noncomputable def hidingByteProveGen {S : Type} (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type}
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (out : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) (s : S) (t : Fin C.w → GoldilocksField[X])
    (ρ : (Fin k → Digest) × Zk.Hiding.Rand C WR) : OracleComp ByteAns ByteArray :=
  (byteFsProve (encMsg encView) (samp s)
      (Zk.Hiding.hNext k ρ.1 fun c => Zk.Hiding.realView C (dec c) t ρ.2) (k + 1) (init s)).bind
    fun p => .pure (out p.1)

/-- The witness-free code of the generic simulator: `hidingByteProveGen` with the view replaced
by `assemble (dec cs) (core cs)`. -/
noncomputable def hidingByteSimCodeGen {S : Type}
    (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d) {Ch : ℕ → Type}
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (out : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) (s : S)
    (ρ : (Fin k → Digest) × ∀ c : (∀ j : Fin k, Ch j), Zk.Hiding.Core C (dec c)) :
    OracleComp ByteAns ByteArray :=
  (byteFsProve (encMsg encView) (samp s)
      (Zk.Hiding.hNext k ρ.1 fun c => Zk.Hiding.assemble (dec c) (ρ.2 c)) (k + 1) (init s)).bind
    fun p => .pure (out p.1)

/-- The generic byte-level simulator: `progSim` of `hidingByteSimCodeGen` with `B` digests. -/
noncomputable def hidingByteSimGen {S : Type} (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type}
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (out : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) (B : ℕ) :
    S → ((Fin k → Digest) × ∀ c : (∀ j : Fin k, Ch j), Zk.Hiding.Core C (dec c)) ×
      (Fin B → Digest) → ByteArray × Log ByteAns :=
  progSim (hidingByteSimCodeGen C samp dec encView out init) B

/-- **Byte-level HVZK from the bad-challenge bound, generic**: `HidingByteHvzkFromBad` for every
statement, with the bad-challenge bound at the statement's challenge procedure and initial
state. -/
def HidingByteHvzkFromBadGen {S : Type} (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (out : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) : Prop :=
  Zk.Hiding.ShapeOk C → ∀ ε : ℝ, (∀ s, HidingByteBad C (samp s) dec encView (init s) ε) →
    ∀ Q2 : ℕ, LazyHvzk (fun (_ : S) t => Zk.Hiding.Honest C t)
      (hidingByteProveGen C samp dec encView out init)
      (hidingByteSimCodeGen C samp dec encView out init) Q2 ε

/-- **The closed-form bad-challenge bound, generic**: for every statement,
`HidingByteBad` with `algBad kOpen + rejBad nBase + chainBad nT`. -/
def BadBoundGen {S : Type} (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d) {Ch : ℕ → Type}
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray) (init : S → ChallengerState)
    (kOpen nBase nT : ℕ) : Prop :=
  ∀ s, HidingByteBad C (samp s) dec encView (init s) (algBad kOpen + rejBad nBase + chainBad nT)

/-- **Unpredictability of the programmed queries, generic**: `HidingByteUnpredictable` for the
generic prover and simulator. -/
def HidingByteUnpredictableGen {S : Type} (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (out : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) (B nT : ℕ) : Prop :=
  ProverUnpredictable (fun (_ : S) t => Zk.Hiding.Honest C t)
      (hidingByteProveGen C samp dec encView out init) (keyUnpred nT) ∧
    SimUnpredictable (fun (_ : S) t => Zk.Hiding.Honest C t)
      (hidingByteSimGen C samp dec encView out init B) (keyUnpred nT)

/-- **The generic composition.** For a relation `Rel` that implies `Honest C t`, the three
generic obligations bound the distance between the real and simulated games by `byteZkLoss`. -/
theorem byteZkGen_bound {S St : Type} (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    (Rel : S → (Fin C.w → GoldilocksField[X]) → Prop) [DecidableRel Rel]
    (hRel : ∀ s t, Rel s t → Zk.Hiding.Honest C t)
    {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (samp : S → (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (out : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → ByteArray)
    (init : S → ChallengerState) {B kOpen nBase nT : ℕ} (hC : Zk.Hiding.ShapeOk C)
    (hB : ∀ s ρ, (hidingByteSimCodeGen C samp dec encView out init s ρ).QueryBound B)
    (hzk : HidingByteHvzkFromBadGen C samp dec encView out init)
    (hbad : BadBoundGen C samp dec encView init kOpen nBase nT)
    (hU : HidingByteUnpredictableGen C samp dec encView out init B nT)
    (A1 : OracleComp ByteAns (S × (Fin C.w → GoldilocksField[X]) × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) {Q1 Q2 : ℕ}
    (hA1 : A1.QueryBound Q1) (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame Rel A1 A2 (hidingByteProveGen C samp dec encView out init) -
        simGame Rel A1 A2 (hidingByteSimGen C samp dec encView out init B)| ≤
      byteZkLoss kOpen nBase nT Q1 := by
  have h1 : 0 ≤ algBad kOpen := by unfold algBad; positivity
  have h2 : 0 ≤ rejBad nBase := by
    unfold rejBad
    exact mul_nonneg (Nat.cast_nonneg _) (ChallengerUniform.rejectProb_nonneg _)
  have h3 : 0 ≤ chainBad nT := by unfold chainBad; positivity
  have hδ : 0 ≤ keyUnpred nT := by unfold keyUnpred; positivity
  refine (nizk_progSim Rel A1 A2 (hidingByteProveGen C samp dec encView out init)
    (hidingByteSimCodeGen C samp dec encView out init) hA1 hA2 hB
    (lazyHvzk_mono hRel (hzk hC _ hbad Q2)) (proverUnpredictable_mono hRel hU.1)
    (simUnpredictable_mono hRel hU.2) (by linarith) hδ hδ).trans (le_of_eq ?_)
  unfold byteZkLoss
  ring

/-! ### The batch prover as an instance -/

theorem hidingByteProve_eq_gen (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type}
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (init : ChallengerState) :
    hidingByteProve C samp dec encView toBatch init =
      hidingByteProveGen C (fun _ : Unit => samp) dec encView
        (fun τ => Wire.encodeZkBatch (toBatch τ)) (fun _ => init) := rfl

theorem hidingByteSim_eq_gen (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type}
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (init : ChallengerState) (B : ℕ) :
    hidingByteSim C samp dec encView toBatch init B =
      hidingByteSimGen C (fun _ : Unit => samp) dec encView
        (fun τ => Wire.encodeZkBatch (toBatch τ)) (fun _ => init) B := rfl

theorem hidingByteHvzkFromBad_of_gen (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (init : ChallengerState)
    (h : HidingByteHvzkFromBadGen C (fun _ : Unit => samp) dec encView
      (fun τ => Wire.encodeZkBatch (toBatch τ)) (fun _ => init)) :
    HidingByteHvzkFromBad C samp dec encView toBatch init :=
  fun hC ε hbad Q2 => h hC ε (fun _ => hbad) Q2

theorem shippedBadBound_of_gen (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i)
    (grindFuel : ℕ) (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray) (key : Wire.ZkKey) (kOpen nBase nT : ℕ)
    (h : BadBoundGen C (fun _ : Unit => shippedSamp sched read grindFuel) dec encView
      (fun _ => v6ZkBatchInit key) kOpen nBase nT) :
    ShippedBadBound C sched read grindFuel dec encView key kOpen nBase nT :=
  h ()

theorem hidingByteUnpredictable_of_gen (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (samp : (i : ℕ) → ChallengerState → OracleComp ByteAns (Ch i × ChallengerState))
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toBatch : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkBatch)
    (init : ChallengerState) (B nT : ℕ)
    (h : HidingByteUnpredictableGen C (fun _ : Unit => samp) dec encView
      (fun τ => Wire.encodeZkBatch (toBatch τ)) (fun _ => init) B nT) :
    HidingByteUnpredictable C samp dec encView toBatch init B nT :=
  h

end Generic

/-! ## The single-proof transcript -/

section SingleTranscript

/-- The claims of a single proof. -/
abbrev Claims : Type := Array (Array Goldilocks)

/-- What is fixed with the circuit: the hiding key, its system, the activation bitmap and the log
trace heights of the proof. -/
structure SinglePublic where
  /-- The hiding key. -/
  key : Wire.ZkKey
  /-- The system of the key. -/
  sys : Stark.System Goldilocks Digest
  /-- The activation bitmap of the proof. -/
  active : Array Bool
  /-- The log trace heights of the proof. -/
  logDegrees : Array ℕ

/-- The part of the first message before the stage-1 commitment: the circuit sizes, the
activation bitmap and the fixed-trace commitment. -/
def singlePrefix (sys : Stark.System Goldilocks Digest) (active : Array Bool) :
    List (Observation Goldilocks GoldilocksExt3 Digest) :=
  Stark.shapeMessage sys ++ Stark.activeMessage active ++ Stark.fixedMessage sys

/-- The part of the first message after the stage-1 commitment: the log trace heights, then the
claims with their lengths. -/
def singleSuffix (logDegrees : Array ℕ) (claims : Claims) :
    List (Observation Goldilocks GoldilocksExt3 Digest) :=
  logDegrees.toList.map Stark.observeNat ++ Stark.claimsMessage claims

/-- The state of the single-proof challenger before the stage-1 commitment. -/
def singleInit (pub : SinglePublic) : ChallengerState :=
  challenger3V6ZkSingle.observeAll (v6ZkSingleInit pub.key) (singlePrefix pub.sys pub.active)

/-- The challenge procedure of the single proof: round `0` absorbs `singleSuffix` before it
samples; every round samples in the domain `v6ZkSingle`. -/
def singleSamp {Ch : ℕ → Type} (sched : ℕ → List SampleKind)
    (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ) (logDegrees : Array ℕ)
    (claims : Claims) (i : ℕ) (s : ChallengerState) :
    OracleComp ByteAns (Ch i × ChallengerState) :=
  shippedSampWith .v6ZkSingle sched read grindFuel i
    (if i = 0 then challenger3V6ZkSingle.observeAll s (singleSuffix logDegrees claims) else s)

/-- **The split of the first message.** For a proof with the fixed bitmap and heights, the state
of the single-proof verifier's challenger (against any `G`) after the first message is
`singleInit pub`, then the 32 bytes of the stage-1 commitment, then `singleSuffix`. -/
theorem observeAll_firstMessage_single (G : DomainSep.KeyedInput → Digest)
    (pub : SinglePublic) (p : Wire.ZkShardProof) (claims : Claims)
    (ha : p.active = pub.active) (hl : p.logDegrees = pub.logDegrees) :
    (zkChallengerOf .v6ZkSingle G).observeAll (v6ZkSingleInit pub.key)
        (Stark.firstMessage pub.sys p claims) =
      challenger3V6ZkSingle.observeAll ((singleInit pub).observeBytes p.stage1Commit.toBytes)
        (singleSuffix pub.logDegrees claims) := by
  have hfm : Stark.firstMessage pub.sys p claims = singlePrefix pub.sys pub.active ++
      ([.digest p.stage1Commit] ++ singleSuffix pub.logDegrees claims) := by
    simp only [Stark.firstMessage, singlePrefix, singleSuffix, ha, hl, List.append_assoc]
  have hobs : ∀ s obs, (zkChallengerOf .v6ZkSingle G).observeAll s obs =
      obs.foldl ChallengerState.observe3 s := fun _ _ => rfl
  have hobs' : ∀ s obs, challenger3V6ZkSingle.observeAll s obs =
      obs.foldl ChallengerState.observe3 s := fun _ _ => rfl
  simp only [hobs, hobs', singleInit, hfm, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

end SingleTranscript

/-! ## The single-proof prover and the statement -/

section Single

variable {d WR m k : ℕ}

/-- The relation of the single proof: the trace is honest and publishes the claims. -/
def singleRel (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    (claimsOf : (Fin C.w → GoldilocksField[X]) → Claims) :
    Claims → (Fin C.w → GoldilocksField[X]) → Prop :=
  fun cl t => Zk.Hiding.Honest C t ∧ claimsOf t = cl

/-- **The honest byte-level hiding single prover.** `hidingByteProveGen` from `singleInit pub`
with the challenge procedure `singleSamp` of the claims; the output is the `WireZkSingle`
encoding of the shard proof `toProof τ` of the transcript `τ`. -/
noncomputable def hidingByteProveSingle (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i)
    (grindFuel : ℕ) (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toProof : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkShardProof)
    (pub : SinglePublic) :
    Claims → (Fin C.w → GoldilocksField[X]) → (Fin k → Digest) × Zk.Hiding.Rand C WR →
      OracleComp ByteAns ByteArray :=
  hidingByteProveGen C (singleSamp sched read grindFuel pub.logDegrees) dec encView
    (fun τ => Wire.encodeZkSingle (toProof τ)) (fun _ => singleInit pub)

/-- The witness-free code of the single-proof simulator. -/
noncomputable def hidingByteSimCodeSingle (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i)
    (grindFuel : ℕ) (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toProof : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkShardProof)
    (pub : SinglePublic) :
    Claims → (Fin k → Digest) × (∀ c : (∀ j : Fin k, Ch j), Zk.Hiding.Core C (dec c)) →
      OracleComp ByteAns ByteArray :=
  hidingByteSimCodeGen C (singleSamp sched read grindFuel pub.logDegrees) dec encView
    (fun τ => Wire.encodeZkSingle (toProof τ)) (fun _ => singleInit pub)

/-- **The byte-level single-proof simulator**: it sees the claims and not the trace, draws the
digests of the commitments, a core sample for every challenge vector and `B` digests, and
outputs the proof bytes and the log it programs. -/
noncomputable def hidingByteSimSingle (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d)
    {Ch : ℕ → Type} (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i)
    (grindFuel : ℕ) (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toProof : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkShardProof)
    (pub : SinglePublic) (B : ℕ) :
    Claims → ((Fin k → Digest) × ∀ c : (∀ j : Fin k, Ch j), Zk.Hiding.Core C (dec c)) ×
      (Fin B → Digest) → ByteArray × Log ByteAns :=
  hidingByteSimGen C (singleSamp sched read grindFuel pub.logDegrees) dec encView
    (fun τ => Wire.encodeZkSingle (toProof τ)) (fun _ => singleInit pub) B

/-- **The loss of byte-level zero knowledge of the single proof**: the terms of the batch loss.
The first transcript query holds the uniform stage-1 commitment, every later one starts with a
fresh uniform digest, as in the batch transcript. -/
noncomputable def byteZkSingleLoss (kOpen nBase nT Q1 : ℕ) : ℝ := byteZkLoss kOpen nBase nT Q1

/-- **The closed-form bad-challenge bound at the single-proof challenger**, for every claims:
`BadBoundGen` at `singleSamp` and `singleInit pub`. The proof plan of `ShippedBadBound` applies,
with the domain `v6ZkSingle` and `singleSuffix` absorbed before the first hash. -/
def ShippedBadBoundSingle (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d) {Ch : ℕ → Type}
    (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ)
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray) (pub : SinglePublic)
    (kOpen nBase nT : ℕ) : Prop :=
  BadBoundGen C (singleSamp sched read grindFuel pub.logDegrees) dec encView
    (fun _ => singleInit pub) kOpen nBase nT

open Classical in
/-- **Byte-level zero knowledge of the hiding single proof.** Keyed BLAKE3 is the byte oracle
`ByteAns`. The statement is the claims, the witness a trace `t` with `Honest C t` and
`claimsOf t` the claims. The honest prover outputs the `WireZkSingle` bytes of the shard proof
`toProof τ`, whose algebraic part is `realView C (dec cs) t ρ` at the challenges `cs` the
single-proof verifier's challenger derives (from `v6ZkSingleInit pub.key`, absorbing the first
message, sampling in the domain `v6ZkSingle`); the simulator `hidingByteSimSingle` sees the
claims and not `t`, and outputs bytes and the log it programs. For every adversary whose first
phase makes `Q1` queries and whose second `Q2`, the real and simulated games differ by at most
`byteZkSingleLoss`:

`3/p² + kOpen/p³ + nBase · rejectProb 256 + nT² / 2²⁵⁶ + Q1 · 2 · (nT + 1) / 2²⁵⁶`. -/
def ByteLevelZkSingle (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d) {Ch : ℕ → Type}
    [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ)
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toProof : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkShardProof)
    (pub : SinglePublic) (claimsOf : (Fin C.w → GoldilocksField[X]) → Claims)
    (B kOpen nBase nT : ℕ) : Prop :=
  ∀ (St : Type) (A1 : OracleComp ByteAns (Claims × (Fin C.w → GoldilocksField[X]) × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (Q1 Q2 : ℕ),
    A1.QueryBound Q1 → (∀ st π, (A2 st π).QueryBound Q2) →
      |realGame (singleRel C claimsOf) A1 A2
          (hidingByteProveSingle C sched read grindFuel dec encView toProof pub) -
        simGame (singleRel C claimsOf) A1 A2
          (hidingByteSimSingle C sched read grindFuel dec encView toProof pub B)| ≤
        byteZkSingleLoss kOpen nBase nT Q1

open Classical in
/-- **`ByteLevelZkSingle` from its three obligations**: the generic byte-level HVZK from the
bad-challenge bound, the closed-form bad-challenge bound at the single-proof challenger, and the
generic unpredictability of the programmed queries, all at the single-proof prover. -/
theorem byteLevelZkSingle_of (C : Zk.Hiding.Circuit GoldilocksField Fp3Model d) {Ch : ℕ → Type}
    [∀ i, Fintype (Ch i)] [∀ i, DecidableEq (Ch i)]
    (sched : ℕ → List SampleKind) (read : (i : ℕ) → List Sample → Ch i) (grindFuel : ℕ)
    (dec : (∀ j : Fin k, Ch j) → Zk.Hiding.Chal C WR m)
    (encView : Zk.Hiding.View C WR m → ByteArray)
    (toProof : Transcript (Digest ⊕ Zk.Hiding.View C WR m) Ch (k + 1) → Wire.ZkShardProof)
    (pub : SinglePublic) (claimsOf : (Fin C.w → GoldilocksField[X]) → Claims)
    {B kOpen nBase nT : ℕ} (hC : Zk.Hiding.ShapeOk C)
    (hB : ∀ s ρ, (hidingByteSimCodeSingle C sched read grindFuel dec encView toProof pub s
      ρ).QueryBound B)
    (hzk : HidingByteHvzkFromBadGen C (singleSamp sched read grindFuel pub.logDegrees) dec
      encView (fun τ => Wire.encodeZkSingle (toProof τ)) (fun _ => singleInit pub))
    (hbad : ShippedBadBoundSingle C sched read grindFuel dec encView pub kOpen nBase nT)
    (hU : HidingByteUnpredictableGen C (singleSamp sched read grindFuel pub.logDegrees) dec
      encView (fun τ => Wire.encodeZkSingle (toProof τ)) (fun _ => singleInit pub) B nT) :
    ByteLevelZkSingle C sched read grindFuel dec encView toProof pub claimsOf B kOpen nBase
      nT := by
  intro St A1 A2 Q1 Q2 hA1 hA2
  exact byteZkGen_bound C (singleRel C claimsOf) (fun _ _ h => h.1) _ dec encView _ _ hC hB hzk
    hbad hU A1 A2 hA1 hA2

end Single

end Cryptix.CertiFRI.P3.ByteZk
