import CryptixProofs.CertiFRI.P3.ByteOracle
import CryptixProofs.CertiFRI.P3.ByteQueries
import CryptixProofs.CertiFRI.P3.ByteFailClosed
import CryptixProofs.CertiFRI.P3.ChallengerUniform
import CryptixProofs.CertiFRI.P3.GoldilocksExt3Soundness

/-!
# From the field-level ideal verifier to the byte-level verifier

The soundness theorems over `GoldilocksExt3` (`P3/GoldilocksExt3Soundness.lean`
and its successors) bound the probability that the ideal verifier
(`batchTensorPrunedSpongeAccepts`, `batchTensorMultiArityPrunedSpongeAccepts`)
accepts a bad attempt, for the verifier run with ideal primitives: Merkle
hashers and a sponge challenger answered by a random oracle on field-level
queries. The executable `v6` verifier hashes bytes with keyed BLAKE3. This file
states the link between the two and proves the parts of it that hold.

## The byte-level experiment

`P3/ByteOracle.lean` defines the byte-level verifiers, the executable
verifiers with every keyed BLAKE3 evaluation answered by an oracle
`G : DomainSep.KeyedInput → Digest`, and proves that at `G = keyedDigest`
they are the executable verifiers. Here:

* `byteExperiment verifyM adv attempt`: the adversary runs against the
  byte-level oracle, then the verifier, given as an oracle computation
  `verifyM`;
* `ComputesByteVerifier V N verifyM`: `verifyM` computes the byte-level
  verifier `V` against every oracle, with at most `N` queries;
* `exists_computesVerifyBatchBounded`,
  `exists_computesVerifyBatchMultiArityBounded`: such computations exist for
  the binary and the multi-arity verifier of batches of at most `S` shards,
  with `N = byteBatchQueries sys.fri.numQueries S` (`P3/ByteQueries.lean`).
  This bound is proved; it counts rejection sampling at its worst case and is
  larger than the number of sponge steps of the field-level experiment.

## What holds

* `HashCall.input_injective` (`P3/EncodingInjective.lean`): distinct hash
  calls of the byte-level verifier are distinct oracle queries.
* `ChallengerUniform.prob_ext3M_mem_le` (`P3/ChallengerUniform.lean`): over a
  fresh uniform word stream the sampled challenge lands in a set `S` with
  probability at most `|S| / p ^ 3`; the sampling adds no error.
* `FailClosed.verifyBatchOf_eq_strict` (`P3/ByteFailClosed.lean`): a failed
  sample makes the whole verifier reject.

## The leaf queries

The ideal model hashes a row of base elements as its values in `K`
(`inputHasher`) and a row of extension elements as the values in `K` of the
base coordinates of its entries (`friHasher`), which is what the byte-level
hashers do with bytes (`Encoding.baseHasherSep_flatten3`). So for every
byte-level oracle `G` one field-level oracle reproduces both byte-level hashers
(`induced_hashers`): the Merkle queries of the byte-level verifier are, up to an
injective relabelling, the Merkle queries of the ideal verifier.

## The remaining obligation

`ByteLinkObligation` and `ByteLinkObligationMultiArity` state the link as a
reduction: a computation of the byte-level verifier with the proved query
bound, and for every byte-level adversary with at most `Q` queries and every
property `E` of attempts, a field-level adversary with at most `Q' Q` queries
whose ideal experiment accepts an attempt with property `E` at least as often,
up to an additive `ε Q`. They are definitions, not theorems. The hybrid over the
hash chain of the transcript is proved from a transcript simulator
(`P3/ByteLinkHybrid.lean`, `byteLinkObligation_of_simulation`,
`byteLinkObligationMultiArity_of_simulation`); the simulator is not.
The byte-level soundness statements that follow from them are in
`P3/ByteLinkSoundness.lean`.
-/

namespace Cryptix.CertiFRI.P3.ByteLink

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle ByteQueries

/-! ## The field-level hashers are induced by a byte-level oracle -/

/-- **The byte-level hashers are the hashers of the ideal model.** For every
byte-level oracle `G` there is one field-level oracle whose input hasher and
folding-round hasher are the two byte-level hashers: the ideal model hashes a
row of extension elements as the row of the base coordinates of its entries
(`friHasher`), as `ext3HasherSep` does with bytes. The base field must be read
injectively in `K`. -/
theorem induced_hashers {K : Type} [Field K] {Msg : Type} {Chal : ℕ → Type}
    [∀ i, Inhabited (Chal i)] (m : FieldModel Goldilocks GoldilocksExt3 K)
    (hinj : Function.Injective m.base.toModel) (sep : DomainSep)
    (G : DomainSep.KeyedInput → Digest) :
    ∃ f : ∀ x : FSQuery Msg Chal (HashQuery K Digest), MerkleAnswer Msg Chal K Digest x,
      inputHasher m (hasherOf f) = baseHasherOf sep G ∧
        friHasher m (hasherOf f) = ext3HasherOf sep G := by
  classical
  have hmap : Function.Injective fun r : Array Goldilocks => r.map m.base.toModel := by
    intro r₁ r₂ h
    apply Array.ext_getElem?
    intro i
    have := congrArg (fun r : Array K => r[i]?) h
    simp only [Array.getElem?_map] at this
    cases h₁ : r₁[i]? <;> cases h₂ : r₂[i]? <;> simp_all [hinj.eq_iff]
  let rowOf : Array K → Array Goldilocks := Function.invFun fun r : Array Goldilocks =>
    r.map m.base.toModel
  have hrow : ∀ r : Array Goldilocks, rowOf (r.map m.base.toModel) = r :=
    Function.leftInverse_invFun hmap
  refine ⟨fun x => match x with
    | .chal (i := i) _ _ => (default : Chal i)
    | .other (.rows xs) => G ((HashCall.leaf (rowOf xs)).input sep)
    | .other (.node a b) => G ((HashCall.node a b).input sep), ?_, ?_⟩
  · refine merkleHasher_ext ?_ rfl
    funext row
    show G ((HashCall.leaf (rowOf (row.map m.base.toModel))).input sep) = _
    rw [hrow]
    rfl
  · refine merkleHasher_ext ?_ rfl
    funext row
    show G ((HashCall.leaf (rowOf ((flatten3 row).map m.base.toModel))).input sep) = _
    rw [hrow]
    rfl

/-! ## The byte-level experiment -/

/-- The byte-level experiment: the adversary runs against the byte-level
oracle and outputs `a`, then the verifier computation `verifyM` runs on
`attempt a` against the same oracle. -/
def byteExperiment {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
    (adv : OracleComp ByteAns A) (attempt : A → Att) : OracleComp ByteAns (A × Bool) :=
  adv.bind fun a => (verifyM (attempt a)).bind fun b => .pure (a, b)

/-- `verifyM` computes the byte-level verifier `V` against every oracle, with at
most `N` queries on every path. -/
structure ComputesByteVerifier {Att : Type} (V : (DomainSep.KeyedInput → Digest) → Att → Bool)
    (N : ℕ) (verifyM : Att → OracleComp ByteAns Bool) : Prop where
  /-- Against a total oracle `G` the computation returns the verdict of the
  byte-level verifier against `G`. -/
  run_eq : ∀ a G, (verifyM a).run G = V G a
  /-- The computation makes at most `N` queries. -/
  queryBound : ∀ a, (verifyM a).QueryBound N

theorem exists_computes {Att : Type} {V : (DomainSep.KeyedInput → Digest) → Att → Bool} {N : ℕ}
    (h : ∀ a, BQC (fun G => V G a) N) : ∃ verifyM, ComputesByteVerifier V N verifyM := by
  choose c hc hrun using h
  exact ⟨c, ⟨fun a G => hrun a G, hc⟩⟩

/-- **A computation of the binary byte-level verifier with the proved query
bound**, for batches of at most `S` shards. -/
theorem exists_computesVerifyBatchBounded (S : ℕ) (sep : DomainSep) (init : ChallengerState)
    (sys : System Goldilocks Digest) :
    ∃ verifyM, ComputesByteVerifier (fun G a => verifyBatchBoundedOf S sep G init sys a)
      (byteBatchQueries sys.fri.numQueries S) verifyM :=
  exists_computes fun a => qc_verifyBatchBoundedOf sep S init sys a

/-- **A computation of the multi-arity byte-level verifier with the proved
query bound**, for batches of at most `S` shards. -/
theorem exists_computesVerifyBatchMultiArityBounded (S : ℕ) (sep : DomainSep)
    (init : ChallengerState) (sys : System Goldilocks Digest) :
    ∃ verifyM, ComputesByteVerifier (fun G a => verifyBatchMultiArityBoundedOf S sep G init sys a)
      (byteBatchQueries sys.fri.numQueries S) verifyM :=
  exists_computes fun a => qc_verifyBatchMultiArityBoundedOf sep S init sys a

/-- Under `ComputesByteVerifier`, the outcome of the verifier step of the
byte-level experiment is the verdict of the byte-level verifier against any
oracle that agrees with the final log. -/
theorem byteExperiment_accepts {Att : Type} {V : (DomainSep.KeyedInput → Digest) → Att → Bool}
    {N : ℕ} {verifyM : Att → OracleComp ByteAns Bool} (hv : ComputesByteVerifier V N verifyM)
    {A : Type} (adv : OracleComp ByteAns A) (attempt : A → Att)
    {l l' : Log ByteAns} {out : A × Bool}
    (hout : Outcome (byteExperiment verifyM adv attempt) l out l')
    (G : DomainSep.KeyedInput → Digest) (hG : ∀ x y, l'.dlookup x = some y → G x = y) :
    out.2 = V G (attempt out.1) := by
  unfold byteExperiment at hout
  obtain ⟨a, l₁, _, h₂⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, h₃, h₄⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₄
  rw [← hv.run_eq]
  exact (h₃.run_eq hG).symm

theorem queryBound_byteExperiment {A Att : Type} {verifyM : Att → OracleComp ByteAns Bool}
    {N Q : ℕ} (hv : ∀ a, (verifyM a).QueryBound N) {adv : OracleComp ByteAns A}
    (hadv : adv.QueryBound Q) (attempt : A → Att) :
    (byteExperiment verifyM adv attempt).QueryBound (Q + N) :=
  (hadv.bind fun a => (hv (attempt a)).bind fun _ => queryBound_pure _ 0).mono (by omega)

/-! ## The remaining obligations -/

/-- **The link between the binary byte-level verifier and the field-level
verifier.**

There is a computation of the byte-level verifier of batches of at most
`B.shards` shards with at most `byteBatchQueries sys.fri.numQueries B.shards`
queries, and for every byte-level adversary with at most `Q` queries and every
property `E` of attempts there is a field-level adversary with at most `Q' Q`
queries such that the byte-level experiment accepts an attempt with property
`E` with at most the probability that the ideal experiment accepts one, plus
`ε Q`.

Expected shape of the parameters: `Q'` linear in `Q`, and `ε` a collision term
of the order of `(Q + N) ^ 2 / 2 ^ 256` for the byte inputs of the transcript
hash chain. The Merkle queries of the two verifiers agree up to a relabelling
(`induced_hashers`). -/
def ByteLinkObligation (sep : DomainSep) (init : ChallengerState) (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : Bounds) (fslots slots width : ℕ) (Q' : ℕ → ℕ)
    (ε : ℕ → ℝ) : Prop :=
  ∃ verifyM : BAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool,
    ComputesByteVerifier (fun G a => verifyBatchBoundedOf B.shards sep G init sys a)
      (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
    ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
      ∀ (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest)
        (E : BAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop),
        ∃ adv' : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
            width) A,
          adv'.QueryBound (Q' Q) ∧
          prob (fun out _ => out.2 = true ∧ E (attempt out.1))
              (byteExperiment verifyM adv attempt) [] ≤
            prob (fun out l =>
                (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                    width x,
                  (∀ x y, l.dlookup x = some y → f x = y) ∧
                    batchTensorPrunedSpongeAccepts s₀ GoldilocksExt3.starkModel sys f
                      (attempt out.1) = true) ∧
                  E (attempt out.1))
              (batchExperimentTensorStarkPrunedSponge s₀ GoldilocksExt3.starkModel sys B adv'
                attempt) [] + ε Q

/-- **The link between the multi-arity byte-level verifier and the field-level
verifier**: `ByteLinkObligation` for `verifyBatchMultiArityBoundedOf` and the
multi-arity ideal experiment, the verifier of the Endpoint 1 profiles. -/
def ByteLinkObligationMultiArity (sep : DomainSep) (init : ChallengerState) (s₀ : Digest)
    (sys : System Goldilocks Digest) (hcap : 0 < sys.fri.maxLogArity) (B : Bounds)
    (fslots slots width : ℕ) (Q' : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  ∃ verifyM : BAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool,
    ComputesByteVerifier (fun G a => verifyBatchMultiArityBoundedOf B.shards sep G init sys a)
      (byteBatchQueries sys.fri.numQueries B.shards) verifyM ∧
    ∀ (A : Type) (adv : OracleComp ByteAns A) (Q : ℕ), adv.QueryBound Q →
      ∀ (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest)
        (E : BAttemptPruned Goldilocks GoldilocksExt3 Digest → Prop),
        ∃ adv' : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
            width) A,
          adv'.QueryBound (Q' Q) ∧
          prob (fun out _ => out.2 = true ∧ E (attempt out.1))
              (byteExperiment verifyM adv attempt) [] ≤
            prob (fun out l =>
                (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                    width x,
                  (∀ x y, l.dlookup x = some y → f x = y) ∧
                    batchTensorMultiArityPrunedSpongeAccepts s₀ GoldilocksExt3.starkModel sys f
                      (attempt out.1) = true) ∧
                  E (attempt out.1))
              (batchExperimentTensorMultiStarkPrunedSponge s₀ GoldilocksExt3.starkModel sys hcap
                B adv' attempt) [] + ε Q

end Cryptix.CertiFRI.P3.ByteLink
