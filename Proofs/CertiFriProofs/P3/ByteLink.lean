import CertiFriProofs.P3.ByteOracle
import CertiFriProofs.P3.ByteQueries
import CertiFriProofs.P3.ByteFailClosed
import CertiFriProofs.P3.ChallengerUniform
import CertiFriProofs.P3.GoldilocksExt3Soundness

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

* `induced_hashers_collide`, `no_induced_hashers`: the ideal verifier hashes
  base rows and extension rows with one hasher on rows of the model field
  (`inputHasher m H`, `friHasher m H`), so a row of base elements and the same
  row embedded in the extension are one field-level query. The byte-level
  verifier hashes them at two distinct keyed inputs
  (`ByteOracle.leafInput_ne_flatten3_embed`). For an injective `G` no
  field-level oracle reproduces both byte-level hashers.
* Conversely the byte-level leaf of a cubic-extension row is the leaf of its
  base coordinates (`Encoding.baseHasherSep_flatten3`), and a base row of
  length `3 k` and an extension row of length `k` with the same coordinates
  are one byte-level query, which a field-level model with a row-kind tag
  keeps apart. So a tag on the field-level leaf query does not remove the
  mismatch either.
* `induced_hashers_flat`: if the field-level hasher of the folding rounds
  hashed the base coordinates of a row (`friHasherFlat`), as the code does,
  then for every byte-level oracle `G` one field-level oracle reproduces both
  byte-level hashers. This is the form of the ideal model the link needs.

## The remaining obligation

`ByteLinkObligation` and `ByteLinkObligationMultiArity` state the link as a
reduction: a computation of the byte-level verifier with the proved query
bound, and for every byte-level adversary with at most `Q` queries and every
property `E` of attempts, a field-level adversary with at most `Q' Q` queries
whose ideal experiment accepts an attempt with property `E` at least as often,
up to an additive `ε Q`. They are definitions, not theorems: the reduction
needs the ideal model of `induced_hashers_flat` and a hybrid over the hash
chain of the transcript (`P3/ByteTranscript.lean`). The byte-level soundness
statements that follow from them are in `P3/ByteLinkSoundness.lean`.
-/

namespace CertiFri.P3.ByteLink

open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open Encoding ByteOracle ByteQueries

/-! ## The field-level hashers are not induced by a byte-level oracle -/

/-- If one field-level oracle `f` reproduces both byte-level hashers, then `G`
gives the same digest to a row of base elements and to the same row embedded
in the extension. -/
theorem induced_hashers_collide {K : Type} [Field K] {Msg : Type} {Chal : ℕ → Type}
    (m : FieldModel Goldilocks GoldilocksExt3 K)
    (f : ∀ x : FSQuery Msg Chal (HashQuery K Digest), MerkleAnswer Msg Chal K Digest x)
    (sep : DomainSep) (G : DomainSep.KeyedInput → Digest)
    (h₁ : inputHasher m (hasherOf f) = baseHasherOf sep G)
    (h₂ : friHasher m (hasherOf f) = ext3HasherOf sep G) (row : Array Goldilocks) :
    G ((HashCall.leaf row).input sep) =
      G ((HashCall.leaf
        (flatten3 (row.map (ExtensionOps.embed (EF := GoldilocksExt3))))).input sep) := by
  have e₁ := congrArg (fun H => MerkleHasher.hashRows H row) h₁
  have e₂ := congrArg (fun H => MerkleHasher.hashRows H
    (row.map (ExtensionOps.embed (EF := GoldilocksExt3)))) h₂
  simp only [inputHasher, friHasher, hasherOf, baseHasherOf, ext3HasherOf] at e₁ e₂
  have hmap : (row.map (ExtensionOps.embed (EF := GoldilocksExt3))).map m.ext.toModel =
      row.map m.base.toModel := by
    rw [Array.map_map]
    congr 1
    funext a
    exact m.embed a
  rw [hmap] at e₂
  rw [← e₁, ← e₂]

/-- For an injective byte-level oracle, no field-level oracle reproduces both
byte-level hashers. -/
theorem no_induced_hashers {K : Type} [Field K] {Msg : Type} {Chal : ℕ → Type}
    (m : FieldModel Goldilocks GoldilocksExt3 K)
    (f : ∀ x : FSQuery Msg Chal (HashQuery K Digest), MerkleAnswer Msg Chal K Digest x)
    (sep : DomainSep) {G : DomainSep.KeyedInput → Digest} (hG : Function.Injective G) :
    ¬ (inputHasher m (hasherOf f) = baseHasherOf sep G ∧
        friHasher m (hasherOf f) = ext3HasherOf sep G) := by
  rintro ⟨h₁, h₂⟩
  have hrow : (#[Goldilocks.zero] : Array Goldilocks).size ≠ 0 := by decide
  exact leafInput_ne_flatten3_embed sep _ hrow
    (hG (induced_hashers_collide m f sep G h₁ h₂ #[Goldilocks.zero]))

/-! ## The ideal model the link needs -/

/-- The hasher of the folding rounds when the hash functions are `H` and a row
of extension elements is hashed as the row of its base coordinates, read in
`K`: what `ext3HasherSep` does with bytes. -/
def friHasherFlat {K : Type} [Field K] (m : FieldModel Goldilocks GoldilocksExt3 K)
    {D : Type} (H : MerkleHasher K D) : MerkleHasher GoldilocksExt3 D where
  hashRows xs := H.hashRows ((flatten3 xs).map m.base.toModel)
  compress := H.compress

/-- **With the folding-round leaves hashed as base coordinates, the hashers are
induced.** For every byte-level oracle `G` there is one field-level oracle whose
input hasher and flattened folding-round hasher are the two byte-level
hashers. The base field must be read injectively in `K`. -/
theorem induced_hashers_flat {K : Type} [Field K] {Msg : Type} {Chal : ℕ → Type}
    [∀ i, Inhabited (Chal i)] (m : FieldModel Goldilocks GoldilocksExt3 K)
    (hinj : Function.Injective m.base.toModel) (sep : DomainSep)
    (G : DomainSep.KeyedInput → Digest) :
    ∃ f : ∀ x : FSQuery Msg Chal (HashQuery K Digest), MerkleAnswer Msg Chal K Digest x,
      inputHasher m (hasherOf f) = baseHasherOf sep G ∧
        friHasherFlat m (hasherOf f) = ext3HasherOf sep G := by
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
hash chain. As the ideal model is stated, the leaf queries it merges and the
byte-level verifier keeps apart (`induced_hashers_collide`) are a further
obstacle; with the ideal model of `induced_hashers_flat` they are not. -/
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

end CertiFri.P3.ByteLink
