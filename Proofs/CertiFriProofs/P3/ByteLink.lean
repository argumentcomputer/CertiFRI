import CertiFriProofs.P3.ByteOracle
import CertiFriProofs.P3.ChallengerUniform
import CertiFriProofs.P3.GoldilocksExt3Soundness

/-!
# From the field-level ideal verifier to the byte-level verifier

The soundness theorems over `GoldilocksExt3` (`P3/GoldilocksExt3Soundness.lean`)
bound the probability that `batchTensorPrunedSpongeAccepts` accepts a bad
attempt, for the verifier run with ideal primitives: Merkle hashers and a
sponge challenger answered by a random oracle on field-level queries. The
executable `v6` verifier hashes bytes with keyed BLAKE3. This file states the
link between the two and proves the parts of it that hold as stated.

## The byte-level experiment

`P3/ByteOracle.lean` defines `ByteOracle.verifyBatchOf sep G init sys`, the
executable verifier with every keyed BLAKE3 evaluation answered by an oracle
`G` on keyed inputs, and proves that at `G = keyedDigest` it is the executable
verifier. Here:

* `byteExperiment verifyM adv attempt`: the adversary runs against the
  byte-level oracle, then the verifier, given as an oracle computation
  `verifyM`;
* `ComputesVerifyBatch sep init sys N verifyM`: `verifyM` computes
  `verifyBatchOf sep · init sys` against every oracle, with at most `N`
  queries.

## What holds

* `HashCall.input_injective` (`P3/EncodingInjective.lean`): distinct hash
  calls of the byte-level verifier are distinct oracle queries.
* `ChallengerUniform.prob_ext3M_mem_le` (`P3/ChallengerUniform.lean`): over a
  fresh uniform word stream the sampled challenge lands in a set `S` with
  probability at most `|S| / p ^ 3`; the sampling adds no error.

## What does not hold as the ideal model is stated

* `induced_hashers_collide`, `no_induced_hashers`: the ideal verifier hashes
  base rows and extension rows with one hasher on rows of the model field
  (`inputHasher m H`, `friHasher m H`), so a row of base elements and the same
  row embedded in the extension are one field-level query. The byte-level
  verifier hashes them at two distinct keyed inputs
  (`ByteOracle.leafInput_ne_flatten3_embed`). Hence no field-level oracle
  reproduces both byte-level hashers unless `G` collides on those inputs; for
  an injective `G` none does. The field-level oracle induced by `G` is not a
  composition of `G` with an injective encoding of the field-level queries,
  and the link needs an ideal model whose leaf queries record the kind of
  row, or an argument that the verifier never asks both queries of such a
  pair.
* Conversely the byte-level leaf of a cubic-extension row is the leaf of its
  base coordinates (`Encoding.baseHasherSep_flatten3`), which the ideal model
  keeps apart.
* The transcript: a challenge of the ideal sponge is one fresh answer to the
  round index, the previous state and the message. The byte-level challenger
  hashes the previous digest followed by the undelimited bytes of the
  observations, with no round index, and squeezes more than one digest per
  round when it needs more than 32 bytes. The induced field-level answer is
  uniform only outside the event that two of these byte inputs coincide, an
  event of probability of the order of `N ^ 2 / 2 ^ 256` that the link has to
  charge.

## The remaining obligation

`ByteLinkObligation` states the link as a reduction: there is a byte-level
verifier computation with at most `B.shards * shardQueriesPrunedSponge sys B 32`
queries, and every byte-level adversary has a field-level adversary whose
ideal experiment accepts the same attempts at least as often, up to an
additive `ε`. With it, the field-level soundness theorems bound the byte-level
experiment.
-/

namespace CertiFri.P3.ByteLink

open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open Encoding ByteOracle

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

/-! ## The byte-level experiment and the remaining obligation -/

/-- The byte-level experiment: the adversary runs against the byte-level
oracle and outputs `a`, then the verifier computation `verifyM` runs on
`attempt a` against the same oracle. -/
def byteExperiment {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
    (adv : OracleComp ByteAns A) (attempt : A → Att) : OracleComp ByteAns (A × Bool) :=
  adv.bind fun a => (verifyM (attempt a)).bind fun b => .pure (a, b)

/-- `verifyM` computes the byte-level verifier `verifyBatchOf sep · init sys`
against every oracle, with at most `N` queries on every path. -/
structure ComputesVerifyBatch (sep : DomainSep) (init : ChallengerState)
    (sys : System Goldilocks Digest) (N : ℕ)
    (verifyM : BAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool) :
    Prop where
  /-- Against a total oracle `G` the computation returns the verdict of the
  byte-level verifier against `G`. -/
  run_eq : ∀ a G, (verifyM a).run G = verifyBatchOf sep G init sys a
  /-- The computation makes at most `N` queries. -/
  queryBound : ∀ a, (verifyM a).QueryBound N

/-- **The remaining obligation of the link between the byte-level and the
field-level verifier.**

There is a computation of the byte-level verifier with at most
`B.shards * shardQueriesPrunedSponge sys B 32` queries, and for every
byte-level adversary with at most `Q` queries and every property `E` of
attempts there is a field-level adversary with at most `Q' Q` queries such
that the byte-level experiment accepts an attempt with property `E` with at
most the probability that the ideal experiment accepts one, plus `ε Q`.

Expected shape of the parameters: `Q'` linear in `Q`, and `ε` a collision term
of the order of `(Q + N) ^ 2 / 2 ^ 256` for the byte inputs of the transcript
hash chain. As the ideal model is stated, the obligation also has to absorb the
leaf queries that the field-level model merges and the byte-level verifier
keeps apart (`induced_hashers_collide`). -/
def ByteLinkObligation (sep : DomainSep) (init : ChallengerState) (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : Bounds) (fslots slots width : ℕ) (Q' : ℕ → ℕ)
    (ε : ℕ → ℝ) : Prop :=
  ∃ verifyM : BAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool,
    ComputesVerifyBatch sep init sys (B.shards * shardQueriesPrunedSponge sys B 32) verifyM ∧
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

/-- Under `ComputesVerifyBatch`, the outcome of the verifier step of the
byte-level experiment is the verdict of the byte-level verifier against any
oracle that agrees with the final log. -/
theorem byteExperiment_accepts {sep : DomainSep} {init : ChallengerState}
    {sys : System Goldilocks Digest} {N : ℕ}
    {verifyM : BAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hv : ComputesVerifyBatch sep init sys N verifyM) {A : Type} (adv : OracleComp ByteAns A)
    (attempt : A → BAttemptPruned Goldilocks GoldilocksExt3 Digest)
    {l l' : Log ByteAns} {out : A × Bool}
    (hout : Outcome (byteExperiment verifyM adv attempt) l out l')
    (G : DomainSep.KeyedInput → Digest) (hG : ∀ x y, l'.dlookup x = some y → G x = y) :
    out.2 = verifyBatchOf sep G init sys (attempt out.1) := by
  unfold byteExperiment at hout
  obtain ⟨a, l₁, _, h₂⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, h₃, h₄⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₄
  rw [← hv.run_eq]
  exact (h₃.run_eq hG).symm

end CertiFri.P3.ByteLink
