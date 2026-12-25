import CryptixProofs.CertiFRI.P3.ByteLink
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiFRI.Theory.Oracle.Collision

/-!
# The hash chain of the byte challenger

The field-level challenger answers a sponge query `(round, previous state,
message)`, where the message is a list of observations with their kinds. The
byte challenger (`Cryptix/CertiFRI/P3/Challenger.lean`) instead hashes its input
buffer: the previous digest followed by the bytes of what was observed since,
with no round index and nothing to delimit the observations, and it rehashes
the digest alone when a round needs more than 31 bytes. This file proves the
deterministic and probabilistic parts of relating the two.

## The input of a hash

* `observeAll_input`: from a state whose input buffer is a digest `d`,
  absorbing a nonempty list `m` of observations leaves the input buffer
  `d ++ obs3ListBytes m` and an empty output buffer, so the next sample hashes
  exactly that.
* `obs3ListBytes_append_inj`: the encoding of observations is prefix-free once
  the kinds are fixed: equal bytes and equal kinds give equal lists and equal
  remainders.
* `stepInput_injective`: the input `d ++ obs3ListBytes m` of a hash determines
  `d` and, for a fixed sequence of kinds, `m`.

## Chains

`ByteChain l init steps d`: the log `l` of the byte-level oracle holds a chain
of transcript hashes from the initial input buffer `init` along the
observation lists `steps` (one per hash; a rehash absorbs the empty list),
ending with the digest `d`.

* `ByteChain.unique`: in a log without a collision of digests, two chains with
  the same number of steps, the same kinds of observations at each step and
  the same final digest are equal. So the byte-level transcript is a function
  of its final state, as the field-level transcript is of the sponge state
  (`spongeSupports_unique_transcript`).
* `prob_byteExperiment_logCollision_le`: a byte-level experiment with at most
  `N` queries ends with a collision of digests with probability at most
  `N (N - 1) / 2 ^ 257` (stated as `(1 / 2 ^ 256) N (N - 1) / 2`), by
  `prob_logCollision_le`.

## Kinds

The uniqueness needs the kinds of the observations of each step to agree.
`batchFirstMessage_kinds`, `claimsMessage_kinds`, `secondMessage_kinds`,
`finalMessage_kinds` and `finalMessageMulti_kinds` give the kinds of the messages of the STARK and FRI
transcripts as functions of sizes the key and the shape fix, and of the sizes
of the arrays of the proof. The batch preamble is self-delimiting except for
the activation bitmaps, whose length the shape check fixes to the number of
circuits (`batchFirstMessage_kinds`).

`obs3ListBytes_base_ext_eq_digest` (`P3/EncodingInjective.lean`) shows that the
kinds cannot be dropped. Together with `ByteChain.unique` and the collision
bound this is the deterministic core of the hybrid the link
(`ByteLinkObligation`) needs; the hybrid is proved from a transcript simulator
(`P3/ByteLinkHybrid.lean`), which is not.
-/

namespace Cryptix.CertiFRI.P3.ByteTranscript

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle ByteLink

/-! ## The input of a hash -/

theorem obs3ListBytes_append (l₁ l₂ : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    obs3ListBytes (l₁ ++ l₂) = obs3ListBytes l₁ ++ obs3ListBytes l₂ := by
  induction l₁ with
  | nil => simp [obs3ListBytes, ByteArray.empty_append]
  | cons o l ih => simp [obs3ListBytes, ih, ByteArray.append_assoc]

theorem obs3ListBytes_size :
    ∀ l : List (Observation Goldilocks GoldilocksExt3 Digest),
      (obs3ListBytes l).size = (l.map obs3Width).sum
  | [] => rfl
  | o :: l => by
    simp only [obs3ListBytes, ByteArray.size_append, obs3Bytes_size, obs3ListBytes_size l,
      List.map_cons, List.sum_cons]

theorem obs3Width_eq_of_kind {o₁ o₂ : Observation Goldilocks GoldilocksExt3 Digest}
    (h : obs3Kind o₁ = obs3Kind o₂) : obs3Width o₁ = obs3Width o₂ :=
  obs3Width_eq_iff.mpr h

theorem sum_widths_eq_of_kinds :
    ∀ {l₁ l₂ : List (Observation Goldilocks GoldilocksExt3 Digest)},
      l₁.map obs3Kind = l₂.map obs3Kind → (l₁.map obs3Width).sum = (l₂.map obs3Width).sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | o₁ :: l₁, o₂ :: l₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.map_cons, List.sum_cons]
    rw [obs3Width_eq_of_kind h.1, sum_widths_eq_of_kinds h.2]

theorem byteArray_append_inj {a₁ a₂ b₁ b₂ : ByteArray} (h : a₁ ++ b₁ = a₂ ++ b₂)
    (hs : a₁.size = a₂.size) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hl := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at hl
  obtain ⟨h₁, h₂⟩ := List.append_inj hl (by simp only [Array.length_toList]; exact hs)
  exact ⟨bytes_eq_of_toList h₁, bytes_eq_of_toList h₂⟩

/-- **The encoding of observations is prefix-free for fixed kinds.** -/
theorem obs3ListBytes_append_inj {l₁ l₂ : List (Observation Goldilocks GoldilocksExt3 Digest)}
    {r₁ r₂ : ByteArray} (hk : l₁.map obs3Kind = l₂.map obs3Kind)
    (h : obs3ListBytes l₁ ++ r₁ = obs3ListBytes l₂ ++ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have hs : (obs3ListBytes l₁).size = (obs3ListBytes l₂).size := by
    rw [obs3ListBytes_size, obs3ListBytes_size, sum_widths_eq_of_kinds hk]
  obtain ⟨h₁, h₂⟩ := byteArray_append_inj h hs
  exact ⟨obs3ListBytes_injective hk h₁, h₂⟩

/-- **The input of a hash step determines the previous digest and, for fixed
kinds, the observations.** -/
theorem stepInput_injective {d₁ d₂ : Digest}
    {m₁ m₂ : List (Observation Goldilocks GoldilocksExt3 Digest)}
    (hk : m₁.map obs3Kind = m₂.map obs3Kind)
    (h : d₁.toBytes ++ obs3ListBytes m₁ = d₂.toBytes ++ obs3ListBytes m₂) : d₁ = d₂ ∧ m₁ = m₂ := by
  obtain ⟨h₁, h₂⟩ := byteArray_append_inj h (by rw [digest_toBytes_size, digest_toBytes_size])
  exact ⟨DomainSep.digest_toBytes_injective h₁, obs3ListBytes_injective hk h₂⟩

/-- Absorbing a nonempty list of observations appends their bytes to the input
buffer and empties the output buffer, whatever the hash. -/
theorem observeAll_input (hash : ByteArray → ByteArray) (s : ChallengerState)
    {m : List (Observation Goldilocks GoldilocksExt3 Digest)} (hm : m ≠ []) :
    ((challenger3With hash).observeAll s m).input = s.input ++ obs3ListBytes m ∧
      ((challenger3With hash).observeAll s m).output = [] := by
  obtain ⟨o, l, rfl⟩ := List.exists_cons_of_ne_nil hm
  rw [observeAll3_eq]
  exact ⟨rfl, rfl⟩

/-! ## Chains of transcript hashes -/

/-- The keyed input of a transcript hash of `bytes`. -/
abbrev tInput (sep : DomainSep) (bytes : ByteArray) : DomainSep.KeyedInput :=
  (HashCall.transcript bytes).input sep

/-- The log `l` holds a chain of transcript hashes from the input buffer `init`
along the observation lists `steps`, ending with the digest `d`: the first
hash takes `init` followed by the first list, and each later hash the previous
digest followed by the next list. -/
inductive ByteChain (sep : DomainSep) (l : Log ByteAns) (init : ByteArray) :
    List (List (Observation Goldilocks GoldilocksExt3 Digest)) → Digest → Prop
  | first {m : List (Observation Goldilocks GoldilocksExt3 Digest)} {d : Digest} :
      (⟨tInput sep (init ++ obs3ListBytes m), d⟩ : Sigma ByteAns) ∈ l → ByteChain sep l init [m] d
  | next {steps : List (List (Observation Goldilocks GoldilocksExt3 Digest))}
      {m : List (Observation Goldilocks GoldilocksExt3 Digest)} {d d' : Digest} :
      ByteChain sep l init steps d →
      (⟨tInput sep (d.toBytes ++ obs3ListBytes m), d'⟩ : Sigma ByteAns) ∈ l →
      ByteChain sep l init (steps ++ [m]) d'

/-- The collision of digests in a log of the byte-level oracle: two entries
with different queries and the same answer. -/
def DigestCollision (l : Log ByteAns) : Prop :=
  LogCollision (fun _ (d : Digest) => some d) l

theorem tInput_inj {sep : DomainSep} {a b : ByteArray} (h : tInput sep a = tInput sep b) : a = b :=
  congrArg DomainSep.KeyedInput.payload h

theorem ByteChain.length_pos {sep : DomainSep} {l : Log ByteAns} {init : ByteArray}
    {steps : List (List (Observation Goldilocks GoldilocksExt3 Digest))} {d : Digest}
    (h : ByteChain sep l init steps d) : 0 < steps.length := by
  cases h <;> simp

/-- **Chains are unique in a log without a collision of digests.** Two chains
with the same number of steps, observations of the same kinds at each step,
and the same final digest have the same steps. -/
theorem ByteChain.unique {sep : DomainSep} {l : Log ByteAns} {init : ByteArray}
    (hl : ¬ DigestCollision l) :
    ∀ {steps₁ steps₂ : List (List (Observation Goldilocks GoldilocksExt3 Digest))} {d : Digest},
      ByteChain sep l init steps₁ d → ByteChain sep l init steps₂ d →
      steps₁.map (List.map obs3Kind) = steps₂.map (List.map obs3Kind) → steps₁ = steps₂ := by
  intro steps₁ steps₂ d h₁ h₂ hk
  induction h₁ generalizing steps₂ with
  | @first m₁ d hmem₁ =>
    cases h₂ with
    | @first m₂ _ hmem₂ =>
      have hq := eq_of_not_logCollision hl hmem₁ hmem₂ (z := d) rfl rfl
      have hb := tInput_inj hq
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hk
      have := (byteArray_append_inj (a₁ := init) (a₂ := init) hb rfl).2
      rw [obs3ListBytes_injective hk this]
    | @next steps m₂ e _ hc _ =>
      have := hc.length_pos
      have hlen := congrArg List.length hk
      simp only [List.length_map, List.length_cons, List.length_nil, List.length_append] at hlen
      omega
  | @next steps₁ m₁ e₁ d hc₁ hmem₁ ih =>
    cases h₂ with
    | @first m₂ _ hmem₂ =>
      have := hc₁.length_pos
      have hlen := congrArg List.length hk
      simp only [List.length_map, List.length_cons, List.length_nil, List.length_append] at hlen
      omega
    | @next steps₂ m₂ e₂ _ hc₂ hmem₂ =>
      have hq := eq_of_not_logCollision hl hmem₁ hmem₂ (z := d) rfl rfl
      have hb := tInput_inj hq
      rw [List.map_append, List.map_append] at hk
      have hlen : (steps₁.map (List.map obs3Kind)).length = (steps₂.map (List.map obs3Kind)).length := by
        have := congrArg List.length hk
        simp only [List.length_append, List.length_map, List.length_singleton] at this
        simp only [List.length_map]
        omega
      obtain ⟨hk₁, hk₂⟩ := List.append_inj hk hlen
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hk₂
      obtain ⟨rfl, rfl⟩ := stepInput_injective hk₂ hb
      rw [ih hc₂ hk₁]

/-! ## The probability of a collision -/

theorem fractionLE_digest (x : DomainSep.KeyedInput) (z : Digest) :
    FractionLE (fun y : ByteAns x => (some y : Option Digest) = some z) (1 / 2 ^ 256) := by
  have := FractionLE.of_injective (β := Digest) (Option.some_injective Digest) (some z)
  rwa [card_digest, Nat.cast_pow, Nat.cast_ofNat] at this

/-- **Collisions of digests.** A computation against the byte-level oracle with
at most `N` queries ends with a collision of digests with probability at most
`N (N - 1) / 2 ^ 257`. -/
theorem prob_digestCollision_le {α : Type} {c : OracleComp ByteAns α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => DigestCollision l) c [] ≤ 1 / 2 ^ 256 * N * (N - 1) / 2 :=
  prob_logCollision_le (obs := fun _ (d : Digest) => some d) (κ := 1 / 2 ^ 256)
    (by positivity) (fun x z => fractionLE_digest x z) hc

/-- **Collisions in the byte-level experiment.** With an adversary of at most
`Q` queries and a verifier computation of at most `N` queries, the
experiment ends with a collision of digests with probability at most
`(Q + N) (Q + N - 1) / 2 ^ 257`. -/
theorem prob_byteExperiment_digestCollision_le {A Att : Type}
    {verifyM : Att → OracleComp ByteAns Bool} {N Q : ℕ} (hv : ∀ a, (verifyM a).QueryBound N)
    {adv : OracleComp ByteAns A} (hadv : adv.QueryBound Q) (attempt : A → Att) :
    prob (fun _ l => DigestCollision l) (byteExperiment verifyM adv attempt) [] ≤
      1 / 2 ^ 256 * ((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) / 2 :=
  prob_digestCollision_le (queryBound_byteExperiment hv hadv attempt)

/-! ## The kinds of the transcript messages -/

section Kinds

/-- The kinds of `observeNat`: a base element. -/
@[simp] theorem obs3Kind_observeNat (n : ℕ) :
    obs3Kind (observeNat (F := Goldilocks) (EF := GoldilocksExt3) (D := Digest) n) = 0 := rfl

/-- The kinds of the claims message: a base element for the count, then for
each claim a base element for its length and one per element. -/
theorem claimsMessage_kinds (claims : Array (Array Goldilocks)) :
    (claimsMessage (EF := GoldilocksExt3) (D := Digest) claims).map obs3Kind =
      0 :: claims.toList.flatMap (fun c => 0 :: List.replicate c.size 0) := by
  simp [claimsMessage, obs3Kind, Function.comp_def, List.map_flatMap, observeNat, List.map_const']

/-- **The kinds of the first message of the batch verifier** are fixed by the
key and the sizes of the preamble: the shape and the fixed commitment of the
system, the number of headers and, per header, its bitmap, its commitment, its
heights and its claims, then the messages with their lengths. -/
theorem batchFirstMessage_kinds (sys : System Goldilocks Digest)
    (pre : BatchPreamble Goldilocks Digest) :
    (batchFirstMessage (EF := GoldilocksExt3) sys pre).map obs3Kind =
      (shapeMessage (EF := GoldilocksExt3) sys).map obs3Kind
        ++ (fixedMessage (EF := GoldilocksExt3) sys).map obs3Kind
        ++ 0 :: pre.headers.toList.flatMap (fun h =>
          List.replicate h.active.size 0 ++ [2]
            ++ 0 :: List.replicate h.logDegrees.size 0
            ++ 0 :: h.claims.toList.flatMap (fun c => 0 :: List.replicate c.size 0))
        ++ 0 :: pre.messages.toList.flatMap (fun m =>
          0 :: List.replicate m.args.size 0 ++ [0]) := by
  simp [batchFirstMessage, activeMessage, claimsMessage, obs3Kind, Function.comp_def,
    List.map_flatMap, observeNat, List.map_const']

/-- The kinds of the message between the lookup challenges and the constraint
challenge: a digest, then one extension element per intermediate sum. -/
theorem secondMessage_kinds {InputProof CommitProof : Type}
    (proof : Proof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    (secondMessage proof).map obs3Kind =
      2 :: List.replicate proof.intermediateAccumulators.size 1 := by
  unfold secondMessage
  simp [obs3Kind, Function.comp_def, List.map_const']

/-- The kinds of the final message of binary FRI: one extension element per
coefficient, then one base element per round. -/
theorem finalMessage_kinds (rounds : ℕ) (finalPoly : Array GoldilocksExt3) :
    (Fri.finalMessage (F := Goldilocks) (D := Digest) rounds finalPoly).map obs3Kind =
      List.replicate finalPoly.size 1 ++ List.replicate rounds 0 := by
  unfold Fri.finalMessage
  simp [obs3Kind, Function.comp_def, List.map_const', List.map_replicate]

/-- The kinds of the final message of multi-arity FRI: one extension element
per coefficient, then one base element per round. -/
theorem finalMessageMulti_kinds (arities : List ℕ) (finalPoly : Array GoldilocksExt3) :
    (Fri.finalMessageMulti (F := Goldilocks) (D := Digest) arities finalPoly).map obs3Kind =
      List.replicate finalPoly.size 1 ++ List.replicate arities.length 0 := by
  unfold Fri.finalMessageMulti
  simp [obs3Kind, Function.comp_def, List.map_const']

end Kinds

end Cryptix.CertiFRI.P3.ByteTranscript
