import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Cryptix.CertiFRI.P3.Challenger
import CryptixProofs.CertiFRI.P3.EncodingInjective

/-!
# Rejection sampling of Goldilocks elements: counting

The challenger samples a base element by rejection
(`ChallengerState.sampleBaseWith`): it reads up to `n` machine words and
returns the first that is below the order `p = 2^64 - 2^32 + 1`, or fails.
This file isolates the facts about words and fuel that make this sampling
exact; the probabilities against a random oracle are in
`P3/ChallengerUniform.lean`.

* `card_uint64`, `card_canonical`, `card_noncanonical`, `card_preimage`: of the
  `2 ^ 64` words, exactly `p` are canonical and `2 ^ 32 - 1` are rejected, and
  each element has exactly one canonical word. The statements hold for any
  `Fintype UInt64` instance.
* `sampleBaseWith_fst`: from a state that is not exhausted, `sampleBaseWith`
  returns the first canonical word among the next `n` words of the challenger
  (`firstCanonical (wordStream hash n s)`); from an exhausted state it fails
  (`sampleBaseWith_of_exhausted`). Sampling a word never sets `exhausted`
  (`sampleWord_exhausted`), but a sample that hashes clears the flag
  (`sampleByte_exhausted_of_hash`).
* `acceptProb n` and `rejectProb n`: the probabilities, for independent
  uniform words, that rejection sampling with fuel `n` returns a given element
  and that it fails. `order_mul_acceptProb_add`: `p · acceptProb n +
  rejectProb n = 1`, so conditional on success the element is exactly
  uniform; `acceptProb_le`: no element is returned with probability above
  `1 / p`; `rejectProb_eq`: the failure probability is
  `((2 ^ 32 - 1) / 2 ^ 64) ^ n`, below `2 ^ (-8192)` at the shipped fuel
  (`rejectProb_rejectionFuel_lt`).
-/

namespace Cryptix.CertiFRI.P3.ChallengerUniform

open Goldilocks

-- The audited signatures quantify over every finite enumeration of UInt64.
-- Keep that binder on these declarations, including where a default exists.
set_option linter.concreteInstances false in
/-- The words that are not canonical. -/
def noncanonical [Fintype UInt64] : Finset UInt64 :=
  Finset.univ.filter fun w => order ≤ w.toNat

theorem order_add : order + (2 ^ 32 - 1) = 2 ^ 64 := by decide

set_option linter.concreteInstances false in
theorem card_uint64 [Fintype UInt64] : Fintype.card UInt64 = 2 ^ 64 := by
  rw [← Finset.card_univ]
  rw [Finset.card_nbij' (s := Finset.univ) (t := Finset.range (2 ^ 64)) UInt64.toNat UInt64.ofNat
    (fun w _ => Finset.mem_range.mpr w.toNat_lt) (fun _ _ => Finset.mem_univ _)
    (fun w _ => UInt64.ofNat_toNat)
    (fun n hn => UInt64.toNat_ofNat_of_lt' (Finset.mem_range.mp hn))]
  exact Finset.card_range _

set_option linter.concreteInstances false in
/-- Among the `2 ^ 64` words, `2 ^ 32 - 1` are at least the order. -/
theorem card_noncanonical [Fintype UInt64] : (noncanonical).card = 2 ^ 32 - 1 := by
  unfold noncanonical
  rw [Finset.card_nbij' (t := Finset.Ico order (2 ^ 64)) UInt64.toNat UInt64.ofNat
    (fun w hw => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hw).2, w.toNat_lt⟩)
    (fun n hn => by
      have h := Finset.mem_Ico.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [UInt64.toNat_ofNat_of_lt' h.2]
      exact h.1)
    (fun w _ => UInt64.ofNat_toNat)
    (fun n hn => UInt64.toNat_ofNat_of_lt' (Finset.mem_Ico.mp hn).2)]
  rw [Nat.card_Ico]
  decide

set_option linter.concreteInstances false in
/-- Among the `2 ^ 64` words, `p` are canonical. -/
theorem card_canonical [Fintype UInt64] :
    (Finset.univ.filter fun w : UInt64 => (ofCanonical? w).isSome).card = order := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset UInt64)) (fun w : UInt64 => (ofCanonical? w).isSome)
  have hnone : (Finset.univ.filter fun w : UInt64 => ¬ (ofCanonical? w).isSome) = noncanonical := by
    unfold noncanonical
    apply Finset.filter_congr
    intro w _
    rw [Option.not_isSome_iff_eq_none, Goldilocks.ofCanonical?_eq_none_iff]
  rw [hnone, card_noncanonical, Finset.card_univ, card_uint64] at hsplit
  have := order_add
  omega

set_option linter.concreteInstances false in
/-- Each element has exactly one canonical word. -/
theorem card_preimage [Fintype UInt64] (a : Goldilocks) :
    (Finset.univ.filter fun w : UInt64 => ofCanonical? w = some a).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨a.val, ?_⟩
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Goldilocks.ofCanonical?_eq_some_iff]
  exact eq_comm

/-! ## Rejection sampling over a word stream -/

/-- The element rejection sampling returns from a list of words: the first
canonical word, if any. -/
def firstCanonical : List UInt64 → Option Goldilocks
  | [] => none
  | w :: ws =>
    match ofCanonical? w with
    | some a => some a
    | none => firstCanonical ws

/-- The words the challenger samples from a state, `n` of them, one after
the other. -/
def wordStream (hash : ByteArray → ByteArray) : Nat → ChallengerState → List UInt64
  | 0, _ => []
  | n + 1, s => (ChallengerState.sampleWord hash s).1 ::
      wordStream hash n (ChallengerState.sampleWord hash s).2

theorem sampleByte_exhausted (hash : ByteArray → ByteArray) {s : ChallengerState}
    (hs : s.exhausted = false) : (ChallengerState.sampleByte hash s).2.exhausted = false := by
  unfold ChallengerState.sampleByte
  split
  · exact hs
  · dsimp only
    split <;> rfl

/-- A sample that has to hash leaves a state that is not exhausted, whatever
the state before: the flag `exhausted` is not sticky across a hash. A failed
`sampleExt3` therefore makes the verifier reject only if `Challenger.ok` is
checked (as `Challenger.checkWitness` does) before the next `sampleBits`. -/
theorem sampleByte_exhausted_of_hash (hash : ByteArray → ByteArray) {s : ChallengerState}
    (hs : s.output = []) : (ChallengerState.sampleByte hash s).2.exhausted = false := by
  unfold ChallengerState.sampleByte
  rw [hs]
  dsimp only
  split <;> rfl

theorem sampleBytes_exhausted (hash : ByteArray → ByteArray) :
    ∀ (count : Nat) (shift acc : UInt64) {s : ChallengerState}, s.exhausted = false →
      (ChallengerState.sampleBytes hash count shift acc s).2.exhausted = false
  | 0, _, _, _, hs => hs
  | count + 1, shift, acc, s, hs => by
    unfold ChallengerState.sampleBytes
    exact sampleBytes_exhausted hash count _ _ (sampleByte_exhausted hash hs)

/-- Sampling a word from a state that is not exhausted leaves it not
exhausted. -/
theorem sampleWord_exhausted (hash : ByteArray → ByteArray) {s : ChallengerState}
    (hs : s.exhausted = false) : (ChallengerState.sampleWord hash s).2.exhausted = false :=
  sampleBytes_exhausted hash 8 0 0 hs

/-- From a state that is not exhausted, `sampleBaseWith` with fuel `n` returns
the first canonical word among the next `n` words of the challenger, and fails
when all `n` are rejected. -/
theorem sampleBaseWith_fst (hash : ByteArray → ByteArray) :
    ∀ (n : Nat) {s : ChallengerState}, s.exhausted = false →
      (ChallengerState.sampleBaseWith hash n s).map Prod.fst = firstCanonical (wordStream hash n s)
  | 0, _, _ => rfl
  | n + 1, s, hs => by
    unfold ChallengerState.sampleBaseWith
    rw [hs]
    simp only [Bool.false_eq_true, ite_false, wordStream, firstCanonical]
    cases ofCanonical? (ChallengerState.sampleWord hash s).1 with
    | some a => rfl
    | none => exact sampleBaseWith_fst hash n (sampleWord_exhausted hash hs)

/-- From an exhausted state `sampleBaseWith` fails. -/
theorem sampleBaseWith_of_exhausted (hash : ByteArray → ByteArray) :
    ∀ (n : Nat) {s : ChallengerState}, s.exhausted = true →
      ChallengerState.sampleBaseWith hash n s = none
  | 0, _, _ => rfl
  | n + 1, s, hs => by
    unfold ChallengerState.sampleBaseWith
    rw [hs]
    rfl

/-! ## The probabilities of rejection sampling

For a stream of independent uniform words, rejection sampling with fuel `n`
returns a given element with probability `acceptProb n` and fails with
probability `rejectProb n`. Each word is rejected with probability
`(2 ^ 32 - 1) / 2 ^ 64` and is any given element with probability `1 / 2 ^ 64`,
whence the recursions below. -/

/-- The probability that a word is rejected. -/
noncomputable def rejectRate : ℝ := (2 ^ 32 - 1 : ℝ) / 2 ^ 64

/-- The probability that rejection sampling with fuel `n` returns a given
element. -/
noncomputable def acceptProb : Nat → ℝ
  | 0 => 0
  | n + 1 => (1 + (2 ^ 32 - 1 : ℝ) * acceptProb n) / 2 ^ 64

/-- The probability that rejection sampling with fuel `n` fails. -/
noncomputable def rejectProb : Nat → ℝ
  | 0 => 1
  | n + 1 => (2 ^ 32 - 1 : ℝ) * rejectProb n / 2 ^ 64

theorem rejectProb_eq (n : Nat) : rejectProb n = rejectRate ^ n := by
  induction n with
  | zero => simp [rejectProb]
  | succ n ih => rw [rejectProb, ih, pow_succ, rejectRate]; ring

theorem order_real : (order : ℝ) = 2 ^ 64 - (2 ^ 32 - 1) := by
  have h := order_add
  have : ((order + (2 ^ 32 - 1) : Nat) : ℝ) = (2 ^ 64 : Nat) := by rw [h]
  push_cast at this
  linarith

/-- The success and failure probabilities add up: `p · acceptProb n +
rejectProb n = 1`. So, conditional on success, the element is uniform on the
`p` elements of the field. -/
theorem order_mul_acceptProb_add (n : Nat) : (order : ℝ) * acceptProb n + rejectProb n = 1 := by
  induction n with
  | zero => simp [acceptProb, rejectProb]
  | succ n ih =>
    rw [acceptProb, rejectProb, order_real] at *
    field_simp
    nlinarith [ih]

theorem acceptProb_nonneg (n : Nat) : 0 ≤ acceptProb n := by
  induction n with
  | zero => simp [acceptProb]
  | succ n ih => rw [acceptProb]; positivity

theorem rejectProb_nonneg (n : Nat) : 0 ≤ rejectProb n := by
  rw [rejectProb_eq, rejectRate]; positivity

/-- A given element is returned with probability at most `1 / p`: the
sampler is never more likely than the uniform distribution to return any
element. -/
theorem acceptProb_le (n : Nat) : acceptProb n ≤ 1 / order := by
  have h := order_mul_acceptProb_add n
  have hp : (0 : ℝ) < order := by rw [order_real]; norm_num
  rw [le_div_iff₀ hp]
  nlinarith [rejectProb_nonneg n]

/-- With the shipped fuel of `256` words the failure probability is below
`2 ^ (-8192)`. -/
theorem rejectProb_rejectionFuel_lt :
    rejectProb ChallengerState.rejectionFuel < (1 / 2 ^ 32) ^ 256 := by
  rw [rejectProb_eq, ChallengerState.rejectionFuel]
  have hne : (256 : ℕ) ≠ 0 := by decide
  have hr : rejectRate < 1 / 2 ^ 32 := by rw [rejectRate]; norm_num [order]
  have h0 : 0 ≤ rejectRate := by rw [rejectRate]; norm_num [order]
  generalize (256 : ℕ) = n at hne ⊢
  exact pow_lt_pow_left₀ hr h0 hne

end Cryptix.CertiFRI.P3.ChallengerUniform
