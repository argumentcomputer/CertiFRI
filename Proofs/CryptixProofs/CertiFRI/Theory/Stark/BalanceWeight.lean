import Mathlib

/-!
# Weights of integer multiplicities, and messages told apart by fingerprints

`balanced_int_of_balanced` (`BalanceInt.lean`) turns balance in the field into
balance over the integers, for integer lifts of the multiplicities whose
absolute values add up to less than the characteristic. This file supplies
the bookkeeping around it.

## Contents

* `IntLift items W`: the multiplicities of a list of items are the images of
  integers whose absolute values add up to at most `W`. It is closed under
  concatenation (`IntLift.append`) and flat maps (`intLift_flatMap`,
  `intLift_flatMap_const`), and a list whose multiplicities are each the image
  of an integer of absolute value at most `w` has `W = length * w`
  (`intLift_of_forall`). `sum_natAbs_append`, `sum_natAbs_flatMap_le` and
  `sum_natAbs_le_length_mul` are the same facts for lists of integers.
* `FieldBalancedBy key items`, `IntBalancedBy key zs`: for every value of
  `key` on the messages, the multiplicities of the items with that value add
  up to zero, in the field or in the integers. With `key` the fingerprint
  polynomial, the first is `Balanced` (`Balance.lean`).
  `intBalancedBy_of_fieldBalancedBy` is `balanced_int_of_balanced` for any
  key.
* `hornerPoly`: `∑ i, args_i * X ^ i`, by Horner's rule; the same definition
  as `fpPoly` (`Balance.lean`). `coeff_hornerPoly`: its coefficients are the
  arguments. `hornerPoly_inj_of_length_eq`: two messages of the same length
  with the same polynomial are equal. `HasArity k arity m`: the first `k`
  arguments of a message (for instance a channel tag) determine its length;
  `hornerPoly_inj_of_hasArity`: on such messages the polynomial is injective.
* `intBalancedBy_id_of_injOn`: balance by a key that is injective on the
  messages is balance by message. `sent_eq_received`: for a list balanced by
  message, the multiset of the messages sent (each as many times as its
  positive multiplicity) is that of the messages received (each as many times
  as its negated negative multiplicity).
-/

namespace Cryptix.CertiFRI.Stark.Model

open Polynomial

/-! ## Sums of absolute values -/

section NatAbs

variable {α ι : Type*}

/-- The sum of the absolute values of the multiplicities of a concatenation. -/
theorem sum_natAbs_append (l₁ l₂ : List (ℤ × α)) :
    ((l₁ ++ l₂).map fun it => it.1.natAbs).sum =
      (l₁.map fun it => it.1.natAbs).sum + (l₂.map fun it => it.1.natAbs).sum := by
  rw [List.map_append, List.sum_append]

/-- The sum of the absolute values of the multiplicities of a flat map is at
most the sum of bounds for the parts. -/
theorem sum_natAbs_flatMap_le (l : List ι) (f : ι → List (ℤ × α)) (W : ι → ℕ)
    (h : ∀ i ∈ l, ((f i).map fun it => it.1.natAbs).sum ≤ W i) :
    ((l.flatMap f).map fun it => it.1.natAbs).sum ≤ (l.map W).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, sum_natAbs_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- A list of items whose multiplicities have absolute value at most `w` has
multiplicities whose absolute values add up to at most `length * w`. -/
theorem sum_natAbs_le_length_mul (l : List (ℤ × α)) (w : ℕ)
    (h : ∀ it ∈ l, it.1.natAbs ≤ w) :
    (l.map fun it => it.1.natAbs).sum ≤ l.length * w := by
  induction l with
  | nil => simp
  | cons it l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ w]
    exact Nat.add_le_add (h it List.mem_cons_self)
      (ih fun it' hit' => h it' (List.mem_cons_of_mem it hit'))

end NatAbs

/-! ## Integer lifts of multiplicities -/

section Lift

variable {K α ι : Type*} [Ring K]

/-- The multiplicities of a list of items are the images of integers whose
absolute values add up to at most `W`. -/
def IntLift (items : List (K × α)) (W : ℕ) : Prop :=
  ∃ zs : List (ℤ × α), zs.map (fun it => ((it.1 : K), it.2)) = items ∧
    (zs.map fun it => it.1.natAbs).sum ≤ W

/-- A lift within a bound is within any larger bound. -/
theorem IntLift.mono {items : List (K × α)} {W W' : ℕ} (h : IntLift items W) (hW : W ≤ W') :
    IntLift items W' := by
  obtain ⟨zs, hzs, hsum⟩ := h
  exact ⟨zs, hzs, hsum.trans hW⟩

/-- The empty list has a lift of weight zero. -/
theorem intLift_nil : IntLift ([] : List (K × α)) 0 :=
  ⟨[], rfl, le_rfl⟩

/-- Lifts of two lists give a lift of their concatenation, within the sum of
the bounds. -/
theorem IntLift.append {l₁ l₂ : List (K × α)} {W₁ W₂ : ℕ} (h₁ : IntLift l₁ W₁)
    (h₂ : IntLift l₂ W₂) : IntLift (l₁ ++ l₂) (W₁ + W₂) := by
  obtain ⟨zs₁, hzs₁, hsum₁⟩ := h₁
  obtain ⟨zs₂, hzs₂, hsum₂⟩ := h₂
  refine ⟨zs₁ ++ zs₂, ?_, ?_⟩
  · rw [List.map_append, hzs₁, hzs₂]
  · rw [sum_natAbs_append]
    exact Nat.add_le_add hsum₁ hsum₂

/-- Lifts of the parts of a flat map give a lift of the flat map, within the
sum of the bounds. -/
theorem intLift_flatMap (l : List ι) (f : ι → List (K × α)) (W : ι → ℕ)
    (h : ∀ i ∈ l, IntLift (f i) (W i)) : IntLift (l.flatMap f) (l.map W).sum := by
  induction l with
  | nil => exact intLift_nil
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).append (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- Lifts of the parts of a flat map, each within `W`, give a lift of the flat
map within `length * W`. -/
theorem intLift_flatMap_const (l : List ι) (f : ι → List (K × α)) (W : ℕ)
    (h : ∀ i ∈ l, IntLift (f i) W) : IntLift (l.flatMap f) (l.length * W) := by
  have hl := intLift_flatMap l f (fun _ => W) h
  rwa [List.map_const', List.sum_replicate, smul_eq_mul] at hl

/-- A list whose multiplicities are each the image of an integer of absolute
value at most `w` has a lift within `length * w`. -/
theorem intLift_of_forall (items : List (K × α)) (w : ℕ)
    (h : ∀ it ∈ items, ∃ z : ℤ, it.1 = (z : K) ∧ z.natAbs ≤ w) :
    IntLift items (items.length * w) := by
  induction items with
  | nil => exact (intLift_nil).mono (by simp)
  | cons it items ih =>
    obtain ⟨z, hz, hzw⟩ := h it List.mem_cons_self
    obtain ⟨zs, hzs, hsum⟩ := ih fun it' hit' => h it' (List.mem_cons_of_mem it hit')
    refine ⟨(z, it.2) :: zs, ?_, ?_⟩
    · rw [List.map_cons, hzs, ← hz]
    · rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ w]
      exact Nat.add_le_add hzw hsum

/-- A list without items has a lift within any bound. -/
theorem intLift_of_eq_nil {items : List (K × α)} (h : items = []) (W : ℕ) : IntLift items W := by
  subst h
  exact intLift_nil.mono (Nat.zero_le W)

end Lift

/-! ## Balance by a key -/

section Balance

variable {K α β : Type*}

open Classical in
/-- For every value of `key` on the messages, the multiplicities, in a ring,
of the items with that value add up to zero. -/
def FieldBalancedBy [AddCommMonoid K] (key : α → β) (items : List (K × α)) : Prop :=
  ∀ b : β, ((items.filter fun it => key it.2 = b).map Prod.fst).sum = 0

open Classical in
/-- For every value of `key` on the messages, the integer multiplicities of the
items with that value add up to zero. -/
def IntBalancedBy (key : α → β) (zs : List (ℤ × α)) : Prop :=
  ∀ b : β, ((zs.filter fun it => key it.2 = b).map Prod.fst).sum = 0

/-- A sum over the members of a list that pass a test does not depend on how
the test is decided. -/
theorem sum_filter_decide_congr {γ M : Type*} [AddMonoid M] (P : γ → Prop) (l : List γ)
    (f : γ → M) (d₁ d₂ : DecidablePred P) :
    ((l.filter fun x => @decide (P x) (d₁ x)).map f).sum =
      ((l.filter fun x => @decide (P x) (d₂ x)).map f).sum := by
  obtain rfl : d₁ = d₂ := funext fun _ => Subsingleton.elim _ _
  rfl

/-- The absolute value of a sum of integers is at most the sum of the absolute
values. -/
private theorem natAbs_sum_le (l : List ℤ) : l.sum.natAbs ≤ (l.map Int.natAbs).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (Int.natAbs_add_le a l.sum).trans (Nat.add_le_add_left ih _)

/-- A sum of natural numbers over the members of a list that pass a test is at
most the sum over the whole list. -/
private theorem sum_map_filter_le {γ : Type*} (l : List γ) (t : γ → Bool) (f : γ → ℕ) :
    ((l.filter t).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons]
    split
    · rw [List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left ih _
    · exact ih.trans (Nat.le_add_left _ _)

/-- **Balance over the integers, for any key.** Integer multiplicities that are
balanced by `key` in a field of characteristic `p` are balanced by `key` over
the integers, when their absolute values add up to less than `p`. In
characteristic zero there is no condition. -/
theorem intBalancedBy_of_fieldBalancedBy [Field K] {p : ℕ} [CharP K p] (key : α → β)
    {zs : List (ℤ × α)} (hbal : FieldBalancedBy key (zs.map fun it => ((it.1 : K), it.2)))
    (hsmall : p = 0 ∨ (zs.map fun it => it.1.natAbs).sum < p) : IntBalancedBy key zs := by
  classical
  intro b
  have h := hbal b
  set n := ((zs.filter fun it => key it.2 = b).map Prod.fst).sum with hn
  have hcast : (n : K) = 0 := by
    rw [hn, Int.cast_list_sum, List.map_map]
    rw [List.filter_map, List.map_map] at h
    simpa [Function.comp_def] using h
  rw [CharP.intCast_eq_zero_iff K p] at hcast
  rcases hsmall with rfl | hsmall
  · rw [Nat.cast_zero] at hcast
    exact zero_dvd_iff.mp hcast
  · refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hcast ?_
    rw [Int.natAbs_natCast]
    refine lt_of_le_of_lt ((natAbs_sum_le _).trans ?_) hsmall
    rw [List.map_map]
    exact sum_map_filter_le zs _ _

/-- Balance by a key that is injective on the messages of the list is balance
by message. -/
theorem intBalancedBy_id_of_injOn (key : α → β) {zs : List (ℤ × α)} {S : Set α}
    (hS : ∀ it ∈ zs, it.2 ∈ S) (hinj : Set.InjOn key S) (hbal : IntBalancedBy key zs) :
    IntBalancedBy id zs := by
  classical
  intro m
  by_cases hm : m ∈ S
  · have h := hbal (key m)
    convert h using 3
    refine List.filter_congr fun it hit => ?_
    simp only [id, decide_eq_decide]
    exact ⟨fun h => h ▸ rfl, fun h => hinj (hS it hit) hm h⟩
  · rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro it hit
      simp only [id, decide_eq_true_eq]
      rintro rfl
      exact hm (hS it hit)

end Balance

/-! ## Messages sent and messages received -/

section Multiset

variable {α : Type*}

/-- The messages sent: each message as many times as its multiplicity, when
that is positive. -/
def sentMsgs (zs : List (ℤ × α)) : Multiset α :=
  (zs.flatMap fun it => List.replicate it.1.toNat it.2 : List α)

/-- The messages received: each message as many times as its negated
multiplicity, when that is positive. -/
def receivedMsgs (zs : List (ℤ × α)) : Multiset α :=
  (zs.flatMap fun it => List.replicate (-it.1).toNat it.2 : List α)

/-- The number of times a message occurs in a flat map of replications. -/
private theorem count_flatMap_replicate [DecidableEq α] (zs : List (ℤ × α)) (g : ℤ → ℕ)
    (m : α) :
    (zs.flatMap fun it => List.replicate (g it.1) it.2).count m =
      ((zs.filter fun it => it.2 = m).map fun it => g it.1).sum := by
  induction zs with
  | nil => simp
  | cons it zs ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.count_replicate, List.filter_cons]
    by_cases h : it.2 = m
    · simp [h]
    · simp [h]

/-- An integer is the difference of its positive part and its negative part. -/
private theorem sum_toNat_sub_sum_toNat (l : List ℤ) :
    (((l.map Int.toNat).sum : ℕ) : ℤ) - (((l.map fun z => (-z).toNat).sum : ℕ) : ℤ) = l.sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have hz : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
    linarith

/-- **Messages sent are the messages received.** For a list of messages with
integer multiplicities in which the multiplicities of every message add up to
zero, the multiset of the messages sent, each as many times as its positive
multiplicity, is the multiset of the messages received, each as many times as
its negated negative multiplicity. -/
theorem sent_eq_received {zs : List (ℤ × α)} (h : IntBalancedBy id zs) :
    sentMsgs zs = receivedMsgs zs := by
  classical
  refine Multiset.ext.mpr fun m => ?_
  rw [sentMsgs, receivedMsgs, Multiset.coe_count, Multiset.coe_count,
    count_flatMap_replicate zs Int.toNat m, count_flatMap_replicate zs (fun z => (-z).toNat) m]
  have hm : ((zs.filter fun it => it.2 = m).map Prod.fst).sum = 0 :=
    (sum_filter_decide_congr _ zs Prod.fst _ _).trans (h m)
  have hsub := sum_toNat_sub_sum_toNat ((zs.filter fun it => it.2 = m).map Prod.fst)
  rw [List.map_map, List.map_map, hm] at hsub
  exact Int.ofNat_inj.mp (sub_eq_zero.mp hsub)

end Multiset

/-! ## Fingerprint polynomials -/

section Horner

variable {R : Type*} [Semiring R]

/-- The polynomial `∑_i args_i * X ^ i` of a message, by Horner's rule. It is
the fingerprint polynomial `fpPoly` of `Balance.lean`, by the same definition. -/
noncomputable def hornerPoly (args : List R) : R[X] :=
  args.foldr (fun a acc => acc * X + C a) 0

/-- The coefficients of the polynomial of a message are its arguments, and zero
past its end. -/
theorem coeff_hornerPoly (args : List R) (i : ℕ) : (hornerPoly args).coeff i = args.getD i 0 := by
  induction args generalizing i with
  | nil => simp [hornerPoly]
  | cons a l ih =>
    have hcons : hornerPoly (a :: l) = hornerPoly l * X + C a := rfl
    rw [hcons, coeff_add, coeff_C]
    cases i with
    | zero => simp
    | succ i => simp [coeff_mul_X, ih]

/-- Messages with the same polynomial agree at every position. -/
theorem getD_eq_of_hornerPoly_eq {m m' : List R} (h : hornerPoly m = hornerPoly m') (i : ℕ) :
    m.getD i 0 = m'.getD i 0 := by
  rw [← coeff_hornerPoly, ← coeff_hornerPoly, h]

/-- Two lists of the same length that agree at every position are equal. -/
private theorem eq_of_getD_eq {m m' : List R} (hlen : m.length = m'.length)
    (h : ∀ i, m.getD i 0 = m'.getD i 0) : m = m' := by
  refine List.ext_getElem hlen fun i h₁ h₂ => ?_
  have hi := h i
  rwa [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at hi

/-- **The polynomial is injective on messages of one length.** Two messages of
the same length with the same polynomial are equal. -/
theorem hornerPoly_inj_of_length_eq {m m' : List R} (hlen : m.length = m'.length)
    (h : hornerPoly m = hornerPoly m') : m = m' :=
  eq_of_getD_eq hlen (getD_eq_of_hornerPoly_eq h)

/-- The first `k` arguments of the message determine its length through
`arity`: for instance a channel tag followed by arguments whose number the tag
fixes. -/
def HasArity (k : ℕ) (arity : List R → ℕ) (m : List R) : Prop :=
  k ≤ m.length ∧ m.length = arity (m.take k)

/-- **The polynomial is injective on messages whose prefix fixes their
length.** -/
theorem hornerPoly_inj_of_hasArity {k : ℕ} {arity : List R → ℕ} {m m' : List R}
    (hm : HasArity k arity m) (hm' : HasArity k arity m')
    (h : hornerPoly m = hornerPoly m') : m = m' := by
  have hget := getD_eq_of_hornerPoly_eq h
  have htake : m.take k = m'.take k := by
    refine eq_of_getD_eq (by rw [List.length_take, List.length_take, min_eq_left hm.1,
      min_eq_left hm'.1]) fun i => ?_
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
      List.getElem?_take]
    split
    · rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
      exact hget i
    · rfl
  refine hornerPoly_inj_of_length_eq ?_ h
  rw [hm.2, hm'.2, htake]

/-- The polynomial is injective on the set of messages whose prefix of length
`k` fixes their length. -/
theorem hornerPoly_injOn_hasArity (k : ℕ) (arity : List R → ℕ) :
    Set.InjOn hornerPoly {m : List R | HasArity k arity m} :=
  fun _ hm _ hm' h => hornerPoly_inj_of_hasArity hm hm' h

/-- The polynomial is injective on the set of messages of one length. -/
theorem hornerPoly_injOn_length (n : ℕ) :
    Set.InjOn hornerPoly {m : List R | m.length = n} :=
  fun _ hm _ hm' h => hornerPoly_inj_of_length_eq (hm.trans hm'.symm) h

end Horner

end Cryptix.CertiFRI.Stark.Model
