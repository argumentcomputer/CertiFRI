import CryptixProofs.CertiFRI.Exec.Stark.BalancePinnedBatch

/-!
# Fingerprints identify messages up to trailing zeros

The fingerprint polynomial of a message `m = [m_0, …, m_{n-1}]` is
`hornerPoly m = ∑ i, m_i * X ^ i` (`BalanceWeight.lean`), whose coefficients are
the arguments of the message and zero past its end. Appending zeros to a message
does not change its polynomial, and this is the only way two messages can have
the same one: `hornerPoly m = hornerPoly m'` exactly when `m` and `m'` agree once
their trailing zeros are dropped (`hornerPoly_eq_iff_trimZeros_eq`), that is,
when the longer of the two is the shorter followed by zeros
(`eq_append_zeros_of_hornerPoly_eq`).

Balance of the fingerprints is therefore balance of the messages modulo trailing
zeros. Balance by a key only depends on which messages the key identifies
(`TableBalanceBy.congr_key`), so table balance by the fingerprint polynomial is
table balance by `trimZeros`. Replacing every message by its trimmed form, this
is table balance message by message (`TableBalanceBy.map_id`), and the integer
receivers of `TableBalanceBy.exists_intBalanced` apply: the trimmed senders,
followed by integer multiplicities for the trimmed receivers, are balanced
message by message over the integers, and the multiset of the trimmed messages
sent is that of the trimmed messages received
(`TableBalanceBy.exists_intBalanced_trim`). A sender of `m` and a receiver of
`m ++ [0, 0]` thus count as the same message, and nothing distinguishes them.

## Contents

* `trimZeros`: a message without its trailing zeros. `hornerPoly_trimZeros`,
  `hornerPoly_append_replicate_zero`: dropping or appending zeros keeps the
  polynomial. `trimZeros_eq_of_getD_eq`, `hornerPoly_eq_iff_trimZeros_eq`,
  `eq_append_zeros_of_hornerPoly_eq`: equal polynomials are equal messages up to
  trailing zeros.
* `TableBalanceBy.congr_key`, `TableBalanceBy.map_id`: changing the key of table
  balance.
* `TableBalanceBy.trimZeros_of_hornerPoly`, `TableBalanceBy.exists_intBalanced_trim`:
  **integer balance modulo trailing zeros**.
-/

namespace Cryptix.CertiFRI.Stark.Model

open Polynomial

/-! ## Trailing zeros -/

section Trim

variable {R : Type*}

/-- The message `m` without its trailing zeros: the shortest list that is `m`
up to zeros appended at the end. -/
def trimZeros [Zero R] [DecidableEq R] : List R → List R
  | [] => []
  | a :: l => if trimZeros l = [] ∧ a = 0 then [] else a :: trimZeros l

/-- A list that is zero at every position has no entries left once its trailing
zeros are dropped. -/
theorem trimZeros_eq_nil_of_getD [Zero R] [DecidableEq R] {m : List R}
    (h : ∀ i, m.getD i 0 = 0) : trimZeros m = [] := by
  induction m with
  | nil => rfl
  | cons a l ih =>
    have ha : a = 0 := h 0
    have hl : trimZeros l = [] := ih fun i => h (i + 1)
    simp [trimZeros, ha, hl]

/-- Two lists that agree at every position, reading zero past their ends, agree
once their trailing zeros are dropped. -/
theorem trimZeros_eq_of_getD_eq [Zero R] [DecidableEq R] {m m' : List R}
    (h : ∀ i, m.getD i 0 = m'.getD i 0) : trimZeros m = trimZeros m' := by
  induction m generalizing m' with
  | nil =>
    exact (trimZeros_eq_nil_of_getD fun i => (h i).symm.trans (List.getD_nil ..)).symm
  | cons a l ih =>
    cases m' with
    | nil => exact trimZeros_eq_nil_of_getD fun i => (h i).trans (List.getD_nil ..)
    | cons a' l' =>
      have ha : a = a' := h 0
      have hl : trimZeros l = trimZeros l' := ih fun i => h (i + 1)
      simp only [trimZeros, ha, hl]

/-- Appending zeros changes no position, reading zero past the end. -/
theorem getD_append_replicate_zero [Zero R] (m : List R) (k i : ℕ) :
    (m ++ List.replicate k 0).getD i 0 = m.getD i 0 := by
  induction m generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

variable [Semiring R]

/-- **Dropping trailing zeros keeps the fingerprint polynomial.** -/
theorem hornerPoly_trimZeros [DecidableEq R] (m : List R) :
    hornerPoly (trimZeros m) = hornerPoly m := by
  induction m with
  | nil => rfl
  | cons a l ih =>
    have hcons : ∀ l' : List R, hornerPoly (a :: l') = hornerPoly l' * X + C a := fun _ => rfl
    rw [trimZeros]
    split
    · next h =>
      obtain ⟨hl, rfl⟩ := h
      rw [hcons, ← ih, hl]
      simp [hornerPoly]
    · rw [hcons, hcons, ih]

/-- **Appending zeros keeps the fingerprint polynomial.** -/
theorem hornerPoly_append_replicate_zero (m : List R) (k : ℕ) :
    hornerPoly (m ++ List.replicate k 0) = hornerPoly m := by
  ext i
  rw [coeff_hornerPoly, coeff_hornerPoly, getD_append_replicate_zero]

/-- **The fingerprint polynomial identifies a message up to trailing zeros.**
Two messages have the same polynomial exactly when they agree once their
trailing zeros are dropped. -/
theorem hornerPoly_eq_iff_trimZeros_eq [DecidableEq R] {m m' : List R} :
    hornerPoly m = hornerPoly m' ↔ trimZeros m = trimZeros m' := by
  refine ⟨fun h => trimZeros_eq_of_getD_eq (getD_eq_of_hornerPoly_eq h), fun h => ?_⟩
  rw [← hornerPoly_trimZeros m, h, hornerPoly_trimZeros]

/-- **Messages with one polynomial differ by trailing zeros.** Of two messages
with the same polynomial, the longer is the shorter followed by zeros. -/
theorem eq_append_zeros_of_hornerPoly_eq {m m' : List R} (h : hornerPoly m = hornerPoly m')
    (hlen : m.length ≤ m'.length) :
    m' = m ++ List.replicate (m'.length - m.length) 0 := by
  refine hornerPoly_inj_of_length_eq ?_ ?_
  · rw [List.length_append, List.length_replicate]
    omega
  · rw [hornerPoly_append_replicate_zero, h]

end Trim

/-! ## Changing the key of table balance -/

section Key

variable {K α β γ : Type*}

open Classical

/-- Filtering by the key of a member does not depend on the key, among keys
that identify the same messages. -/
private theorem filter_congr_key {δ : Type*} {k₁ : α → β} {k₂ : α → γ}
    (hk : ∀ a b, k₁ a = k₁ b ↔ k₂ a = k₂ b) (l : List (δ × α)) (a : α) :
    l.filter (fun x => decide (k₂ x.2 = k₂ a)) = l.filter (fun x => decide (k₁ x.2 = k₁ a)) :=
  List.filter_congr fun x _ => decide_eq_decide.mpr (hk x.2 a).symm

/-- Filtering by a value that is not a key of any message keeps nothing. -/
private theorem filter_key_eq_nil {δ : Type*} {k : α → γ} (l : List (δ × α)) {c : γ}
    (hc : ¬∃ a, k a = c) : l.filter (fun x => decide (k x.2 = c)) = [] :=
  List.filter_eq_nil_iff.mpr fun x _ he => hc ⟨x.2, of_decide_eq_true he⟩

/-- **Table balance depends only on which messages the key identifies.** Two
keys that identify the same pairs of messages give the same table balance. -/
theorem TableBalanceBy.congr_key [Ring K] {k₁ : α → β} {k₂ : α → γ} {S : List (ℤ × α)}
    {T : List (K × α)} (hk : ∀ a b, k₁ a = k₁ b ↔ k₂ a = k₂ b) (h : TableBalanceBy k₁ S T) :
    TableBalanceBy k₂ S T := by
  have hnet : ∀ a, netBy k₂ S (k₂ a) = netBy k₁ S (k₁ a) := by
    intro a
    unfold netBy
    rw [filter_congr_key hk]
  have hnil : ∀ c, (¬∃ a, k₂ a = c) → netBy k₂ S c = 0 := by
    intro c hc
    unfold netBy
    rw [filter_key_eq_nil S hc]
    rfl
  refine ⟨fun c hc => ?_, fun c => ?_⟩
  · by_cases hr : ∃ a, k₂ a = c
    · obtain ⟨a, rfl⟩ := hr
      rw [hnet] at hc
      obtain ⟨t, ht, he⟩ := h.mem _ hc
      exact ⟨t, ht, (hk t.2 a).mp he⟩
    · exact absurd (hnil c hr) hc
  · by_cases hr : ∃ a, k₂ a = c
    · obtain ⟨a, rfl⟩ := hr
      rw [hnet, filter_congr_key hk, h.sum]
    · rw [hnil c hr, filter_key_eq_nil T hr]
      simp

/-- **Table balance by a key is table balance of the keys.** Replacing every
message by its key turns table balance by the key into table balance message by
message. -/
theorem TableBalanceBy.map_id [Ring K] {key : α → β} {S : List (ℤ × α)} {T : List (K × α)}
    (h : TableBalanceBy key S T) :
    TableBalanceBy id (S.map fun it => (it.1, key it.2)) (T.map fun t => (t.1, key t.2)) := by
  have hnet : ∀ b, netBy id (S.map fun it => (it.1, key it.2)) b = netBy key S b := by
    intro b
    unfold netBy
    rw [List.filter_map, List.map_map]
    rfl
  refine ⟨fun b hb => ?_, fun b => ?_⟩
  · rw [hnet] at hb
    obtain ⟨t, ht, he⟩ := h.mem b hb
    exact ⟨(t.1, key t.2), List.mem_map.mpr ⟨t, ht, rfl⟩, he⟩
  · rw [hnet, ← h.sum b, List.filter_map, List.map_map]
    rfl

end Key

/-! ## Integer balance modulo trailing zeros -/

section IntTrim

variable {K : Type*}

/-- **Table balance of fingerprints is table balance modulo trailing zeros.** -/
theorem TableBalanceBy.trimZeros_of_hornerPoly [Field K] [DecidableEq K]
    {S : List (ℤ × List K)} {T : List (K × List K)} (h : TableBalanceBy hornerPoly S T) :
    TableBalanceBy trimZeros S T :=
  h.congr_key fun _ _ => hornerPoly_eq_iff_trimZeros_eq

/-- **Integer balance modulo trailing zeros.** If the senders `S` and the
receivers `T` satisfy table balance of the fingerprint polynomials, there are
integers `R` for the trimmed receivers, whose sum over the receivers of each
trimmed message has the image of the receivers' sum in the field: the trimmed
senders followed by `R` are balanced message by message over the integers, and
the multiset of the trimmed messages sent is that of the trimmed messages
received. -/
theorem TableBalanceBy.exists_intBalanced_trim [Field K] [DecidableEq K]
    {S : List (ℤ × List K)} {T : List (K × List K)} (h : TableBalanceBy hornerPoly S T) :
    ∃ R : List (ℤ × List K), R.map Prod.snd = T.map (fun t => trimZeros t.2) ∧
      (∀ m, ((netBy id R m : ℤ) : K) = ((T.filter fun t => trimZeros t.2 = m).map Prod.fst).sum) ∧
      IntBalancedBy id ((S.map fun it => (it.1, trimZeros it.2)) ++ R) ∧
      sentMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) =
        receivedMsgs ((S.map fun it => (it.1, trimZeros it.2)) ++ R) := by
  obtain ⟨R, hR, hnet, hbal, hsent⟩ := h.trimZeros_of_hornerPoly.map_id.exists_intBalanced
  refine ⟨R, by rw [hR, List.map_map]; rfl, fun m => ?_, hbal, hsent⟩
  rw [hnet m, List.filter_map, List.map_map]
  exact sum_filter_decide_congr _ T _ _ _

end IntTrim

end Cryptix.CertiFRI.Stark.Model
