import Cryptix.CertiAkita.Fp128Challenges

/-!
# Unfiltered signed unit shells

In dimension `d` choose exactly `w` nonzero coefficients, all ±1.
Each slot uses its low `w` bits for signs in increasing position order
and its high bits for a colex subset rank. A supported slot width selects
an initial segment of the ranked shell, with no reduction of excess ranks.

The Pascal recurrence in `Sparse` specifies the ordering. For execution,
compute the initial binomial coefficient in at most `w` steps and update
the two branch sizes as each position is visited.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell

private theorem choose_empty (w : Nat) : Sparse.choose 0 (w+1) = 0 := by
  by_cases hn : Sparse.choose 0 (w+1) = 0
  · exact hn
  have h := (Sparse.unrank_spec 0 (w+1) 0 (Nat.pos_of_ne_zero hn)).1
  simp [Sparse.unrank] at h

/-- Count the ways to distinguish one selected position. -/
private theorem distinguished (d w : Nat) :
    (w+1) * Sparse.choose (d+1) (w+1) = (d+1) * Sparse.choose d w := by
  induction d generalizing w with
  | zero =>
    cases w <;> simp [Sparse.choose_succ, choose_empty, Sparse.choose_zero]
  | succ d ih =>
    rw [Sparse.choose_succ (d+1) w, Nat.mul_add, ih w]
    cases w with
    | zero => simp [Sparse.choose_zero, Nat.add_comm]
    | succ w =>
      rw [Nat.succ_mul (w+1), ih w, Nat.add_right_comm, ← Nat.mul_add,
        ← Sparse.choose_succ, Nat.succ_mul (d+1)]

private def chooseFast : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | d+1, w+1 => (d+1) * chooseFast d w / (w+1)

private theorem chooseFast_eq (d w : Nat) : chooseFast d w = Sparse.choose d w := by
  induction d generalizing w with
  | zero => cases w <;> simp [chooseFast, Sparse.choose_zero, choose_empty]
  | succ d ih =>
    cases w with
    | zero => rw [chooseFast, Sparse.choose_zero]
    | succ w =>
      rw [chooseFast, ih, ← distinguished, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

def capacity (d w : Nat) := 2^w * chooseFast d w

theorem capacity_eq (d w : Nat) : capacity d w = 2^w * Sparse.choose d w := by
  rw [capacity, chooseFast_eq]

/-- Of all weight-`w` subsets of `d+1` positions, this many contain position `d`. -/
private def selected (d w total : Nat) := w * total / (d+1)

private theorem selected_eq (d w : Nat) :
    selected d (w+1) (Sparse.choose (d+1) (w+1)) = Sparse.choose d w := by
  rw [selected, distinguished, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

private theorem skipped_eq (d w : Nat) :
    Sparse.choose (d+1) w - selected d w (Sparse.choose (d+1) w) = Sparse.choose d w := by
  cases w with
  | zero => simp [selected, Sparse.choose_zero]
  | succ w => rw [selected_eq, Sparse.choose_succ, Nat.add_sub_cancel_left]

private def unrank : Nat → Nat → Nat → Nat → List Bool
  | 0, _, _, _ => []
  | d+1, 0, _, _ => false :: unrank d 0 1 0
  | d+1, w+1, total, r =>
    let yes := selected d (w+1) total
    let no := total - yes
    if r < no then false :: unrank d (w+1) no r
    else true :: unrank d w yes (r-no)

private theorem unrank_eq (d w r : Nat) :
    unrank d w (Sparse.choose d w) r = Sparse.unrank d w r := by
  induction d generalizing w r with
  | zero => rfl
  | succ d ih =>
    cases w with
    | zero =>
      rw [unrank, Sparse.unrank]
      simpa only [Sparse.choose_zero] using congrArg (false :: ·) (ih 0 0)
    | succ w =>
      rw [unrank, Sparse.unrank]
      dsimp only
      rw [skipped_eq, selected_eq, ih, ih]

private def rank : Nat → Nat → Nat → List Bool → Nat
  | d+1, w, total, bit :: rest =>
    let yes := selected d w total
    let no := total - yes
    if bit then no + rank d (w-1) yes rest else rank d w no rest
  | _, _, _, _ => 0

private theorem rank_eq (mask : List Bool) :
    rank mask.length (mask.count true) (Sparse.choose mask.length (mask.count true)) mask =
      Sparse.rank mask := by
  induction mask with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | false =>
      simp [rank, Sparse.rank, skipped_eq, ih]
    | true =>
      simp only [List.length_cons, List.count_cons_self, rank, Sparse.rank, ↓reduceIte]
      rw [skipped_eq, selected_eq, Nat.add_sub_cancel, ih]

private def mask (d w r : Nat) := (unrank d w (chooseFast d w) r).reverse

private theorem mask_length (d w r : Nat) : (mask d w r).length = d := by
  rw [mask, List.length_reverse, chooseFast_eq, unrank_eq, Sparse.unrank_length]

/-- Only zero and the two signed unit coefficients are admitted. -/
def allowed (x : F) : Bool := x == 0 || Sparse.isUnit x

def Valid {d : Nat} (w : Nat) (v : Vector F d) : Prop :=
  (v.toList.filter Sparse.isUnit).length = w ∧ v.toList.all allowed = true

/-- Total decoder. The width premise of `decode_valid` guarantees membership. -/
def decode (d w k : Nat) (slot : Fin (2^k)) : Vector F d :=
  let xs := mask d w (slot.val / 2^w)
  ⟨(Sparse.expand xs [] slot.val 0).toArray, by simp [Sparse.expand_length, xs, mask_length]⟩

private def signs : List F → Nat
  | [] => 0
  | x :: xs =>
    if Sparse.isUnit x then (if x == -1 then 1 else 0) + 2 * signs xs else signs xs

private theorem expand_spec (xs : List Bool) (bits : Nat) :
    let ys := Sparse.expand xs [] bits 0
    ys.map Sparse.isUnit = xs ∧ (ys.filter Sparse.isUnit).length = xs.count true ∧
      ys.all allowed = true ∧ signs ys = bits % 2^(xs.count true) := by
  induction xs generalizing bits with
  | nil => simp [Sparse.expand, signs, Nat.mod_one]
  | cons x xs ih =>
    cases x with
    | false =>
      have ⟨mask, wt, ok, lo⟩ := ih bits
      simp [Sparse.expand, signs, show Sparse.isUnit 0 = false by decide,
        show allowed 0 = true by decide, mask, wt, ok, lo]
    | true =>
      have ⟨mask, wt, ok, lo⟩ := ih (bits/2)
      have unit : Sparse.isUnit (Sparse.sign bits 1) = true := by
        unfold Sparse.sign
        split <;> decide
      have permit : allowed (Sparse.sign bits 1) = true := by simp [allowed, unit]
      have bit : (if Sparse.sign bits 1 = -1 then 1 else 0) = bits % 2 := by
        rcases show bits % 2 = 0 ∨ bits % 2 = 1 by omega with h | h <;>
          simp only [Sparse.sign, h] <;> decide
      simp [Sparse.expand, signs, unit, permit, bit, mask, wt, ok, lo, Nat.pow_succ', Nat.mod_mul]

/-- Recover the signed colex word. The caller supplies the schedule's weight. -/
def encode {d : Nat} (w : Nat) (v : Vector F d) : Nat :=
  let xs := v.toList
  signs xs + 2^w * rank d w (chooseFast d w) (xs.map Sparse.isUnit).reverse

private theorem mask_spec (d w k : Nat) (fit : 2^k ≤ 2^w * Sparse.choose d w)
    (slot : Fin (2^k)) :
    let xs := mask d w (slot.val / 2^w)
    xs.count true = w ∧ rank d w (chooseFast d w) xs.reverse = slot.val / 2^w := by
  have bound : slot.val / 2^w < Sparse.choose d w := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), Nat.mul_comm]
    exact Nat.lt_of_lt_of_le slot.isLt fit
  have ⟨count, value⟩ := Sparse.unrank_spec _ _ _ bound
  have eq := rank_eq (Sparse.unrank d w (slot.val / 2^w))
  rw [Sparse.unrank_length, count, value] at eq
  simp only [mask, chooseFast_eq, unrank_eq, List.count_reverse, List.reverse_reverse, count, eq,
    and_self]

theorem decode_valid (d w k : Nat) (fit : 2^k ≤ 2^w * Sparse.choose d w)
    (slot : Fin (2^k)) : Valid w (decode d w k slot) := by
  have ⟨_, wt, ok, _⟩ := expand_spec (mask d w (slot.val / 2^w)) slot.val
  simpa [Valid, decode] using And.intro (wt.trans (mask_spec d w k fit slot).1) ok

theorem encode_decode (d w k : Nat) (fit : 2^k ≤ 2^w * Sparse.choose d w)
    (slot : Fin (2^k)) : encode w (decode d w k slot) = slot.val := by
  have ⟨count, value⟩ := mask_spec d w k fit slot
  have ⟨support, _, _, bits⟩ := expand_spec (mask d w (slot.val / 2^w)) slot.val
  simp [encode, decode, support, bits, count, value, Nat.mod_add_div]

theorem decode_injective (d w k : Nat) (fit : 2^k ≤ 2^w * Sparse.choose d w)
    {x y : Fin (2^k)} (h : decode d w k x = decode d w k y) : x = y := by
  apply Fin.ext
  rw [← encode_decode d w k fit x, ← encode_decode d w k fit y, h]

end Cryptix.CertiAkita.Fp128.UnitShell
