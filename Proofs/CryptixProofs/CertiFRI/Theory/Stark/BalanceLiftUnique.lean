import CryptixProofs.CertiFRI.Theory.Stark.BalanceWeight

/-!
# When an integer lift of multiplicities is unique

`IntLift items W` (`BalanceWeight.lean`) says that *some* list of integers of
total absolute value at most `W` maps onto the multiplicities of `items`. The
bound `W < p` used by `balanced_int_of_balanced` and
`intBalancedBy_of_fieldBalancedBy` makes every such lift balanced over the
integers, but it does not make the lift unique: a residue can have two
representatives of absolute value at most `W` when `W ≥ p / 2`.

## Contents

* `intCast_inj_of_natAbs_add_lt`: two integers with the same image in a ring
  of characteristic `p` are equal when their absolute values add up to less
  than `p`.
* `intLift_eq_of_map_eq`: two lists of integers with the same image, whose
  absolute values add up to less than `p` together, are equal;
  `intLift_eq_of_two_mul_lt`: the same for two lifts each within `W`, when
  `2 * W < p`. Under `2 * W < p` the lift in `IntLift items W` is unique.
* `intLift_not_unique_of_odd`, `intLift_not_unique_goldilocks`: `W < p` alone
  does not give uniqueness. For an odd `p`, the one-item lists `[((p - 1) / 2, a)]`
  and `[(-((p + 1) / 2), a)]` have the same image, both are within
  `W = (p + 1) / 2 < p`, and they differ; the second is stated in
  `ZMod 18446744069414584321`, the Goldilocks field.
-/

namespace Cryptix.CertiFRI.Stark.Model

section Unique

variable {K α : Type*} [Ring K] {p : ℕ} [CharP K p]

/-- Two integers with the same image in a ring of characteristic `p` are equal
when their absolute values add up to less than `p`. -/
theorem intCast_inj_of_natAbs_add_lt {a b : ℤ} (h : (a : K) = (b : K))
    (hab : a.natAbs + b.natAbs < p) : a = b := by
  have hdvd : (p : ℤ) ∣ a - b := by
    rw [← CharP.intCast_eq_zero_iff K p, Int.cast_sub, h, sub_self]
  have hlt : (a - b).natAbs < (p : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt (Int.natAbs_sub_le a b) hab
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt
  omega

/-- Two lists of integers with the same image in a ring of characteristic `p`
are equal when the absolute values of both lists add up to less than `p`. -/
theorem intLift_eq_of_map_eq :
    ∀ {zs zs' : List (ℤ × α)},
      zs.map (fun it => ((it.1 : K), it.2)) = zs'.map (fun it => ((it.1 : K), it.2)) →
      (zs.map fun it => it.1.natAbs).sum + (zs'.map fun it => it.1.natAbs).sum < p →
      zs = zs'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (a, x) :: zs, (b, y) :: zs', h, hsum => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hab, hxy⟩, hrest⟩ := h
    simp only [List.map_cons, List.sum_cons] at hsum
    have hhead : a = b := intCast_inj_of_natAbs_add_lt hab (by omega)
    have htail : zs = zs' := intLift_eq_of_map_eq hrest (by omega)
    rw [hhead, hxy, htail]

/-- **Uniqueness of a lift under `2 * W < p`.** Two lifts of the same
multiplicities, each of total absolute value at most `W`, are equal when
`2 * W < p`. -/
theorem intLift_eq_of_two_mul_lt {zs zs' : List (ℤ × α)} {W : ℕ}
    (h : zs.map (fun it => ((it.1 : K), it.2)) = zs'.map (fun it => ((it.1 : K), it.2)))
    (hzs : (zs.map fun it => it.1.natAbs).sum ≤ W)
    (hzs' : (zs'.map fun it => it.1.natAbs).sum ≤ W) (hW : 2 * W < p) : zs = zs' :=
  intLift_eq_of_map_eq h (by omega)

end Unique

section Counterexample

variable {K α : Type*} [Ring K] {p : ℕ} [CharP K p]

/-- **`W < p` does not make a lift unique.** For an odd characteristic `p`, the
one-item lists `[((p - 1) / 2, a)]` and `[(-((p + 1) / 2), a)]` have the same
image, both have total absolute value at most `W = (p + 1) / 2`, which is less
than `p` when `p > 1`, and they differ. -/
theorem intLift_not_unique_of_odd (hp : p % 2 = 1) (a : α) :
    let zs : List (ℤ × α) := [((((p - 1) / 2 : ℕ) : ℤ), a)]
    let zs' : List (ℤ × α) := [(-(((p + 1) / 2 : ℕ) : ℤ), a)]
    zs.map (fun it => ((it.1 : K), it.2)) = zs'.map (fun it => ((it.1 : K), it.2)) ∧
      (zs.map fun it => it.1.natAbs).sum ≤ (p + 1) / 2 ∧
      (zs'.map fun it => it.1.natAbs).sum ≤ (p + 1) / 2 ∧ zs ≠ zs' := by
  intro zs zs'
  have hsplit : (((p - 1) / 2 : ℕ) : ℤ) - (-(((p + 1) / 2 : ℕ) : ℤ)) = (p : ℤ) := by
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [zs, zs', List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
    rw [← sub_eq_zero, ← Int.cast_sub, hsplit, Int.cast_natCast, CharP.cast_eq_zero]
  · simp only [zs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Int.natAbs_natCast]
    omega
  · simp only [zs', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Int.natAbs_neg, Int.natAbs_natCast, le_refl]
  · simp only [zs, zs', ne_eq, List.cons.injEq, Prod.mk.injEq, and_true]
    omega

/-- **`W < p` does not make a lift unique, in the Goldilocks field.** With
`p = 18446744069414584321`, the one-item lists `[((p - 1) / 2, a)]` and
`[(-((p + 1) / 2), a)]` have the same image in `ZMod p`, both are within
`W = (p + 1) / 2`, `W < p`, and they differ. -/
theorem intLift_not_unique_goldilocks (a : α) :
    ∃ zs zs' : List (ℤ × α),
      zs.map (fun it => ((it.1 : ZMod 18446744069414584321), it.2)) =
          zs'.map (fun it => ((it.1 : ZMod 18446744069414584321), it.2)) ∧
        (zs.map fun it => it.1.natAbs).sum ≤ (18446744069414584321 + 1) / 2 ∧
        (zs'.map fun it => it.1.natAbs).sum ≤ (18446744069414584321 + 1) / 2 ∧
        (18446744069414584321 + 1) / 2 < 18446744069414584321 ∧ zs ≠ zs' := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    intLift_not_unique_of_odd (K := ZMod 18446744069414584321) (p := 18446744069414584321)
      (by norm_num) a
  exact ⟨_, _, h1, h2, h3, by norm_num, h4⟩

end Counterexample

end Cryptix.CertiFRI.Stark.Model
