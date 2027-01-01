import CryptixProofs.CertiAkita.QuadTraceRawData

/-!
# Cancellation of coefficients off the four trace offsets

For every exponent i not divisible by n = 2ˢ, translating the sum
index by one fixed amount adds D modulo 2D to all exponents. This
negates every coefficient. The construction is by parity induction.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadTrace

theorem half_shift (s i : ℕ) (bad : ¬ 2^s ∣ i) :
    ∃ t : Fin (2^s), ∃ u : ℕ, 8*t.val*i = 4*2^s + 8*2^s*u := by
  induction s generalizing i with
  | zero => exact (bad (by simp)).elim
  | succ s ih =>
    have pos := Nat.two_pow_pos s
    rcases Nat.mod_two_eq_zero_or_one i with even | odd
    · have eq : i = i/2 * 2 := by omega
      have smaller : ¬ 2^s ∣ i/2 := by
        rintro ⟨k,hk⟩
        apply bad
        refine ⟨k,?_⟩
        calc
          i = i/2 * 2 := eq
          _ = _ := by rw [hk,Nat.pow_succ]; ring
      obtain ⟨t,u,shift⟩ := ih _ smaller
      have live : t.val < 2^(s+1) := by rw [Nat.pow_succ]; omega
      refine ⟨⟨t.val,live⟩,u,?_⟩
      change 8*t.val*i = _
      calc
        _ = 8*t.val*(i/2)*2 := by rw [Nat.mul_assoc (8*t.val),← eq]
        _ = _ := by rw [shift,Nat.pow_succ]; ring
    · have live : 2^s < 2^(s+1) := by rw [Nat.pow_succ]; omega
      refine ⟨⟨2^s,live⟩,i/2,?_⟩
      change 8*2^s*i = _
      calc
        _ = 8*2^s*(i/2*2+1) := by rw [show i/2*2+1 = i by omega]
        _ = _ := by rw [Nat.pow_succ]; ring

variable {n : ℕ} {F : Type*} [Field F]

theorem translate_exponent {t : Fin n} {i u : ℕ} (shift : 8*t.val*i = 4*n + 8*n*u)
    (j : Fin n) (c : ℕ) :
    (8*(j+t).val+c)*i ≡ (8*j.val+c)*i + 4*n [MOD 8*n] := by
  have cycle : (8*(j+t).val+c)*i ≡ (8*(j.val+t.val)+c)*i [MOD 8*n] := by
    rw [Fin.val_add]
    exact (((Nat.mod_modEq (j.val+t.val) n).mul_left' 8).add_right c).mul_right i
  refine cycle.trans ?_
  have eq : (8*(j.val+t.val)+c)*i = ((8*j.val+c)*i + 4*n) + 8*n*u := by
    calc
      _ = (8*j.val+c)*i + 8*t.val*i := by ring
      _ = _ := by rw [shift,Nat.add_assoc]
  rw [eq]
  exact Nat.add_mul_mod_self_left _ _ _

theorem phase_zero (hn : 0 < n) (power : ∃ s : ℕ, n = 2^s)
    (two : (2 : F) ≠ 0) (i c : ℕ) (bad : ¬ n ∣ i) (k : Fin (4*n)) :
    (∑ j : Fin n, (monomial ((8*j.val+c)*i) k : F)) = 0 := by
  obtain ⟨t,u,shift⟩ : ∃ t : Fin n, ∃ u : ℕ, 8*t.val*i = 4*n + 8*n*u := by
    obtain ⟨s,rfl⟩ := power
    exact half_shift s i bad
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let f : Fin n → F := fun j => monomial ((8*j.val+c)*i) k
  have cancel (j : Fin n) : f (j+t) = -f j :=
    (monomial_mod k (translate_exponent shift j c)).trans (monomial_flip _ k)
  have oppositeSum : (∑ j, f j) = -(∑ j, f j) := by
    calc
      _ = ∑ j, f (j+t) := (Equiv.sum_comp (Equiv.addRight t) f).symm
      _ = ∑ j, -f j := Finset.sum_congr rfl fun j _ => cancel j
      _ = _ := Finset.sum_neg_distrib ..
  have doubled : (2 : F) * (∑ j, f j) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp oppositeSum
  exact (mul_eq_zero.mp doubled).resolve_left two

theorem rawBasis_zero_of_not_dvd (hn : 0 < n) (power : ∃ s : ℕ, n = 2^s)
    (two : (2 : F) ≠ 0) (i : ℕ) (bad : ¬ n ∣ i) (k : Fin (4*n)) :
    (rawBasis i k : F) = 0 := by
  rw [rawBasis,Finset.sum_add_distrib,phase_zero hn power two i 1 bad,
    phase_zero hn power two i (8*n-1) bad,add_zero]

end Cryptix.CertiAkita.QuadTrace
