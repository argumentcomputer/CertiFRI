import CryptixProofs.CertiAkita.QuadTraceRawData

/-!
# The four surviving monomials in the raw trace

On exponents a·n, adding eight to the automorphism exponent preserves
the monomial modulo 8n. The two progressions therefore act as 1 and
7, respectively, at all four offsets.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadTrace

variable {F : Type*} [Field F] {n : ℕ}

def mask (k : Fin (4*n)) (d : ℕ) : F := if k.val = d then 1 else 0

theorem phase_multiple (j c a : ℕ) (k : Fin (4*n)) :
    (monomial ((8*j+c)*(a*n)) k : F) = monomial (c*a*n) k := by
  apply monomial_mod
  rw [show (8*j+c)*(a*n) = c*a*n + 8*n*(j*a) by ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem raw_multiple (hn : 0 < n) (a : ℕ) (k : Fin (4*n)) :
    (rawBasis (a*n) k : F) =
      (n : F) * (monomial (a*n) k + monomial (7*a*n) k) := by
  have plus (j : Fin n) :
      (monomial ((8*j.val+1)*(a*n)) k : F) = monomial (a*n) k := by
    rw [phase_multiple,Nat.one_mul]
  have minus (j : Fin n) :
      (monomial ((8*j.val+(8*n-1))*(a*n)) k : F) = monomial (7*a*n) k := by
    rw [show 8*j.val+(8*n-1) = 8*(j.val+(n-1))+7 by omega,phase_multiple]
  simp only [rawBasis,plus,minus,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem turn (e t : ℕ) (k : Fin (4*n)) :
    (monomial (e+4*n+8*n*t) k : F) = -monomial e k := by
  have eq : e+4*n+8*n*t ≡ e+4*n [MOD 8*n] := Nat.add_mul_mod_self_left _ _ _
  exact (monomial_mod k eq).trans (monomial_flip e k)

private theorem as_mask (k : Fin (4*n)) {e : ℕ} (low : e < 4*n) :
    (monomial e k : F) = mask k e := monomial_low k low

theorem raw_zero (hn : 0 < n) (k : Fin (4*n)) :
    (rawBasis 0 k : F) = (n : F) * (mask k 0 + mask k 0) := by
  simpa only [Nat.zero_mul,Nat.mul_zero,as_mask k (by omega : 0 < 4*n)]
    using raw_multiple (F := F) hn 0 k

theorem raw_one (hn : 0 < n) (k : Fin (4*n)) :
    (rawBasis n k : F) = (n : F) * (mask k n - mask k (3*n)) := by
  have h := raw_multiple (F := F) hn 1 k
  rw [Nat.one_mul,show 7*1*n = 3*n+4*n+8*n*0 by ring,turn,
    as_mask k (by omega : n < 4*n),as_mask k (by omega : 3*n < 4*n),← sub_eq_add_neg] at h
  exact h

theorem raw_two (hn : 0 < n) (k : Fin (4*n)) : (rawBasis (2*n) k : F) = 0 := by
  rw [raw_multiple hn,show 7*2*n = 2*n+4*n+8*n*1 by ring,turn,add_neg_cancel,mul_zero]

theorem raw_three (hn : 0 < n) (k : Fin (4*n)) :
    (rawBasis (3*n) k : F) = (n : F) * (mask k (3*n) - mask k n) := by
  rw [raw_multiple hn,show 7*3*n = n+4*n+8*n*2 by ring,turn,
    as_mask k (by omega : 3*n < 4*n),as_mask k (by omega : n < 4*n),← sub_eq_add_neg]

end Cryptix.CertiAkita.QuadTrace
