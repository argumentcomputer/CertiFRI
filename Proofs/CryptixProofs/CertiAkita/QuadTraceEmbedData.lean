import CryptixProofs.CertiAkita.QuadTraceFlat

/-!
# The quadratic scalar inside the 4n-coefficient ring

The generator is Xⁿ + X⁻ⁿ = Xⁿ − X³ⁿ. Only the constant coefficient
and the two indicated offsets can be nonzero. Positivity of n keeps
these three addresses distinct.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadTrace

variable {F : Type*} [Field F] {n : ℕ}

def embed (x : E F) (j : Fin (4*n)) : F :=
  (if j.val = 0 then x.re else 0) + (if j.val = n then x.im else 0) -
    (if j.val = 3*n then x.im else 0)

theorem embed_zero (hn : 0 < n) (x : E F) : embed x (offset hn 0) = x.re := by
  have pos : 0 ≠ n := by omega
  have late : 0 ≠ 3*n := by omega
  simp [embed,offset_val,pos,late]

theorem embed_one (hn : 0 < n) (x : E F) : embed x (offset hn 1) = x.im := by
  have pos : n ≠ 0 := by omega
  have late : n ≠ 3*n := by omega
  simp [embed,offset_val,pos,late]

theorem embed_three (hn : 0 < n) (x : E F) : embed x (offset hn 3) = -x.im := by
  have addr : (offset hn 3).val = 3*n := rfl
  have pos : 3*n ≠ 0 := by omega
  have early : 3*n ≠ n := by omega
  simp only [embed,addr,ite_eq_right pos,ite_eq_right early,↓reduceIte,zero_add,zero_sub]

theorem embed_off (x : E F) (j : Fin (4*n)) (h0 : j.val ≠ 0)
    (h1 : j.val ≠ n) (h3 : j.val ≠ 3*n) : embed x j = 0 := by
  simp [embed,h0,h1,h3]

theorem embed_two (hn : 0 < n) (x : E F) : embed x (offset hn 2) = 0 := by
  have addr : (offset hn 2).val = 2*n := rfl
  exact embed_off x _ (by omega) (by omega) (by omega)

theorem embed_injective (hn : 0 < n) : Function.Injective (embed (F := F) (n := n)) := by
  intro x y eq
  apply QuadraticAlgebra.ext
  · exact (embed_zero hn x).symm.trans ((congrFun eq _).trans (embed_zero hn y))
  · exact (embed_one hn x).symm.trans ((congrFun eq _).trans (embed_one hn y))

theorem project_embed (hn : 0 < n) (two : (2 : F) ≠ 0) (x : E F) :
    project hn (embed x) = x := by
  rw [project,embed_zero,embed_one,embed_three]
  have im : (x.im - -x.im) / 2 = x.im := by rw [div_eq_iff two]; ring
  rw [im]

theorem sigma_embed (hn : 0 < n) (x : E F) :
    sigmaNeg (embed (n := n) x) = embed x := by
  funext i
  by_cases zero : i.val = 0
  · rw [sigmaNeg,ite_eq_left zero]
  · have inv : (opposite i).val = 4*n - i.val := by rw [opposite,dite_eq_right zero]
    have pos : (opposite i).val ≠ 0 := by omega
    have low : (opposite i).val = n ↔ i.val = 3*n := by omega
    have high : (opposite i).val = 3*n ↔ i.val = n := by omega
    simp only [sigmaNeg,ite_eq_right zero,embed,ite_eq_right pos,low,high,zero_add]
    ring

/-- Every nonzero residue is outside the scalar embedding's support. -/
theorem embed_residue (x : E F) (a : Fin 4) (i : Fin n) (nz : i.val ≠ 0) :
    blocks (embed x) a i = 0 := by
  have rem : (blockIndex a i).val % n = i.val := by
    rw [blockIndex_val,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt i.isLt]
  have avoid (b : ℕ) : (blockIndex a i).val ≠ b*n := by
    intro hit
    rw [hit,Nat.mul_mod_left] at rem
    exact nz rem.symm
  exact embed_off x _ (by simpa using avoid 0) (by simpa using avoid 1) (avoid 3)

end Cryptix.CertiAkita.QuadTrace
