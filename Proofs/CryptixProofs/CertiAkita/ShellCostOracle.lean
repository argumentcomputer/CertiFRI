import CryptixProofs.CertiAkita.ShellCostCircuit

/-!
# A refreshed scalar call costs one call to the original oracle

Add an independent uniform digest register. At the selected key, swap
the answer into that register before querying, then swap back and apply
the supplied digest locally. XOR preserves the uniform superposition.
The auxiliary register returns to its initial state for every input,
so it can be reused, including during reversal.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellCost

open ShellTicket
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Qrom
open Qrom.Reprogram
open scoped Classical

variable {p : Plan} {W : Type} [Fintype W]

def extend (ψ : Vec p W) : Vec p (W × Digest64) :=
  euclidean fun t =>
    ψ (t.1,t.2.1,t.2.2.1) / ((Real.sqrt (Fintype.card Digest64 : ℝ) : ℝ) : ℂ)

private theorem uniform (z : ℂ) :
    (∑ _ : Digest64, ‖z / ((Real.sqrt (Fintype.card Digest64 : ℝ) : ℝ) : ℂ)‖^2) = ‖z‖^2 := by
  have pos : 0 < (Fintype.card Digest64 : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt pos.le,
    mul_div_cancel₀ _ pos.ne']

theorem extend_norm (ψ : Vec p W) : ‖extend ψ‖^2 = ‖ψ‖^2 := by
  rw [extend,euclidean_sq,sqNorm,EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type,uniform]

variable (x : Lane p) (d : Digest64)

def swapAt (s : Register p (W × Digest64)) : Register p (W × Digest64) :=
  if s.1 = x then (s.1,s.2.2.2,s.2.2.1,s.2.1) else s

def toggleAt (s : Register p (W × Digest64)) : Register p (W × Digest64) :=
  if s.1 = x then (s.1,(Qrom.xor d).symm s.2.1,s.2.2) else s

omit [Fintype W] in
theorem swap_twice : Function.Involutive (swapAt (W := W) x) := by
  rintro ⟨v,y,w,a⟩
  by_cases eq : v = x <;> simp [swapAt,eq]

omit [Fintype W] in
theorem toggle_twice : Function.Involutive (toggleAt (W := W) x d) := by
  have inv : Function.Involutive (Qrom.xor d).symm := fun y => (Qrom.xor d).symm_apply_apply y
  rintro ⟨v,y,w,a⟩
  by_cases eq : v = x <;> simp [toggleAt,eq,inv y]

def permute (π : Equiv.Perm (Register p W)) : Iso p W :=
  reversible _ (isUnitary_permUnitary π)

/-- All three fixed operations use only the observed address and
the challenge digest. The sole call has no override. -/
def physical : Circuit p (W × Digest64) :=
  let swapGate := Circuit.fixed (permute (swap_twice x).toPerm)
  let turn := Circuit.fixed (permute (toggle_twice x d).toPerm)
  .seq swapGate (.seq (.call none) (.seq swapGate turn))

theorem physical_calls : (physical (W := W) x d).calls = 1 := rfl

theorem physical_eval (H : ShellTicket.Table p) (ψ : Vec p W) :
    (physical x d).eval H (extend ψ) = extend (query (Function.update H x d) ψ) := by
  ext ⟨v,y,w,a⟩
  let z := swapAt x (toggleAt x d (v,y,w,a))
  change extend ψ (swapAt x (z.1,(Qrom.xor (H z.1)).symm z.2.1,z.2.2)) =
    extend (query (Function.update H x d) ψ) (v,y,w,a)
  by_cases eq : v = x
  · subst v
    simp only [z,swapAt,toggleAt,ite_true,query_apply,extend,euclidean,PiLp.toLp_apply,
      ask,Function.update_self]
  · simp only [z,swapAt,toggleAt,ite_eq_right eq,query_apply,extend,euclidean,PiLp.toLp_apply,
      ask,Function.update_of_ne eq]

end Cryptix.CertiAkita.Shallow.ShellCost
