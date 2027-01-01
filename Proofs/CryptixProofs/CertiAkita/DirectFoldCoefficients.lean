import CryptixProofs.CertiAkita.DirectFoldTarget

/-!
# Coefficientwise characterization for all 1,889 positions

Recovering separate equations from the batched identity is reversible.
The converse uses the degree bound for the actual residual and the
prescribed values of the probe on monomials only.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

theorem expand (p : Polynomial L) (small : p.natDegree ≤ 1888) (a : E) :
    p.eval (model a) = ∑ i : Index, model a ^ i.val * p.coeff i.val := by
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < 1889 by omega),
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem recover_coefficient (p : Polynomial L) (small : p.natDegree ≤ 1888)
    (i : Index) (b : Probe (spike i.val)) :
    b.read (fun a => p.eval (model a)) = p.coeff i.val := by
  simp only [expand p small]
  rw [Probe.total]
  have hk (k : Index) :
      b.read (fun a => model a ^ k.val * p.coeff k.val) =
        spike i.val k.val * p.coeff k.val := by
    rw [Probe.times,b.monomial _ k.isLt]
  simp [hk,spike,Fin.val_inj]

theorem separates (f : E → L) (degreeBound : Poly 1888 f) :
    (∀ a, f a = 0) ↔ ∀ r : Row, ∀ b : Probe (selectRow r), b.read f = 0 := by
  constructor
  · intro all r b
    rw [show f = 0 from funext all,map_zero]
  · intro rows
    obtain ⟨p,small,values⟩ := degreeBound
    have atSlot (i : Index) : p.coeff i.val = 0 := by
      obtain ⟨r,rfl⟩ := order.surjective i
      obtain ⟨b⟩ := available (selectRow r)
      rw [← recover_coefficient p small (order r) b]
      simp only [values]
      exact rows r b
    intro a
    rw [← values,expand p small]
    exact Finset.sum_eq_zero fun i _ => by rw [atSlot,mul_zero]

open DigitCheck (Shape)
def against (s : Shape) (u : Array F) (f : List E → L) :=
  ∑ i : Fin (2^(s.n+2)), f (corner (s.n+2) i.val) * cell u i.val

theorem collect (w : ℕ → L) (s : Shape) (u : Array F)
    {f : E → List E → E} {v : List E → L} (h : ∀ xs, Pick w 0 (fun a => f a xs) (v xs))
    (p : Probe w) : p.read (fun a => weighted s u (f a)) = against s u v := by
  unfold weighted against
  rw [Probe.total]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Probe.times,(h _).read]

end Cryptix.CertiAkita.Direct.Product.Fold
