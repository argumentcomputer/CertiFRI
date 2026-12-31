import CryptixProofs.CertiAkita.FiberBound

/-!
# A squared-norm transition estimate for a compressed query

Regroup the state by the queried key and the database away from that
key. In every fiber with nonzero good input, removing the queried entry
leaves a good database within the size budget. Thus the fresh-entry
fraction applies. Summing the fiber estimates preserves their constant.
-/

namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom

variable {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]

omit [Nonempty Y] in
private theorem split_sqNorm (φ : QState (COState (X × W) X Y)) :
    sqNorm φ = ∑ x : X, ∑ rest : {z : X // z ≠ x} → Option Y,
      sqNorm (fun p : W × Option Y => φ ((x, p.1), extendDB x rest p.2)) := by
  rw [sqNorm, ← Equiv.sum_comp (coFiberEquiv X W Y).symm]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, coFiberEquiv, Equiv.coe_fn_symm_mk, sqNorm]
  rfl

/-- Lift a squared transition bound on one answer register to the norm
of the global transition from the good to the bad subspace. -/
theorem transition_bound
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (Bad : (X → Option Y) → Prop) [DecidablePred Bad]
    {k : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hMono : ∀ D x u, Bad (Function.update D x none) → Bad (Function.update D x (some u)))
    (hFrac : ∀ D x, dbSize D ≤ k → D x = none → ¬ Bad D →
      FractionLE (fun u : Y => Bad (Function.update D x (some u))) ε)
    {ψ : QState (COState (X × W) X Y)}
    (hsupp : ∀ s, ψ s ≠ 0 → dbSize s.2 ≤ k) :
    normQ (proj (fun s => Bad s.2) (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))) ≤
      Real.sqrt (8 * ε) * normQ ψ := by
  unfold normQ
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 8 * ε)]
  apply Real.sqrt_le_sqrt
  rw [split_sqNorm, split_sqNorm ψ, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun rest _ => ?_
  let full := fun u => Bad (extendDB x rest u)
  let g : QState (W × Option Y) := fun p => ψ ((x, p.1), extendDB x rest p.2)
  let f := proj (fun p : W × Option Y => ¬ full p.2) g
  have action :
      (fun p : W × Option Y =>
        proj (fun s : COState (X × W) X Y => Bad s.2)
          (compressedOracle V (proj (fun s => ¬ Bad s.2) ψ))
          ((x, p.1), extendDB x rest p.2)) =
      proj (fun p => full p.2) (compressedOracleFiber (V x) f) := by
    funext p
    simp only [proj, compressedOracle_on_fiber]
    rfl
  rw [action]
  by_cases hf : f = 0
  · refine (sqNorm_proj_le _ _).trans ?_
    rw [(isUnitary_compressedOracleFiber (hV x)).preserve_sqNorm, hf, sqNorm_zero]
    exact mul_nonneg (by positivity) (sqNorm_nonneg _)
  obtain ⟨⟨w, o⟩, hw⟩ := Function.ne_iff.mp hf
  have good : ¬ full o := by
    intro h
    exact hw (by simp [f, proj, h])
  have supp : ψ ((x,w), extendDB x rest o) ≠ 0 := by
    simpa [f, proj, good, g] using hw
  have size := (dbSize_none_le_extend x rest o).trans (hsupp _ supp)
  have base : ¬ full none := by
    cases o with
    | none => exact good
    | some u =>
      intro h
      have hm := hMono (extendDB x rest none) x u
      rw [update_extendDB, update_extendDB] at hm
      exact good (hm h)
  let B := fun u => full (some u)
  have frac : FractionLE B ε := by
    refine (hFrac _ x size (extendDB_self x rest none) base).mono_left ?_
    intro u hu
    rw [update_extendDB]
    exact hu
  have vanish : ∀ w u, B u → f (w, some u) = 0 := by
    intro w u hu
    change full (some u) at hu
    simp [f, proj, hu]
  have same : proj (fun p => full p.2) (compressedOracleFiber (V x) f) =
      proj (fiberBad B) (compressedOracleFiber (V x) f) := by
    funext ⟨w, o⟩
    cases o with
    | none => simp [proj, fiberBad, base]
    | some u => rfl
  rw [same]
  exact (fiber_sq (hV x) frac f vanish).trans
    (mul_le_mul_of_nonneg_left (sqNorm_proj_le _ g) (by positivity))

end Cryptix.CertiAkita.Qrom
