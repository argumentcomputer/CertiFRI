import CryptixProofs.CertiAkita.Transition
import CryptixProofs.CertiFRI.Qrom.StarkPinnedQrom

/-!
# A sharp entry cost for a mutable compressed-database predicate

The entry and exit estimates apply to different fibers of one
query. On a fiber whose missing entry is good, the Akita squared
bound costs eight times the entry fraction. When the missing
entry is bad, a good input must be supported on the restoring
answers. CertiFRI's estimate for this case costs twenty times
their fraction. Summing over disjoint fibers keeps the maximum.
-/

namespace Cryptix.CertiAkita.Qrom

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom

variable {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]

/-- One fiber at a fixed query key and fixed values away from it.
The input vanishes on each bad component, including the blank
component if erasing the entry makes the predicate true. -/
theorem mutable_fiber_sq {V : Y → QState W → QState W}
    (unitary : ∀ u, IsUnitary (V u)) (bad : Option Y → Prop) [DecidablePred bad]
    {enter leave : ℝ}
    (inRate : ¬bad none → FractionLE (fun y => bad (some y)) enter)
    (outRate : bad none → FractionLE (fun y => ¬bad (some y)) leave)
    (f : QState (W × Option Y)) (zero : ∀ w o, bad o → f (w,o) = 0) :
    sqNorm (proj (fun p => bad p.2) (compressedOracleFiber V f)) ≤
      max (8 * enter) (20 * leave) * sqNorm f := by
  by_cases base : bad none
  · let G := fun u => ¬bad (some u)
    have vanish : ∀ w u, ¬G u → f (w,some u) = 0 :=
      fun w u h => zero w _ (not_not.mp h)
    have same : proj (fun p => bad p.2) (compressedOracleFiber V f) =
        proj (fiberNotG G) (compressedOracleFiber V f) := by
      funext ⟨w,o⟩
      cases o <;> simp [proj,fiberNotG,G,base]
    rw [same]
    exact (compressedOracleFiber_unbad_bound (G := G) unitary (outRate base) f
      (fun w => zero w none base) vanish).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (sqNorm_nonneg _))
  · let B := fun u => bad (some u)
    have same : proj (fun p => bad p.2) (compressedOracleFiber V f) =
        proj (fiberBad B) (compressedOracleFiber V f) := by
      funext ⟨w,o⟩
      cases o with
      | none => simp [proj,fiberBad,base]
      | some => rfl
    rw [same]
    exact (fiber_sq (B := B) unitary (inRate base) f (fun w _ => zero w _)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sqNorm_nonneg _))

omit [Nonempty Y] in
private theorem split (φ : QState (COState (X × W) X Y)) :
    sqNorm φ = ∑ x : X, ∑ rest : {z : X // z ≠ x} → Option Y,
      sqNorm (fun p : W × Option Y => φ ((x,p.1),extendDB x rest p.2)) := by
  rw [sqNorm,← Equiv.sum_comp (coFiberEquiv X W Y).symm]
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,coFiberEquiv,Equiv.coe_fn_symm_mk,sqNorm]
  rfl

theorem mutable_transition_bound
    {V : X → Y → QState W → QState W} (hV : ∀ x y, IsUnitary (V x y))
    (bad : (X → Option Y) → Prop) [DecidablePred bad]
    {k : ℕ} {enter leave : ℝ} (positive : 0 ≤ max (8 * enter) (20 * leave))
    (inRate : ∀ D x, dbSize D ≤ k → D x = none → ¬bad D →
      FractionLE (fun y : Y => bad (Function.update D x (some y))) enter)
    (outRate : ∀ D x, dbSize D ≤ k → D x = none → bad D →
      FractionLE (fun y : Y => ¬bad (Function.update D x (some y))) leave)
    {ψ : QState (COState (X × W) X Y)}
    (support : ∀ s, ψ s ≠ 0 → dbSize s.2 ≤ k) :
    normQ (proj (fun s => bad s.2) (compressedOracle V (proj (fun s => ¬bad s.2) ψ))) ≤
      Real.sqrt (max (8 * enter) (20 * leave)) * normQ ψ := by
  unfold normQ
  rw [← Real.sqrt_mul positive]
  apply Real.sqrt_le_sqrt
  rw [split,split ψ,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun rest _ => ?_
  let full := fun o => bad (extendDB x rest o)
  let g : QState (W × Option Y) := fun p => ψ ((x,p.1),extendDB x rest p.2)
  let f := proj (fun p : W × Option Y => ¬full p.2) g
  have action :
      (fun p : W × Option Y =>
        proj (fun s : COState (X × W) X Y => bad s.2)
          (compressedOracle V (proj (fun s => ¬bad s.2) ψ))
          ((x,p.1),extendDB x rest p.2)) =
      proj (fun p => full p.2) (compressedOracleFiber (V x) f) := by
    funext p
    simp only [proj,compressedOracle_on_fiber]
    rfl
  rw [action]
  by_cases hf : f = 0
  · refine (sqNorm_proj_le _ _).trans ?_
    rw [(isUnitary_compressedOracleFiber (hV x)).preserve_sqNorm,hf,sqNorm_zero]
    exact mul_nonneg positive (sqNorm_nonneg _)
  have zero : ∀ w o, full o → f (w,o) = 0 := fun w o h => by simp [f,proj,h]
  obtain ⟨⟨w,o⟩,hw⟩ := Function.ne_iff.mp hf
  have good : ¬full o := fun h => hw (zero w o h)
  have supp : ψ ((x,w),extendDB x rest o) ≠ 0 := by simpa [f,proj,good,g] using hw
  have size := (dbSize_none_le_extend x rest o).trans (support _ supp)
  apply le_trans _ (mul_le_mul_of_nonneg_left (sqNorm_proj_le (fun p : W × Option Y => ¬full p.2) g) positive)
  refine mutable_fiber_sq (hV x) full ?_ ?_ f zero
  · intro base
    have h := inRate _ x size (extendDB_self x rest none) base
    simpa only [update_extendDB] using h
  · intro base
    have h := outRate _ x size (extendDB_self x rest none) base
    simpa only [update_extendDB] using h

end Cryptix.CertiAkita.Qrom
