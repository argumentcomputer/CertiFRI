import CryptixProofs.CertiAkita.V7SamplePhysical
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# Total field projection for the independent v7 sampling experiment

The simulation allocates one independent auxiliary field element per
extension draw. Only exhaustion uses it. The physical reader remains
partial, and an accepted sample must have the success bit as well as
the projected value. This completion gives a balanced total map for
the sponge theorem without treating exhaustion as verification success.
-/

namespace Cryptix.CertiAkita.V7Sample

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_prod avg_const avg_indicator)

abbrev Source := Blocks 40 × Fp5Model

def fill (x : Source) : Fp5Model := (extModel x.1).getD x.2

theorem on_success {b : Blocks 40} {x : Fp5Model} (h : extModel b = some x)
    (fallback : Fp5Model) : fill (b,fallback) = x := by
  simp only [fill,h,Option.getD_some]

theorem on_failure {b : Blocks 40} (h : extModel b = none)
    (fallback : Fp5Model) : fill (b,fallback) = fallback := by
  simp only [fill,h,Option.getD_none]

theorem accepted_iff (b : Blocks 40) (fallback x : Fp5Model) :
    extModel b = some x ↔ (extModel b).isSome = true ∧ fill (b,fallback) = x := by
  cases h : extModel b with
  | none => simp
  | some y => simp [on_success h]

theorem physical_fill {c : V7Challenger} (boundary : Boundary c) {x : GoldilocksExt5}
    (ok : (V7Challenger.sampleExt5Aux 64 c).2 = some x) (fallback : Fp5Model) :
    fill (physical 40 c,fallback) = x.toModel :=
  on_success (by rw [physical_model boundary,ok];rfl) fallback

theorem physical_failure {c : V7Challenger} (boundary : Boundary c)
    (fail : (V7Challenger.sampleExt5Aux 64 c).2 = none) (fallback : Fp5Model) :
    (extModel (physical 40 c)).isSome = false ∧ fill (physical 40 c,fallback) = fallback := by
  have none : extModel (physical 40 c) = Option.none := by
    rw [physical_model boundary,fail];rfl
  exact ⟨by rw [none];rfl,on_failure none fallback⟩

private theorem fallback_mass {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (v : Option C) (x : C) :
    avg (fun y => if v.getD y = x then (1 : ℝ) else 0) =
      (if v = some x then 1 else 0) +
        (if v = none then 1 else 0) / (Fintype.card C : ℝ) := by
  cases v with
  | none => simp [avg]
  | some a =>
    simp only [Option.getD_some,Option.some.injEq,reduceCtorEq,ite_false,zero_div,add_zero]
    by_cases h : a = x <;> simp [h,avg_const]

private theorem avg_div {U : Type} [Fintype U] (f : U → ℝ) (c : ℝ) :
    avg (fun u => f u / c) = avg f / c := by
  rw [avg,avg,←Finset.sum_div,div_right_comm]

/-- The rejected mass is distributed equally across the whole field. -/
theorem fill_mass (x : Fp5Model) :
    avg (fun u : Source => if fill u = x then (1 : ℝ) else 0) =
      1 / (Fintype.card Fp5Model : ℝ) := by
  unfold fill
  rw [avg_prod]
  simp only [fallback_mass,avg_add,avg_div,extModel_mass,extModel_none]
  rw [←add_div,add_sub_cancel]

theorem fill_fiber (x : Fp5Model) :
    Fintype.card {u : Source // fill u = x} = Fintype.card (Blocks 40) := by
  have full : (Fintype.card Source : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have nonzero : (Fintype.card Fp5Model : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := fill_mass x
  rw [avg_indicator,div_eq_iff full,Fintype.card_prod,Nat.cast_mul,
    mul_comm (Fintype.card (Blocks 40) : ℝ),←mul_assoc,one_div,inv_mul_cancel₀ nonzero,one_mul] at h
  rw [Fintype.card_subtype]
  exact Nat.cast_injective (R := ℝ) h

/-- A separate enumeration inside each fiber preserves the sampled
coordinate. Its residual size is the number of 40-block tapes. -/
noncomputable def split : Source ≃ Fp5Model × Blocks 40 :=
  (Equiv.sigmaFiberEquiv fill).symm.trans
    ((Equiv.sigmaCongrRight (β₂ := fun _ => Blocks 40)
      fun x => Fintype.equivOfCardEq (fill_fiber x)).trans
      (Equiv.sigmaEquivProd Fp5Model (Blocks 40)))

theorem split_first (u : Source) : (split u).1 = fill u := rfl

theorem fill_balanced : Balanced fill :=
  ⟨Blocks 40,inferInstance,split,split_first⟩

theorem fill_product (ι : Type) [Finite ι] :
    Balanced (fun (u : ι → Source) (i : ι) => fill (u i)) :=
  fill_balanced.postcomp

theorem fill_fraction {p : Fp5Model → Prop} {ε : ℝ} (h : FractionLE p ε) :
    FractionLE (fun u => p (fill u)) ε :=
  h.comap fill_balanced

end Cryptix.CertiAkita.V7Sample
