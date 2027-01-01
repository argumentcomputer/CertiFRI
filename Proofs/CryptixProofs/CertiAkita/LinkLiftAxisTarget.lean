import CryptixProofs.CertiAkita.LinkLiftAxisMoments
import CryptixProofs.CertiWHIR.Exec.WhirRefines

/-!
# Checked AIR target and public dimensions

The verifier uses the same twenty powers of the sampled quintic mixer
for the target and the second axis. The equality compares four times
the target with the evaluation before the signed lift divides by four.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkAxis

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open Cryptix.CertiWHIR.Exec.Ext5AirSound
  (ext5_toModel_zero ext5_toModel_add ext5_toModel_mul toModel_injective)
open Cryptix.CertiWHIR.Exec.Refines (powersExt5_refines)
open LinkWire (Transcript)
open LinkLift (unflatten Bounded)

def mixer (t : Transcript) : Fp5Model := (GoldilocksExt5.ofBasis t.gold).toModel

def mixedTarget (t : Transcript) (o : OuterAirTransparentResult) : Fp5Model :=
  ∑ i : Fin 20, (o.targets.getD i.val GoldilocksExt5.zero).toModel * mixer t ^ i.val

theorem power_at (t : Transcript) (i : ℕ) (hi : i < 20) :
    ((powers t).getD i GoldilocksExt5.zero).toModel = mixer t ^ i := by
  have spec := powersExt5_refines (GoldilocksExt5.ofBasis t.gold) 20
  have live : i < (powers t).size := by rw [powers,spec.1]; exact hi
  rw [← Array.getElem_eq_getD (h := live)]
  exact spec.2 i live

theorem mixed_model (t : Transcript) (o : OuterAirTransparentResult) :
    (mixed o.targets (powers t)).toModel = mixedTarget t o := by
  let term := fun i => (o.targets.getD i GoldilocksExt5.zero).mul
    ((powers t).getD i GoldilocksExt5.zero)
  have aux (n : ℕ) :
      ((List.range n).foldl (fun a i => a.add (term i)) GoldilocksExt5.zero).toModel =
        ∑ i : Fin n, (term i.val).toModel := by
    induction n with
    | zero => simp [ext5_toModel_zero]
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ext5_toModel_add,
        ih,Fin.sum_univ_castSucc]
      rfl
  refine (aux 20).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [term]
  rw [ext5_toModel_mul,power_at t i.val i.isLt]

private theorem four_sum {R : Type*} [CommRing R] (x : R) : x+x+x+x = 4*x := by ring

theorem four_model (t : Transcript) (o : OuterAirTransparentResult) :
    (fourTarget o.targets (powers t)).toModel = 4 * mixedTarget t o := by
  rw [fourTarget,ext5_toModel_add,ext5_toModel_add,ext5_toModel_add,mixed_model,four_sum]

theorem target_iff (t : Transcript) (o : OuterAirTransparentResult) :
    momentValue t.moments = fourTarget o.targets (powers t) ↔
      LinkLift.reduce (unflatten t.moments) = mixedTarget t o := by
  rw [← toModel_injective.eq_iff,moment_model,four_model,LinkLift.reduce,
    div_eq_iff LinkLift.four_ne,mul_comm (mixedTarget t o)]

theorem nv_iff (m n : ℕ) :
    nv? m = some n ↔ (m = 24 ∧ n = 30) ∨ (m = 27 ∧ n = 32) := by
  constructor
  · intro h
    unfold nv? at h
    split at h <;> cases h <;> simp
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> rfl

structure Domain (t : Transcript) (o : OuterAirTransparentResult) : Prop where
  modes : (o.zWhir.size = 24 ∧ t.nv = 30) ∨ (o.zWhir.size = 27 ∧ t.nv = 32)
  nonce : t.nonce < 16
  gold : t.gold.size = 5
  targets : o.targets.size = 20
  length : t.moments.size = 5*127
  bounded : Bounded (unflatten t.moments)

theorem domain_iff (t : Transcript) (o : OuterAirTransparentResult) :
    shape t o = true ↔ Domain t o := by
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq,nv_iff,
    Array.all_eq_true_iff_forall_mem]
  constructor
  · rintro ⟨⟨m,n,g,tg,len⟩,ok⟩
    exact ⟨m,n,g,tg,len,(LinkLift.bounded_iff len).mpr ok⟩
  · intro h
    exact ⟨⟨h.modes,h.nonce,h.gold,h.targets,h.length⟩,
      (LinkLift.bounded_iff h.length).mp h.bounded⟩

variable {t : Transcript} {o : OuterAirTransparentResult}

theorem Domain.dimensions (h : Domain t o) :
    t.nv/2 ≤ o.zWhir.size ∧ 20 * 2^(o.zWhir.size-t.nv/2) ≤ 2^(t.nv/2) ∧
    2^(t.nv/2) * 2^(t.nv/2) ≤ 2^32 := by
  rcases h.modes with ⟨m,n⟩ | ⟨m,n⟩ <;> rw [m,n] <;> decide

theorem axes_model (t : Transcript) (o : OuterAirTransparentResult) (axes : Axes) :
    axes? t o = some axes ↔ Domain t o ∧
      LinkLift.reduce (unflatten t.moments) = mixedTarget t o ∧
      factors (t.nv/2) o.zWhir (powers t) = axes := by
  rw [axes_iff,domain_iff,target_iff]

end Cryptix.CertiAkita.LinkAxis
