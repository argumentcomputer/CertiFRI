import CryptixProofs.CertiAkita.ReprogramLanes

/-!
# The exact cost of the work-only lane

Decompose the last digest into a high 18-bit word and its remaining
494 bits. All other lanes and unused challenge bits remain intact.
The change of variables holds for every real-valued observable, even
when it depends on the entire work digest.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open Quantum.Track

abbrev Other := {j : Fin 9 // j ≠ 8} → Digest64
abbrev Paid := Tail × Other × Qrom.Word × Qrom.Word × Qrom.Word × Fin (2^110)

private def highLow : Fin (2^18) × Fin (2^110) ≃ Qrom.Word := finProdFinEquiv

private def unpack : Rest ≃ Tail × Qrom.Words × Other :=
  Equiv.prodCongr (Equiv.refl _)
    ((Equiv.funSplitAt (8 : Fin 9) Digest64).trans (Equiv.prodCongr Qrom.words (Equiv.refl _)))

private def rearrange : Fin (2^18) × Paid ≃ Tail × Qrom.Words × Other where
  toFun
    | (hi,t,r,a,b,c,lo) => (t,(a,b,c,highLow (hi,lo)),r)
  invFun
    | (t,(a,b,c,w),r) => ((highLow.symm w).1,t,r,a,b,c,(highLow.symm w).2)
  left_inv p := by
    obtain ⟨hi,t,r,a,b,c,lo⟩ := p
    simp only [Equiv.symm_apply_apply]
  right_inv p := by
    obtain ⟨t,⟨a,b,c,w⟩,r⟩ := p
    simp only [Prod.mk.eta,Equiv.apply_symm_apply]

def splitWork : Fin (2^18) × Paid ≃ Rest := rearrange.trans unpack.symm

def embed (u : Paid) : Rest := splitWork (0,u)

private theorem high_zero (hi : Fin (2^18)) (lo : Fin (2^110)) :
    (highLow (hi,lo)).val < 2^110 ↔ hi = 0 := by
  change lo.val + 2^110 * hi.val < 2^110 ↔ hi = 0
  rw [Fin.ext_iff,Fin.val_zero]
  omega

theorem split_work_iff (z : Fin (2^18)) (u : Paid) :
    Paired.work ((splitWork (z,u)).2 8) = true ↔ z = 0 := by
  obtain ⟨t,r,a,b,c,lo⟩ := u
  let p := (z,t,r,a,b,c,lo)
  have eq : Qrom.unpack ((splitWork p).2 8) = (a,b,c,highLow (z,lo)) :=
    congrArg (fun v => v.2.1) (unpack.apply_symm_apply (rearrange p))
  rw [Paired.work,decide_eq_true_eq,eq]
  exact high_zero z lo

theorem embedded (u : Paid) : Paired.work ((embed u).2 8) = true :=
  (split_work_iff 0 u).mpr rfl

theorem embed_injective : Function.Injective embed :=
  fun _ _ eq => (Prod.mk.inj (splitWork.injective eq)).2

theorem paid_iff (u : Rest) : Paired.work (u.2 8) = true ↔ ∃! p : Paid, embed p = u := by
  constructor
  · obtain ⟨⟨z,p⟩,rfl⟩ := splitWork.surjective u
    intro h
    obtain rfl := (split_work_iff z p).mp h
    exact ⟨p,rfl,fun _ eq => embed_injective eq⟩
  · rintro ⟨p,rfl,_⟩
    exact embedded p

theorem work_average (f : Rest → ℝ) :
    avg (fun u : Rest => if Paired.work (u.2 8) then f u else 0) =
      (1/(2:ℝ)^18) * avg (fun u : Paid => f (embed u)) := by
  rw [← avg_equiv splitWork,avg_prod]
  have cases (z : Fin (2^18)) :
      avg (fun u : Paid =>
        if Paired.work ((splitWork (z,u)).2 8) then f (splitWork (z,u)) else 0) =
      if z = 0 then avg (fun u : Paid => f (embed u)) else 0 := by
    by_cases h : z = 0
    · subst z
      simp only [split_work_iff,ite_true]
      rfl
    · simp only [split_work_iff,h,ite_false,avg_zero]
  simp_rw [cases]
  rw [avg,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,one_div_mul_eq_div]

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
