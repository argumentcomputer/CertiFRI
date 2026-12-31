import CryptixProofs.CertiAkita.WeightedInter

/-!
# Backward reconstruction from the third scalar for M22

The line and sum-check events use the same progression of challenges.
The result applies to arbitrary round-entry weights and claims, including
a weight containing the high-half functional.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Inter

open Polynomial Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.Multilinear
open scoped Classical

attribute [local irreducible] ctx stage leaves logSize word candidates

variable {k m : ℕ} {D : Table} {u : InterSc3State m}

theorem recover (hk : k < 5) (clean : Clean k D u) (out : Folded k D u) :
    Open k D u.s2.s1.entry := by
  obtain ⟨_,ok₁,ok₂,ok₃,_,hκ⟩ := stage_ok hk
  obtain ⟨hdom,h32,_⟩ := shape hk
  obtain ⟨n₁,n₂,n₃⟩ := clean
  have first := not_or.mp n₁
  have second := not_or.mp n₂
  have third := not_or.mp n₃
  obtain ⟨P,B,deg,large,agree,exact₃⟩ := out
  rcases whir_three_fold_reconstruct_259 hdom h32 hκ ok₁ ok₂ ok₃
    (word k D u.s2.s1.entry.root) u.s2.s1.α0.toModel u.s2.α1.toModel u.α2.toModel
    deg large agree with bad₁|bad₂|bad₃|⟨Q,E,d,sub,size,atQ,he⟩
  · apply False.elim
    apply first.1
    rw [line,show (stage k).cert.thrLo + 2^1 - 1 = (stage k).cert.thrLo + 1 by omega]
    exact bad₁
  · apply False.elim
    apply second.1
    rw [line,show (stage k).cert.thrLo + 2^2 - 1 = (stage k).cert.thrLo + 3 by omega]
    exact bad₂
  · apply False.elim
    apply third.1
    rw [line,show (stage k).cert.thrLo + 2^3 - 1 = (stage k).cert.thrLo + 7 by omega]
    exact bad₃
  have mem : Q ∈ candidates k D u.s2.s1.entry.root := by
    rw [list_eq, mem_singleJohnsonList]
    exact ⟨d,size.trans (Finset.card_le_card fun z hz =>
      Finset.mem_filter.mpr ⟨sub hz,atQ z hz⟩)⟩
  rw [← he,polyTable_foldPoly,polyTable_foldPoly,polyTable_foldPoly] at exact₃
  have exact₂ : u.s2.claim2 = whirClaimSum u.s2.wt2
      (foldFirst u.s2.α1.toModel (foldFirst u.s2.s1.α0.toModel (polyTable (m+3) Q))) :=
    Classical.byContradiction fun ne => third.2 ⟨Q,mem,ne,exact₃⟩
  have exact₁ : u.s2.s1.claim1 = whirClaimSum u.s2.s1.wt1
      (foldFirst u.s2.s1.α0.toModel (polyTable (m+3) Q)) :=
    Classical.byContradiction fun ne => second.2 ⟨Q,mem,ne,exact₂⟩
  exact ⟨Q,mem,Classical.byContradiction fun ne => first.2 ⟨Q,mem,ne,exact₁⟩⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.Inter
