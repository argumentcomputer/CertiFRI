import Cryptix.CertiAkita.AirWork
import CryptixProofs.CertiAkita.AirAdaptive

/-!
# Selective work on the two highest-degree AIR draws

Only the mixing and column challenges carry the extra test. For each
permitted answer there are eight answers with the same field decoding
and original work check. This counting argument concerns one digest,
not two independent oracles or an independence assumption on the prover.
-/

noncomputable section

namespace Cryptix.CertiAkita.OuterAir.Work

open Fp128 OuterGkr Cryptix.CertiFRI.Oracle
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical
set_option exponentiation.threshold 512

private def widen (x : F) : Qrom.Word :=
  ⟨x.val, lt_trans x.isLt (by decide : q < 2^128)⟩

abbrev Free := Fin (2^116) × Fin (2^125)

private def assemble (z : Ext × Free) : Digest64 :=
  Qrom.words.symm (widen z.1.re, widen z.1.im,
    ⟨z.2.1.val, lt_trans z.2.1.isLt (by decide : (2:ℕ)^116 < 2^128)⟩,
    ⟨z.2.2.val, lt_trans z.2.2.isLt (by decide : (2:ℕ)^125 < 2^128)⟩)

private theorem member {α β γ : Type} [Fintype β] [DecidableEq γ]
    (f : α × β → γ) {s : Finset α} {x : α} (hx : x ∈ s)
    {y : β} {z : γ} (hz : f (x,y) = z) :
    z ∈ (s ×ˢ (Finset.univ : Finset β)).image f :=
  Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,hz⟩

variable {n : ℕ}

private theorem fiber (k : Key n) (active : strict k = true)
    (d : Digest64) (r : Ext) (ok : OuterRound.draw? (filter k d) = some r) :
    ∃ z, assemble (r,z) = d := by
  have pass : passes d = true := by
    by_contra no
    have hf : filter k d = reject := by simp [filter, active, no]
    rw [hf,reject_none] at ok
    contradiction
  have hf : filter k d = d := by simp [filter, pass]
  rw [hf] at ok
  have final : (Qrom.unpack d).2.2.2.val < 2^125 := of_decide_eq_true pass
  unfold OuterRound.draw? at ok
  dsimp only at ok
  split at ok <;> try contradiction
  next hw =>
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact ⟨(⟨_,hw⟩,⟨_,final⟩), Qrom.words.symm_apply_apply d⟩

theorem draw_rate (k : Key n) (active : strict k = true)
    (s : Finset Ext) (hs : s.card ≤ 31) :
    FractionLE (fun d => ∃ r, OuterRound.draw? (filter k d) = some r ∧ r ∈ s)
      (5 / 2^268) := by
  let cover := s ×ˢ (Finset.univ : Finset Free)
  refine ⟨cover.image assemble, ?_, ?_⟩
  · have bound : (cover.image assemble).card ≤ 31 * 2^241 := by
      refine Finset.card_image_le.trans ?_
      have size : Fintype.card Free = 2^241 := by
        simp only [Free,Fintype.card_prod,Fintype.card_fin,← pow_add]
      simp only [cover, Finset.card_product, Finset.card_univ, size]
      exact Nat.mul_le_mul_right _ hs
    rw [Qrom.digest_card,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ ≤ (31:ℝ) * 2^241 := by exact_mod_cast bound
      _ ≤ _ := by norm_num
  · rintro d ⟨r,hd,mem⟩
    obtain ⟨z,eq⟩ := fiber k active d r hd
    exact member assemble mem eq

private theorem mix_rate (k : Key n) (active : strict k = true)
    (t : Trace) (ys : List Ext) (len : ys.length = n)
    (a b : OuterLogUp.Node) :
    FractionLE (fun d => mixed n t ys a b (filter k d)) (5 / 2^268) := by
  by_cases bad : a ≠ b ∨ Live n t ys
  · have deg : (gap t ys a b).natDegree ≤ 15 := by
      apply (OuterRound.polynomial_degree _ _).trans
      simp [residual]
    have hs : (gap t ys a b).roots.toFinset.card ≤ 31 :=
      (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (deg.trans (by decide)))
    refine (draw_rate k active _ hs).mono_left ?_
    rintro d ⟨_,r,hd,eq⟩
    refine ⟨r,hd,?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (gap_ne t ys len a b bad)]
    change (gap t ys a b).eval r = 0
    rw [gap, OuterRound.polynomial_eval, OuterRound.horner, OuterRound.horner]
    unfold OuterLogUp.mix at eq
    linear_combination eq
  · exact (FractionLE.false.mono_left (fun _ h => bad h.1)).mono_right (by positivity)

private theorem filtered (k : Key n) (test : strict k = true)
    (p : Ext → Prop) [DecidablePred p] (bound : (Finset.univ.filter p).card ≤ 31) :
    FractionLE (fun d => ∃ r, OuterRound.draw? (filter k d) = some r ∧ p r)
      (5 / 2^268) := by
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using draw_rate k test _ bound

theorem mark_rate (ctx : Context) (t : Trace) (k : Key n) :
    FractionLE (fun d => mark ctx t k (filter k d)) (5 / 2^268) := by
  cases k with
  | tree u => exact V2.mark_rate (fun _ => tree n ctx t) u
  | sc h ys len lam u =>
    exact OuterRound.Key.mark_rate
      (fun _ => summand ctx h ys lam t) (fun _ => lowDegree ctx h ys lam t) u
  | draw h link past size nonce =>
    by_cases last : past.length = n
    · simp only [mark,ite_eq_left last]
      exact mix_rate _ (by simp [strict,last]) t past last _ _
    · simp only [mark,filter,strict,last,decide_false,Bool.false_and,
        Bool.false_eq_true,ite_false]
      exact (lost_rate_one _ _ _ (by omega)).mono_right (by gcongr; norm_num)
  | batch h link point len targets width nonce =>
    by_cases bad : ∃ j < 32, atColumn targets j ≠ row point t j
    · have small := powers_roots 5 _ _ bad
      exact (filtered (.batch h link point len targets width nonce) rfl _ small).mono_left
        fun _ hit => hit.2
    · exact (FractionLE.false.mono_left (fun _ h => bad h.1)).mono_right (by positivity)

theorem selected_rate (ref : Reference) (k : Key n) :
    FractionLE (fun d => selectedMark ref k (filter k d)) (5 / 2^268) :=
  mark_rate ⟨.zero,(ref k.scope).1,(ref k.scope).2.1,[]⟩ (ref k.scope).2.2 k

end Cryptix.CertiAkita.OuterAir.Work
