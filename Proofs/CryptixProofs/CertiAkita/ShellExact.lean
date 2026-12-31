import CryptixProofs.CertiAkita.ShellSupply

/-!
# Exact block recovery against a fixed supplied table

The extractor records two responses on one state and runs the packed
checker. It never needs the reference table. The experiment scores the
returned block by equality with the supplied one. A separate script
uses the table to turn disagreement in the original experiment into a
validated matrix witness.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow.ShellTicket

open Cryptix.CertiBlake2b (Digest64)
open Fp128 Fp128.UnitShell Quantum.DistinctProbe
open scoped Classical

variable {B W : Type} (p : Plan) (rows : ∀ v, Rows (atSite p v))
  (src : ∀ v, Supply (rows v)) (choose : B → Lane p) (P : B → Oracle p → Prop)
  (value : ∀ x : Lane p, B → (rows x.1).Value)

def correct (H : Table p) (x : Lane p) (d e : Digest64) (a b : (rows x.1).Value) :=
  let s := rows x.1
  ∃ i : Fin s.m, Fin.castLE s.fit i = x.2 ∧
    Recover.extract? (atSite p x.1) s.h s.A s.images i
      (window p (refresh p H x d) x.1 s.fit)
      (window p (refresh p H x e) x.1 s.fit) a b = some ((src x.1).xs.get i)

attribute [local irreducible] Recover.extract? Recover.check Recover.image Recover.fold slot

theorem correct_iff (H : Table p) (x : Lane p) (d e : Digest64)
    (diff : slot (atSite p x.1) d ≠ slot (atSite p x.1) e) :
    correct p rows src H x d e (reference p rows src x (refresh p H x d))
      (reference p rows src x (refresh p H x e)) ↔ x.2.val < (rows x.1).m := by
  constructor
  · rintro ⟨i,hi,_⟩
    rw [← hi]
    exact i.isLt
  · rcases x with ⟨v,j⟩
    intro live
    let i : Fin (rows v).m := ⟨j.val,live⟩
    refine ⟨i,rfl,?_⟩
    have h := Recover.honest (rows v).positive
      ((neighbors_iff p H v (rows v).fit i d e).mpr diff) (rows v).A (src v).xs
    rw [(src v).pin] at h
    exact h

variable [Fintype W]

def exactBlock : Statistic p B W := fun H x U ψ =>
  let V := pass p choose (bounded p rows src choose P value) H x
  both fun d e =>
    if slot (atSite p x.1) d = slot (atSite p x.1) e then 0 else
    ∑ a, ∑ b, if correct p rows src H x d e a b then
      ‖pair U V (fun _ => value x) d e ψ a b‖^2 else 0

private theorem single {R : Type} [Fintype R] (f : R → R → ℝ)
    (pos : ∀ a b, 0 ≤ f a b) (a b : R) :
    f a b ≤ ∑ c, ∑ d, f c d :=
  (Finset.single_le_sum (f := f a) (fun d _ => pos a d) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun c => ∑ d, f c d)
      (fun c _ => Finset.sum_nonneg fun d _ => pos c d) (Finset.mem_univ a))

private theorem component {S R : Type} [Fintype S] {C : Type} (U : Quantum.Strategy S C B)
    (V : C → B → Prop) (out : B → R) (f : C → R) (d : C) (ψ : Quantum.State S) :
    U.accept (fun e b => V e b ∧ out b = f e) d ψ =
      select U V (fun _ => out) d (f d) ψ := by
  apply (U.act d).injective
  simp only [select,Quantum.Strategy.accept,LinearIsometryEquiv.apply_symm_apply]

theorem lower_exact (H : Table p) (x : Lane p)
    (U : Quantum.Strategy (Register p W) Digest64 B) (ψ : Quantum.State (Register p W)) :
    let V := bounded p rows src choose P value
    twice p choose (agrees p choose V value (reference p rows src)) H x U ψ ≤
      exactBlock p rows src choose P value H x U ψ := by
  intro V
  rw [twice,pass_agrees]
  let ok := pass p choose V H x
  let f := fun d => reference p rows src x (refresh p H x d)
  refine mono fun d e => ?_
  by_cases eq : slot (atSite p x.1) d = slot (atSite p x.1) e
  · rw [ite_eq_left eq,ite_eq_left eq]
  rw [ite_eq_right eq,ite_eq_right eq,component,component]
  let amp := pair U ok (fun _ => value x) d e ψ
  let score := fun a b => if correct p rows src H x d e a b then ‖amp a b‖^2 else (0:ℝ)
  have pos : ∀ a b, 0 ≤ score a b := by
    intro a b
    unfold score
    split
    · exact sq_nonneg _
    · exact le_rfl
  refine le_trans ?_ (single score pos (f d) (f e))
  by_cases nz : amp (f d) (f e) = 0
  · change ‖amp (f d) (f e)‖^2 ≤ _
    rw [nz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact pos _ _
  obtain ⟨⟨z,⟨hx,_,live,_⟩,_⟩,_⟩ := pair_witness _ _ _ nz
  rw [hx] at live
  have hit : correct p rows src H x d e (f d) (f e) := (correct_iff p rows src H x d e eq).mpr live
  exact (ite_eq_left hit).symm.le

variable (packet : W → B) (A : Qrom.Prover (Lane p) Digest64 W) (Q : ℕ)

theorem fs_to_exact :
    let V := bounded p rows src choose P value
    let a := Qrom.probability A Qrom.xor Q (event p packet V)
    let w := Qrom.probability A Qrom.xor Q (matrix p rows src choose value packet)
    let recovered := mean p packet choose A Q (exactBlock p rows src choose P value)
    (max 0 (a - w - factor Q * rate))^3 ≤ (factor Q)^3 * recovered := by
  intro V a w recovered
  have h := transfer p packet choose (agrees p choose V value (reference p rows src)) A Q
    (exactBlock p rows src choose P value) fun H x U ψ _ =>
      lower_exact p rows src choose P value H x U ψ
  refine le_trans (pow_le_pow_left₀ (le_max_left 0 _) ?_ 3) h
  have splitBound := split p packet choose V A Q value (reference p rows src)
  have bad := mismatch_bound p rows src choose P value packet A Q
  have le := sub_le_iff_le_add'.mpr (splitBound.trans (add_le_add bad le_rfl))
  exact max_le_max le_rfl (sub_le_sub le le_rfl)

end Cryptix.CertiAkita.Shallow.ShellTicket
