import CryptixProofs.CertiAkita.LinkLiftRoots
import CryptixProofs.CertiFRI.Theory.Oracle.Balanced

/-!
# Three independent finite draws, with a gate on the first

Only the first coordinate pays for passing the gate. Its bad set
already includes the gate test. The two subsequent conditional
rates are multiplied by the gate rate, even when their bad sets
depend on all earlier successful coordinates. Rejections carry no
accepting mass.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadDraw

open Cryptix.CertiFRI.Oracle

private theorem gated {A B : Type} [Fintype A] [Fintype B] {ε δ : ℝ}
    (P : A → Prop) (R : A × B → Prop) (nonneg : 0 ≤ δ)
    (active : FractionLE P ε) (required : ∀ a b, R (a,b) → P a)
    (each : ∀ a, FractionLE (fun b => R (a,b)) δ) : FractionLE R (ε*δ) := by
  classical
  obtain ⟨s,size,mem⟩ := active
  choose T card hit using each
  let fiber := fun a => (T a).image (Prod.mk a)
  have bound (a : A) : ((fiber a).card : ℝ) ≤ δ * Fintype.card B :=
    (Nat.cast_le.mpr (show (fiber a).card ≤ (T a).card from Finset.card_image_le)).trans
      (card a)
  refine ⟨s.biUnion fiber,?_,?_⟩
  · have union : ((s.biUnion fiber).card : ℝ) ≤ ∑ a ∈ s, ((fiber a).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((Finset.sum_le_sum fun a _ => bound a).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right size
      (mul_nonneg nonneg (Nat.cast_nonneg (Fintype.card B)))).trans_eq ?_
    ring
  · rintro ⟨a,b⟩ ok
    exact Finset.mem_biUnion.mpr ⟨a,mem _ (required a b ok),
      Finset.mem_image.mpr ⟨b,hit a b ok,rfl⟩⟩

variable {D U : Type}

def Through (select : D → Option U) (P : U → Prop) (d : D) :=
  ∃ x, select d = some x ∧ P x

private def tailEvent (plain : D → Option U) (R : U → Prop) (W : U → U → Prop)
    (v : D × D) : Prop :=
  ∃ s w, plain v.1 = some s ∧ plain v.2 = some w ∧ (R s ∨ W s w)

def Triple (first plain : D → Option U) (P : U → Prop) (R : U → U → Prop)
    (W : U → U → U → Prop) (v : D × D × D) : Prop :=
  ∃ r s w, first v.1 = some r ∧ plain v.2.1 = some s ∧ plain v.2.2 = some w ∧
    (P r ∨ R r s ∨ W r s w)

variable [Fintype D] [Nonempty D] {α β γ ε : ℝ}

private theorem tail_rate (plain : D → Option U) (R : U → Prop) (W : U → U → Prop)
    (nonneg : 0 ≤ γ) (mid : FractionLE (Through plain R) β)
    (last : ∀ s, ¬R s → FractionLE (Through plain (W s)) γ) :
    FractionLE (tailEvent plain R W) (β+γ) := by
  apply LinkLift.pair_rate (Through plain R) (tailEvent plain R W) nonneg mid
  intro d safe
  cases read : plain d with
  | none =>
    apply (FractionLE.false.mono_right nonneg).mono_left
    rintro _ ⟨_,_,value,_⟩
    cases (read.symm.trans value)
  | some s =>
    have good : ¬R s := fun bad => safe ⟨s,read,bad⟩
    apply (last s good).mono_left
    rintro _ ⟨_,w,value,hw,ok⟩
    obtain rfl := Option.some.inj (read.symm.trans value)
    exact ⟨w,hw,ok.resolve_left good⟩

theorem triple_rate (first plain : D → Option U) (P : U → Prop) (R : U → U → Prop)
    (W : U → U → U → Prop) (b : 0 ≤ β) (g : 0 ≤ γ)
    (work : FractionLE (fun d => ∃ x, first d = some x) ε)
    (start : FractionLE (Through first P) α)
    (mid : ∀ r, ¬P r → FractionLE (Through plain (R r)) β)
    (last : ∀ r s, ¬P r → ¬R r s → FractionLE (Through plain (W r s)) γ) :
    FractionLE (Triple first plain P R W) (α + ε*(β+γ)) := by
  let rest := fun v : D × D × D =>
    ∃ r, first v.1 = some r ∧ ¬P r ∧ tailEvent plain (R r) (W r) v.2
  have bound : FractionLE rest (ε*(β+γ)) := by
    refine gated _ rest (add_nonneg b g) work ?_ ?_
    · rintro _ _ ⟨r,read,_⟩
      exact ⟨r,read⟩
    · intro d
      by_cases live : ∃ r, first d = some r ∧ ¬P r
      · obtain ⟨r,read,safe⟩ := live
        apply (tail_rate plain (R r) (W r) g (mid r safe)
          (fun s => last r s safe)).mono_left
        rintro _ ⟨_,value,_,hit⟩
        obtain rfl := Option.some.inj (read.symm.trans value)
        exact hit
      · apply (FractionLE.false.mono_right (add_nonneg b g)).mono_left
        rintro _ ⟨r,read,safe,_⟩
        exact live ⟨r,read,safe⟩
  have early : FractionLE (fun v : D × D × D => Through first P v.1) α :=
    start.comap Balanced.fst
  apply (early.or bound).mono_left
  rintro v ⟨r,s,w,hr,hs,hw,wrong⟩
  by_cases bad : P r
  · exact .inl ⟨r,hr,bad⟩
  · exact .inr ⟨r,hr,bad,s,w,hs,hw,wrong.resolve_left bad⟩

end Cryptix.CertiAkita.QuadDraw
