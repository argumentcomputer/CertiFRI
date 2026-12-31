import CryptixProofs.CertiAkita.V7PcsStep

/-!
# Conditional uniform experiment for the last v7 PCS queries

Fix the committed rows, messages, tensor and fold challenges of a run.
Vary only a fresh vector of independent uniform query indices and,
for the paid experiment, a fresh independent proof-of-work answer.
The counting formulas also cover repeated indices. The correspondence
to the observed indices is pointwise. These results do not assert
that the verifier's physical transcript has this product law.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.TailSet

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Oracle (FractionLE fractionLE_iff_card_filter)
open DrawPins (Rows)
open PcsStep (Run Frame)
open scoped Classical

variable (u : Run) (com : Rows)

abbrev Index := Fin (2^u.P.n)
abbrev Indices := Fin u.P.queries → Index u

def point (i : Index u) := pointOfIndex u.P.ω u.P.n u.P.n i.val

/-- Inverse by the model verifier's own index reader. -/
def pointEquiv : Index u ≃ ↥(u.P.ldt.domain 0) where
  toFun i := ⟨point u i,pointOfIndex_mem_twoAdicDomain' u.P.prim (Nat.zero_le _) _⟩
  invFun x := ⟨u.P.indexOf x,u.P.indexOf_lt _⟩
  left_inv i := by
    apply Fin.ext
    exact (pointOfIndex_inj u.P.prim le_rfl (u.P.indexOf_lt _) i.isLt).mp
      (u.P.pointOfIndex_indexOf (pointEquiv_mem i))
  right_inv x := Subtype.ext (u.P.pointOfIndex_indexOf x.property)
where
  pointEquiv_mem (i : Index u) : point u i ∈ twoAdicDomain u.P.ω u.P.n 0 :=
    pointOfIndex_mem_twoAdicDomain' u.P.prim (Nat.zero_le _) _

def hit (xs : Indices u) := ∀ t, point u (xs t) ∈ u.accepting com

def paid (bits : ℕ) (draw : Fin (2^bits) × Indices u) :=
  draw.1.val = 0 ∧ hit u com draw.2

theorem count_one :
    (Finset.univ.filter fun i : Index u => point u i ∈ u.accepting com).card =
      (u.accepting com).card := by
  refine Finset.card_bij (fun i _ => point u i) (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ _ _ _ eq => (pointEquiv u).injective (Subtype.ext eq)) ?_
  intro x hx
  obtain ⟨i,eq⟩ := (pointEquiv u).surjective ⟨x,(Finset.mem_filter.mp hx).1⟩
  have e : point u i = x := congrArg Subtype.val eq
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ hx⟩,e⟩

theorem count :
    (Finset.univ.filter (hit u com)).card = (u.accepting com).card ^ u.P.queries := by
  have e : Finset.univ.filter (hit u com) =
      Fintype.piFinset fun _ : Fin u.P.queries =>
        Finset.univ.filter fun i : Index u => point u i ∈ u.accepting com := by
    ext xs
    simp [hit,Fintype.mem_piFinset]
  rw [e,Fintype.card_piFinset,Finset.prod_const,count_one,Finset.card_univ,Fintype.card_fin]

theorem count_paid (bits : ℕ) :
    (Finset.univ.filter (paid u com bits)).card = (u.accepting com).card ^ u.P.queries := by
  rw [← count]
  refine Finset.card_bij (fun draw _ => draw.2) ?_ ?_ ?_
  · intro draw h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.2⟩
  · intro x hx y hy eq
    exact Prod.ext (Fin.ext (((Finset.mem_filter.mp hx).2.1).trans
      (Finset.mem_filter.mp hy).2.1.symm)) eq
  · intro xs h
    exact ⟨(⟨0,Nat.two_pow_pos bits⟩,xs),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,(Finset.mem_filter.mp h).2⟩,rfl⟩

theorem total :
    Fintype.card (Indices u) = (u.P.ldt.domain 0).card ^ u.P.queries := by
  unfold Indices
  rw [Fintype.card_fun,Fintype.card_congr (pointEquiv u),Fintype.card_coe,
    Fintype.card_fin]

variable {u com} {θ : ℝ}

theorem uniform (h : u.pending com θ u.P.rounds) :
    FractionLE (hit u com) (θ ^ u.P.queries) := by
  have small : ((u.accepting com).card : ℝ) < θ * (u.P.ldt.domain 0).card :=
    u.P.ldt.card_accepting_lt _ _ _ (u.codeword com) h.2 h.1
  rw [fractionLE_iff_card_filter,count,total,Nat.cast_pow,Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) small.le _

theorem uniform_paid (h : u.pending com θ u.P.rounds) (bits : ℕ) :
    FractionLE (paid u com bits) (θ ^ u.P.queries / 2^bits) := by
  rw [fractionLE_iff_card_filter,count_paid,← count,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]
  exact (uniform h).card_filter_le

theorem work28 (h : u.pending com θ u.P.rounds) :
    FractionLE (paid u com 28) (θ ^ u.P.queries / 2^28) := uniform_paid h 28

theorem observed (range : ∀ t, u.idx t < 2^u.P.n) :
    u.QueryMiss com θ ↔ u.pending com θ u.P.rounds ∧
      hit u com (fun t => ⟨u.idx t,range t⟩) := by
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨h,indices⟩
    exact ⟨h,u.P.ldt.card_accepting_lt _ _ _ (u.codeword com) h.2 h.1,indices⟩

/-- A checked schedule already supplies the numerical upper bound for
this single conditional product experiment. -/
theorem admitted {s : Schedule} {f : Frame} {ok : f.Shape}
    (ad : s.Admits f.params) (h : (f.actual ok).pending com s.theta (f.actual ok).P.rounds) :
    FractionLE (paid (f.actual ok) com f.params.queryPowBits) allowance :=
  (uniform_paid h f.params.queryPowBits).mono_right ad.query

theorem admitted28 {s : Schedule} {f : Frame} {ok : f.Shape}
    (ad : s.Admits f.params) (h : (f.actual ok).pending com s.theta (f.actual ok).P.rounds) :
    FractionLE (paid (f.actual ok) com 28) allowance := by
  have price := admitted ad h
  rwa [ad.2.2.2.1] at price

end Cryptix.CertiAkita.V7.TailSet
