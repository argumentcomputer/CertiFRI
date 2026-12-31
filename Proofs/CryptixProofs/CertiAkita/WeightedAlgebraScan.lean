import CryptixProofs.CertiAkita.WeightedAlgebraM22

/-!
# Five dependent extension draws from one XOF buffer

If the first 36 words contain 25 canonical residues the five successive
draws finish inside that prefix. This also respects the 64-attempt
per-limb limit. The bad-buffer count is over subsets of the same 36
words. No fresh random buffer is assumed between extension elements.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Hop4Air
  Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Multilinear Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI Cryptix.CertiWHIR.WhirMCA
open scoped Classical


abbrev Stream := Fin 192 → UInt64

def scanFive (ws : Stream) : Option (ℕ × GoldilocksExt5 × GoldilocksExt5 × GoldilocksExt5 ×
    GoldilocksExt5 × GoldilocksExt5) := do
  let (i,r) ← xofScanExt5 ws 0
  let (j,g) ← xofScanExt5 ws i
  let (k,b) ← xofScanExt5 ws j
  let (l,z) ← xofScanExt5 ws k
  let (p,u) ← xofScanExt5 ws l
  return (p,r,g,b,z,u)

private def window : Finset (Fin 192) := Finset.univ.filter fun i => i.val < 36

private theorem window_card : window.card = 36 := by
  have eq : window = Finset.univ.image
      (fun j : Fin 36 => (⟨j.val,by omega⟩ : Fin 192)) := by
    ext i
    simp only [window, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨⟨i.val,h⟩,rfl⟩,fun ⟨j,e⟩ => by rw [← e];exact j.isLt⟩
  rw [eq,Finset.card_image_of_injective _ (by intro i j h;exact Fin.ext (congrArg (@Fin.val 192) h)),
    Finset.card_univ,Fintype.card_fin]

private def left (ws : Stream) (p : ℕ) : Finset (Fin 192) :=
  window.filter fun i => p ≤ i.val ∧ (ws i).toNat < Goldilocks.order

private theorem base_step (ws : Stream) {p fuel : ℕ} (bound : 36 ≤ p+fuel)
    (live : 0 < (left ws p).card) :
    ∃ t x, xofScanBase ws p fuel = some (t,x) ∧ (left ws t).card+1 = (left ws p).card := by
  induction fuel generalizing p with
  | zero =>
    obtain ⟨i,h⟩ := Finset.card_pos.mp live
    simp only [left,window,Finset.mem_filter] at h
    omega
  | succ f ih =>
    have h : p < 36 := by
      obtain ⟨i,h⟩ := Finset.card_pos.mp live
      simp only [left,window,Finset.mem_filter] at h
      omega
    have fit : p < 192 := by omega
    rw [xofScanBase,dite_eq_left fit]
    cases e : Goldilocks.ofCanonical? (ws ⟨p,fit⟩) with
    | none =>
      have bad : ¬ (ws ⟨p,fit⟩).toNat < Goldilocks.order :=
        fun ht => by have ok := (ofCanonical?_isSome_iff _).mpr ht; rw [e] at ok;cases ok
      have t : left ws p = left ws (p+1) := by
        ext i
        by_cases he : i.val = p
        · have eq : i = ⟨p,fit⟩ := Fin.ext he
          simp [eq,left,bad]
        · simp only [left,Finset.mem_filter,show p ≤ i.val ↔ p+1 ≤ i.val by omega]
      rw [t] at live ⊢
      exact ih (by omega) live
    | some x =>
      have good := (ofCanonical?_isSome_iff (ws ⟨p,fit⟩)).mp (by rw [e];rfl)
      have t : left ws p = insert ⟨p,fit⟩ (left ws (p+1)) := by
        ext i
        by_cases he : i.val = p
        · have eq : i = ⟨p,fit⟩ := Fin.ext he
          simp [eq,left,window,h,good]
        · have eq : i ≠ ⟨p,fit⟩ := fun hh => he (congrArg Fin.val hh)
          simp only [left,Finset.mem_filter,Finset.mem_insert,eq,false_or,
            show p ≤ i.val ↔ p+1 ≤ i.val by omega]
      exact ⟨p+1,x,rfl,by rw [t, Finset.card_insert_of_notMem (by simp [left])]⟩

private theorem next (ws : Stream) {p : ℕ} (live : 0 < (left ws p).card) :
    ∃ t x, xofScanBase ws p sampleFuel = some (t,x) ∧
      (left ws t).card+1 = (left ws p).card :=
  base_step ws (fuel := sampleFuel) (by unfold sampleFuel; omega) live

private theorem five (ws : Stream) {p : ℕ} (live : 5 ≤ (left ws p).card) :
    ∃ t x, xofScanExt5 ws p = some (t,x) ∧ (left ws t).card + 5 = (left ws p).card := by
  obtain ⟨p₁,x₁,h₁,e₁⟩ := next ws (p := p) (by omega)
  obtain ⟨p₂,x₂,h₂,e₂⟩ := next ws (p := p₁) (by omega)
  obtain ⟨p₃,x₃,h₃,e₃⟩ := next ws (p := p₂) (by omega)
  obtain ⟨p₄,x₄,h₄,e₄⟩ := next ws (p := p₃) (by omega)
  obtain ⟨p₅,x₅,h₅,e₅⟩ := next ws (p := p₄) (by omega)
  exact ⟨_,_,xofScanExt5_of_steps h₁ h₂ h₃ h₄ h₅,by omega⟩

private theorem enough (ws : Stream) (live : 25 ≤ (left ws 0).card) : scanFive ws ≠ none := by
  obtain ⟨p₁,x₁,h₁,e₁⟩ := five ws (p := 0) (by omega)
  obtain ⟨p₂,x₂,h₂,e₂⟩ := five ws (p := p₁) (by omega)
  obtain ⟨p₃,x₃,h₃,e₃⟩ := five ws (p := p₂) (by omega)
  obtain ⟨p₄,x₄,h₄,e₄⟩ := five ws (p := p₃) (by omega)
  obtain ⟨p₅,x₅,h₅,e₅⟩ := five ws (p := p₄) (by omega)
  simp [scanFive,h₁,h₂,h₃,h₄,h₅]

private def blocked (s : Finset (Fin 192)) : Finset Stream :=
  Fintype.piFinset (fun i : Fin 192 =>
    if i ∈ s then Finset.univ.filter (fun w : UInt64 => ¬w.toNat < Goldilocks.order)
    else Finset.univ)

private theorem blocked_card (s : Finset (Fin 192)) (c : s.card = 12) :
    ((blocked s).card : ℝ) ≤ (1 / (2 : ℝ)^384) * Fintype.card Stream := by
  let U := Fintype.card UInt64
  let E := Finset.univ.filter (fun w : UInt64 => ¬w.toNat < Goldilocks.order)
  have e : (blocked s).card = E.card ^ 12 * U ^ 180 := by
    unfold blocked
    rw [Fintype.card_piFinset]
    have hc : (Finset.univ.filter (fun i => i ∉ s)).card = 180 := by
      have eq := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => i ∈ s)
      rw [Finset.filter_mem_eq_inter,Finset.univ_inter,c,Finset.card_univ,Fintype.card_fin] at eq
      omega
    simp only [apply_ite Finset.card,Finset.card_univ]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter,c,hc]
  have up : (E.card : ℝ)^12 ≤ ((1 / (2:ℝ)^32) * U)^12 :=
    pow_le_pow_left₀ (by positivity) card_nonCanonicalU64_le _
  rw [e, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, card_fin192_u64, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right up (by positivity)).trans_eq ?_
  rw [mul_pow,div_pow,one_pow,← pow_mul,mul_assoc,← pow_add]

attribute [local irreducible] window

/-- A failed scan requires at least 12 noncanonical positions in the
first 36 words. Counting every subset gives a conservative bound. -/
theorem scanFive_failure : FractionLE (fun ws => scanFive ws = none)
    (2^36 / (2:ℝ)^384) := by
  let choices := window.powersetCard 12
  have count : choices.card ≤ 2^36 := by
    have h : choices ⊆ window.powerset := fun _ hs =>
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
    simpa only [Finset.card_powerset,window_card] using Finset.card_le_card h
  refine ⟨choices.biUnion blocked,?_,?_⟩
  · have h : ((choices.biUnion blocked).card : ℝ) ≤ ∑ s ∈ choices, ((blocked s).card : ℝ) :=
      by exact_mod_cast Finset.card_biUnion_le
    refine h.trans ((Finset.sum_le_sum fun s hs =>
      blocked_card s (Finset.mem_powersetCard.mp hs).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div]
    gcongr
    exact_mod_cast count
  · intro ws fail
    have short : ¬ 25 ≤ (left ws 0).card := fun h => enough ws h fail
    let bad := window.filter (fun i => ¬(ws i).toNat < Goldilocks.order)
    have hcard : (left ws 0).card + bad.card = 36 := by
      simpa only [left,zero_le,true_and,window_card,bad] using
        Finset.card_filter_add_card_filter_not (s := window)
          (p := fun i => (ws i).toNat < Goldilocks.order)
    have big (i j : ℕ) (e : i+j=36) (short : ¬25 ≤ i) : 12 ≤ j := by omega
    obtain ⟨s,sub,c⟩ := Finset.exists_subset_card_eq (s := bad) (big _ _ hcard short)
    have ret : s ∈ choices := Finset.mem_powersetCard.mpr
      ⟨fun i hi => (Finset.mem_filter.mp (sub hi)).1,c⟩
    refine Finset.mem_biUnion.mpr ⟨s,ret,?_⟩
    rw [blocked,Fintype.mem_piFinset]
    intro i
    split
    · next hi => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (sub hi)).2⟩
    · exact Finset.mem_univ _

end Cryptix.CertiAkita.BlindedHop.Weighted
