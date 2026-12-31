import CryptixProofs.CertiAkita.BlindedSalt

/-!
# Fresh hidden salts for unindexed WHIR leaf hashes

No separation of row payloads is assumed. For arbitrary fixed disclosed
salts, bound the probability of any hidden salt matching another hidden
salt or a disclosed one. Disclosed salts may themselves coincide.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Salt

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.Zk Cryptix.CertiWHIR.WhirZk
open scoped Classical

variable {I J : Type*}

def Fresh (shown : J → Salt64) (σ : I → Salt64) :=
  Function.Injective σ ∧ ∀ i j, σ i ≠ shown j

def repeatAt (shown : J → Salt64) (p : I × (I ⊕ J)) (σ : I → Salt64) :=
  match p.2 with
  | .inl j => p.1 ≠ j ∧ σ j = σ p.1
  | .inr j => shown j = σ p.1

theorem fresh_iff (shown : J → Salt64) (σ : I → Salt64) :
    Fresh shown σ ↔ ∀ p, ¬ repeatAt shown p σ := by
  constructor
  · rintro ⟨inj,miss⟩ ⟨i,j|j⟩ h
    · exact h.1 (inj h.2.symm)
    · exact miss i j h.symm
  · intro none
    exact ⟨fun {i j} e => Classical.byContradiction fun ne => none (i,.inl j) ⟨ne,e.symm⟩,
      fun i j e => none (i,.inr j) e.symm⟩

variable [Fintype I] [DecidableEq I] [Fintype J]

private theorem hit {A : Type*} [Fintype A] (x : A) :
    avg (fun y => indicator (x = y)) ≤ 1 / Fintype.card A := by
  simp [indicator,avg]

omit [Fintype J] in
theorem repeat_rate (shown : J → Salt64) (p : I × (I ⊕ J)) :
    avg (fun σ => indicator (repeatAt shown p σ)) ≤ 1 / Fintype.card Salt64 := by
  obtain ⟨i,j|j⟩ := p
  · by_cases h : i = j
    · subst j
      simp [repeatAt,indicator,avg]
    rw [← avg_equiv (Equiv.piSplitAt i fun _ => Salt64).symm,avg_prod,avg_comm]
    refine (avg_mono fun t => ?_).trans_eq (avg_const _)
    have ne : j ≠ i := Ne.symm h
    have e (a : Salt64) : repeatAt shown (i,.inl j)
        ((Equiv.piSplitAt i fun _ => Salt64).symm (a,t)) ↔ t ⟨j,ne⟩ = a := by
      simp [repeatAt,Equiv.piSplitAt_symm_apply,ne,h]
    simp only [e]
    exact hit _
  · simpa only [repeatAt,Option.some.injEq] using
      (coordinate (S := Salt64) i (some (shown j)))

theorem failure (shown : J → Salt64) :
    avg (fun σ : I → Salt64 => if Fresh shown σ then (0:ℝ) else 1) ≤
      (Fintype.card I:ℝ) * (Fintype.card I + (Fintype.card J:ℝ)) / Fintype.card Salt64 := by
  let f := fun p => fun σ : I → Salt64 => indicator (repeatAt shown p σ)
  calc
    _ ≤ avg (fun σ => ∑ p, f p σ) := by
      refine avg_mono fun σ => ?_
      have nn (p) (_ : p ∈ Finset.univ) : 0 ≤ f p σ := by
        unfold f indicator
        split <;> norm_num
      split
      · exact Finset.sum_nonneg nn
      · next h =>
        obtain ⟨p,bad⟩ := not_forall_not.mp (mt (fresh_iff shown σ).mpr h)
        exact le_trans (by simp [f,indicator,bad] : (1:ℝ) ≤ f p σ)
          (Finset.single_le_sum nn (Finset.mem_univ p))
    _ = ∑ p, avg (f p) := avg_sum f
    _ ≤ ∑ _ : I × (I ⊕ J), 1 / (Fintype.card Salt64 : ℝ) :=
      Finset.sum_le_sum fun p _ => repeat_rate shown p
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_sum,
        nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,←mul_div_assoc,mul_one]

theorem fresh_bound (shown : J → Salt64) (rows : Fintype.card I + Fintype.card J ≤ 2^24) :
    avg (fun σ : I → Salt64 => if Fresh shown σ then (0:ℝ) else 1) ≤ 1/(2:ℝ)^464 := by
  have all : (Fintype.card I:ℝ) + Fintype.card J ≤ 2^24 := by exact_mod_cast rows
  have hid : (Fintype.card I:ℝ) ≤ 2^24 := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans all
  refine (failure shown).trans ?_
  calc
    _ ≤ (2^24 * 2^24 : ℝ) / Fintype.card Salt64 := by gcongr
    _ = _ := by
      rw [card_salt64,Nat.cast_pow,Nat.cast_ofNat,show 512 = 24 + 24 + 464 by decide,
        pow_add,pow_add,← div_div,div_self (by positivity)]

end Cryptix.CertiAkita.BlindedHop.Salt
