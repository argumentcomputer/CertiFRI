import CryptixProofs.CertiAkita.LinkSignPower

/-!
# Batching the 704 reported probes into a single field equality

The draws and the signed reports are fixed before the power challenge.
The two constants may be arbitrary and need not match. A discrepancy
is a difference after casting the signed report into fp128.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkSign


open Cryptix.CertiFRI.Oracle

variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}

def observed (X : I → J → K) (draws : Fin n → Draw I J) (j : Fin n) : K :=
  probe X (draws j).1 (draws j).2

def claimed (reports : Fin n → ℤ) (j : Fin n) : K := reports j

def Wrong (X : I → J → K) (draws : Fin n → Draw I J) (reports : Fin n → ℤ) : Prop :=
  ∃ j, claimed reports j ≠ observed X draws j

theorem correct_good {X : I → J → K} {draws : Fin n → Draw I J} {reports : Fin n → ℤ}
    (bounded : ∀ j, (reports j).natAbs ≤ 2^83)
    (correct : ¬ Wrong X draws reports) : ∀ j, Good X (draws j) := by
  intro j
  apply good_of_cast (bounded j)
  by_contra falseReport
  exact correct ⟨j,falseReport⟩

theorem probe_rate (X : I → J → K) (draws : Fin 704 → Draw I J) (reports : Fin 704 → ℤ)
    (c d : K) (wrong : Wrong X draws reports) :
    FractionLE (fun w => mix c (claimed reports) w = mix d (observed X draws) w)
      (704 / (Fp128.q : ℝ)) := by
  have card : Fintype.card K = Fp128.q := ZMod.card _
  simpa only [card,Nat.cast_ofNat] using
    power_rate c d (claimed reports) (observed X draws) wrong

theorem probe_gap_rate (X : I → J → K) (draws : Fin 704 → Draw I J)
    (reports : Fin 704 → ℤ) (c : K) (wrong : Wrong X draws reports) :
    FractionLE (fun w : K => c + ∑ j : Fin 704, w^(j.val+1) *
        (claimed reports j - observed X draws j) = 0) (704 / (Fp128.q : ℝ)) := by
  have card : Fintype.card K = Fp128.q := ZMod.card _
  have discrepancy : ∃ j, claimed reports j - observed X draws j ≠ 0 := by
    obtain ⟨j,h⟩ := wrong
    exact ⟨j,sub_ne_zero.mpr h⟩
  simpa only [card,Nat.cast_ofNat] using
    discrepancy_rate c (fun j => claimed reports j - observed X draws j) discrepancy

theorem probe_extension_rate {L : Type*} [Field L] [Fintype L] (φ : K →+* L)
    (X : I → J → K) (draws : Fin 704 → Draw I J) (reports : Fin 704 → ℤ)
    (c d : L) (wrong : Wrong X draws reports) :
    FractionLE (fun w => mix c (φ ∘ claimed reports) w = mix d (φ ∘ observed X draws) w)
      (704 / (Fintype.card L : ℝ)) := by
  have bad : ∃ j, (φ ∘ claimed reports) j ≠ (φ ∘ observed X draws) j := by
    obtain ⟨j,h⟩ := wrong
    exact ⟨j,fun eq => h (φ.injective eq)⟩
  simpa only [Nat.cast_ofNat] using
    power_rate c d (φ ∘ claimed reports) (φ ∘ observed X draws) bad

end Cryptix.CertiAkita.LinkSign
