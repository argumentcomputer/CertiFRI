import Cryptix.CertiAkita.V7DegreeShape
import Cryptix.CertiFRI.Stark.Admissible
import Cryptix.CertiFRI.P3.Goldilocks
import Cryptix.CertiFRI.P3.Digest

/-!
# Fixed-key checks for v7 pinned batches

The caller supplies the system and size bounds before sampling.
These extra checks are independent of the proof bytes and the
transcript. They apply to the system used by the pinned verifier,
including any reduction of its degree ceiling.
-/

namespace Cryptix.CertiAkita.V7.FixedKey

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3

variable (sys : System Goldilocks Digest64) (B : BatchBounds)

def check :=
  sys.admissible && Admissible.mainWidthOk sys &&
    decide (Admissible.boundsMax sys B < Goldilocks.order)

theorem check_iff : check sys B = true ↔
    sys.admissible = true ∧ Admissible.mainWidthOk sys = true ∧
      Admissible.boundsMax sys B < Goldilocks.order := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

/-- Lowering a checked system's ceiling requires checking the heights
of the fixed traces against the new ceiling. -/
theorem reduced_iff {d : Nat} (hd : d ≤ sys.maxLogDegree) (h : check sys B = true) :
    check (V7Degree.reduce sys d) B = true ↔
      Admissible.heightOk (V7Degree.reduce sys d) = true := by
  rw [check_iff]
  obtain ⟨adm,main,size⟩ := (check_iff sys B).mp h
  obtain ⟨fixed,_,plain⟩ := Admissible.admissible_spec adm
  constructor
  · exact fun ok => (Admissible.admissible_spec ok.1).2.1
  · intro height
    refine ⟨?_,main,?_⟩
    · rw [System.admissible,Bool.and_eq_true,Bool.and_eq_true]
      exact ⟨⟨fixed,height⟩,plain⟩
    · simp only [Admissible.boundsMax,V7Degree.reduce] at size ⊢
      omega

end Cryptix.CertiAkita.V7.FixedKey
