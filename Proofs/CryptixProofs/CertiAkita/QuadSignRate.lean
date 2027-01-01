import CryptixProofs.CertiAkita.QuadSignCell

/-!
# Uniform signed-probe error over the p275 field

A single violating cell suffices. Four translates of the bad set
cover the sign space, giving the same bound at every matrix size.
Both axes and all 704 probes are drawn from the product space.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSign

open Cryptix.CertiFRI.Oracle (FractionLE)
open QuadField (K)
open LinkSign (Draw Signs toggle toggle_twice)

variable {I J : Type} [Fintype I] [Fintype J]

theorem miss_iff (X : I → J → K) (d : Signs I J) :
    SignMiss X d ↔ (∃ i j, 2^85 < (4 * X i j).valMinAbs.natAbs) ∧
      ∀ k, ∃ s : ℤ, s.natAbs ≤ 2^83 ∧ (s : K) = actual X d k := by
  change (Bad X ∧ ∀ k, Good X (d k)) ↔ _
  simp only [Bad,small_iff,not_le,good_iff,actual]

theorem miss_of_reports {X : I → J → K} {d : Signs I J} {v : Fin 704 → ℤ}
    (bad : Bad X) (small : ∀ k, (v k).natAbs ≤ 2^83)
    (correct : ∀ k, (v k : K) = actual X d k) :
    SignMiss X d :=
  ⟨bad,fun k => (good_iff X (d k)).mpr ⟨v k,small k,correct k⟩⟩

variable [DecidableEq I] [DecidableEq J]

theorem one_rate (X : I → J → K) (bad : Bad X) : FractionLE (Good X) (3/4) := by
  obtain ⟨i,j,outside⟩ := bad
  let f : Draw I J → Draw I J := fun d => (toggle i d.1,d.2)
  let g : Draw I J → Draw I J := fun d => (d.1,toggle j d.2)
  let h : Draw I J → Draw I J := fun d => (toggle i d.1,toggle j d.2)
  apply LinkSign.four_rate (Good X) f g h
  · intro d
    simp only [f,toggle_twice]
  · intro d
    simp only [g,toggle_twice]
  · intro d
    simp only [h,toggle_twice]
  · intro d base left right both
    exact outside (four X i j d.1 d.2 base left right both)

theorem miss_rate (X : I → J → K) : FractionLE (SignMiss X) (1/2^290) := by
  by_cases bad : Bad X
  · have many := LinkSign.independent _ (one_rate X bad) 704
    exact (many.mono_right LinkSign.eps_704).mono_left fun _ ok => ok.2
  · exact (FractionLE.false.mono_right (by positivity : (0 : ℝ) ≤ 1/2^290)).mono_left
      fun _ ok => bad ok.1

/-- A prover can choose the integer reports after seeing every sign. -/
theorem reported_rate (X : I → J → K) (report : Signs I J → Fin 704 → ℤ) :
    FractionLE (fun d => Bad X ∧ (∀ k, (report d k).natAbs ≤ 2^83) ∧
      ∀ k, (report d k : K) = actual X d k) (1/2^290) :=
  (miss_rate X).mono_left fun _ h => miss_of_reports h.1 h.2.1 h.2.2

end Cryptix.CertiAkita.QuadSign
