import CryptixProofs.CertiAkita.WeightedInterRate
import CryptixProofs.CertiAkita.WeightedInterRecover

/-!
# M22 OOD, query and weighted shift estimates

The exceptional leaf set and incoming claim do not depend on the
query tape. The shift predicate may depend on every sampled index.
We count the work digest, all indices and failed extension-field
scans in the same answer.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Inter

open Polynomial Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Qrom
  Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.Multilinear
open scoped Classical
set_option exponentiation.threshold 384

variable {k m : ℕ}

/-- Explicit integer inequalities used below. 28 is the actual work
parameter in all four post-initial rounds. -/
theorem constants (lo : 1 ≤ k) (hi : k < 5) :
    let r := stage k
    r.qpow = 28 ∧ count k + 60 ≤ 192 ∧ leaves k < 64 ∧
    0 < r.cert.thrLo ∧ 0 < r.cert.d ∧
    (maxList k).choose 2 * (r.cert.d - 1) ≤ 2113927200 ∧
    ((r.cert.thrLo-1)/8)^(count k)*8*2^259 ≤ 3*2^28*(2^leaves k)^(count k) := by
  interval_cases k <;> decide +kernel

attribute [local irreducible] ctx stage count logSize word candidates

theorem query_cost (lo : 1 ≤ k) (hi : k < 5) {b : ℕ} (small : 8*b < (stage k).cert.thrLo) :
    (1/(2:ℝ)^(stage k).qpow) * ((b:ℝ)/2^leaves k)^(count k) ≤ (3/8:ℝ)/2^259 := by
  obtain ⟨cost,_,_,_,_,_,limit⟩ := constants lo hi
  rw [cost,div_pow]
  have le : b ^ count k ≤ (((stage k).cert.thrLo-1)/8) ^ count k :=
    Nat.pow_le_pow_left (by omega) _
  have raw := (Nat.mul_le_mul_right (2^259) (Nat.mul_le_mul_right 8 le)).trans limit
  have r : (b:ℝ) ^ count k * 8 * 2^259 ≤ 3*2^28 * ((2:ℝ)^leaves k)^(count k) := by
    exact_mod_cast raw
  field_simp
  linarith

theorem ood_rate (lo : 1 ≤ k) (hi : k < 5) (D : Table) (root : Digest64) :
    FractionLE (Peel.oodAnswer (candidates k D root)) (1/(2:ℝ)^289) := by
  obtain ⟨_,_,_,_,pos,small,_⟩ := constants lo hi
  have deg : ∀ P ∈ candidates k D root, P.natDegree < (stage k).cert.d := by
    intro P mem
    by_cases zero : P = 0
    · simpa only [zero,Polynomial.natDegree_zero] using pos
    have bound := degree mem
    rw [Polynomial.degree_eq_natDegree zero] at bound
    exact_mod_cast bound
  have parts := whir_ood_list_unique _ deg
  have null : ∀ _ : Fp5Model, FractionLE (fun _ : Fp5Model => False) 0 :=
    fun _ => FractionLE.false
  refine ((fractionLE_whirQromY_abs_twoExt5 parts null).mono_left ?_).mono_right ?_
  · rintro y (no | ⟨j,a,b,scan,bad⟩)
    · change xofScanTwoExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = none at no
      rw [no];trivial
    · change xofScanTwoExt5 (xofWords fun i : Fin 24 => y i.succ) 0 = some (j,a,b) at scan
      rw [scan];exact bad
  · have num := (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2
      (list_size hi D root))).trans small
    rw [Fp5Model.card_fp5Model]
    calc
      _ ≤ (2113927200:ℝ)/↑(Goldilocks.order^5) + 0 + 10/2^384 := by gcongr; exact_mod_cast num
      _ ≤ _ := by norm_num [Goldilocks.order]

def badLeaves (k : ℕ) (D : Table) (s : InterOodValState m) : Finset (Leaf k) :=
  interBadQuerySetGen ctx k (k+1) D s

def shift (k : ℕ) (D : Table) (s : InterOodValState m) (q : Queries k) :=
  let u := s.s4.s3
  let pts := point k ∘ q
  shiftBatchBad (candidates (k+1) D s.s4.nextRoot) u.wt3 u.claim3
    s.s4.oodPt0.toModel s.oodVal0.toModel s.s4.oodPt1.toModel s.oodVal1.toModel
    pts (thirdWord k D u ∘ pts)

theorem shift_rate (lo : 1 ≤ k) (hi : k+1 < 5) (D : Table) (s : InterOodValState m)
    (q : Queries k) : FractionLE (shift k D s q) ((1/32:ℝ)/2^259) := by
  have room := (constants lo (by omega)).2.1
  exact fractionLE_shiftBatchBad_259 (by omega : count k+3 ≤ 200)
    _ (stage_ok hi).2.2.2.2.1 _ (list_size hi D s.s4.nextRoot) _ _ _ _ _ _ _ _

theorem small (lo : 1 ≤ k) (hi : k < 5) (D : Table) (s : InterOodValState m) :
    8 * (badLeaves k D s).card < (stage k).cert.thrLo := by
  rw [badLeaves,stage]
  apply interBadQuerySetGen_card_lt
  rw [← stage]
  exact (constants lo hi).2.2.2.1

def drawn (h : leaves k < 64) (f : Fin (count k) → UInt64) : Queries k :=
  fun i => ⟨maskQueryWord _ (f i),maskQueryWord_lt h _⟩

def positions (h : leaves k < 64) (space : count k + 60 ≤ 192) (y : WhirQromY) :=
  drawn h (fun i => wordsOf y ⟨i.val,by omega⟩)

def queryAnswer (h : leaves k < 64) (space : count k + 60 ≤ 192)
    (B : Finset (Leaf k)) (test : Queries k → Fp5Model → Prop) (y : WhirQromY) :=
  (checkPowDigest (stage k).qpow (y 0) = true ∧ ∀ j, positions h space y j ∈ B) ∨
    xofHitAt (wordsOf y) (count k) (test (positions h space y))

theorem query_rate (lo : 1 ≤ k) (hi : k < 5) (h : leaves k < 64)
    (space : count k + 60 ≤ 192) {B : Finset (Leaf k)} (size : 8*B.card < (stage k).cert.thrLo)
    {test : Queries k → Fp5Model → Prop}
    (rate : ∀ q, FractionLE (test q) ((1/32:ℝ)/2^259)) :
    FractionLE (queryAnswer h space B test) ((1/2:ℝ)/2^259) := by
  have bits := (constants lo hi).1
  have both := fractionLE_whirQromY_powQueryAndShift
    (powBits := (stage k).qpow) (by omega) (by omega) h space B
    (fun xs => test (drawn h xs)) (fun _ => rate _)
  refine (both.mono_left ?_).mono_right ?_
  · rintro y (all|no|⟨j,α,scan,exc⟩)
    · exact Or.inl all
    · right
      change xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) (count k) = none at no
      rw [no];trivial
    · right
      change xofScanExt5 (xofWords fun i : Fin 24 => y i.succ) (count k) = some (j,α) at scan
      rw [scan];exact exc
  · refine (add_le_add (query_cost lo hi size) le_rfl).trans ?_
    norm_num

theorem combined_rate (lo : 1 ≤ k) (hi : k+1 < 5) (D : Table)
    (s : InterOodValState m) (h : leaves k < 64) (space : count k + 60 ≤ 192) :
    FractionLE (queryAnswer h space (badLeaves k D s) (shift k D s)) ((1/2:ℝ)/2^259) :=
  query_rate lo (by omega) h space (small lo (by omega) D s) (shift_rate lo hi D s)

end Cryptix.CertiAkita.BlindedHop.Weighted.Inter
