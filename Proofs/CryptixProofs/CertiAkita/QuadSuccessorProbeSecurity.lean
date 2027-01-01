import CryptixProofs.CertiAkita.QuadSuccessorProbe

/-!
# Cost of a false equality-weight range test

The measured output chooses the profile and key function. Both
the vector and the four auxiliary entries at each main position
can depend on the whole oracle. An inconsistent view at any visited
address is charged on the right. No independence across probes or
across the five errors is used.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)

namespace Nibble

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space)
open LinkPath (Hash)
open Qrom (Prover xor probability)
open scoped Classical

structure Probes (W : Type) where
  profile : W → Profile
  key : W → Address
  book : Space → View
  digits : W → Hash → Array F
  aux : W → Hash → ℕ → Fin 4 → K

namespace Probes

variable {W : Type} (p : Probes W)

def values (w : W) (H : Hash) : Aux (p.profile w) := fun i => p.aux w H i.val

def errors (w : W) (H : Hash) := residual (p.profile w) (p.digits w H) (p.values w H)

def draw (w : W) := sample (p.key w) (dimension (p.profile w)) []

def Passed (w : W) (H : Hash) :=
  (p.digits w H).size = active (p.profile w) ∧
    ∃ ys, (p.draw w).run H = some ys ∧ ∀ j, value (p.errors w H) j ys = 0

def Aligned (w : W) (H : Hash) :=
  Tracked p.book (p.key w) H (p.errors w H) (dimension (p.profile w)) []

def FalsePass (w : W) (H : Hash) :=
  p.Passed w H ∧ ¬ ∃ x, read? (p.profile w) (p.digits w H) = some x

theorem queries (w : W) : (p.draw w).QueryBound 27 :=
  (cost ..).mono (show dimension (p.profile w) ≤ 27 by cases p.profile w <;> decide)

theorem marked (w : W) (H : Hash) (bad : p.FalsePass w H ∧ p.Aligned w H) :
    ∃ q d, (q,d) ∈ OracleReplay.trace H (p.draw w) ∧ Mark (p.book q) d := by
  obtain ⟨⟨⟨fit,ys,run,zero⟩,wrong⟩,ok⟩ := bad
  have live : Live (p.errors w H) [] := (live_iff _).mpr fun good =>
    wrong ((admits_iff ..).mpr ⟨fit,p.values w H,good⟩)
  exact locate (p.key w) H p.book (p.errors w H) _ [] ys (Nat.zero_add _) ok live run zero

set_option exponentiation.threshold 512

def price (Q : ℕ) : ℝ := 16 * ((Q+28 : ℕ) : ℝ)^2 * (1/2^280) + 54/2^512

theorem price_le (Q : ℕ) : price Q ≤ (1/2^19) * (((Q+36 : ℕ) : ℝ)/2^128)^2 := by
  have mono : ((Q+28 : ℕ) : ℝ)^2 ≤ ((Q+36 : ℕ) : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
  have lower : (1 : ℝ) ≤ ((Q+36 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ Q+36 by omega)
  have one : (1 : ℝ) ≤ ((Q+36 : ℕ) : ℝ)^2 := one_le_pow₀ lower
  rw [price,div_pow]
  linarith only [mono,one]

variable [Fintype W] (C : Prover Space Digest64 W) (Q : ℕ)

theorem aligned_bound :
    probability C xor Q (fun w H => p.FalsePass w H ∧ p.Aligned w H) ≤ price Q := by
  have bound := Qrom.trace_bound p.draw (fun q => Mark (p.book q)) (fun _ => rate _)
    (by positivity) C xor (QuadLane.addr default 0) Digest64.zero Qrom.xor_blank Q 27 _
    p.queries p.marked
  rw [Qrom.digest_card] at bound
  simpa only [price,Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)*27 = 54 by norm_num] using bound

theorem reduction :
    probability C xor Q p.FalsePass ≤
      probability C xor Q (fun w H => p.Passed w H ∧ ¬ p.Aligned w H) + price Q := by
  refine (Qrom.probability_split C xor Q _ _ _ ?_).trans (add_le_add le_rfl (p.aligned_bound C Q))
  intro w H h
  by_cases eq : p.Aligned w H
  · exact .inr ⟨h,eq⟩
  · exact .inl ⟨h.1,eq⟩

end Probes
end Nibble
end Cryptix.CertiAkita.QuadSuccessor
