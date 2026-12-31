import Cryptix.CertiAkita.Shallow
import CryptixProofs.CertiAkita.ShellProfile
import CryptixProofs.CertiAkita.MarkedQuery
import Mathlib.Tactic.Linarith

/-!
# Adaptive single-target bound for a shallow fold challenge

The output can select any level, slot and binding digest. The target
polynomial at each key must be fixed before sampling the oracle. A
folding proof needs to bound its own set of accepting challenges.
-/

noncomputable section

namespace Cryptix.CertiAkita.Shallow

open Cryptix.CertiBlake2b Fp128.UnitShell
open scoped Classical

set_option exponentiation.threshold 512

variable {W : Type} [Fintype W] (p : Plan)
  (target : (k : Key p) → Vector Fp128.F (profile p k).d)
  (output : W → Key p) (A : Qrom.Prover (Key p) Digest64 W) (Q : ℕ)

def hit (w : W) (H : Key p → Digest64) :=
  let k := output w
  draw (profile p k) (H k) = target k

theorem target_bound :
    Qrom.probability A Qrom.xor Q (hit p target output) ≤
      16 * ((Q+2 : ℕ) : ℝ)^2 * (1 / 2^265) + 2 / 2^512 := by
  let blank : Key p :=
    (⟨0, by cases p <;> simp [Plan.levels]⟩,0,Digest64.zero)
  have h := Qrom.single_query output
    (fun k d => draw (profile p k) d = target k)
    (fun k => draw_rate _ (target k)) (by positivity) A Qrom.xor blank
    Digest64.zero Qrom.xor_blank Q
  unfold hit
  simpa only [Qrom.digest_card, Nat.cast_pow, Nat.cast_ofNat] using h

theorem target_bound_64 (hQ : Q+2 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (hit p target output) ≤ 1 / 2^132 := by
  have h : ((Q+2 : ℕ) : ℝ) ≤ 2^64 := by exact_mod_cast hQ
  refine (target_bound p target output A Q).trans ?_
  calc
    _ ≤ 16 * ((2:ℝ)^64)^2 * (1 / 2^265) + 2 / 2^512 := by gcongr
    _ ≤ _ := by norm_num

end Cryptix.CertiAkita.Shallow
