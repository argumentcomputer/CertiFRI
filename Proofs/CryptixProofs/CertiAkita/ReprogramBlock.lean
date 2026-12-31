import CryptixProofs.CertiAkita.ReprogramPair
import CryptixProofs.CertiAkita.CoordinatePairExtraction

/-!
# A recovered block or a matrix witness from a measured ticket

The two-probe branch returns one coordinate with its actual A image
and two projected values, or a bounded matrix witness. The bound
charges the measured-response disturbance and repeated challenge
word separately. Recovery of different coordinates in different
experiments cannot be combined as if they shared one first message.
-/

noncomputable section
namespace Cryptix.CertiAkita.OuterAir.Paired.Public.FS

open Cryptix.CertiBlake2b (Digest64)
open FirstFold (Setup)
open OuterGkr Quantum.Track.Adaptive
open scoped Classical

variable {W : Type} [Fintype W]
  (s : Setup) (context : Digest64 → Context) (frame : W → ByteArray)
  (extra : W → Hash → Prop)
  (A : Qrom.Prover Domain Digest64 W) (Q : ℕ) (i : Fin 8)

def blockStat : Statistic W := fun x => Pair.blocks s x.2 i
def conflictStat : Statistic W := fun x => Pair.matrix s x.2 i

theorem exact_split :
    mean context frame A Q (twoStat s i) =
      mean context frame A Q (blockStat s i) + mean context frame A Q (conflictStat s i) := by
  rw [← mean_add]
  refine congrArg (mean context frame A Q) ?_
  funext x U ψ
  exact Pair.split ..

def alternatives :=
  mean context frame A Q (blockStat s i) + mean context frame A Q (conflictStat s i) +
    mean context frame A Q (pairGap s i)

theorem selected_block :
    let p := mean context frame A Q (shotStat s)
    p^3 ≤ alternatives s context frame A Q i + p / 2^128 := by
  have h := pair_lower s context frame A Q i
  rwa [exact_split] at h

theorem fs_to_block :
    Qrom.probability A Qrom.xor Q (success s context frame extra) ^ 3 ≤
      loss Q ^ 3 * (alternatives s context frame A Q i +
        mean context frame A Q (shotStat s) / 2^128) := by
  have h := pair_transfer s context frame extra A Q i
  rwa [exact_split] at h

private theorem factor {p e : ℝ} (hp : 0 ≤ p) (h : p^3 ≤ e + p / 2^128) :
    p ≤ 1/2^63 ∨ (3/4)*p^3 ≤ e := by
  by_cases lo : p ≤ 1/2^63
  · exact .inl lo
  right
  have sq : (1/2^63:ℝ)^2 ≤ p^2 := by
    have cut : (1:ℝ)/2^63 ≤ p := le_of_not_ge lo
    gcongr
  have scale := mul_le_mul_of_nonneg_left sq hp
  linarith only [scale,h]

theorem either_bound :
    let a := Qrom.probability A Qrom.xor Q (success s context frame extra)
    a ≤ loss Q * (1/2^63) ∨
      (3/4)*a^3 ≤ loss Q ^ 3 * alternatives s context frame A Q i := by
  intro a
  have h := one_shot s context frame extra A Q
  have nn : 0 ≤ loss Q := by unfold loss; positivity
  rcases factor (shot_bound s context frame A Q).1 (selected_block s context frame A Q i)
    with small | large
  · exact .inl (h.trans (mul_le_mul_of_nonneg_left small nn))
  · right
    have he := (Odd.strictMono_pow (show Odd 3 by decide)).monotone h
    refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
    rw [mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left large (pow_nonneg nn _)

end Cryptix.CertiAkita.OuterAir.Paired.Public.FS
