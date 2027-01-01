import CryptixProofs.CertiAkita.DirectTailGame
import CryptixProofs.CertiAkita.DirectTailSignRecover
import CryptixProofs.CertiAkita.DirectTailSignLimits

/-!
# Cost of a false preceding trace evaluation

The first three terms use exactly the same measured third readout
as the matrix comparison. The fresh signed comparison uses a second
mask with a separate charged program. There is no independent draw
of the preceding commitment or of the terminal value.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open Cryptix.CertiBlake2b (Digest64)
open QuadField (E F K L model)
open LinkDigest (Space blake)
open TraceLine (Hash Claim)
open SignedMask (Problem)
open DigitCheck (shape)
open Qrom (Prover probability xor)
open ExtractRegistry (World Basis Samples Trial born mass marginal born_nonneg)
open Replay (Route Before Done Explained)
open Rows (pathF pathH decodedE decodedT)
open scoped Classical
open Product.Physical
open ExtractMeter (Strategy)
open Meter (Cost)

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (v u : W → Array F)
open Replay.Route (fromWork)

variable [Fintype W]

private theorem partition (a c : ℝ) (A B D E F : Prop) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (cover : A → B ∨ c = a ∨ D ∨ E ∨ F) :
    (if A then a else 0) ≤
      ((if B then a else 0) + c) + (if D then a else 0) +
      ((if E then a else 0) + (if F then a else 0)) := by
  by_cases ok : A
  · rw [ite_eq_left ok]
    rcases cover ok with h|h|h|h|h
    · rw [ite_eq_left h]
      split_ifs <;> linarith only [ha,hc]
    · rw [h]
      split_ifs <;> linarith only [ha]
    · rw [ite_eq_left h]
      split_ifs <;> linarith only [ha,hc]
    · rw [ite_eq_left h]
      split_ifs <;> linarith only [ha,hc]
    · rw [ite_eq_left h]
      split_ifs <;> linarith only [ha,hc]
  · rw [ite_eq_right ok]
    repeat' first | apply add_nonneg | exact hc | exact ite_nonneg ha le_rfl

theorem split_mass (A : Prover Space Digest64 W) (Q : ℕ) (setup : s.size = x.profile.capacity)
    (event backup : World W → Prop)
    (cover : ∀ ω, event ω → backup ω ∨ gap r x s v ω.2.2.2 ω.1 ∧ r.Seen x s (fromWork u) ω) :
    mass A Q event ≤
      (mass A Q backup + (r.samples x s (fromWork u) A Q).loss) +
      probability A xor Q (r.hit x s (fromWork u) A Q) +
      (mass A Q (fun ω => solo r x s v u ω.2.2.2 ω.1) +
       mass A Q (select r x s v u).Charged) := by
  rw [marginal]
  unfold mass Samples.loss
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  refine partition _ _ _ _ _ _ _ (born_nonneg A Q ω) (Samples.charge_nonneg _ ω) ?_
  intro yes
  rcases cover ω yes with fail|⟨miss,ok⟩
  · exact .inl fail
  · exact .inr ((classified r x s v u A Q setup ω miss).resolve_left (fun h => h.2 ok))

variable (C : Strategy W) (D : Replay.Comparison.Decoder x.profile W)
    (E : Pair.Solo W) (M : Pair.Engine W) (binding single double digest : Cost → ℝ)

def comparisons :=
  Real.sqrt (r.overlap x s (fromWork u) C.prover C.calls * binding (D.cost C)) +
  single (oneCost C E 1569) + comparison r x s v u C double digest M

private theorem group (a b c d e f : ℝ) :
    (a+b)+c+(d+(e+f)) = a+(b+d+e)+(c+f) := by ring

theorem priced_cover (pin : QuadSetup.Receipt x.profile.capacity s)
    (read : D.Computed u)
    (left : OneComputed E (one r x s v u)) (right : TwoComputed M (two r x s v u))
    (third : Replay.Comparison.RowLimit x.profile s binding)
    (first : OneLimit (oneScore x.profile s) single)
    (pairs : TwoLimit (twoRows x.profile s) double) (hashes : TwoLimit twoDigest digest)
    (event backup : World W → Prop)
    (cover : ∀ ω, event ω → backup ω ∨ gap r x s v ω.2.2.2 ω.1 ∧ r.Seen x s (fromWork u) ω) :
    mass C.prover C.calls event ≤
      mass C.prover C.calls backup +
      comparisons r x s v u C D E M binding single double digest +
      (Replay.price C.calls + QuadLane.price C.calls) := by
  have base := r.overlap_bound x s (fromWork u) C.prover C.calls
    ((r.trial x s u C D read).trans (Replay.Comparison.limit pin third C D _ (D.bounded C read)))
  have mode := (r.samples x s (fromWork u) C.prover C.calls).loss_le.trans base
  have product := r.hit_bound x s (fromWork u) C.prover C.calls
  have signed := priced r x s v u C pin E M left right single double digest first pairs hashes
  refine ((split_mass r x s v u C.prover C.calls pin.size event backup cover).trans
    (add_le_add (add_le_add (add_le_add le_rfl mode) product) signed)).trans ?_
  exact (group ..).le

theorem priced_gap (pin : QuadSetup.Receipt x.profile.capacity s)
    (read : D.Computed u)
    (left : OneComputed E (one r x s v u)) (right : TwoComputed M (two r x s v u))
    (third : Replay.Comparison.RowLimit x.profile s binding)
    (first : OneLimit (oneScore x.profile s) single)
    (pairs : TwoLimit (twoRows x.profile s) double) (hashes : TwoLimit twoDigest digest) :
    mass C.prover C.calls (fun ω => gap r x s v ω.2.2.2 ω.1) ≤
      mass C.prover C.calls (unavailable r x s v u) +
      comparisons r x s v u C D E M binding single double digest +
      (Replay.price C.calls + QuadLane.price C.calls) := by
  apply priced_cover r x s v u C D E M binding single double digest pin read left right third
    first pairs hashes
  intro ω miss
  by_cases seen : r.Seen x s (fromWork u) ω
  · exact .inr ⟨miss,seen⟩
  · exact .inl ⟨miss,seen⟩

end Cryptix.CertiAkita.Direct.Tail.Sign
