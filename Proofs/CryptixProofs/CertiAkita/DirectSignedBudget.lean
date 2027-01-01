import CryptixProofs.CertiAkita.DirectSignedCharge

/-!
# One public PCS oracle term for both signed folds

Two single-lane prices suffice because the differing coordinate
is selected before its value is exposed. The slack in the public
query shift also covers the additive digest terms.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open ExtractRegistry.Observation (Plan forget)
open SignedMask (Problem rest)

open Readout (book samples conflicts)

def signedPrice (Q : ℕ) := budget Q + QuadLane.price Q + QuadLane.price Q

def allowance (Q : ℕ) := (193/16384) * (((Q+81 : ℕ) : ℝ)/2^128)^2

private theorem estimate (p a b : ℝ) (big : 512 ≤ p^2) (positive : 0 < p)
    (wide : a^2 + 1 ≤ b^2) :
    8 * a^2 * (1/(p^2 * 2048)) + 2 / (p^2 * p^2) ≤ 1/256 * (b/p)^2 := by
  field_simp
  nlinarith only [big,mul_le_mul_of_nonneg_left wide (sq_nonneg p)]

theorem lane_bound (Q : ℕ) :
    QuadLane.price Q ≤ 1/256 * (((Q+81 : ℕ) : ℝ)/2^128)^2 := by
  have factor : (2:ℝ)^267 = ((2:ℝ)^128)^2 * 2048 := by
    rw [← pow_mul,show (2048:ℝ) = 2^11 by norm_num,← pow_add]
  have double : (2:ℝ)^512 = ((2:ℝ)^128)^2 * ((2:ℝ)^128)^2 := by
    rw [← pow_mul,← pow_add]
  rw [QuadLane.price,factor,double]
  refine estimate _ _ _ (by norm_num) (by positivity) ?_
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) Q]

theorem signed_le (Q : ℕ) : signedPrice Q ≤ allowance Q := by
  unfold signedPrice allowance budget
  linarith only [lane_bound Q]

variable {W : Type} [Fintype W] (T : Trial W) (front : Front) (x : Input)
    (cells : W → Array F)

def residual :=
  mass T.prover T.queries (missing T front x cells) +
    conflicts T .first + conflicts T .second +
    Selection.bill T x front cells .first + Selection.bill T x front cells .second

private theorem account (a b c d e f g : ℝ) :
    a + b + c + d + (e+g) + (f+g) = b + c + d + e + f + (a+g+g) := by ring

theorem measured (implementation : T.verifier = reader front) (radius : T.radius ≤ 8) :
    probability T.prover xor T.queries (failure front x T.input T.later) ≤
      residual T front x cells + signedPrice T.queries := by
  have room : 2*(2*T.radius) < QuadField.p := by
    exact lt_of_le_of_lt (by omega : 2*(2*T.radius) ≤ 32) (by decide +kernel)
  have terms := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (joint x front (book T) T.input T.prover T.queries)
    (le_refl (mass T.prover T.queries (missing T front x cells))))
    (Readout.loss_bound T .first room)) (Readout.loss_bound T .second room))
    (Selection.bound T x front cells .first)) (Selection.bound T x front cells .second)
  refine (billed T front x cells implementation radius).trans (terms.trans (le_of_eq ?_))
  exact account _ _ _ _ _ _ _

end Cryptix.CertiAkita.Direct.Product.Physical
