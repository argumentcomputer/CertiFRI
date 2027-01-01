import CryptixProofs.CertiAkita.DirectForkPinned

/-!
# Separate query counts for the measured prover and its retry controller

The earlier PCS price uses the number of queries made by the
controller. Only the observation term is priced at the original
strategy's query count. The remaining charges are kept explicit.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)
open Direct.Tail (Header blocks imageTerms laneValues tape seedFrom)
open Direct.Tail.Rows (pathF pathH decodedT decodedE rawZ)
open Reduction.Projection (eqTable)
open Product.Fold (signedAction responseImage responseImage_base imageConvolution_base)
open TraceLine (Claim Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Direct.Tail.Replay (Route Before Done Explained)
open Direct.Tail.Sign (Prior)
open Qrom (Prover probability xor)
open scoped Classical
open Direct.Tail (seedMessage seedAddress parsed_seed_room header_exact header?)
open Direct.Tail.Rows (path_compare pathH_compare path_capacity loaded_bound PathDisagreement)
open Direct.Tail.Sign (pick_equiv tag)
open Product.Physical (failed)
open Direct.Tail.Check (verify_iff)
open Cryptix.CertiAkita.Direct.Sequential (Public Packet)
open Transfer (reports)
open Product.Physical.Pair (Programs)
open Product.Physical.Pair.Games (KernelLimit DigestLimit)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open ExtractMeter (Strategy)
open Meter (Cost)

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (read : W → Array F)

variable (cells left : W → Array F) (C : Strategy W)
    (D : Decoder x.profile W) (rate : Cost → ℝ) (R : ℕ)
    (B : Strategy (Output W x.profile))

open Direct.Tail.Replay.Route (fromWork)
open Product.Physical

def scale (Q : ℕ) := (((Q + 81 : ℕ) : ℝ) / 2^128)^2

def oracleCost (a : Profile) (q b : ℕ) :=
  193 / 16384 * scale b + ((width a : ℝ)+1)/512 * scale q

def oracleFactor (a : Profile) := (193 + 32 * ((width a : ℝ)+1))/16384

theorem coefficients :
    oracleFactor .a26 = 1665/16384 ∧ oracleFactor .a27 = 1665/16384 ∧
    oracleFactor .c30 = 2433/16384 := by
  obtain ⟨a,b,c⟩ := width_exact
  simp only [oracleFactor,a,b,c]
  norm_num

theorem scale_mono {a b : ℕ} (ok : a ≤ b) : scale a ≤ scale b := by
  unfold scale
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)) _

theorem cap_oracle (a : Profile) (q b N : ℕ) (prover : q ≤ N) (controller : b ≤ N) :
    oracleCost a q b ≤ oracleFactor a * scale N := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (scale_mono controller)
    (by norm_num : (0:ℝ) ≤ 193 / 16384)) (mul_le_mul_of_nonneg_left (scale_mono prover)
      (by positivity : (0:ℝ) ≤ ((width a : ℝ)+1)/512))) ?_
  rw [← add_mul]
  exact le_of_eq (by congr 1;unfold oracleFactor;ring)

def earlierCosts (setupCert : QuadSetup.Receipt x.profile.capacity s)
    (progs : Programs (Output W x.profile)) (kernel hash : Cost → ℝ) :=
  let live := saved x.profile cells
  let T := checkedTrial x s setupCert r.front (emitted x.profile r.input) live
    (saved x.profile left) (carry x.profile read) B
  kernel (progs.one.cost B) + Pair.charge T r.front x live (Pair.rates progs B kernel hash)

def recoveryCosts :=
  probability C.prover xor C.calls (fun w H => Accepted r x s w H ∧ ¬earlier r s cells left w) +
  (reports r x s C.prover C.calls R (Conflict r x s read) +
    reports r x s C.prover C.calls R (Rejected x.profile read)) +
  (((width x.profile : ℝ)+1) *
    (probability C.prover xor C.calls (diagnostic r x s read) +
      Real.sqrt (r.overlap x s (fromWork read) C.prover C.calls * rate (D.cost C))) +
    Transfer.attempts r x s C.prover C.calls R)

private theorem split (a b c d e f g m : ℝ) (mn : 0 ≤ m) (bound : e ≤ 1/512 * f) :
    a + 193/16384*b + (c + (m*(d+e)+g)) ≤
      a + (c + (m*d+g)) + (193/16384*b + m/512*f) := by
  linarith only [mul_le_mul_of_nonneg_left bound mn]

theorem separate_costs {pin : Public}
    (valid : pin.input = some x) (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate)
    (law : Controller r x s C R B) (progs : Programs (Output W x.profile))
    (exec : progs.Implements r.front x s (reportData r x read cells left))
    (kernel hash : Cost → ℝ) (rows : KernelLimit s kernel) (hashes : DigestLimit hash) :
    probability C.prover xor C.calls (r.bad pin) ≤
      earlierCosts r x s read cells left B (QuadSetup.derive_receipt setup) progs kernel hash +
      recoveryCosts r x s read cells left C D rate R +
      oracleCost x.profile C.calls B.calls := by
  have result := pinned_recovery r x s read cells left C D rate R B
    valid setup pos cpu limit law progs exec kernel hash rows hashes
  refine result.trans ?_
  exact split _ _ _ _ _ _ _ _ (by positivity) (Direct.Tail.Replay.price_le C.calls)

theorem bounded_queries {pin : Public}
    (valid : pin.input = some x) (setup : QuadSetup.derive? x.profile.capacity = some s)
    (pos : 0 < R) (cpu : D.Computed read) (limit : RowLimit x.profile s rate)
    (law : Controller r x s C R B) (progs : Programs (Output W x.profile))
    (exec : progs.Implements r.front x s (reportData r x read cells left))
    (kernel hash : Cost → ℝ) (rows : KernelLimit s kernel) (hashes : DigestLimit hash)
    (N : ℕ) (initial : C.calls ≤ N) (overall : B.calls ≤ N) :
    probability C.prover xor C.calls (r.bad pin) ≤
      earlierCosts r x s read cells left B (QuadSetup.derive_receipt setup) progs kernel hash +
      recoveryCosts r x s read cells left C D rate R +
      oracleFactor x.profile * scale N :=
  (separate_costs r x s read cells left C D rate R B valid setup pos cpu limit law progs exec
    kernel hash rows hashes).trans (add_le_add le_rfl (cap_oracle _ _ _ _ initial overall))

end Cryptix.CertiAkita.Direct.Fork.Tail
