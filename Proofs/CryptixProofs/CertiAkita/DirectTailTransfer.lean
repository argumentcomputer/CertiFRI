import CryptixProofs.CertiAkita.DirectTailCharge

/-!
# One experiment for the prefix and third commitment

Use the very same recorded state for the measured opening and
for the two predecessor folds. This charges disturbance only once.
The PCS relation and the public endpoint of the original event
contain no decoder, readout predicate or registry.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Replay

open QuadField (E F L model)
open QuadCube (cube)
open QuadRound (Wrong beginAt Hit)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open Reduction (Pending Cursor)
open LinkDigest (Space blake)
open TraceLine (Hash Register)
open Product (Query cursor cursor_advance)
open DigitCheck (Program andThen? run_next)
open Qrom (Prover xor probability)
open OracleSplit (hide join)
open OracleReplay (trace)
open scoped Classical

open Cryptix.CertiAkita.Direct.Sequential (Packet Public)
open Product.Physical (reader)
open Product.Physical (failed failure)
open ExtractRegistry (Basis World Samples mass marginal born born_nonneg disturbance)
open Product.Physical
open ExtractMeter (Strategy)
open Meter (Cost Word bits)
open ExtractRegistry.Observation (Plan forget)

namespace Route

variable {W U V : Type} [Fintype W] [Fintype U] [Fintype V]
    (r : Route W) (pin : Public) {x : Input} {P : Plan W U V}
    {A : Prover Space Digest64 W} {Q : ℕ} (live : U → V → Array F)
    (decode : ((W × U) × V) → Array F)

def oracleBudget (Q : ℕ) := (225/16384) * (((Q+81 : ℕ) : ℝ)/2^128)^2

theorem prices (Q : ℕ) : signedPrice Q + price Q ≤ oracleBudget Q := by
  apply le_trans (add_le_add (signed_le Q) (price_le Q))
  rw [Product.Physical.allowance,oracleBudget,← add_mul]
  exact le_of_eq (by congr 1;norm_num)

private theorem group (u v a b c : ℝ) (rate : a+b ≤ c) :
    u + a + (v + b) ≤ u + v + c := by linarith only [rate]

theorem transfer (valid : pin.input = some x) (radius : P.radius ≤ 8) :
    let T := recorded r.front r.input r.backed P A Q
    let lifted := r.pull (forget (L:=U) (K:=V))
    probability A xor Q (r.bad pin) ≤
      Product.Physical.residual T r.front x (Pair.recover live) +
      lifted.residual x P.setup (fromWork decode) T.prover Q +
      oracleBudget Q + disturbance A Q T.prover Q forget := by
  intro T lifted
  rw [bad,with_pin pin r.front r.input r.passed valid]
  refine (ExtractRegistry.compare A Q T.prover Q forget
    (failure r.front x r.input r.passed)).trans (add_le_add ?_ le_rfl)
  refine (lifted.measured x P.setup (fromWork decode) T.prover Q).trans ?_
  have first := Product.Physical.measured T r.front x (Pair.recover live) rfl radius
  refine le_trans (add_le_add first (le_refl (lifted.residual x P.setup (fromWork decode) T.prover Q + price Q))) ?_
  exact group _ _ _ _ _ (prices Q)

end Route

end Cryptix.CertiAkita.Direct.Tail.Replay
