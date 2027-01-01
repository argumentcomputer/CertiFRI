import CryptixProofs.CertiAkita.DirectTailTransfer
import CryptixProofs.CertiAkita.DirectTailGame

/-!
# Conditional PCS reduction through the packed tail

The original failure event specializes to the native packet in
Route.bad_bytes. The same recorded circuit and setup underlie the
five earlier checks and the new pair decoder. The bound exposes
all three unpriced opening obligations, the two sorts of row games,
the digest games, overlap and recording disturbance. The signed
tail equations are carried forward in Route.backed. Proving that
they recover the previous packed opening remains separate.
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
open Product.Physical.Pair.Games (KernelLimit DigestLimit)

variable {W U V : Type} [Fintype W] [Fintype U] [Fintype V]
    (r : Route W) (pin : Public) {x : Input} {P : Plan W U V}
    {A : Prover Space Digest64 W} {Q : ℕ} (live : U → V → Array F)
    (decode : ((W × U) × V) → Array F)

variable {C : Strategy ((W × U) × V)}

theorem pinned (valid : pin.input = some x)
    (same : Pair.Aligned r.front r.input r.backed P A Q C x)
    (progs : Pair.Programs ((W × U) × V))
    (exec : progs.Implements r.front x P.setup (Pair.work r.input P live))
    (D : Comparison.Decoder x.profile ((W × U) × V))
    (cpu : D.Computed decode)
    (kernel digest rows : Cost → ℝ)
    (old : KernelLimit P.setup kernel) (hashes : DigestLimit digest)
    (third : Comparison.RowLimit x.profile P.setup rows) :
    let T := recorded r.front r.input r.backed P A Q
    let lifted := r.pull (forget (L:=U) (K:=V))
    let read := fromWork decode
    probability A xor Q (r.bad pin) ≤
      (mass T.prover Q (unfinished T r.front x (Pair.recover live)) +
        kernel (progs.one.cost C) +
        Pair.charge T r.front x (Pair.recover live) (Pair.rates progs C kernel digest)) +
      (mass T.prover Q (lifted.unavailable x P.setup read) +
        Real.sqrt (lifted.overlap x P.setup read T.prover Q * rows (D.cost C))) +
      oracleBudget Q + disturbance A Q T.prover Q forget := by
  intro T lifted read
  have receipt := QuadSetup.derive_receipt same.setup
  have first := (Pair.Games.one C receipt progs.one exec.single).trans
    (old.single C progs.one _ (exec.single.bounded C))
  have pairs := Pair.charge_mono T r.front x (Pair.recover live)
    (Pair.job_limit receipt C progs exec kernel digest old hashes)
  have earlier := ((same.run live).processed r.front).trans
    (add_le_add (add_le_add le_rfl first) pairs)
  have last := lifted.metered x P.setup decode C D same.state same.queries cpu rows
    (Comparison.limit receipt third)
  exact (r.transfer pin live decode valid same.radius).trans
    (add_le_add (add_le_add (add_le_add earlier last) le_rfl) le_rfl)

end Route

end Cryptix.CertiAkita.Direct.Tail.Replay
