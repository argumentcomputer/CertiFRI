import CryptixProofs.CertiAkita.DirectTailMeter
import CryptixProofs.CertiAkita.DirectTailDispute

/-!
# Charging a disputed third opening

Two independent executions sharing the non-product answers have
to report unequal vectors that explain the same commitment. The
game sees just the two work labels and pays for the decoder. No
quantum register or oracle table is available to the CPU for free.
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

namespace Route
open Comparison (Decoder Limit cells)
variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (decode : W → Array F) (C : Strategy W) (D : Decoder x.profile W)

def fromWork (read : W → Array F) (i : Basis W) := read i.2.2

theorem trial (cpu : D.Computed decode) :
    r.fresh x s (fromWork decode) C.prover C.calls ≤ D.game C s := by
  apply Pair.covered
  · intro a
    simp only [samples]
    split <;> first | exact le_rfl | exact born_nonneg ..
  · intro a J i b same hit
    obtain ⟨l,t,diff⟩ := hit
    obtain ⟨_,right,left,ne⟩ := r.same_commit x s _ t l same diff
    obtain ⟨tr,run,_,emits⟩ := cpu a.2.2.2 i.2.2 (Pair.joint a.1 J)
    exact ⟨tr,_,run,emits,_,_,_,left,right,Ne.symm ne,rfl⟩

theorem metered {A : Prover Space Digest64 W} {Q : ℕ}
    (state : C.prover = A) (calls : C.calls = Q)
    (cpu : D.Computed decode) (rate : Cost → ℝ) (limit : Limit x.profile s rate) :
    r.residual x s (fromWork decode) A Q ≤
      mass A Q (r.unavailable x s (fromWork decode)) +
        Real.sqrt (r.overlap x s (fromWork decode) A Q * rate (D.cost C)) := by
  subst A Q
  exact add_le_add le_rfl (r.overlap_bound x s _ _ _
    ((r.trial x s decode C D cpu).trans (limit C D _ (D.bounded C cpu))))

theorem metered_cutoff (cpu : D.Computed decode)
    (rate : Cost → ℝ) (limit : Limit x.profile s rate) {t : ℝ} (pos : 0 < t) :
    (r.samples x s (fromWork decode) C.prover C.calls).pairLoss ≤
      Refresh.rare region (r.samples x s (fromWork decode) C.prover C.calls) t +
      rate (D.cost C)/t :=
  r.cutoff x s _ _ _ pos ((r.trial x s decode C D cpu).trans (limit C D _ (D.bounded C cpu)))

end Route

end Cryptix.CertiAkita.Direct.Tail.Replay
