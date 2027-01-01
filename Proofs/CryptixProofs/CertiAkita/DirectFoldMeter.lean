import CryptixProofs.CertiAkita.DirectFoldQrom

/-!
# Conditional computational price of the remaining direct event

A conversion to an actual bounded game must take the selected
packet and cover each residual case. The limit is charged at the
width, query and time bill of the converted computation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Fold

variable {κ : Type} [ShellTape κ]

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

open ExtractMeter (Strategy Reader Compatible Limit bill loss)
open Meter (Format Script Realization Cost)

variable {W Z : Type} [Fintype W]
    {fmt : Format Space Digest64 W Z} {pack : W → ByteArray}
    {process : Script Space Digest64 Z} {N : ℕ}

theorem metered (pin : Sequential.Public) {x : Input} (valid : pin.input = some x)
    (front : Front) (B : Book) (input : W → Packet) (cells : W → Hash → Array F)
    (later : W → Hash → TraceLine.Claim → Prop) (R : Reader W) (A : Strategy W)
    (M : Realization fmt pack process N) (format : Compatible R fmt)
    (score : Z → Prop) (adv : Cost → ℝ)
    (convert : ∀ w H, Residual pin front input later B cells w H →
      score ((process (pack w)).run H))
    (paid : Limit fmt score adv) :
    A.probability xor (Unexplained pin front input later) ≤
      loss A * adv (bill R A M.plan N) + budget A.calls := by
  refine (native_reduction pin front input later valid B cells A.prover A.calls).trans
    (add_le_add ?_ le_rfl)
  refine (ExtractMeter.reduce R A _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine le_trans ?_ (paid R A M.plan _ (ExtractMeter.within R A M format))
  exact ExtractMeter.success_mono R A fun w H h => (M.success_iff score w H).mpr (convert w H h)

end Cryptix.CertiAkita.Direct.Product.Fold
