import CryptixProofs.CertiAkita.DirectFoldPinned

/-!
# Responses of the original inputs on the two physical signed tapes

The source tape multiplies eight signed planes per position. The
carried tape uses 1,024 positions and one signed digit at each.
Both challenges act by substitution of X⁴ in the 1,024-block.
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

open QuadTrace (convolution)
open QuadPartial (iota)
open QuadProduct (lift)

def challenges₁ (h : Header) (b : Fin h.x.profile.width) :=
  lift (readLane .first (seed h.x h.q h.opening) b.val).get

def challenges₂ (h : Second.Header) (b : Fin (Second.blocks h.a)) :=
  lift (readLane .second (Second.seed h) b.val).get

def honest₁ (h : Header) (cells : Array F) (i : Fin (8*h.x.profile.width)) (k : Fin 1024) : K :=
  ∑ b : Fin h.x.profile.width, convolution (iota (challenges₁ h b))
    (lift (QuadMatrixCommit.digits cells 1024 h.x.profile.width (b.val*h.x.profile.width) i)) k

def honest₂ (h : Second.Header) (u : Array F) (i : Fin 1024) (k : Fin 1024) : K :=
  ∑ b : Fin (Second.blocks h.a), convolution (iota (challenges₂ h b))
    (fun j => QuadField.scalar (u.getD ((b.val*1024+i.val)*1024+j.val) 0)) k

end Cryptix.CertiAkita.Direct.Product.Fold
