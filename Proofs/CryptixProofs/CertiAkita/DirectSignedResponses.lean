import CryptixProofs.CertiAkita.DirectSignedStable
import CryptixProofs.CertiAkita.DirectSignedResponseAction
import CryptixProofs.CertiAkita.DirectSignedImageBase
import CryptixProofs.CertiAkita.DirectSignedCarrierHonest

/-!
# The canonical F branches of both signed folds

Equality of the full predecessor path identifies the response
matrix action, even if the reported partial commitment is wrong.
Either the two bounded responses give a concrete row conflict or
their equality gives the signed convolution equation on the carrier.
The first array needs only the weak bound at the child step.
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

variable {κ : Type} [ShellTape κ]

theorem matrix₁ (h : Header) (c : Claims) (s cells u : Array F)
    (rows : Equations (.source h c s) u)
    (path : sourceF h.x.profile u = initialF h.x.profile s cells) :
    signedAction s (signedZ₁ h.x.profile u) = signedAction s (honest₁ h cells) := by
  funext j
  apply (algebraMap K L).injective
  rw [response_action₁ h c s u ((equations_iff ..).mpr rows),imageTotal₁_base h s cells u path,
    honestAction₁]

theorem matrix₂ (h : Second.Header) (c : Claims) (s u v : Array F)
    (rows : Equations (.carried h c s) v)
    (path : childF h.a v = previousF h.a s u) :
    signedAction s (signedZ₂ v) = signedAction s (honest₂ h u) := by
  funext j
  apply (algebraMap K L).injective
  rw [response_action₂ h c s v ((equations_iff ..).mpr rows),imageTotal₂_base h s u v path,
    honestAction₂]

def Matches₁ (h : Header) (cells u : Array F) :=
  ∀ j, (∑ b, convolution (liftCarrier (challenges₁ h b)) (decoded₁ h.x.profile u b) j) =
        ∑ b, convolution (liftCarrier (challenges₁ h b))
          (MLE.planes h.x.profile cells (h.q.point.map model) b) j

def Matches₂ (h : Second.Header) (u v : Array F) :=
  ∀ j, (∑ b, convolution (liftCarrier (challenges₂ h b)) (decoded₂ h.a v b) j) =
        ∑ b, convolution (liftCarrier (challenges₂ h b))
          (previousPlanes h.a u (h.previous.point.map model) b) j

theorem response₁ (h : Header) (c : Claims) (s cells u : Array F)
    (rows : Equations (.source h c s) u) (len : h.q.point.length = h.x.profile.nv)
    (range : Ranged (shape .first h.x.profile) u)
    (path : sourceF h.x.profile u = initialF h.x.profile s cells) :
    ResponseConflict₁ h s cells u ∨ Matches₁ h cells u := by
  rcases honest_or_conflict₁ h s cells u range (matrix₁ h c s cells u rows path) with same|cf
  · right
    have input : totalZ₁ (shape .first h.x.profile) h u =
        fun i k => algebraMap K L (honest₁ h cells i k) := by
      rw [← same]
      exact funext fun i => funext fun k => totalZ₁_at h u i k
    intro j
    rw [← carrierTotal₁,← honestContract₁ h cells len,← input]
    exact ((response_equations₁ h c s u ((equations_iff ..).mpr rows)).2 j).symm
  · exact .inl cf

theorem response₂ (h : Second.Header) (c : Claims) (s u v : Array F)
    (rows : Equations (.carried h c s) v) (len : h.previous.point.length = Reduction.axes h.a)
    (weak : Bounded 8 u) (range : Ranged (shape .second h.a) v)
    (path : childF h.a v = previousF h.a s u) :
    ResponseConflict₂ h s u v ∨ Matches₂ h u v := by
  rcases honest_or_conflict₂ h s u v weak range (matrix₂ h c s u v rows path) with same|cf
  · right
    have input : totalZ₂ (shape .second h.a) v =
        fun i k => algebraMap K L (honest₂ h u i k) := by
      rw [← same]
      exact funext fun i => funext fun k => totalZ₂_at h.a v i k
    intro j
    rw [← carrierTotal₂,← honestContract₂ h u len,← input]
    exact ((response_equations₂ h c s v ((equations_iff ..).mpr rows)).2 j).symm
  · exact .inl cf

end Cryptix.CertiAkita.Direct.Product.Physical
