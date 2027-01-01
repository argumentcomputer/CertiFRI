import CryptixProofs.CertiAkita.DirectSignedMeter

/-!
# Physical signed address count for each direct layout

The two lane vectors occupy disjoint personalizations, even for
identical seeds. This accounts for distinct physical addresses. A
specific evaluation strategy may compute the same digest repeatedly.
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

abbrev Position (a : Profile) := Fin a.width ⊕ Fin (Second.blocks a)

def address (a : Profile) (l r : Digest64) : Position a → Space
  | .inl i => SignedMask.addr .first l (i.castLE (first_room a))
  | .inr j => SignedMask.addr .second r (j.castLE (second_room a))

theorem distinct (a : Profile) (l r : Digest64) : Function.Injective (address a l r) := by
  rintro (i|i) (j|j) eq
  · have same := (SignedMask.addr_injective eq).2
    exact congrArg Sum.inl (Fin.ext (congrArg (fun k : Fin 1024 => k.val) same))
  · exact Edge.noConfusion (SignedMask.addr_unique eq).1
  · exact Edge.noConfusion (SignedMask.addr_unique eq).1
  · have same := (SignedMask.addr_injective eq).2
    exact congrArg Sum.inr (Fin.ext (congrArg (fun k : Fin 1024 => k.val) same))

def laneCount (a : Profile) := a.width + Second.blocks a

theorem addresses (a : Profile) (l r : Digest64) :
    (Finset.univ.image (address a l r)).card = laneCount a := by
  rw [Finset.card_image_of_injective _ (distinct a l r),Finset.card_univ]
  simp only [Position,laneCount,Fintype.card_sum,Fintype.card_fin]

theorem outside_other_draws (a : Profile) (l r : Digest64) (i : Position a) :
    ¬reserved (address a l r i) ∧ ∀ e, ¬region e (address a l r i) := by
  have used : signedRegion (address a l r i) := by
    cases i
    · exact ⟨.first,rfl⟩
    · exact ⟨.second,rfl⟩
  obtain ⟨off,other⟩ := separate_signed used
  exact ⟨off,fun _ h => other (region_tag h)⟩

def priced (a : Profile) := laneCount a + pricedCalls a

theorem counts :
    (laneCount .a26 = 640 ∧ laneCount .a27 = 640 ∧ laneCount .c30 = 1280) ∧
    priced .a26 = 839 ∧ priced .a27 = 839 ∧ priced .c30 = 1487 := by decide +kernel

end Cryptix.CertiAkita.Direct.Product.Physical
