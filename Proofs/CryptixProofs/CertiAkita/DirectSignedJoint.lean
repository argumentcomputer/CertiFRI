import CryptixProofs.CertiAkita.DirectSignedOracle

/-!
# Price of the two ranges, two products and trace with live lanes

The selection of a product program may use every signed response,
including earlier fold-dependent choices. The selected product's
own region is hidden until its local oracle reduction runs.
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

def broken (x : Input) (front : Front) (B : Book) (e : Edge) (b : Packet) (H : Hash) :=
  @Bad _ (tape H) x front B e b H

def lost (x : Input) (front : Front) (B : Book) (b : Packet) (H : Hash) :=
  @Lost _ (tape H) x front B b H

theorem separate_loss (x : Input) (front : Front) (B : Book) (b : Packet) (H : Hash) :
    lost x front B b H ↔ Sequential.Loss (reader front) (restricted B) b H ∨
      broken x front B .first b H ∨ broken x front B .second b H := by
  simp only [lost,Lost,Sequential.Loss,Sequential.RangeLoss,Sequential.LineLoss,select_eq,
    last_eq,frozen,broken]

def localEvent (x : Input) (e : Edge) (B : Book) (G : Hash) (z : Option Request) :=
  @Loss _ (tape G) x e G (register B e G) z

def localChoice (front : Front) (e : Edge) (G : Hash) (b : Packet) :=
  @choose _ (tape G) front b G e

theorem local_eq (x : Input) (front : Front) (B : Book) (b : Packet) (H : Hash) (e : Edge) :
    localEvent x e B (hide (region e) H) (localChoice front e (hide (region e) H) b) H =
      broken x front B e b H := by
  change localEvent x e B (omitProduct e H) (localChoice front e (omitProduct e H) b) H = _
  unfold localEvent localChoice
  rw [tape_omit,stable_register,@choose_stable _ (tape H)]
  rfl

variable {W : Type} [Fintype W] (x : Input) (front : Front) (B : Book) (input : W → Packet)
    (A : Prover Space Digest64 W) (Q : ℕ)

theorem product (e : Edge) :
    probability A xor Q (fun w => broken x front B e (input w)) ≤ price Q := by
  have step := OracleSplit.lift (region e) (localEvent x e B)
    (fun G => @localized _ (tape G) x e G (register B e G)) Q (price Q)
    (fun G sel C => @bound _ (tape G) _ _ x e G (register B e G) sel C Q)
    id (fun G w => localChoice front e G (input w)) A
  simpa only [id_eq,local_eq] using step

theorem joint :
    probability A xor Q (fun w => lost x front B (input w)) ≤ budget Q := by
  let pair := fun w H => broken x front B .first (input w) H ∨ broken x front B .second (input w) H
  have h := Qrom.probability_split A xor Q (fun w => lost x front B (input w))
    (fun w => Sequential.Loss (reader front) (restricted B) (input w)) pair
    (fun _ _ => (separate_loss ..).mp)
  have p := Qrom.probability_split A xor Q pair
    (fun w => broken x front B .first (input w))
    (fun w => broken x front B .second (input w)) (fun _ _ z => z)
  exact h.trans ((add_le_add (Sequential.joint (reader front) (restricted B) input A Q)
    (p.trans (add_le_add (product x front B input A Q .first)
      (product x front B input A Q .second)))).trans (budget_le Q))

end Cryptix.CertiAkita.Direct.Product.Physical
