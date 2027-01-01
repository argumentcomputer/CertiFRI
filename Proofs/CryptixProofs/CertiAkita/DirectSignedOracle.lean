import CryptixProofs.CertiAkita.DirectFoldPinned

/-!
# Both signed challenge domains in the physical product experiment

The answers selected from the single coherent oracle drive the
actual signed weights. Reserving the range and line addresses or
hiding either product region leaves the same signed tape. The
product and sequential reductions can therefore use those answers
before their local conditioning steps.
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

theorem separate_signed {z : Space} (h : signedRegion z) :
    ¬reserved z ∧ z.personal ≠ tag := by
  obtain ⟨e,eq⟩ := h
  have a : z.personal ≠ "IX.Akita.QRng016".toUTF8 := by rw [eq];cases e <;> decide +kernel
  have b : z.personal ≠ "IX.Akita.QSum016".toUTF8 := by rw [eq];cases e <;> decide +kernel
  have c : z.personal ≠ TraceLine.tag := by rw [eq];cases e <;> decide +kernel
  refine ⟨?_,by rw [eq];cases e <;> decide +kernel⟩
  rintro (h|h|h)
  · exact h.1.elim a b
  · exact h.1.elim a b
  · exact c h

def view (H : Hash) : Hash := fun z => if signedRegion z then H z else blake z

abbrev tape (H : Hash) := ShellTape.ofHash (view H)

theorem draw (H : Hash) (e : Edge) (d : Digest64) (i : ℕ) :
    @readLane _ (tape H) e d i = QuadShell.draw (H (laneAddress e d i)) := by
  rw [tape,actual_lane,view,ite_eq_left (show signedRegion (laneAddress e d i) from ⟨e,rfl⟩)]

theorem view_blake : view blake = blake := by
  funext z
  simp only [view,ite_self]

theorem tape_outside (H : Hash) : tape (outside H) = tape H := by
  apply congrArg ShellTape.ofHash
  funext z
  unfold view
  split
  · next h => exact OracleSplit.outside _ (separate_signed h).1 H
  · rfl

theorem tape_omit (e : Edge) (H : Hash) : tape (omitProduct e H) = tape H := by
  apply congrArg ShellTape.ofHash
  funext z
  unfold view
  split
  · next h => exact OracleSplit.outside _ (fun hit => (separate_signed h).2 (region_tag hit)) H
  · rfl

def reader (f : Front) : Surround where
  start _ := Sequential.enter f
  product₁ G := @process₁ _ (tape G) G
  product₂ G := @process₂ _ (tape G) G

def frozen (f : Front) (H : Hash) := @pipeline _ (tape H) f

theorem first_eq (front : Front) (b : Packet) (H : Hash) :
    Sequential.first (reader front) b H = Sequential.first (frozen front H) b H := by
  have eq : Sequential.afterFirst (reader front) b H =
      Sequential.afterFirst (frozen front H) b H := by
    funext h
    simp only [Sequential.afterFirst,reader,frozen,pipeline]
    rw [tape_outside H]
  rw [Sequential.first,Sequential.first,eq]
  simp only [start,reader,frozen,pipeline]

theorem middle_eq (front : Front) (b : Packet) (H : Hash) :
    Sequential.middle (reader front) b H = Sequential.middle (frozen front H) b H := by
  rw [Sequential.middle,Sequential.middle,first_eq]

theorem select_eq (front : Front) (b : Packet) (H : Hash) (e : Edge) :
    select (reader front) b H e = select (frozen front H) b H e := by
  cases e
  · simp only [select,start,reader,frozen,pipeline]
  · rw [select,select,middle_eq]

theorem last_eq (front : Front) (b : Packet) (H : Hash) :
    last (reader front) b H = last (frozen front H) b H := by
  have eq : Sequential.afterSecond (reader front) b H =
      Sequential.afterSecond (frozen front H) b H := by
    funext h
    simp only [Sequential.afterSecond,reader,frozen,pipeline]
    rw [tape_outside H]
  rw [last,last,Sequential.second,Sequential.second,middle_eq,eq]

theorem ran_eq (front : Front) (b : Packet) (H : Hash) (r : Record) :
    Ran (reader front) b H r ↔ Ran (frozen front H) b H r := by
  simp only [Ran,select_eq,last_eq]

theorem native (front : Front) (b : Packet) :
    Sequential.execute (reader front) b blake =
      TraceLine.derive? front b.x b.cm b.arithmetic b.first b.second b.line := by
  have eq : frozen front blake = @pipeline _ NativeTape.fixed front := by
    rw [frozen,tape,view_blake]
    rfl
  rw [Sequential.execute,last_eq,eq,← Sequential.execute]
  exact execute_blake front b

end Cryptix.CertiAkita.Direct.Product.Physical
