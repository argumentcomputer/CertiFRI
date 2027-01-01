import CryptixProofs.CertiAkita.DirectSignedResponses

/-!
# The two partial-evaluation problems at the signed lane draws

Both sides refer to the same measured output. The incoming point
and the public partial commitment enter the actual 64-byte seed.
The saved side comes from the successor digits and the other side
from the predecessor cells, with no scalar opening supplied.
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

open SignedMask (Problem)

theorem first_room (a : Profile) : a.width ≤ 1024 := by cases a <;> decide +kernel
theorem second_room (a : Profile) : Second.blocks a ≤ 1024 := by cases a <;> decide +kernel

def initial (h : Header) (cells u : Array F) : Problem :=
  ⟨h.x.profile.width,first_room _,decoded₁ h.x.profile u,
    MLE.planes h.x.profile cells (h.q.point.map model)⟩

def carried (h : Second.Header) (u v : Array F) : Problem :=
  ⟨Second.blocks h.a,second_room _,decoded₂ h.a v,previousPlanes h.a u (h.previous.point.map model)⟩

def parentSeed (h : Header) := seed h.x h.q h.opening

theorem parent_match (H : Hash) (h : Header) (cells u : Array F)
    (same : @Matches₁ _ (tape H) h cells u) :
    (initial h cells u).Folded .first (parentSeed h) H := by
  intro j
  have f (b : Fin h.x.profile.width) :
      @challenges₁ _ (tape H) h b = QuadProduct.lift
        (SignedMask.draw .first H (parentSeed h) (b.castLE (first_room _))).get := by
    unfold challenges₁
    rw [draw]
    rfl
  have e := same j
  simp only [f] at e
  exact e

theorem child_match (H : Hash) (h : Second.Header) (u v : Array F)
    (same : @Matches₂ _ (tape H) h u v) :
    (carried h u v).Folded .second (Second.seed h) H := by
  simp only [SignedMask.Problem.Folded,carried]
  intro j
  have f (b : Fin (Second.blocks h.a)) :
      @challenges₂ _ (tape H) h b = QuadProduct.lift
        (SignedMask.draw .second H (Second.seed h) (b.castLE (second_room _))).get := by
    unfold challenges₂
    rw [draw]
    rfl
  have e := same j
  simp only [f] at e
  exact e

/-- A checked partial payload and a committed predecessor, prior
to the signed consistency test. -/
structure SourcePair (x : Input) where
  h : Header
  cells : Array F
  u : Array F
  s : Array F
  bound : h.x = x
  root : Valid h.x h.cm h.q
  setup : QuadSetup.derive? x.profile.capacity = some s
  prev : commit? h.x s cells = some h.cm
  op : Checked (sourceH h.x.profile u) s h.opening

structure CarriedPair (x : Input) where
  h : Second.Header
  u : Array F
  v : Array F
  s : Array F
  bound : h.a = x.profile
  length : h.previous.point.length = Reduction.axes h.a
  setup : QuadSetup.derive? x.profile.capacity = some s
  prev : ExtractRegistry.Matches (shape .first h.a) s 8 h.previous.cm u
  op : Checked (childH h.a v) s h.opening
  range : Ranged (shape .second h.a) v

def Admitted (x : Input) (e : Edge) (d : Digest64) (p : Problem) :=
  match e with
  | .first => ∃ q : SourcePair x, parentSeed q.h = d ∧ initial q.h q.cells q.u = p
  | .second => ∃ q : CarriedPair x, Second.seed q.h = d ∧ carried q.h q.u q.v = p

def empty : Problem := ⟨0,Nat.zero_le _,fun i => i.elim0,fun i => i.elim0⟩

def label (front : Front) (b : Packet) (H : Hash) (cells u v : Array F) : Edge → Problem
  | .first => ((start (reader front) b H).map (fun h => initial h cells u)).getD empty
  | .second => ((Sequential.middle (reader front) b H).map (fun h => carried h u v)).getD empty

/-- Admission records the header selected on this execution, together
with the actual cell and successor arrays. Coincidence of partial
labels alone is insufficient for a two-execution reduction. -/
def Attested (front : Front) (b : Packet) (H : Hash) (cells u v : Array F)
    (x : Input) (e : Edge) (d : Digest64) (p : Problem) :=
  match e with
  | .first => ∃ q : SourcePair x, parentSeed q.h = d ∧ initial q.h q.cells q.u = p ∧
      start (frozen front H) b H = some q.h ∧ q.cells = cells ∧ q.u = u
  | .second => ∃ q : CarriedPair x, Second.seed q.h = d ∧ carried q.h q.u q.v = p ∧
      Sequential.middle (frozen front H) b H = some q.h ∧ q.u = u ∧ q.v = v

theorem Attested.admitted {front : Front} {b : Packet} {H : Hash} {cells u v : Array F}
    {x : Input} {e : Edge} {d : Digest64} {p : Problem}
    (a : Attested front b H cells u v x e d p) : Admitted x e d p := by
  cases e
  · obtain ⟨row,key,pair,_⟩ := a
    exact ⟨row,key,pair⟩
  · obtain ⟨row,key,pair,_⟩ := a
    exact ⟨row,key,pair⟩

def Live (front : Front) (b : Packet) (H : Hash) (cells u v : Array F) (e : Edge) :=
  let d := seedAt front b H e
  let p := label front b H cells u v e
  Attested front b H cells u v b.x e d p ∧ p.saved ≠ p.actual ∧ p.Folded e d H

theorem label_first {front : Front} {b : Packet} {H : Hash} {h : Header}
    (hit : start (frozen front H) b H = some h) (cells u v : Array F) :
    label front b H cells u v .first = initial h cells u := by
  have inputs : start (reader front) b H = start (frozen front H) b H := by
    simp only [start,reader,frozen,pipeline]
  rw [label,inputs,hit,Option.map_some,Option.getD_some]

theorem label_second {front : Front} {b : Packet} {H : Hash} {h : Second.Header}
    (hit : Sequential.middle (frozen front H) b H = some h) (cells u v : Array F) :
    label front b H cells u v .second = carried h u v := by
  rw [label,middle_eq,hit,Option.map_some,Option.getD_some]

end Cryptix.CertiAkita.Direct.Product.Physical
