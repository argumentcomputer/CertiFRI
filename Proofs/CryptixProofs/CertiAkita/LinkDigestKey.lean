import CryptixProofs.CertiAkita.LinkedReplay
import CryptixProofs.CertiAkita.LinkWire
import Cryptix.CertiBlake2b.P3Bridge
import Mathlib.Tactic.DeriveFintype

/-!
# Typed inputs to the linked quadratic transcript

A parent message carries exactly the previous digest, the round number
and the two transmitted coefficients. Its digest selects a row of
sixteen draw queries. Each trial uses the low 128 bits of one digest
and succeeds only for a canonical scalar.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkDigest

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open Fp128 (F le readScalar?)

abbrev toDigest := Cryptix.CertiBlake2b.P3Bridge.ofP3Digest

structure Message where
  prev : Digest64
  index : Fin 32
  c0 : F
  c2 : F
  deriving DecidableEq, Fintype

abbrev Addr := Qrom.Chain.Address Message 15
abbrev Oracle := Qrom.Chain.Oracle Message 15
abbrev Row := Qrom.Chain.Row 15

def row (H : Oracle) (d : Digest64) : Row := fun i => H (.inr (((),d),i))

def body (m : Message) := le 16 m.c0.val ++ le 16 m.c2.val

def tag : Addr → String
  | .inl _ => "IX.Akita.LStep01"
  | .inr _ => "IX.Akita.LDraw01"

def parts : Addr → List ByteArray
  | .inl m => [m.prev.toBytes,le 4 m.index.val,body m]
  | .inr ((_,d),i) => [d.toBytes,le 4 3,le 4 i.val]

def hash : Oracle := fun a => toDigest (WideAir.hashParts (tag a) (parts a))

def trial (v : Row) (i : ℕ) : Option F :=
  if hi : i < 16 then readScalar? (v ⟨i,hi⟩).toBytes 0 else none

def read (v : Row) : Option F := (List.range 16).findSome? (trial v)

theorem step_hash (d : P3.Digest64) (i : Fin 32) (x y : F) :
    hash (.inl ⟨toDigest d,i,x,y⟩) =
      toDigest (LinkWire.stepHash d i.val (le 16 x.val ++ le 16 y.val)) := rfl

theorem draw_hash (d : P3.Digest64) (i : Fin 16) :
    row hash (toDigest d) i = toDigest (WideAir.hashParts "IX.Akita.LDraw01"
      [d.toBytes,le 4 3,le 4 i.val]) := rfl

private theorem find_congr (xs : List ℕ) (f g : ℕ → Option F)
    (agree : ∀ i ∈ xs, f i = g i) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have tail := ih (fun j h => agree j (List.mem_cons_of_mem _ h))
    rw [List.findSome?,List.findSome?,agree i (List.mem_cons_self ..),tail]

attribute [local irreducible] List.findSome? readScalar? WideAir.hashParts hash

private theorem trial_hash (d : P3.Digest64) (i : ℕ) (hi : i < 16) :
    trial (row hash (toDigest d)) i = LinkWire.fieldTrial d 3 i := by
  rw [trial,dite_eq_left hi,draw_hash]
  exact congrArg (fun b => readScalar? b 0)
    (Cryptix.CertiBlake2b.P3Bridge.toBytes_ofP3Digest _)

theorem read_hash (d : P3.Digest64) :
    read (row hash (toDigest d)) = LinkWire.draw? d 3 := by
  unfold read LinkWire.draw?
  refine find_congr (List.range 16) (trial (row hash (toDigest d))) _ ?_
  exact fun i hi => trial_hash d i (List.mem_range.mp hi)

end Cryptix.CertiAkita.LinkDigest
