import CryptixProofs.CertiAkita.V7DrawPinsWords

/-!
# Executable row reconstruction at a fixed v7 preamble

Read the physical scalar sequence directly at the prescribed widths.
The decoder and its soundness theorem use the same row shape. An
explicit verification of both the layout and the exact pending
string rejects trailing bytes or a noncanonical coordinate.
-/

namespace Cryptix.CertiAkita.V7.DrawPins

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)
open DrawLabel (Pre)

private def readList {α β : Type} (read : β → Decoder α) : List β → Decoder (List α)
  | [] => pure []
  | shape :: rest => do
    let x ← read shape
    let xs ← readList read rest
    return x :: xs

private theorem list_back {α β : Type} {read : β → Decoder α}
    {shape : α → β} {enc : α → List UInt8}
    (one : ∀ x tail, read (shape x) (enc x ++ tail) = some (x,tail))
    (xs : List α) (tail : List UInt8) :
    readList read (xs.map shape) (xs.flatMap enc ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons,List.append_assoc,readList,bind_apply,one]
    dsimp only
    rw [bind_apply,ih]
    rfl

private def collect {α β : Type} (read : β → Decoder α) (shapes : List β) :
    Decoder (Array α) := do
  let xs ← readList read shapes
  return xs.toArray

private theorem collect_back {α β : Type} {read : β → Decoder α}
    {shape : α → β} {enc : α → List UInt8}
    (one : ∀ x tail, read (shape x) (enc x ++ tail) = some (x,tail))
    (xs : Array α) (tail : List UInt8) :
    collect read (xs.toList.map shape) (encMany enc xs ++ tail) = some (xs,tail) := by
  rw [collect,bind_apply,encMany,list_back one]
  simp only [pure_apply,Array.toArray_toList]

private theorem row_back (xs : Array GoldilocksExt5) (tail : List UInt8) :
    many quintic xs.size (encMany scalar xs ++ tail) = some (xs,tail) :=
  many_encMany read_scalar (fun _ _ => trivial) rfl tail

def decoder (sys : Sys) (pre : Pre) : Decoder Pins :=
  collect (collect (many quintic)) (pinLayout sys pre)

def read? (sys : Sys) (pre : Pre) (bs : ByteArray) : Option Pins := do
  let p ← run (decoder sys pre) bs
  if pinsOk sys pre p && pending p == bs then return p else none

variable {sys : Sys} {pre : Pre} {p : Pins}

theorem decoder_exact (ok : pinsOk sys pre p = true) (tail : List UInt8) :
    decoder sys pre ((pending p).data.toList ++ tail) = some (p,tail) := by
  have one (shard : Array (Array GoldilocksExt5)) (t : List UInt8) :
      collect (many quintic) (shard.toList.map (·.size))
        (encMany (encMany scalar) shard ++ t) = some (shard,t) :=
    collect_back (shape := Array.size) (enc := encMany scalar) row_back shard t
  have all := collect_back (shape := fun a : Array (Array GoldilocksExt5) =>
    a.toList.map (·.size)) (enc := encMany (encMany scalar)) one p tail
  rw [decoder,←pinShape_of_pinsOk ok,bytes_eq]
  simp only [flat,List.flatMap_assoc]
  exact all

theorem recover (ok : pinsOk sys pre p = true) :
    read? sys pre (pending p) = some p := by
  rw [read?,run,runList_of (decoder_exact ok [])]
  simp only [bind,Option.bind_some,ok,beq_self_eq_true,Bool.and_self,ite_true,pure]

theorem read_iff (bs : ByteArray) : read? sys pre bs = some p ↔
    pinsOk sys pre p = true ∧ pending p = bs := by
  constructor
  · intro h
    obtain ⟨q,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next yes =>
      cases h
      exact ⟨(Bool.and_eq_true_iff.mp yes).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).2⟩
    · cases h
  · rintro ⟨ok,rfl⟩
    exact recover ok

end Cryptix.CertiAkita.V7.DrawPins
