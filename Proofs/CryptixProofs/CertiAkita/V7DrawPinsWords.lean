import CryptixProofs.CertiAkita.V7DrawLabelWords

/-!
# Concatenated quintic values of the second v7 absorption

The physical pin message contains no shard, row, or column counts.
The canonical five little-endian coordinates occupy exactly forty
bytes. The concatenated list is recoverable independently of the
shape, and the known preamble supplies the original row boundaries.
-/

namespace Cryptix.CertiAkita.V7.DrawPins

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Physical (Sys Obs observed bytes)
open DrawLabel (Pre)

abbrev Pins := Array (Array (Array GoldilocksExt5))

def pending (p : Pins) :=
  bytes (pinnedMessage (F := Goldilocks) (D := Digest64) p)

def flat (p : Pins) : List GoldilocksExt5 :=
  p.toList.flatMap fun shard => shard.toList.flatMap Array.toList

theorem message (p : Pins) :
    pinnedMessage (F := Goldilocks) (D := Digest64) p = (flat p).map .ext := by
  simp only [flat,List.map_flatMap,pinnedMessage]

def scalar (x : GoldilocksExt5) :=
  encFelt x.c0 ++ encFelt x.c1 ++ encFelt x.c2 ++ encFelt x.c3 ++ encFelt x.c4

def quintic : Decoder GoldilocksExt5 := do
  let a ← felt
  let b ← felt
  let c ← felt
  let d ← felt
  let e ← felt
  return ⟨a,b,c,d,e⟩

theorem read_scalar : Inverts quintic scalar (fun _ => True) := by
  intro x _ tail
  simp only [quintic,scalar,List.append_assoc,bind_enc felt_inverts trivial]
  rfl

theorem scalar_bytes (x : GoldilocksExt5) :
    (observed (.ext x)).data.toList = scalar x := by
  have coord (v : Goldilocks) : Encoding.elemBytes v = encFelt v := DrawLabel.base v
  simp only [observed,GoldilocksExt5.pushBytes,Encoding.pushBytes_toList,coord,scalar]
  rfl

theorem bytes_eq (p : Pins) :
    (pending p).data.toList = (flat p).flatMap scalar := by
  rw [pending,message]
  exact DrawLabel.list_map _ _ _ (fun x _ => scalar_bytes x)

theorem size (p : Pins) : (pending p).size = 40 * (flat p).length := by
  rw [ByteArray.size,← Array.length_toList,bytes_eq]
  induction flat p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,show (scalar x).length = 40 from rfl,
      ih,List.length_cons]
    omega

theorem exact_size (p : Pins) :
    (pending p).size = 40 * (pinnedMessage (F := Goldilocks) (D := Digest64) p).length := by
  rw [message,List.length_map,size]

def readFlat? (bs : ByteArray) : Option (List Obs) :=
  (run (many quintic (bs.size/40)) bs).map fun xs => xs.toList.map .ext

theorem read_flat (p : Pins) :
    readFlat? (pending p) = some (pinnedMessage p) := by
  have parse := many_encMany read_scalar (xs := (flat p).toArray)
    (fun _ _ => trivial) (n := (pending p).size/40) (by rw [size,List.size_toArray];omega) []
  rw [encMany,List.toList_toArray,←bytes_eq] at parse
  rw [readFlat?,run,runList_of parse,message,Option.map_some,List.toList_toArray]

variable {sys : Sys} {pre : Pre} {p q : Pins}

theorem recover_layout (ok : pinsOk sys pre p = true) :
    (readFlat? (pending p)).map (pinsOf sys pre) = some p := by
  rw [read_flat,Option.map_some,pinsOf_pinnedMessage ok]

theorem pending_inj (left : pinsOk sys pre p = true) (right : pinsOk sys pre q = true)
    (eq : pending p = pending q) : p = q := by
  have h := recover_layout left
  rw [eq,recover_layout right] at h
  exact Option.some.inj h.symm

end Cryptix.CertiAkita.V7.DrawPins
