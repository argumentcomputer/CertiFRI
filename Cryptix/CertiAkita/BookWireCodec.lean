import Cryptix.CertiAkita.BookWirePrefix

/-!
# Direct openings ending in a single signed Rice response

The final `u32` length is checked against the actual remaining bytes
before slicing the payload. No allocation depends on an untrusted length.
The statements here are generic in the public list of sites.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookWire

open Fp128 (le)
open Fp128.Wire (Frame Framed Site)

def capBytes (ss : List Site) := (ss.map Site.maxBytes).sum + 4 + Rice.maxBytes

private def finish? (bs : ByteArray) (frames : Array Frame) (j : Nat) : Option Framed :=
  if j+4 ≤ bs.size ∧ bs.size - (j+4) ≤ Rice.maxBytes ∧
      bs.extract j (j+4) = le 4 (bs.size - (j+4)) then
    let z := bs.extract (j+4) bs.size
    (Rice.decode z).map fun xs => ⟨frames,j+4,z,xs⟩
  else none

def parseSites (ss : List Site) (bs : ByteArray) : Option Framed :=
  if bs.size ≤ capBytes ss then do
    let (frames,j) ← readPrefix ss bs
    finish? bs frames j
  else none

structure Valid (ss : List Site) (bs : ByteArray) (f : Framed) : Prop where
  cap : bs.size ≤ capBytes ss
  hasWord : 4 ≤ f.responseOffset
  frames : Prefix bs 0 ss f.messages.toList (f.responseOffset - 4)
  word : bs.extract (f.responseOffset - 4) f.responseOffset = le 4 f.response.size
  body : bs.extract f.responseOffset bs.size = f.response
  eof : f.responseOffset + f.response.size = bs.size
  decoded : Rice.decode f.response = some f.coordinates

variable {ss : List Site} {bs : ByteArray} {f : Framed}

theorem parseSites_valid (h : parseSites ss bs = some f) : Valid ss bs f := by
  unfold parseSites at h
  split at h <;> try contradiction
  next cap =>
    obtain ⟨⟨frames,j⟩,pre,done⟩ := Option.bind_eq_some_iff.mp h
    change finish? bs frames j = some f at done
    unfold finish? at done
    split at done <;> try contradiction
    next ok =>
      obtain ⟨xs,dec,eq⟩ := Option.map_eq_some_iff.mp done
      cases eq
      have len : (bs.extract (j+4) bs.size).size = bs.size - (j+4) := by simp
      refine ⟨cap, Nat.le_add_left 4 j, ?_, ?_, rfl, ?_, dec⟩
      · simpa only [Nat.add_sub_cancel] using readPrefix_valid pre
      · simpa only [Nat.add_sub_cancel, len] using ok.2.2
      · simpa only [len] using Nat.add_sub_of_le ok.1

theorem Valid.parse (h : Valid ss bs f) : parseSites ss bs = some f := by
  have hp : readPrefix ss bs = some (f.messages,f.responseOffset-4) :=
    readPrefix_iff.mpr h.frames
  have len : bs.size - f.responseOffset = f.response.size := by
    rw [← h.eof,Nat.add_sub_cancel_left]
  have endp : f.responseOffset ≤ bs.size := Nat.le.intro h.eof
  rw [parseSites, ite_eq_left h.cap, hp]
  change finish? bs f.messages (f.responseOffset - 4) = some f
  rw [finish?, Nat.sub_add_cancel h.hasWord, len,
    ite_eq_left ⟨endp,(Rice.decode_valid h.decoded).bytes,h.word⟩]
  simp only [h.body,h.decoded,Option.map_some]

theorem parseSites_iff : parseSites ss bs = some f ↔ Valid ss bs f :=
  ⟨parseSites_valid,Valid.parse⟩

theorem Valid.terminal (h : Valid ss bs f) : Rice.Valid f.response f.coordinates :=
  Rice.decode_valid h.decoded

theorem Valid.length_fits (h : Valid ss bs f) : f.response.size < 2^32 :=
  Nat.lt_of_le_of_lt h.terminal.bytes (by decide)

theorem Valid.count (h : Valid ss bs f) : f.messages.size = ss.length := by
  simpa only [Array.length_toList] using h.frames.count

/-- The contiguous prefix, little-endian length and response reconstruct
the full input. No byte can be hidden in a gap or trailer. -/
theorem Valid.encoded (h : Valid ss bs f) :
    bs = encodeMessages (f.messages.toList.map Frame.message) ++
      (le 4 f.response.size ++ f.response) := by
  have endp : f.responseOffset ≤ bs.size := Nat.le.intro h.eof
  calc
    bs = bs.extract 0 bs.size := ByteArray.extract_zero_size.symm
    _ = _ := by
      rw [ByteArray.extract_eq_extract_append_extract f.responseOffset (Nat.zero_le _) endp,
        ByteArray.extract_eq_extract_append_extract (k := f.responseOffset)
          (f.responseOffset-4) (Nat.zero_le _) (Nat.sub_le _ _),
        h.frames.encoded, h.word, h.body, ByteArray.append_assoc]

/-- Parser metadata and the raw compressed response need not be compared.
Equality of the decoded messages and coordinates already forces byte equality. -/
theorem Valid.canonical {bs' : ByteArray} {g : Framed} (h : Valid ss bs f)
    (k : Valid ss bs' g)
    (msgs : f.messages.toList.map Frame.message = g.messages.toList.map Frame.message)
    (coords : f.coordinates = g.coordinates) : bs = bs' := by
  have same : f.response = g.response := Rice.canonical h.decoded (coords.symm ▸ k.decoded)
  rw [h.encoded, k.encoded, msgs, same]

end Cryptix.CertiAkita.BookWire
