import Cryptix.CertiAkita.BookWireCodec
import Cryptix.CertiAkita.BookWireSchedule

/-!
# Canonical framing of the direct Ix Akita opening

The input is the proof field of an already framed `IxAkPCS1` packet,
starting immediately after its external length word. The public variable
count selects the entire schedule. Verification of the transcript, work
predicates and algebraic relations is separate.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.BookWire

open Fp128.Wire (Frame Framed)

def parse (p : Profile) (bs : ByteArray) : Option Framed := parseSites (sites p) bs

def check (p : Profile) (bs : ByteArray) : Bool := (parse p bs).isSome

/-- Select strictly by the caller's public dimension. No parsing fallback
to a different schedule is permitted. -/
def parseNv (n : Nat) (bs : ByteArray) : Option Framed :=
  (Profile.ofNv? n).bind fun p => parse p bs

def checkNv (n : Nat) (bs : ByteArray) : Bool := (parseNv n bs).isSome

variable {p : Profile} {bs : ByteArray} {f : Framed}

theorem parse_iff : parse p bs = some f ↔ Valid (sites p) bs f :=
  parseSites_iff

theorem parse_valid (h : parse p bs = some f) : Valid (sites p) bs f := parse_iff.mp h

theorem parseNv_iff (n : Nat) :
    parseNv n bs = some f ↔ ∃ q : Profile, n = q.nv ∧ Valid (sites q) bs f := by
  simp only [parseNv, Option.bind_eq_some_iff, Profile.ofNv?_iff, parse_iff]

theorem checkNv_iff (n : Nat) :
    checkNv n bs = true ↔ ∃ out, ∃ q : Profile, n = q.nv ∧ Valid (sites q) bs out := by
  simp only [checkNv, Option.isSome_iff_exists, parseNv_iff]

theorem parse_counts (h : parse p bs = some f) :
    f.messages.size = frameCount p ∧ f.coordinates.size = 256 * 64 ∧
    f.response.size ≤ 24576 ∧ Rice.normSq f.coordinates ≤ 1668080247 := by
  have ok := parse_valid h
  exact ⟨ok.count.trans (sites_length p),ok.terminal.count,ok.terminal.bytes,ok.terminal.norm⟩

/-- A successful check reads exactly the scheduled canonical messages,
the length of the terminal group and all its signed codes through EOF. -/
theorem check_iff :
    check p bs = true ↔ ∃ out, Valid (sites p) bs out ∧
      bs = encodeMessages (out.messages.toList.map Frame.message) ++
        (Fp128.le 4 out.response.size ++ out.response) ∧
      Rice.Valid out.response out.coordinates := by
  rw [check,Option.isSome_iff_exists]
  constructor
  · rintro ⟨out,read⟩
    have ok := parse_valid read
    exact ⟨out,ok,ok.encoded,ok.terminal⟩
  · rintro ⟨out,ok,_,_⟩
    exact ⟨out,parse_iff.mpr ok⟩

theorem canonical {bs' : ByteArray} {g : Framed}
    (h : parse p bs = some f) (k : parse p bs' = some g)
    (msgs : f.messages.toList.map Frame.message = g.messages.toList.map Frame.message)
    (coords : f.coordinates = g.coordinates) : bs = bs' :=
  (parse_valid h).canonical (parse_valid k) msgs coords

end Cryptix.CertiAkita.BookWire
