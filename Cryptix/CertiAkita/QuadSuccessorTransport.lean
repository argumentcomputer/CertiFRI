import Cryptix.CertiAkita.QuadSuccessorSum

/-!
# Optional short transport of the signed link prefix

Only the 704 offset reports and 635 signed moments change on the
transport. The verifier restores the exact original bytes before
the first transcript call. An input needing wider signed values
does not fit this codec. Neither direction silently truncates.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadSuccessor.Transport

open Fp128 (le)
open LinkWire (unsigned? reportCount reportBound momentsStart roundsStart componentCount momentCount)

def magic := "IxPk7892".toUTF8
def moments := componentCount * momentCount
def first := 12
def middle := first + reportCount*78/8
def last := middle + (moments*92+7)/8
def saved := roundsStart - last

def allowed (n : Nat) := n == 20240 || n == 20376

def packWords (x : ByteArray) (off n width bits lanes : Nat) : ByteArray :=
  (List.range ((n+lanes-1)/lanes)).foldl (fun acc group =>
    let start := group*lanes
    let count := min lanes (n-start)
    let word := (List.range count).foldl (fun z j =>
      let v := (unsigned? x (off+(start+j)*width) width).getD 0
      z + ((v % 2^bits) <<< (j*bits))) 0
    acc ++ le ((count*bits+7)/8) word) .empty

def restoreWords (x : ByteArray) (off n width bits bias : Nat) : ByteArray :=
  (List.range n).foldl (fun acc i =>
    let shift := i*bits % 8
    let word := (unsigned? x (off+i*bits/8) ((shift+bits+7)/8)).getD 0
    let low := (word >>> shift) % 2^bits
    let pos := low + bias
    let neg := low + (if bias == 0 then 2^(8*width) else bias) - 2^bits
    acc ++ le width (if low < 2^(bits-1) then pos else neg)) .empty

def squeeze (x : ByteArray) :=
  magic ++ x.extract 0 4 ++ packWords x 4 reportCount 11 78 4 ++
    packWords x momentsStart moments 16 92 2 ++ x.extract roundsStart x.size

def restore (y : ByteArray) :=
  y.extract 8 first ++ restoreWords y first reportCount 11 78 reportBound ++
    restoreWords y middle moments 16 92 0 ++ y.extract last y.size

def pack? (x : ByteArray) : Option ByteArray :=
  if allowed x.size then
    let y := squeeze x
    if y.size + saved = x.size ∧ restore y = x then some y else none
  else none

def unpack? (y : ByteArray) : Option ByteArray :=
  if allowed (y.size + saved) then
    let x := restore y
    if y.size + saved = x.size ∧ squeeze x = y then some x else none
  else none

theorem bytes : middle = 6876 ∧ last = 14179 ∧ saved = 3729 := by decide +kernel

theorem paired (x y : ByteArray) : pack? x = some y ↔ unpack? y = some x := by
  constructor
  · intro ok
    rw [pack?] at ok
    split at ok
    · next fit =>
      dsimp only at ok
      split at ok
      · next h =>
        cases Option.some.inj ok
        rw [unpack?,h.1,ite_eq_left fit]
        dsimp only
        rw [h.2,ite_eq_left ⟨rfl,rfl⟩]
      · cases ok
    · cases ok
  · intro ok
    rw [unpack?] at ok
    split at ok
    · next fit =>
      dsimp only at ok
      split at ok
      · next h =>
        cases Option.some.inj ok
        have live := h.1 ▸ fit
        rw [pack?,ite_eq_left live]
        dsimp only
        rw [h.2,ite_eq_left ⟨h.1,rfl⟩]
      · cases ok
    · cases ok

theorem correct {x y : ByteArray} (ok : unpack? y = some x) :
    y.size + 3729 = x.size ∧ squeeze x = y ∧ restore y = x := by
  rw [unpack?] at ok
  split at ok
  · dsimp only at ok
    split at ok
    · next h =>
      cases Option.some.inj ok
      exact ⟨h.1,h.2,rfl⟩
    · cases ok
  · cases ok

/-- Apply the same request and sum-check verifier after restoring the
original signed prefix. The raw request cap is still checked. -/
def evaluate? (x : WideAir.Public) (b : QuadRoot.Packet) (header sc : ByteArray) :=
  (unpack? b.tail).bind fun tail => Radix16.RangeSum.evaluate? x {b with tail} header sc

theorem replay {x : WideAir.Public} {b : QuadRoot.Packet} {short : ByteArray}
    (header sc : ByteArray) (ok : pack? b.tail = some short) :
    evaluate? x {b with tail := short} header sc = Radix16.RangeSum.evaluate? x b header sc := by
  simp only [evaluate?,(paired ..).mp ok,Option.bind_some]

end Cryptix.CertiAkita.QuadSuccessor.Transport
