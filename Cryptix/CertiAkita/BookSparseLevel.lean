import Cryptix.CertiAkita.BookSparse
import Cryptix.CertiAkita.BookSparseFilter

/-!
# Sparse challenge tapes for all fp128_dense nv28 and nv30 levels

Each level has one group and one claim. The counts are live blocks,
including the terminal count of six. The four selective-L2 pool lengths
come from the integer pool sizing rule in akita-challenges. Their tape
length includes whole-word padding. The decoder consumes no transcript
framing and never resamples an exhausted pool.
-/

namespace Cryptix.CertiAkita.BookSparse

inductive Layout where
  | units128
  | mixed64 (count : Nat)
  | selective64 (count pool : Nat)
  deriving DecidableEq, Repr

def Layout.count : Layout → Nat
  | .units128 => 1024
  | .mixed64 n => n
  | .selective64 n _ => n

def Layout.bytes : Layout → Nat
  | .units128 => 16512
  | .mixed64 n => n*16
  | .selective64 _ pool => poolBytes pool

def layout? : Nat → Nat → Option Layout
  | 30,0 => some .units128
  | 30,1 => some (.mixed64 242)
  | 30,2 => some (.mixed64 53)
  | 30,3 => some (.mixed64 24)
  | 30,4 => some (.mixed64 11)
  | 28,0 => some (.mixed64 512)
  | 28,1 => some (.mixed64 118)
  | 28,2 => some (.mixed64 34)
  | 28,3 => some (.selective64 19 551)
  | 30,5 | 28,4 => some (.selective64 9 373)
  | 30,6 | 28,5 => some (.selective64 4 297)
  | 30,7 | 28,6 => some (.selective64 6 327)
  | _,_ => none

def levelBytes? (n level : Nat) : Option Nat := (layout? n level).map Layout.bytes

theorem level_sizes :
    (List.range 9).map (levelBytes? 30) =
      [some 16512,some 3872,some 848,some 384,some 176,some 6112,some 4864,some 5360,none] ∧
    (List.range 8).map (levelBytes? 28) =
      [some 8192,some 1888,some 544,some 9024,some 6112,some 4864,some 5360,none] := by
  decide +kernel

def Layout.read? (l : Layout) (bs : ByteArray) : Option (Array Challenge) :=
  match l with
  | .units128 => decode? 30 bs
  | .mixed64 k =>
    if bs.size = k*16 then some (Array.ofFn (n := k) fun i => candidate28 bs i.val)
    else none
  | .selective64 count pool => filtered? bs pool count

def decodeLevel? (n level : Nat) (bs : ByteArray) : Option (Array Challenge) := do
  let l ← layout? n level
  l.read? bs

end Cryptix.CertiAkita.BookSparse
