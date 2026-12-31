import Cryptix.CertiAkita.OuterCompression

/-!
# Checked BLAKE2b compression traces for an entire byte string

The caller supplies the initial state, bytes and expected digest.
The checker derives all block boundaries and counters. Each intermediate
digest must pass the preceding compression and enters the next one.
-/

namespace Cryptix.CertiAkita.OuterBlake.Hash

open Cryptix.CertiBlake2b

abbrev Counter := Digest64 × UInt64 × UInt64

structure Segment where
  rows : List Compression.Round
  digest : Digest64

structure Blocks where
  full : Nat → Block
  last : Block
  delta : UInt64

def count (b : ByteArray) := (b.size-1)/128

def blocks (b : ByteArray) : Blocks :=
  ⟨fun i => bytesBlock b (128*i),
   if b.size = 0 then Block.zero else bytesBlock b (128*count b),
   (b.size - 128*count b).toUInt64⟩

def Blocks.finish (p : Blocks) (s : Counter) : Digest64 :=
  let t := addCounter s.2.1 s.2.2 p.delta
  compress s.1 p.last t.1 t.2 true

def Blocks.emit (p : Blocks) (s : Counter) (i : Nat) : Nat → List Segment
  | 0 =>
    let t := addCounter s.2.1 s.2.2 p.delta
    [⟨Compression.trace s.1 p.last t.1 t.2 true, p.finish s⟩]
  | n+1 =>
    let t := addCounter s.2.1 s.2.2 128
    let d := compress s.1 (p.full i) t.1 t.2 false
    ⟨Compression.trace s.1 (p.full i) t.1 t.2 false,d⟩ ::
      p.emit (d,t) (i+1) n

def Blocks.check (p : Blocks) (s : Counter) (i : Nat) (out : Digest64) :
    Nat → List Segment → Bool
  | 0, [z] =>
    let t := addCounter s.2.1 s.2.2 p.delta
    decide (z.digest = out) && Compression.check s.1 p.last t.1 t.2 true z.rows z.digest
  | n+1, z :: zs =>
    let t := addCounter s.2.1 s.2.2 128
    Compression.check s.1 (p.full i) t.1 t.2 false z.rows z.digest &&
      p.check (z.digest,t) (i+1) out n zs
  | _, _ => false

def trace (init : Digest64) (b : ByteArray) := (blocks b).emit (init,0,0) 0 (count b)

def check (init : Digest64) (b : ByteArray) (ts : List Segment) (out : Digest64) :=
  (blocks b).check (init,0,0) 0 out (count b) ts

theorem Blocks.segment_count (p : Blocks) (s : Counter) (i n : Nat) :
    (p.emit s i n).length = n+1 := by
  induction n generalizing s i with
  | zero => rfl
  | succ n ih => rw [emit, List.length_cons, ih]

end Cryptix.CertiAkita.OuterBlake.Hash
