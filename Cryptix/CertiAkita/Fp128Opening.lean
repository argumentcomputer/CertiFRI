import Cryptix.CertiAkita.Fp128
import Cryptix.CertiAkita.Packing

/-!
# The public commitment and first opening message for fp128_dense, nv = 14

The root has a 64-coefficient carrier and eight coefficients per retained
slot. D uses the same width and dimension as B, but is applied once to
all eight partials. Neither payload depends on later fold challenges.
-/

namespace Cryptix.CertiAkita.Fp128

/-- Encode the v4 committed group (the two matrix keys are part of the
public statement). The schedule and table digests have different roles. -/
private def matrixKey (role : UInt8) (d width bound : Nat) : ByteArray :=
  let table := le 32 0x794707e942cd5a35eba93a1e819d47e56e75cb0c51a210c5a909920b87bfa6e5
  ⟨#[3,2,role]⟩ ++ table ++ le 4 d ++ le 8 1 ++ le 8 width ++ le 16 bound

def groupBytes (cm : Vector F 16) : ByteArray :=
  let layout := [14,1,32,4,8,8].foldl (fun bs x => bs ++ le 8 x) (ByteArray.mk #[4])
  layout ++ le 4 10 ++ le 8 13 ++ matrixKey 1 512 52 53477172 ++
    le 4 3 ++ le 8 43 ++ matrixKey 2 64 344 7 ++ encode cm

def groupDigest (cm : Vector F 16) : ByteArray :=
  let tag := "akita-pcs/commitment-digest/v8".toUTF8.push 0 |>.push 0
  Sha3.sha3_256 (tag ++ groupBytes cm)

/-- Fixed axes, in low-bit-first order. -/
structure RootPoint where
  pack : Vector F 3
  tail : Vector F 6
  pos : Vector F 2
  blocks : Vector F 3

def RootPoint.coords (r : RootPoint) :=
  r.pack.toList ++ r.tail.toList ++ r.pos.toList ++ r.blocks.toList

def partialAt (r : RootPoint) (f : Nat → F) : Nat → Nat → F :=
  Packing.partialAt r.pack.toList r.pos.toList 64 f

theorem scalar (r : RootPoint) (f : Nat → F) :
    mle r.coords f = mle r.blocks.toList (fun b => mle r.tail.toList (partialAt r f b)) := by
  unfold RootPoint.coords partialAt
  have h : 2^r.tail.toList.length = 64 := by simp
  simpa only [h] using Packing.scalar r.pack.toList r.tail.toList r.pos.toList r.blocks.toList f

/-- Compute the prover's first 256 proof bytes using the private table.
This is not a verifier for the rest of the opening. -/
def opening (s : Vector F 65536) (f : Vector F 16384) (r : RootPoint) : Vector F 16 :=
  let es : Vector (Vector F 64) 8 := Vector.ofFn fun b => Vector.ofFn fun k =>
    partialAt r (fun i => f.toArray[i]?.getD 0) b.val k.val
  let raw : Vector F 64 := image (n := 344) s (fun j k =>
    let e := es.get ⟨j.val/43, by omega⟩
    Gadget.balanced 4 43 (e.get k) (j.val%43)) (by decide)
  let first : Vector F 32 := compress (n := 256) s raw (by decide) (by decide) (by decide)
  compress (n := 256) s first (by decide) (by decide) (by decide)

end Cryptix.CertiAkita.Fp128
