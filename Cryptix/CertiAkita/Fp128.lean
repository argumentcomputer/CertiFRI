import Cryptix.CertiAkita.Packed
import Cryptix.Sha3

/-!
# Akita fp128_dense commitment for the 14-variable quickstart

The pinned Rust schedule has eight live blocks, each with four positions
in dimension 512, and eight single-block slices in dimension 64. The
two compression maps use dimensions 32 and 16. The common setup prefix
is the first 65,536 scalars of the upstream SHAKE256 paged stream.
-/

namespace Cryptix.CertiAkita.Fp128

abbrev q := 0xffffffffffffffffffffffff95dc7fe1
abbrev F := Fin q

def le (len x : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for j in [0:len] do b := b.push (x >>> (8*j)).toUInt8
  return b

def readScalar? (bs : ByteArray) (start : Nat) : Option F := do
  if start + 16 > bs.size then none else
    let mut v := 0
    for j in [0:16] do
      let b ← bs[start+j]?
      v := v + (b.toNat <<< (8*j))
    if h : v < q then return ⟨v,h⟩ else none

private def field (tag : String) (value : ByteArray) :=
  le 8 tag.toUTF8.size ++ tag.toUTF8 ++ le 8 value.size ++ value

/-- The public seed of the Rust quickstart. -/
def seed := le 32 0xdeadbeefcafebabe

def pageInput (seed : ByteArray) (i : Nat) : ByteArray :=
  field "domain" "akita/commitment/public-field-stream".toUTF8 ++
  field "derivation" "shake256-paged-v1".toUTF8 ++
  field "page_field_elements" (le 8 4096) ++
  field "seed" seed ++
  field "field" (ByteArray.mk (le 32 q).data.reverse) ++
  field "page" (le 8 i)

/-- Rejection never falls back to modular reduction. Limit the work to
64 extra candidates per public page and report exhaustion. -/
def setup? (seed : ByteArray) : Option (Vector F 65536) := do
  if seed.size != 32 then return ← none
  let mut out : Array F := Array.mkEmpty 65536
  for i in [0:16] do
    let stream := Sha3.shake256 (pageInput seed i) (16 * (4096 + 64))
    let mut accepted := 0
    for j in [0:4096+64] do
      if let some x := readScalar? stream (16*j) then
        out := out.push x
        accepted := accepted + 1
        if accepted == 4096 then break
    if accepted != 4096 then return ← none
  if h : out.size = 65536 then return ⟨out,h⟩ else none

/-- Matrix view with a statically checked capacity. -/
def image {d n : Nat} (s : Vector F 65536) (x : Fin n → Poly q d)
    (h : n*d ≤ 65536) : Vector F d :=
  Poly.Packed.row (fun j k => s.get ⟨j.val*d + k.val, by
    have h1 := Nat.mul_le_mul_right d j.isLt
    rw [Nat.succ_mul] at h1
    omega⟩) x

def inner (s : Vector F 65536) (f : Vector F 16384) (i : Fin 8) : Vector F 512 :=
  image (n := 52) s (fun j k =>
    Gadget.balanced 512 13 (f.get ⟨(i.val*4 + j.val/13)*512 + k.val, by omega⟩)
      (j.val%13)) (by decide)

/-- Split the dimension-512 image into eight native blocks *before*
decomposing. The low digit of each native block comes first. -/
def outer (s : Vector F 65536) (t : Vector F 512) : Vector F 64 :=
  image (n := 344) s (fun j k =>
    Gadget.balanced 4 43 (t.get ⟨(j.val/43)*64 + k.val, by omega⟩)
      (j.val%43)) (by decide)

/-- The compression maps use bit-major order over the entire image. -/
def compress {m d n : Nat} (s : Vector F 65536) (x : Vector F m)
    (live : 0 < m) (_shape : n*d = 128*m) (cap : n*d ≤ 65536) : Vector F d :=
  image (n := n) s (fun j k =>
    let idx := j.val*d + k.val
    Gadget.binary 128 (x.get ⟨idx % m, Nat.mod_lt _ live⟩) (idx / m)) cap

def commit (s : Vector F 65536) (f : Vector F 16384) : Vector F 16 :=
  let us := Vector.ofFn (fun i => outer s (inner s f i))
  let stack : Vector F 512 := Vector.ofFn fun i =>
    (us.get ⟨i.val/64, by omega⟩).get ⟨i.val%64, by omega⟩
  let first : Vector F 32 := compress (n := 2048) s stack (by decide) (by decide) (by decide)
  compress (n := 256) s first (by decide) (by decide) (by decide)

def encode (xs : Vector F 16) : ByteArray :=
  xs.toArray.foldl (fun bs x => bs ++ le 16 x.val) .empty

end Cryptix.CertiAkita.Fp128
