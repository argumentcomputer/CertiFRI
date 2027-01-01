import Cryptix.CertiAkita.QuadProductCore
import Cryptix.CertiAkita.QuadCodec

/-!
# Byte fixture for the candidate quadratic ring

The input has D/2 extension elements on each side. Each side contains
n low slots followed by n high slots. The output concatenates the two
packed rings, their right-conjugated product, the unnormalized trace
and the recovered extension scalar, all little-endian.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.QuadProduct

open QuadField (F E)

def stride? : Nat → Option Nat
  | 256 => some 64
  | 512 => some 128
  | 1024 => some 256
  | 2048 => some 512
  | _ => none

def decode? (n : Nat) (src : ByteArray) : Option (Vector E (4*n)) := do
  guard (src.size = 4*n*32)
  let xs ← (List.range (4*n)).mapM (fun i => QuadField.read? src (32*i))
  if h : xs.toArray.size = 4*n then return ⟨xs.toArray,h⟩ else none

variable {n : Nat}

def leftSlots (v : Vector E (4*n)) : QuadRing.Slots n := fun i =>
  (v.get ⟨i.val,by omega⟩,v.get ⟨n+i.val,by omega⟩)

def rightSlots (v : Vector E (4*n)) : QuadRing.Slots n := fun i =>
  (v.get ⟨2*n+i.val,by omega⟩,v.get ⟨3*n+i.val,by omega⟩)

def encodeRow {d : Nat} (xs : Vector F d) : ByteArray :=
  xs.toArray.foldl (fun out x => out ++ Fp128.le 16 x.val) ByteArray.empty

def encode (out : Output n) : ByteArray :=
  encodeRow out.left ++ encodeRow out.right ++ encodeRow out.product ++
    encodeRow out.raw ++ QuadField.encode out.recovered

def fixture? (d : Nat) (src : ByteArray) : Option ByteArray := do
  let n ← stride? d
  let v ← decode? n src
  if hn : 0 < n then
    let left := leftSlots v
    let right := rightSlots v
    let out := compute left right
    if agrees hn left right out then some (encode out) else none
  else none

end Cryptix.CertiAkita.QuadProduct
