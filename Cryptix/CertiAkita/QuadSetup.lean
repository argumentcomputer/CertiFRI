import Cryptix.CertiAkita.QuadField
import Cryptix.CertiAkita.Fp128Codec

/-!
# Paged public setup for Prime128Offset275

The SHAKE256 input follows the six length-prefixed fields used by
Akita's public-field stream. Every page starts at its own candidate
zero. The requested partial final page need only squeeze its prefix
and the 64 spare candidates. Rejection never reduces a word modulo p.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadSetup

open QuadField (p F)
open Fp128 (le readBounded?)

abbrev Xof := ByteArray → Nat → ByteArray

def capacity : Nat := 16777216
def pageSize : Nat := 4096
def spare : Nat := 64

def field (label : String) (bytes : ByteArray) : ByteArray :=
  le 8 label.toUTF8.size ++ label.toUTF8 ++ le 8 bytes.size ++ bytes

def pageInput (i : Nat) : ByteArray :=
  field "domain" "akita/commitment/public-field-stream".toUTF8 ++
  field "derivation" "shake256-paged-v1".toUTF8 ++
  field "page_field_elements" (le 8 pageSize) ++
  field "seed" Fp128.seed ++
  field "field" (ByteArray.mk (le 32 p).data.reverse) ++
  field "page" (le 8 i)

def byteCount (count : Nat) := 16 * (count + spare)

def stream (xof : Xof) (i count : Nat) : ByteArray :=
  xof (pageInput i) (byteCount count)

def candidate (bytes : ByteArray) (j : Nat) : Option F :=
  readBounded? p bytes (16*j)

def accepted (bytes : ByteArray) (count : Nat) : List F :=
  (List.range (count + spare)).filterMap (candidate bytes)

def sample? (bytes : ByteArray) (count : Nat) : Option (Array F) :=
  if bytes.size = byteCount count then
    let valid := accepted bytes count
    if count ≤ valid.length then some (valid.take count).toArray else none
  else none

def pageWith? (xof : Xof) (i count : Nat) : Option (Array F) :=
  if i < 2^64 ∧ count ≤ pageSize then sample? (stream xof i count) count else none

def page? (i : Nat) := pageWith? Sha3.shake256 i pageSize

def pages (count : Nat) := (count + pageSize - 1) / pageSize

def width (count i : Nat) := min pageSize (count - i*pageSize)

def addPage (xof : Xof) (count : Nat) (out : Array F) (i : Nat) : Option (Array F) := do
  let page ← pageWith? xof i (width count i)
  return out ++ page

/-- Guard the total allocation before generating any bytes. The empty
prefix visits no pages. Any exhausted page rejects the entire request. -/
def deriveWith? (xof : Xof) (count : Nat) : Option (Array F) :=
  if count ≤ capacity then
    (List.range (pages count)).foldlM (addPage xof count) (Array.mkEmpty count)
  else none

def derive? (count : Nat) := deriveWith? Sha3.shake256 count

end Cryptix.CertiAkita.QuadSetup
