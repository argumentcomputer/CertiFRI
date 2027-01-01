import Cryptix.B2M16
import Cryptix.CertiAkita.Fp128Codec

/-!
# Full-width statement binding for direct Aiur

The trusted key digest is the caller's Option 1A VK authentication.
The claim digest includes the row count and width under v7 domain 25.
No legacy short digest or unframed claim is a valid input.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Fp128 (le le_size)

def claimDomain : Nat := 25
def claimTag := "ix/v7/claim/dig".toUTF8.push 0
def claimDigest (wire : ByteArray) := hashWithPersonal claimTag wire

def spread (bs : ByteArray) : ByteArray :=
  ⟨Array.ofFn fun i : Fin (2*bs.size) =>
    if i.val%8 < 4 then bs.data.getD (4*(i.val/8)+i.val%8) 0 else 0⟩

def gather (bs : ByteArray) (n : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => bs.data.getD (8*(i.val/4)+i.val%4) 0⟩

def words (digest : Digest64) := spread digest.toBytes

def row (fields entry : Nat) (xs : ByteArray) :=
  le 8 1 ++ le 8 fields ++ le 8 1 ++ le 8 entry ++ xs

def leafWire (statement : Digest64) := row 18 0 (words statement)

def aggregateWire (entry : Nat) (allowed output : Digest64) :=
  row 34 entry (words allowed ++ words output)

/-- The application takes eight ordered child digests and their union. -/
def unionWire (entry : Nat) (app : ByteArray) := row 146 entry (spread app)

structure StrictClaim where
  specification : Digest64
  binding : Digest64
  root : Digest64
  deriving DecidableEq

def StrictClaim.bytes (x : StrictClaim) :=
  ByteArray.mk #[0xe5,4,3] ++ x.specification.toBytes ++ x.binding.toBytes ++
    ByteArray.mk #[0] ++ x.root.toBytes ++ ByteArray.mk #[0]

def parseStatement? (raw : ByteArray) : Option StrictClaim := do
  guard (raw.size = 197)
  let spec ← Digest64.ofBytes? (raw.extract 3 67)
  let binding ← Digest64.ofBytes? (raw.extract 67 131)
  let root ← Digest64.ofBytes? (raw.extract 132 196)
  let c : StrictClaim := ⟨spec,binding,root⟩
  guard (c.bytes = raw)
  return c

structure Binding where
  vkAuth : Digest64
  statement : Digest64
  claims : Digest64
  deriving DecidableEq

def bind? (vkAuth expected wire : ByteArray) (statement : Digest64) (canonical : ByteArray) :
    Option Binding := do
  let k ← Digest64.ofBytes? vkAuth
  guard (k.toBytes = vkAuth ∧ expected = statement.toBytes ∧ wire = canonical)
  return ⟨k,statement,claimDigest canonical⟩

def leaf? (vkAuth expected raw wire : ByteArray) : Option Binding := do
  let c ← parseStatement? raw
  let d := Cryptix.B2M16.root c.bytes
  bind? vkAuth expected wire d (leafWire d)

def aggregate? (vkAuth expected allowed raw wire : ByteArray) (entry : Nat) : Option Binding := do
  guard (entry < 0xffffffff00000001 ∧ allowed.size = 144)
  let c ← parseStatement? raw
  let d := Cryptix.B2M16.root c.bytes
  bind? vkAuth expected wire d (aggregateWire entry (Cryptix.B2M16.root allowed) d)

/-- The ordered application is checked by the front end. Its last
member must equal the independently supplied union digest. -/
def union? (vkAuth expected app wire : ByteArray) (entry : Nat) : Option Binding := do
  guard (entry < 0xffffffff00000001 ∧ app.size = 576)
  let d ← Digest64.ofBytes? (app.extract 512 576)
  guard (d.toBytes = app.extract 512 576)
  bind? vkAuth expected wire d (unionWire entry app)

end Cryptix.CertiAkita.Direct
