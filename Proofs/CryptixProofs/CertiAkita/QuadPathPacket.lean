import CryptixProofs.CertiAkita.QuadPathPrice
import CryptixProofs.CertiAkita.QuadHeaderData

/-!
# Digest path selected directly by the quadratic link bytes

Every round uses its own 68-byte body, including the nonce. The
selector is defined on arbitrary inputs. After successful parsing the
dummy inputs for short slices and invalid lengths are unreachable.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiFRI.P3 (Digest64)
open LinkDigest (toDigest)
open LinkPath (Hash)
open QuadHeader (Receipt)
open QuadWire (Header first offset)
open QuadField (E)

def slice (wire : ByteArray) (j : ℕ) := wire.extract (offset j) (offset (j+1))

def body (wire : ByteArray) (j : ℕ) : {b : ByteArray // b.size = 68} :=
  if h : (slice wire j).size = 68 then ⟨slice wire j,h⟩
  else ⟨⟨Array.replicate 68 0⟩,Array.size_replicate⟩

def fallback : Input :=
  ⟨⟨⟨Array.replicate 280 0⟩,Cryptix.CertiBlake2b.Digest64.zero,.empty,0,
    Array.size_replicate,by decide⟩,⟨Array.replicate 17908 0⟩,Array.size_replicate,body .empty⟩

def select (ctx : ByteArray) (root : Digest64) (air wire : ByteArray) : Input :=
  let nonce := (LinkWire.unsigned? wire 0 4).getD 16
  let bs := wire.extract 4 first
  if h : ctx.size = 280 ∧ air.size ≤ 2^20 ∧ nonce < 16 ∧ bs.size = 17908 then
    ⟨⟨ctx,toDigest root,air,⟨nonce,h.2.2.1⟩,h.1,h.2.1⟩,bs,h.2.2.2,body wire⟩
  else fallback

variable {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : Digest64}
    {t : Header} (h : Receipt H nv ctx root air wire t)

def chosen (h : Receipt H nv ctx root air wire t) : Input :=
  ⟨h.startKey,wire.extract 4 first,h.bindSize,body wire⟩

attribute [local irreducible] LinkWire.unsigned? fallback QuadField.read?

theorem select_eq : select ctx root air wire = chosen h := by
  simp only [select,h.nonce,Option.getD_some]
  rw [dite_eq_left (show ctx.size = 280 ∧ air.size ≤ 2^20 ∧ t.nonce < 16 ∧
    (wire.extract 4 first).size = 17908 from ⟨h.ctxSize,h.airBound,h.work,h.bindSize⟩)]
  rfl

theorem chosen_seed : d0 H (chosen h) = toDigest t.seed := h.seed.symm

theorem chosen_key : boundKey H (chosen h) = h.bindKey := by
  rw [boundKey,chosen_seed]
  rfl

theorem chosen_state : d1 H (chosen h) = toDigest t.state := by
  rw [d1_parent,chosen_key]
  exact h.state.symm

theorem slice_size {j : ℕ} (len : wire.size = QuadWire.size nv) (lt : j < nv) :
    (slice wire j).size = 68 := by
  rw [slice,ByteArray.size_extract,len]
  unfold offset QuadWire.size QuadWire.roundBytes
  omega

theorem message_body (j : ℕ) (lt : j < nv) (d : Cryptix.CertiBlake2b.Digest64) :
    (message (chosen h) j d).body = slice wire j := by
  change (body wire j).val = _
  rw [body,dite_eq_left (slice_size h.length lt)]

theorem read_slice {j k : ℕ} {x : E} (hk : k ≤ 32)
    (ok : QuadField.read? wire (offset j + k) = some x) :
    QuadField.read? (slice wire j) k = some x := by
  rw [QuadField.read_iff,slice,ByteArray.extract_extract,min_eq_left,
    ← Nat.add_assoc]
  · exact (QuadField.read_iff ..).mp ok
  · unfold offset QuadWire.roundBytes
    omega

theorem parse_body (j : ℕ) (lt : j < nv) (d : Cryptix.CertiBlake2b.Digest64)
    {a b : E} (ha : QuadField.read? wire (offset j) = some a)
    (hb : QuadField.read? wire (offset j+32) = some b) :
    parse (message (chosen h) j d) = some (a,b) := by
  simp only [parse,message_body h j lt d,read_slice (j := j) (k := 0) (by decide) ha,
    read_slice (j := j) (k := 32) (by decide) hb,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some]

end Cryptix.CertiAkita.QuadPath
