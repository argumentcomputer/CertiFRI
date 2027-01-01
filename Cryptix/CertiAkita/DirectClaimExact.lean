import Cryptix.CertiAkita.DirectClaims
import Cryptix.CertiBlake2b.Proofs

/-! The direct input keeps all sixteen LE32 limbs and their high zero words. -/

set_option autoImplicit false
namespace Cryptix.CertiAkita.Direct

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open Fp128 (le le_size)

theorem tag_exact : claimDomain = 25 ∧ claimTag.size = 16 := by decide +kernel

theorem spread_size (bs : ByteArray) : (spread bs).size = 2*bs.size := Array.size_ofFn

theorem words_size (d : Digest64) : (words d).size = 128 := by
  rw [words,spread_size,Digest64.toBytes_size]

theorem expanded_byte (b : ByteArray) (i : Nat) (h : i < 2*b.size) :
    (spread b).data.getD i 0 =
      if i%8 < 4 then b.data.getD (4*(i/8)+i%8) 0 else 0 := by
  simp only [spread,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left h,
    Option.getD_some]

theorem data_byte (d : Digest64) (k : Fin 16) (j : Fin 4) :
    (words d).data.getD (8*k.val+j.val) 0 =
    d.toBytes.data.getD (4*k.val+j.val) 0 := by
  rw [words,expanded_byte _ _ (by rw [Digest64.toBytes_size];omega),
    show (8*k.val+j.val)%8 = j.val by omega,
    show (8*k.val+j.val)/8 = k.val by omega,ite_eq_left j.isLt]

theorem high_byte (d : Digest64) (k : Fin 16) (j : Fin 4) :
    (words d).data.getD (8*k.val+4+j.val) 0 = 0 := by
  rw [words,expanded_byte _ _ (by rw [Digest64.toBytes_size];omega),ite_eq_right (by omega)]

theorem gather_spread (b : ByteArray) : gather (spread b) b.size = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact Array.size_ofFn
  intro i _ hi
  change i < b.size at hi
  simp only [gather,Array.getElem_ofFn]
  have addr : 8*(i/4)+i%4 < 2*b.size := by omega
  change (spread b).data.getD (8*(i/4)+i%4) 0 = _
  rw [expanded_byte _ _ addr,show (8*(i/4)+i%4)%8 = i%4 by omega,
    show (8*(i/4)+i%4)/8 = i/4 by omega,ite_eq_left (by omega),
    Nat.div_add_mod,← Array.getElem_eq_getD (h:=hi)]

theorem words_injective {d e : Digest64} (eq : words d = words e) : d = e := by
  have undo (k : Digest64) : gather (words k) 64 = k.toBytes := by
    have h := gather_spread k.toBytes
    rw [Digest64.toBytes_size] at h
    exact h
  apply Digest64.toBytes_injective
  rw [← undo,← undo e,eq]

theorem leaf_size (d : Digest64) : (leafWire d).size = 160 := by
  simp only [leafWire,row,ByteArray.size_append,le_size,words_size]

theorem aggregate_size (i : Nat) (a b : Digest64) : (aggregateWire i a b).size = 288 := by
  simp only [aggregateWire,row,ByteArray.size_append,le_size,words_size]

theorem union_size (i : Nat) {b : ByteArray} (h : b.size = 576) :
    (unionWire i b).size = 1184 := by
  simp only [unionWire,row,ByteArray.size_append,le_size,spread_size,h]

theorem leaf_injective {d e : Digest64} (h : leafWire d = leafWire e) : d = e := by
  rw [leafWire,leafWire,row,row,ByteArray.append_right_inj] at h
  exact words_injective h

theorem aggregate_injective {i : Nat} {a b c d : Digest64}
    (h : aggregateWire i a b = aggregateWire i c d) : a = c ∧ b = d := by
  rw [aggregateWire,aggregateWire,row,row,ByteArray.append_right_inj] at h
  have left := ByteArray.append_inj_left h (by rw [words_size,words_size])
  rw [left,ByteArray.append_right_inj] at h
  exact ⟨words_injective left,words_injective h⟩

theorem strict {raw : ByteArray} {c : StrictClaim} (ok : parseStatement? raw = some c) :
    raw.size = 197 ∧ c.bytes = raw := by
  unfold parseStatement? at ok
  obtain ⟨_,fit,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,yes,last⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj last
  unfold guard at fit yes
  split at fit
  · split at yes
    · exact ⟨by assumption,by assumption⟩
    · cases yes
  · cases fit

variable {vk expected raw wire canonical : ByteArray} {d : Digest64} {b : Binding}

theorem binding (ok : bind? vk expected wire d canonical = some b) :
    b.vkAuth.toBytes = vk ∧ b.statement = d ∧ expected = d.toBytes ∧
    wire = canonical ∧ b.claims = hashWithPersonal claimTag wire := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,yes,last⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj last
  unfold guard at yes
  split at yes
  · next e =>
    exact ⟨e.1,rfl,e.2.1,e.2.2,congrArg claimDigest e.2.2.symm⟩
  · cases yes

theorem leaf_exact (ok : leaf? vk expected raw wire = some b) :
    (∃ c : StrictClaim, c.bytes = raw) ∧ raw.size = 197 ∧ b.vkAuth.toBytes = vk ∧
    b.statement = Cryptix.B2M16.root raw ∧ expected = b.statement.toBytes ∧
    wire = leafWire b.statement ∧ wire.size = 160 ∧ b.claims = hashWithPersonal claimTag wire := by
  obtain ⟨c,read,eq⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨len,same⟩ := strict read
  obtain ⟨key,stmt,ext,bytes,digest⟩ := binding eq
  rw [same] at stmt ext bytes
  rw [stmt]
  exact ⟨⟨_,same⟩,len,key,rfl,ext,bytes,bytes ▸ leaf_size _,digest⟩

theorem aggregate_exact {id : ByteArray} {i : Nat}
    (ok : aggregate? vk expected id raw wire i = some b) :
    id.size = 144 ∧ i < 0xffffffff00000001 ∧ (∃ c : StrictClaim, c.bytes = raw) ∧
    b.vkAuth.toBytes = vk ∧ b.statement = Cryptix.B2M16.root raw ∧
    expected = b.statement.toBytes ∧ wire = aggregateWire i (Cryptix.B2M16.root id) b.statement ∧
    wire.size = 288 ∧ b.claims = hashWithPersonal claimTag wire := by
  obtain ⟨_,fit,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c,read,eq⟩ := Option.bind_eq_some_iff.mp h
  have same := (strict read).2
  obtain ⟨key,stmt,ext,bytes,digest⟩ := binding eq
  rw [same] at stmt ext bytes
  rw [stmt]
  unfold guard at fit
  split at fit
  · next dim =>
    exact ⟨dim.2,dim.1,⟨_,same⟩,key,rfl,ext,bytes,bytes ▸ aggregate_size ..,digest⟩
  · cases fit

theorem union_exact {app : ByteArray} {i : Nat}
    (ok : union? vk expected app wire i = some b) :
    i < 0xffffffff00000001 ∧ app.size = 576 ∧ b.vkAuth.toBytes = vk ∧
    b.statement.toBytes = app.extract 512 576 ∧ expected = b.statement.toBytes ∧
    wire = unionWire i app ∧ wire.size = 1184 ∧ b.claims = hashWithPersonal claimTag wire := by
  obtain ⟨_,fit,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨d,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,last,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨key,stmt,ext,bytes,digest⟩ := binding h
  unfold guard at fit last
  split at fit
  · next allowed =>
    split at last
    · next eq =>
      rw [stmt]
      exact ⟨allowed.1,allowed.2,key,eq,ext,bytes,bytes ▸ union_size i allowed.2,digest⟩
    · cases last
  · cases fit

end Cryptix.CertiAkita.Direct
