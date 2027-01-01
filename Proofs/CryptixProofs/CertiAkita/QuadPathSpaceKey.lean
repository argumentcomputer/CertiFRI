import Cryptix.CertiAkita.QuadWire
import CryptixProofs.CertiAkita.LinkCoinSeparate

/-!
# Typed keys for the p275 quadratic chain

The seed remains on the original link domain. Both the binding
payload and the per-round body include the new four-byte work nonce.
The two types retain the exact bytes and have finite encodings.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space Seed toDigest blake payload put put_size put_inj)
open LinkPath (Hash)
open Fp128 (le le_size)


open Cryptix.CertiWHIR.Qrom (BoundedBytes)

structure Bind where
  seed : Digest64
  reports : ByteArray
  size : reports.size = 17908
  deriving DecidableEq

structure Message where
  prev : Digest64
  index : Fin 32
  body : ByteArray
  size : body.size = 68
  deriving DecidableEq

private def bindingCode (b : Bind) : Digest64 × BoundedBytes 17908 :=
  (b.seed,BoundedBytes.ofByteArray b.reports b.size.le)

private def stepCode (m : Message) : Digest64 × Fin 32 × BoundedBytes 68 :=
  (m.prev,m.index,BoundedBytes.ofByteArray m.body m.size.le)

instance bindFinite : Fintype Bind := Fintype.ofInjective bindingCode (by
  rintro ⟨d,x,hx⟩ ⟨e,y,hy⟩ h
  obtain ⟨rfl,bytes⟩ := Prod.mk.inj h
  have eq := BoundedBytes.ofByteArray_injective hx.le hy.le bytes
  subst y
  rfl)

instance messageFinite : Fintype Message := Fintype.ofInjective stepCode (by
  rintro ⟨d,i,x,hx⟩ ⟨e,j,y,hy⟩ h
  obtain ⟨rfl,tail⟩ := Prod.mk.inj h
  obtain ⟨rfl,bytes⟩ := Prod.mk.inj tail
  have eq := BoundedBytes.ofByteArray_injective hx.le hy.le bytes
  subst y
  rfl)

inductive Key where
  | start (s : Seed)
  | bind (b : Bind)
  | step (m : Message)
  deriving DecidableEq, Fintype

def Key.prev : Key → Digest64
  | .start s => s.root
  | .bind b => b.seed
  | .step m => m.prev

abbrev Addr := Qrom.Chain.Address Key 0
abbrev PostAddr := Qrom.Chain.Address Key 2

def bindInput (b : Bind) := payload [b.seed.toBytes,b.reports]
def stepInput (m : Message) := payload [m.prev.toBytes,le 4 m.index.val,m.body]

theorem bind_size (b : Bind) : (bindInput b).size = 17988 := by
  change (put (put .empty b.seed.toBytes) b.reports).size = _
  rw [put_size,put_size,b.size,Digest64.toBytes_size,ByteArray.size_empty]

theorem step_size (m : Message) : (stepInput m).size = 160 := by
  change (put (put (put .empty m.prev.toBytes) (le 4 m.index.val)) m.body).size = _
  rw [put_size,put_size,put_size,m.size,Digest64.toBytes_size,le_size,ByteArray.size_empty]

theorem bind_injective : Function.Injective bindInput := by
  rintro ⟨d,x,hx⟩ ⟨e,y,hy⟩ h
  change put (put .empty d.toBytes) x = put (put .empty e.toBytes) y at h
  obtain ⟨base,reports⟩ := put_inj h (.inr (hx.trans hy.symm))
  obtain ⟨_,words⟩ := put_inj base (.inl rfl)
  have seed := Digest64.toBytes_injective words
  subst e y
  rfl

theorem step_injective : Function.Injective stepInput := by
  rintro ⟨d,i,x,hx⟩ ⟨e,j,y,hy⟩ h
  change put (put (put .empty d.toBytes) (le 4 i.val)) x =
    put (put (put .empty e.toBytes) (le 4 j.val)) y at h
  obtain ⟨base,body⟩ := put_inj h (.inr (hx.trans hy.symm))
  obtain ⟨head,index⟩ := put_inj base (.inr (by rw [le_size,le_size]))
  obtain ⟨_,words⟩ := put_inj head (.inl rfl)
  have prev := Digest64.toBytes_injective words
  have same := LinkDigest.index_inj (n := 32) (by decide) index
  subst e j y
  rfl

end Cryptix.CertiAkita.QuadPath
