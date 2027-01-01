import CryptixProofs.CertiAkita.DirectPairReportShape
import CryptixProofs.CertiAkita.MeterBits

/-!
# Fixed bit slots for the paired evidence

Natural numbers use least-significant-bit order. Ring coefficients
are canonical unsigned residues occupying 128 bits each, indexed by
column then coefficient. Byte strings use one presence bit followed
by eight data bits per slot, including in the last live byte.
-/

namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F)
open Meter (Word)
open QuadSuccessor (Columns)

namespace Wire

def cells := 8388608
def message := 2^20 + 1024
def columnBits := cells * 128
def dataBits := 1 + (24 + (24 + (48 + (columnBits + columnBits))))

def cat {m n : ℕ} (x : Word m) (y : Word n) : Word (m+n) := Fin.append x y

theorem halves {m n : ℕ} {x u : Word m} {y v : Word n}
    (same : cat x y = cat u v) : x = u ∧ y = v := by
  constructor
  · funext i
    have h := congrFun same (Fin.castAdd n i)
    rwa [cat,cat,Fin.append_left,Fin.append_left] at h
  · funext i
    have h := congrFun same (Fin.natAdd m i)
    rwa [cat,cat,Fin.append_right,Fin.append_right] at h

def pad {n : ℕ} (cap : ℕ) (x : Word n) : Word cap :=
  fun i => if h : i.val < n then x ⟨i.val,h⟩ else false

theorem pad_inj {n cap : ℕ} (fits : n ≤ cap) {x y : Word n}
    (same : pad cap x = pad cap y) : x = y := by
  funext i
  have h := congrFun same (i.castLE fits)
  simpa only [pad,Fin.val_castLE,dite_eq_left i.isLt] using h

def number (n x : ℕ) : Word n := fun i => (BitVec.ofNat n x).getLsbD i.val

theorem number_inj {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n)
    (eq : number n x = number n y) : x = y := by
  have same : BitVec.ofNat n x = BitVec.ofNat n y :=
    BitVec.eq_of_getLsbD_eq fun i hi => congrFun eq ⟨i,hi⟩
  have v := congrArg BitVec.toNat same
  rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at v

def slot (d n : ℕ) : (Fin n × Fin d) × Fin 128 ≃ Fin (n*d*128) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

def payload {d n : ℕ} (u : Columns d n) : Word (n*d*128) := fun i =>
  let t := (slot d n).symm i
  number 128 (u t.1.1 t.1.2).val t.2

theorem payload_inj {d n : ℕ} : Function.Injective (payload (d:=d) (n:=n)) := by
  intro x y eq
  have fit : p ≤ 2^128 := by decide +kernel
  funext i k
  apply Fin.ext
  apply number_inj ((x i k).isLt.trans_le fit) ((y i k).isLt.trans_le fit)
  funext j
  have bit := congrFun eq (slot d n ((i,k),j))
  simpa only [payload,Equiv.symm_apply_apply] using bit

def columns {d n : ℕ} (x : Columns d n) := pad columnBits (payload x)

theorem columns_inj {d n : ℕ} (fits : n*d ≤ cells)
    {x y : Columns d n} (same : columns x = columns y) : x = y :=
  payload_inj (pad_inj (Nat.mul_le_mul_right 128 fits) same)

def bytes (cap : ℕ) (b : ByteArray) : Word (cap*9) :=
  Meter.Packet.bit b ∘ finProdFinEquiv.symm

theorem emits {cap : ℕ} {b : ByteArray} (h : b.size ≤ cap) :
    Meter.Packet.Emits finProdFinEquiv.toEmbedding (bytes cap b) b :=
  ⟨h,fun _ => by simp [bytes]⟩

theorem bytes_inj {cap : ℕ} {b c : ByteArray} (hb : b.size ≤ cap) (hc : c.size ≤ cap)
    (eq : bytes cap b = bytes cap c) : b = c :=
  Meter.Packet.unique (emits hb) (eq.symm ▸ emits hc)

end Wire
end Cryptix.CertiAkita.Direct.Product.Physical.Pair
