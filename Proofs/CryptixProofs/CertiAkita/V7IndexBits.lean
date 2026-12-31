import CryptixProofs.CertiAkita.MeterBits
import CryptixProofs.CertiAkita.V7Merkle

/-!
# Bit fields of the finite v7 challenge register

Integer fields are little-endian with width determined by the exclusive
public bound. Byte strings retain their ordinary order, with the low bit
first inside each byte. Short fields are padded on the right with zeros.
This register is internal to the finite oracle game.
-/

namespace Cryptix.CertiAkita.V7.Index

open Meter (Word)
open Cryptix.CertiBlake2b (byteOrZero byteOrZero_eq_get)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3

variable {m n : ℕ}

def number (bound x : ℕ) : Word (Nat.clog 2 bound) := fun i =>
  (BitVec.ofNat (Nat.clog 2 bound) x).getLsbD i.val

theorem number_inj {a b : ℕ} (ha : a < n) (hb : b < n)
    (eq : number n a = number n b) : a = b := by
  have h : BitVec.ofNat (Nat.clog 2 n) a = BitVec.ofNat (Nat.clog 2 n) b :=
    BitVec.eq_of_getLsbD_eq fun i hi => congrFun eq ⟨i,hi⟩
  have same := congrArg BitVec.toNat h
  have fit := Nat.le_pow_clog (by decide : 1 < 2) n
  rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ha.trans_le fit),
    Nat.mod_eq_of_lt (hb.trans_le fit)] at same

theorem separate {x x' : Word n} {y y' : Word m}
    (eq : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' := by
  constructor
  · funext i
    simpa only [Fin.append_left] using congrFun eq (Fin.castAdd m i)
  · funext i
    simpa only [Fin.append_right] using congrFun eq (Fin.natAdd n i)

def bytes (cap : ℕ) (b : ByteArray) : Word (cap*8) := fun i =>
  let t : Fin cap × Fin 8 := finProdFinEquiv.symm i
  (byteOrZero b t.1.val).toBitVec.getLsbD t.2.val

theorem byte_at (cap : ℕ) (b : ByteArray) (i : Fin cap) (k : Fin 8) :
    bytes cap b (finProdFinEquiv (i,k)) = (byteOrZero b i.val).toBitVec.getLsbD k.val := by
  simp only [bytes,Equiv.symm_apply_apply]

theorem bytes_inj {x y : ByteArray} (len : x.size = y.size) (fit : x.size ≤ n)
    (eq : bytes n x = bytes n y) : x = y := by
  apply ByteArray.ext_getElem len
  intro i hi hj
  apply UInt8.toBitVec_injective
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let a : Fin n := ⟨i,hi.trans_le fit⟩
  let b : Fin 8 := ⟨k,hk⟩
  have p := congrFun eq (finProdFinEquiv (a,b))
  rw [byte_at,byte_at,byteOrZero_eq_get hi,byteOrZero_eq_get hj] at p
  exact p

def string (cap : ℕ) (b : ByteArray) : Word (Nat.clog 2 (cap+1) + cap*8) :=
  Fin.append (number (cap+1) b.size) (bytes cap b)

theorem string_inj {x y : ByteArray} (hx : x.size ≤ n) (hy : y.size ≤ n)
    (eq : string n x = string n y) : x = y := by
  obtain ⟨len,data⟩ := separate eq
  exact bytes_inj (number_inj (Nat.lt_succ_of_le hx) (Nat.lt_succ_of_le hy) len) hx data

def pad (cap : ℕ) (x : Word n) : Word cap := fun i =>
  if h : i.val < n then x ⟨i.val,h⟩ else false

theorem pad_inj (fits : n ≤ m) : Function.Injective (pad (n := n) m) := by
  intro x y eq
  funext i
  simpa only [pad,Fin.val_castLE,dite_eq_left i.isLt] using congrFun eq (Fin.castLE fits i)

/-- Direct indexing keeps the tag and payload accessible without a
recursion over the requested bit position. -/
def tag (a b : Bool) (x : Word n) : Word (n+2) := fun i =>
  if h₀ : i.val = 0 then a else
  if h₁ : i.val = 1 then b else x ⟨i.val-2,by omega⟩

theorem payload_bit (a b : Bool) (x : Word n) (i : Fin n) :
    tag a b x i.succ.succ = x i := by
  simp [tag]

theorem tag_inj {a b a' b' : Bool} {x y : Word n} (eq : tag a b x = tag a' b' y) :
    a = a' ∧ b = b' ∧ x = y := by
  refine ⟨?_,?_,?_⟩
  · exact congrFun eq ⟨0,by omega⟩
  · exact congrFun eq ⟨1,by omega⟩
  · funext i
    simpa only [payload_bit] using congrFun eq i.succ.succ

def digest (d : Digest64) : Word 512 := bytes 64 d.toBytes

theorem digest_inj : Function.Injective digest := by
  intro x y eq
  exact digest64_toBytes_injective (bytes_inj (x.toBytes_size.trans y.toBytes_size.symm)
    x.toBytes_size.le eq)

end Cryptix.CertiAkita.V7.Index
