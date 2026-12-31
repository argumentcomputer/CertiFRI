import CheckBindingTrace

/-!
# Binding public bytes to Boolean cells

A word is 64 field elements. It is checked by 64 Boolean equations
and eight little-endian packing equations against the original byte
values. The public length is saturated one past the required size
before it is embedded in fp128, so even an arbitrarily long array
cannot pass by modular reduction.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimWire

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake Cryptix.CertiBlake2b
open Fp128 (F q)
open ClaimTrace (zero)
open scoped Fin.CommRing

abbrev Words (n : ℕ) := Fin n → Word

def fp (n : ℕ) : F := Fin.ofNat q n

theorem fp_eq {a b : ℕ} (ha : a < q) (hb : b < q) : fp a = fp b ↔ a = b := by
  rw [fp,fp,Fin.ext_iff,Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

def lengthGate (want n : ℕ) := fp (min n (want+1)) - fp want

theorem length_iff (want n : ℕ) (fits : want+1 < q) :
    lengthGate want n = 0 ↔ n = want := by
  rw [lengthGate,sub_eq_zero,fp_eq ((min_le_right _ _).trans_lt fits) (by omega)]
  omega

def merge {n : ℕ} (rows : Fin n → List F) := (List.ofFn rows).flatten

theorem merge_iff {n : ℕ} (rows : Fin n → List F) :
    zero (merge rows) = true ↔ ∀ i, zero (rows i) = true := by
  simp only [merge,zero,List.all_eq_true,List.mem_flatten,List.mem_ofFn]
  constructor
  · exact fun h i x hx => h x ⟨_,⟨i,rfl⟩,hx⟩
  · rintro h x ⟨_,⟨i,rfl⟩,hx⟩
    exact h i x hx

theorem merge_length {n k : ℕ} (rows : Fin n → List F) (len : ∀ i, (rows i).length = k) :
    (merge rows).length = n*k := by
  rw [merge,List.length_flatten,List.map_ofFn]
  simp only [Function.comp_def,len,List.ofFn_const,List.sum_replicate,smul_eq_mul]

theorem vector_zero {n : ℕ} (f : Fin n → F) :
    zero (List.ofFn f) = true ↔ ∀ i, f i = 0 := by
  simp only [zero,List.all_eq_true,List.mem_ofFn,beq_iff_eq]
  exact ⟨fun h i => h _ ⟨i,rfl⟩,fun h _ ⟨i,eq⟩ => eq ▸ h i⟩

def octet (x : Word) (j : Fin 8) : Word := fun k =>
  if h : k.val < 8 then x ⟨8*j.val+k.val,by omega⟩ else 0

theorem octet_word (x : UInt64) (j : Fin 8) :
    octet (word x) j = word ((x >>> (8*j.val).toUInt64).toUInt8.toUInt64) := by
  funext k
  change octet (word x) j k =
    bit (((x >>> (8*j.val).toUInt64).toUInt8.toUInt64).toNat.testBit k.val)
  have small : 8*j.val < 64 := by omega
  rw [UInt8.toNat_toUInt64,UInt64.toNat_toUInt8,Nat.testBit_mod_two_pow,
    UInt64.toNat_shiftRight,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : 8*j.val < 2^64),
    Nat.mod_eq_of_lt small,Nat.testBit_shiftRight]
  unfold octet
  split
  · next h => rw [decide_eq_true h,Bool.true_and];rfl
  · next h => rw [decide_eq_false h,Bool.false_and];rfl

def byteGate (x : Word) (j : Fin 8) (u : UInt8) :=
  pack (octet x j) - fp u.toNat

theorem byte_iff (x : UInt64) (j : Fin 8) (u : UInt8) :
    byteGate (word x) j u = 0 ↔ (x >>> (8*j.val).toUInt64).toUInt8 = u := by
  rw [byteGate,octet_word,pack_word,UInt8.toNat_toUInt64,sub_eq_zero]
  exact (fp_eq (UInt8.toNat_lt _ |>.trans (by decide)) (u.toNat_lt.trans (by decide))).trans
    UInt8.toNat_inj

def bindWord (b : ByteArray) (off : ℕ) (x : Word) : List F :=
  bitGates x ++ List.ofFn (fun j : Fin 8 => byteGate x j (byteOrZero b (off+j.val)))

theorem bindWord_iff (b : ByteArray) (off : ℕ) (x : Word) :
    zero (bindWord b off x) = true ↔ x = word (word64 b off) := by
  rw [bindWord,ClaimTrace.zero_append,Bool.and_eq_true,vector_zero]
  change ((bitGates x).all (· == 0) = true ∧ _) ↔ _
  rw [bitGates_iff]
  constructor
  · rintro ⟨⟨u,rfl⟩,packets⟩
    have e (j : Fin 8) := (byte_iff ..).mp (packets j)
    have same : word64 (pushWord64 .empty u) 0 = word64 b off := by
      rw [word64_eq_iff]
      intro k hk
      rw [←word64_byte _ _ _ hk]
      change (word64 (pushWord64 .empty u) ByteArray.empty.size >>> _).toUInt8 = _
      rw [word64_pushWord64]
      exact e ⟨k,hk⟩
    exact congrArg word ((word64_pushWord64 .empty u).symm.trans same)
  · rintro rfl
    exact ⟨⟨_,rfl⟩,fun j => (byte_iff ..).mpr (word64_byte b off _ j.isLt)⟩

variable {n : ℕ}

def bytes (n : ℕ) (b : ByteArray) : Words n := fun i => word (word64 b (8*i.val))

def decompose (b : ByteArray) (v : Words n) :=
  merge fun i => bindWord b (8*i.val) (v i)

theorem decompose_iff (b : ByteArray) (v : Words n) :
    zero (decompose b v) = true ↔ v = bytes n b := by
  rw [decompose,merge_iff,funext_iff]
  exact forall_congr' fun _ => bindWord_iff ..

theorem decompose_size (b : ByteArray) (v : Words n) :
    (decompose b v).length = n * 72 := by
  exact merge_length _ (fun _ => by simp [bindWord,bitGates])

end Ix.Cert.Akita.Binding.QromBridge.ClaimWire
