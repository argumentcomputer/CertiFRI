import CheckBindingWireBytes

/-!
# Canonical batch geometry and Goldilocks range checks

The two encoded u64 lengths must be 1 and 18. Each data word and
its slack occupy 64 Boolean cells. Their sum is below the fp128
modulus even before applying the range equation. Equality to
Goldilocks.order minus one is therefore an integer equality.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.QromBridge.ClaimWire

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterBlake Cryptix.CertiBlake2b
open Fp128 (F q)
open ClaimTrace (zero)
open scoped Fin.CommRing

open Cryptix.CertiFRI.P3 (Goldilocks)

theorem word_eq (x y : UInt64) : pack (word x) - pack (word y) = 0 ↔ x = y := by
  rw [sub_eq_zero,pack_word,pack_word]
  exact (fp_eq (x.toNat_lt.trans (by decide)) (y.toNat_lt.trans (by decide))).trans
    UInt64.toNat_inj

def maxFelt := Goldilocks.order - 1

def balance (x slack : Word) := pack x + pack slack - fp maxFelt

theorem balance_iff (x y : UInt64) :
    balance (word x) (word y) = 0 ↔ x.toNat + y.toNat = maxFelt := by
  have lo := x.toNat_lt
  have hi := y.toNat_lt
  have bound : x.toNat + y.toNat < q := by unfold q;omega
  rw [balance,sub_eq_zero,pack_word,pack_word,fp,Fin.ext_iff,Fin.val_add,
    Fin.val_ofNat,Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt (lo.trans (by decide)),
    Nat.mod_eq_of_lt (hi.trans (by decide)),Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt (by decide : maxFelt < q)]

def slack (x : UInt64) := word (maxFelt - x.toNat).toUInt64

def rangeGates (x s : Word) := bitGates s ++ [balance x s]

theorem range_iff (x : UInt64) (s : Word) :
    zero (rangeGates (word x) s) = true ↔ x.toNat < Goldilocks.order ∧ s = slack x := by
  have small : maxFelt - x.toNat < 2^64 :=
    (Nat.sub_le ..).trans_lt (by decide : maxFelt < 2^64)
  have valid (y : UInt64) : x.toNat + y.toNat = maxFelt ↔
      x.toNat < Goldilocks.order ∧ y = (maxFelt - x.toNat).toUInt64 := by
    rw [←UInt64.toNat_inj,UInt64.toNat_ofNat',Nat.mod_eq_of_lt small]
    have : 0 < Goldilocks.order := by decide
    unfold maxFelt
    omega
  rw [rangeGates,ClaimTrace.zero_append,Bool.and_eq_true]
  have one (v : F) : zero [v] = true ↔ v = 0 := by simp [zero]
  rw [one]
  change ((bitGates s).all (· == 0) = true ∧ _) ↔ _
  rw [bitGates_iff]
  constructor
  · rintro ⟨⟨y,rfl⟩,eq⟩
    obtain ⟨lt,rfl⟩ := (valid y).mp ((balance_iff ..).mp eq)
    exact ⟨lt,rfl⟩
  · rintro ⟨lt,rfl⟩
    exact ⟨⟨_,rfl⟩,(balance_iff ..).mpr ((valid _).mpr ⟨lt,rfl⟩)⟩

def body (v : Words 20) : Words 18 := fun i => v ⟨i.val+2,by omega⟩

def read (b : ByteArray) (i : Fin 18) := word64 b (16+8*i.val)

theorem body_bytes (b : ByteArray) (i : Fin 18) :
    body (bytes 20 b) i = word (read b i) := by
  change word (word64 b (8 * (i.val+2))) = _
  rw [show 8*(i.val+2) = 16+8*i.val by omega]
  rfl

def header (v : Words 20) :=
  [pack (v 0) - pack (word 1),pack (v 1) - pack (word 18)]

theorem header_iff (b : ByteArray) :
    zero (header (bytes 20 b)) = true ↔ word64 b 0 = 1 ∧ word64 b 8 = 18 := by
  simp only [zero,header,List.all_cons,List.all_nil,Bool.and_eq_true,beq_iff_eq,and_true]
  exact and_congr (word_eq ..) (word_eq ..)

def ranges (v : Words 20) (s : Words 18) :=
  merge fun i => rangeGates (body v i) (s i)

theorem ranges_iff (b : ByteArray) (s : Words 18) :
    zero (ranges (bytes 20 b) s) = true ↔
      (∀ i, (read b i).toNat < Goldilocks.order) ∧ s = fun i => slack (read b i) := by
  rw [ranges,merge_iff,funext_iff]
  simp only [body_bytes,range_iff,forall_and]

def layout (b : ByteArray) (v : Words 20) (s : Words 18) :=
  [lengthGate 160 b.size] ++ decompose b v ++ header v ++ ranges v s

def Canonical (b : ByteArray) : Prop :=
  b.size = 160 ∧ word64 b 0 = 1 ∧ word64 b 8 = 18 ∧
    ∀ i, (read b i).toNat < Goldilocks.order

theorem layout_iff (b : ByteArray) (v : Words 20) (s : Words 18) :
    zero (layout b v s) = true ↔
      Canonical b ∧ v = bytes 20 b ∧ s = fun i => slack (read b i) := by
  have one (x : F) : zero [x] = true ↔ x = 0 := by simp [zero]
  simp only [layout,ClaimTrace.zero_append,Bool.and_eq_true,one,length_iff 160 _ (by decide),
    decompose_iff,Canonical]
  constructor
  · rintro ⟨⟨⟨size,rfl⟩,counts⟩,values⟩
    obtain ⟨a,c⟩ := (header_iff ..).mp counts
    obtain ⟨lt,rfl⟩ := (ranges_iff ..).mp values
    exact ⟨⟨size,a,c,lt⟩,rfl,rfl⟩
  · rintro ⟨⟨size,a,c,lt⟩,rfl,rfl⟩
    exact ⟨⟨⟨size,rfl⟩,(header_iff ..).mpr ⟨a,c⟩⟩,(ranges_iff ..).mpr ⟨lt,rfl⟩⟩

theorem layout_size (b : ByteArray) (v : Words 20) (s : Words 18) :
    (layout b v s).length = 2613 := by
  have len : (ranges v s).length = 18*65 :=
    merge_length _ (fun _ => by simp [rangeGates,bitGates])
  simp only [layout,List.length_append,List.length_cons,List.length_nil,decompose_size,len]
  rfl

end Ix.Cert.Akita.Binding.QromBridge.ClaimWire
