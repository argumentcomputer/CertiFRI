import CryptixProofs.CertiWHIR.Exec.Ext5AirSound

/-!
# High-byte range checks in the Goldilocks field

Low bytes are checked separately. A query of the form
`TAG_XOR(high, 0, high)` certifies the last byte. The results below
concern membership in the byte table. Obtaining membership from
the multiplicities of a particular AIR is a separate obligation.
-/

namespace Cryptix.CertiAkita.WideLimb

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (tagXor)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (toZMod_ofNat toZMod_injective)

inductive Scale where
  | address
  | clock

def Scale.bits : Scale → ℕ
  | .address => 16
  | .clock => 24

def Scale.radix (s : Scale) := 2 ^ s.bits

/-- Canonical representatives of the two public inverse constants. -/
def Scale.inverse : Scale → ℕ
  | .address => 0xFFFEFFFF00010001
  | .clock => 0xFFFFFEFF00000101

theorem constants :
    Scale.address.inverse = 18446462594437939201 ∧
    Scale.clock.inverse = 18446742969902956801 ∧
    tagXor = 1 := by decide

variable (s : Scale)

theorem inverse_canonical : s.inverse < Goldilocks.order := by cases s <;> decide

theorem inverse_exec :
    Goldilocks.ofNat s.inverse * Goldilocks.ofNat s.radix = (1 : Goldilocks) := by
  cases s <;> decide +kernel

theorem inverse_mul : (s.inverse : GoldilocksField) * (s.radix : GoldilocksField) = 1 := by
  have eq := congrArg Goldilocks.toZMod (inverse_exec s)
  rwa [Goldilocks.toZMod_mul,toZMod_ofNat,toZMod_ofNat,Goldilocks.toZMod_one] at eq

theorem inverse_eq : (s.inverse : GoldilocksField) = ((s.radix : GoldilocksField)⁻¹) :=
  eq_inv_of_mul_eq_one_left (inverse_mul s)

theorem below_order : 2^(s.bits+8) < Goldilocks.order := by cases s <;> decide

theorem bound {lo b : ℕ} (low : lo < s.radix) (byte : b < 256) :
    lo + s.radix*b < 2^(s.bits+8) := by
  rw [pow_add]
  change lo + s.radix*b < s.radix*256
  have h := Nat.mul_le_mul_left s.radix (show b+1 ≤ 256 from byte)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

/-- Uncompressed semantics of the tagged byte-XOR lookup. -/
def xorEntry (tag : ℕ) (x y z : GoldilocksField) :=
  tag = tagXor ∧ ∃ a b : ℕ, a < 256 ∧ b < 256 ∧
    x = a ∧ y = b ∧ z = ((a ^^^ b : ℕ) : GoldilocksField)

theorem xor_zero_iff (x : GoldilocksField) :
    xorEntry tagXor x 0 x ↔ ∃ b : ℕ, b < 256 ∧ x = b := by
  constructor
  · rintro ⟨_,a,_,ha,_,eq,_⟩
    exact ⟨a,ha,eq⟩
  · rintro ⟨b,h,rfl⟩
    exact ⟨rfl,b,0,h,by decide,rfl,by simp,by simp⟩

def high (x : GoldilocksField) (lo : ℕ) := (x - lo) * (s.inverse : GoldilocksField)

def lookup (x : GoldilocksField) (lo : ℕ) :=
  xorEntry tagXor (high s x lo) 0 (high s x lo)

theorem high_eq (x : GoldilocksField) (lo b : ℕ) :
    high s x lo = (b : GoldilocksField) ↔ x = ((lo + s.radix*b : ℕ) : GoldilocksField) := by
  rw [high,Nat.cast_add,Nat.cast_mul]
  constructor
  · intro h
    have eq := congrArg (fun y : GoldilocksField => y * (s.radix : GoldilocksField)) h
    change (x - lo) * (s.inverse : GoldilocksField) * s.radix = (b : GoldilocksField) * s.radix at eq
    rw [mul_assoc,inverse_mul,mul_one,mul_comm (b : GoldilocksField)] at eq
    exact (sub_eq_iff_eq_add.mp eq).trans (add_comm _ _)
  · intro h
    rw [h,add_sub_cancel_left,mul_comm (s.radix : GoldilocksField),mul_assoc,
      mul_comm (s.radix : GoldilocksField),inverse_mul,mul_one]

theorem reconstruct (x : GoldilocksField) {lo : ℕ} (low : lo < s.radix) :
    lookup s x lo ↔ ∃ b : ℕ, b < 256 ∧ x.val = lo + s.radix*b := by
  rw [lookup,xor_zero_iff]
  constructor
  · rintro ⟨b,hb,eq⟩
    refine ⟨b,hb,?_⟩
    rw [(high_eq s _ _ _).mp eq,ZMod.val_natCast_of_lt ((bound s low hb).trans (below_order s))]
  · rintro ⟨b,hb,eq⟩
    refine ⟨b,hb,(high_eq s _ _ _).mpr ?_⟩
    rw [←eq,ZMod.natCast_zmod_val]

theorem lookup_iff (x : GoldilocksField) {lo : ℕ} (low : lo < s.radix) :
    lookup s x lo ↔ x.val < 2^(s.bits+8) ∧ x.val % s.radix = lo := by
  rw [reconstruct s x low]
  constructor
  · rintro ⟨b,hb,eq⟩
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]
    exact ⟨bound s low hb,rfl⟩
  · rintro ⟨lt,eq⟩
    have pos : 0 < s.radix := Nat.two_pow_pos _
    have h : x.val / s.radix < 256 := by
      rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
      rwa [pow_add] at lt
    exact ⟨_,h,by rw [←eq,Nat.mod_add_div]⟩

theorem high_val (x : GoldilocksField) {lo : ℕ} (low : lo < s.radix) (h : lookup s x lo) :
    (high s x lo).val = x.val / s.radix ∧ (high s x lo).val < 256 := by
  obtain ⟨b,hb,eq⟩ := (reconstruct s x low).mp h
  rw [(high_eq s _ _ _).mpr (by rw [←eq,ZMod.natCast_zmod_val] :
    x = ((lo + s.radix*b : ℕ) : GoldilocksField)),ZMod.val_natCast_of_lt
    (hb.trans (by decide : 256 < Goldilocks.order)),eq]
  cases s <;> simp only [Scale.radix,Scale.bits] at low ⊢ <;> omega

end Cryptix.CertiAkita.WideLimb
