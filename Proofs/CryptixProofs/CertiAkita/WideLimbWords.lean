import CryptixProofs.CertiAkita.WideLimb
import CryptixProofs.CertiWHIR.Exec.Blake2b512AirSound

/-!
# Goldilocks words and the executable byte-XOR table

The query is supplied by a Boolean row of the actual virtual table.
Index `16*b` and slot zero supply `(b,0,b)`. The field identities
therefore give an exact check on the canonical representative of an
executable word once its low bytes have been checked.
-/

namespace Cryptix.CertiAkita.WideLimb

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (tagXor)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (toZMod_ofNat toZMod_injective)

open Cryptix.CertiWHIR.Blake2b512Air (xorLutTriple)
open Cryptix.CertiWHIR.Exec.Blake2b512AirSound (xorLutTriple_sound)

theorem inverse_formula (s : Scale) :
    s.inverse = Goldilocks.order - ((Goldilocks.order - 1) >>> s.bits) := by
  cases s <;> decide

def rowBits (g : ℕ) :=
  Array.ofFn fun i : Fin 12 => Goldilocks.ofNat ((g >>> i.val) % 2)

theorem row_bit (g i : ℕ) (hi : i < 12) :
    (Goldilocks.toZMod ((rowBits g).getD i 0)) = (((g >>> i) % 2 : ℕ) : GoldilocksField) := by
  rw [rowBits,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,
    Option.getD_some,toZMod_ofNat]

def supplied (x : Goldilocks) :=
  ∃ g < 4096, ∃ j : Fin 16, xorLutTriple (rowBits g) j = (x,0,x)

theorem row_zero {b : ℕ} (hb : b < 256) :
    xorLutTriple (rowBits (b*16)) 0 = (Goldilocks.ofNat b,0,Goldilocks.ofNat b) := by
  have h := xorLutTriple_sound (b*16) (rowBits (b*16)) (row_bit (b*16)) 0
  have u : ((b*16) >>> 4) &&& 0xFF = b := by
    rw [show (0xFF : ℕ) = 2^8-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
    omega
  have v : (((b*16) &&& 0xF) <<< 4) ||| (0 : Fin 16).val = 0 := by
    change (((b*16) &&& 0xF) <<< 4) ||| (0 : ℕ) = 0
    rw [Nat.or_zero,show (0xF : ℕ) = 2^4-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
      show b*16 % 2^4 = 0 by omega,Nat.zero_shiftLeft]
  rw [u,v] at h
  have z : Goldilocks.ofNat 0 = (0 : Goldilocks) := by decide
  obtain ⟨_,_,_,h₀,h₁,h₂⟩ := h
  exact Prod.ext h₀ (Prod.ext (h₁.trans z) (h₂.trans (congrArg Goldilocks.ofNat (Nat.xor_zero b))))

theorem supplied_iff (x : Goldilocks) :
    supplied x ↔ ∃ b : ℕ, b < 256 ∧ x.toZMod = b := by
  constructor
  · rintro ⟨g,_,j,hit⟩
    have h := xorLutTriple_sound g (rowBits g) (row_bit g) j
    rw [hit] at h
    exact ⟨_,h.1,by rw [h.2.2.2.1,toZMod_ofNat]⟩
  · rintro ⟨b,hb,eq⟩
    have e : x = Goldilocks.ofNat b := toZMod_injective (eq.trans (toZMod_ofNat b).symm)
    exact ⟨b*16,by omega,0,by rw [e]; exact row_zero hb⟩

theorem canonical (x : Goldilocks) : x.toZMod.val = x.toNat :=
  ZMod.val_natCast_of_lt x.toNat_lt_order

theorem byte_iff (x : Goldilocks) : supplied x ↔ x.toNat < 256 := by
  rw [supplied_iff]
  constructor
  · rintro ⟨b,hb,eq⟩
    rw [←canonical x,eq,ZMod.val_natCast_of_lt (hb.trans (by decide : 256 < Goldilocks.order))]
    exact hb
  · intro h
    exact ⟨x.toNat,h,rfl⟩

def wordHigh (s : Scale) (full low : Goldilocks) :=
  (full - low) * Goldilocks.ofNat s.inverse

theorem word_model (s : Scale) (full low : Goldilocks) :
    (wordHigh s full low).toZMod = high s full.toZMod low.toNat := by
  rw [wordHigh,Goldilocks.toZMod_mul,Goldilocks.toZMod_sub,toZMod_ofNat]
  rfl

theorem word_lookup (s : Scale) (full low : Goldilocks) :
    supplied (wordHigh s full low) ↔ lookup s full.toZMod low.toNat := by
  rw [supplied_iff,word_model,lookup,xor_zero_iff]

theorem word_iff (s : Scale) (full low : Goldilocks) (h : low.toNat < s.radix) :
    supplied (wordHigh s full low) ↔
      full.toNat < 2^(s.bits+8) ∧ full.toNat % s.radix = low.toNat := by
  rw [word_lookup,lookup_iff s _ h,canonical]

theorem word_reconstruct (s : Scale) (full low : Goldilocks) (h : low.toNat < s.radix)
    (hit : supplied (wordHigh s full low)) :
    full.toNat = low.toNat + s.radix * (wordHigh s full low).toNat ∧
    (wordHigh s full low).toNat = full.toNat / s.radix ∧
    (wordHigh s full low).toNat < 256 := by
  have eq := high_val s full.toZMod h ((word_lookup ..).mp hit)
  rw [←word_model,canonical,canonical] at eq
  have lo := ((word_iff s full low h).mp hit).2
  refine ⟨?_,eq⟩
  rw [eq.1,← lo,Nat.mod_add_div]

end Cryptix.CertiAkita.WideLimb
