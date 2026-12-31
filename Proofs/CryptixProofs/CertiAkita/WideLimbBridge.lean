import CryptixProofs.CertiAkita.WideLimbClock

/-!
# The high-byte expressions for memory and CPU lookups

The Rust constants are computed in unsigned 64-bit arithmetic.
Address and final timestamp checks apply to a memory record. The
step check applies to a CPU record. The difference check applies
only when memory is enabled. All premises here refer to the
uncompressed lookup tuples on the selected records.
-/

namespace Cryptix.CertiAkita.WideLimb

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (tagXor)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (toZMod_ofNat toZMod_injective)

def inverseWord (s : Scale) : UInt64 :=
  let p : UInt64 := 0xFFFFFFFF00000001
  p - ((p - 1) >>> s.bits.toUInt64)

theorem word_inverse (s : Scale) :
    Goldilocks.ofUInt64 (inverseWord s) = Goldilocks.ofNat s.inverse := by
  cases s <;> decide +kernel

def addressHigh (x a b : Goldilocks) :=
  (x - (a + Goldilocks.ofUInt64 256 * b)) * Goldilocks.ofUInt64 (inverseWord .address)

def upperByte32 (x a b c : Goldilocks) :=
  (x - (a + Goldilocks.ofUInt64 256 * b + Goldilocks.ofUInt64 65536 * c)) *
    Goldilocks.ofUInt64 (inverseWord .clock)

theorem address_eq (x a b : Goldilocks) :
    addressHigh x a b = wordHigh .address x (pack2 a b) := by
  rw [addressHigh,wordHigh,pack2,word_inverse,
    show Goldilocks.ofUInt64 256 = Goldilocks.ofNat 256 by decide]

theorem upper_eq (x a b c : Goldilocks) :
    upperByte32 x a b c = wordHigh .clock x (pack3 a b c) := by
  rw [upperByte32,wordHigh,pack3,pack2,word_inverse,
    show Goldilocks.ofUInt64 256 = Goldilocks.ofNat 256 by decide,
    show Goldilocks.ofUInt64 65536 = Goldilocks.ofNat 65536 by decide]

def Checked24 (x a b : Goldilocks) :=
  supplied a ∧ supplied b ∧ supplied (addressHigh x a b)

def Checked32 (x a b c : Goldilocks) :=
  supplied a ∧ supplied b ∧ supplied c ∧ supplied (upperByte32 x a b c)

variable {x a b c : Goldilocks}

theorem Checked24.spec (h : Checked24 x a b) :
    x.toNat < 2^24 ∧ x.toNat % 2^16 = a.toNat + 256*b.toNat := by
  obtain ⟨ha,hb,hit⟩ := h
  rw [address_eq] at hit
  exact (address_iff _ ha hb).mp hit

theorem Checked32.spec (h : Checked32 x a b c) :
    x.toNat < 2^32 ∧ x.toNat % 2^24 = a.toNat + 256*b.toNat + 65536*c.toNat := by
  obtain ⟨ha,hb,hc,hit⟩ := h
  rw [upper_eq] at hit
  exact (clock_iff _ ha hb hc).mp hit

theorem Checked32.clock (h : Checked32 x a b c) : Clock x := by
  obtain ⟨ha,hb,hc,hit⟩ := h
  rw [upper_eq] at hit
  exact ⟨a,b,c,ha,hb,hc,hit⟩

private theorem byte {n : ℕ} (h : n < 256) :
    supplied (Goldilocks.ofNat n) ∧ (Goldilocks.ofNat n).toNat = n := by
  have eq : (Goldilocks.ofNat n).toNat = n := by
    rw [←canonical,toZMod_ofNat,ZMod.val_natCast_of_lt (h.trans (by decide : 256 < Goldilocks.order))]
  exact ⟨(byte_iff _).mpr (eq.symm ▸ h),eq⟩

theorem address_range (full : Goldilocks) :
    (∃ a b, Checked24 full a b) ↔ full.toNat < 2^24 := by
  constructor
  · rintro ⟨_,_,h⟩
    exact h.spec.1
  · intro lt
    obtain ⟨ha,ea⟩ := byte (Nat.mod_lt full.toNat (by decide : 0 < 256))
    obtain ⟨hb,eb⟩ := byte (Nat.mod_lt (full.toNat / 256) (by decide : 0 < 256))
    refine ⟨_,_,ha,hb,?_⟩
    rw [address_eq,address_iff _ ha hb,ea,eb]
    exact ⟨lt,by omega⟩

theorem time_range (full : Goldilocks) :
    (∃ a b c, Checked32 full a b c) ↔ full.toNat < 2^32 := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact h.spec.1
  · intro lt
    obtain ⟨ha,ea⟩ := byte (Nat.mod_lt full.toNat (by decide : 0 < 256))
    obtain ⟨hb,eb⟩ := byte (Nat.mod_lt (full.toNat / 256) (by decide : 0 < 256))
    obtain ⟨hc,ec⟩ := byte (Nat.mod_lt (full.toNat / 65536) (by decide : 0 < 256))
    refine ⟨_,_,_,ha,hb,hc,?_⟩
    rw [upper_eq,clock_iff _ ha hb hc,ea,eb,ec]
    exact ⟨lt,by omega⟩

theorem clock_range (full : Goldilocks) : Clock full ↔ full.toNat < 2^32 := by
  refine ⟨clock_lt,fun lt => ?_⟩
  obtain ⟨_,_,_,h⟩ := (time_range full).mpr lt
  exact h.clock

theorem memory_record {addr finalTs a₀ a₁ f₀ f₁ f₂ : Goldilocks}
    (address : Checked24 addr a₀ a₁) (final : Checked32 finalTs f₀ f₁ f₂) :
    addr.toNat < 2^24 ∧ finalTs.toNat < 2^32 :=
  ⟨address.spec.1,final.spec.1⟩

theorem enabled_edge {step memPrev s₀ s₁ s₂ d₀ d₁ d₂ : Goldilocks}
    (cpu : Checked32 step s₀ s₁ s₂) (old : Prior memPrev)
    (delta : Checked32 (step - memPrev) d₀ d₁ d₂) :
    step.toNat = memPrev.toNat + (step - memPrev).toNat ∧
    memPrev.toNat ≤ step.toNat ∧ (step + 1).toNat = step.toNat + 1 ∧
    memPrev.toNat < (step + 1).toNat ∧ Prior (step + 1) := by
  obtain ⟨eq,_,le,tick,lt,_,next⟩ := edge old cpu.clock rfl delta.clock rfl
  exact ⟨eq,le,tick,lt,next⟩

end Cryptix.CertiAkita.WideLimb
