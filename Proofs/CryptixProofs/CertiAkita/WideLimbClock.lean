import CryptixProofs.CertiAkita.WideLimbWords

/-!
# Wide addresses and chronological memory edges

The CPU step, elapsed time and final timestamp have three low bytes.
The address has two. A memory edge consumes a timestamp that is zero
or was produced by an earlier bounded step. This last premise is
explicit because a field difference alone cannot enforce ordering.
-/

namespace Cryptix.CertiAkita.WideLimb

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (tagXor)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (toZMod_ofNat toZMod_injective)

def pack2 (a b : Goldilocks) := a + Goldilocks.ofNat 256 * b

def pack3 (a b c : Goldilocks) := pack2 a b + Goldilocks.ofNat 65536 * c

theorem pack2_model (a b : Goldilocks) :
    (pack2 a b).toZMod = ((a.toNat + 256*b.toNat : ℕ) : GoldilocksField) := by
  rw [pack2,Goldilocks.toZMod_add,Goldilocks.toZMod_mul,toZMod_ofNat,Nat.cast_add,Nat.cast_mul]
  rfl

theorem pack3_model (a b c : Goldilocks) :
    (pack3 a b c).toZMod =
      ((a.toNat + 256*b.toNat + 65536*c.toNat : ℕ) : GoldilocksField) := by
  rw [pack3,Goldilocks.toZMod_add,Goldilocks.toZMod_mul,toZMod_ofNat,
    pack2_model,Nat.cast_add (a.toNat + 256*b.toNat) (65536*c.toNat),
    Nat.cast_mul 65536 c.toNat]
  rfl

variable {a b c : Goldilocks}

theorem low16 (ha : supplied a) (hb : supplied b) :
    (pack2 a b).toNat = a.toNat + 256*b.toNat ∧ (pack2 a b).toNat < 2^16 := by
  have x := (byte_iff _).mp ha
  have y := (byte_iff _).mp hb
  have lt : a.toNat + 256*b.toNat < 2^16 := by omega
  rw [←canonical,pack2_model,ZMod.val_natCast_of_lt (lt.trans (by decide : 2^16 < Goldilocks.order))]
  exact ⟨rfl,lt⟩

theorem low24 (ha : supplied a) (hb : supplied b) (hc : supplied c) :
    (pack3 a b c).toNat = a.toNat + 256*b.toNat + 65536*c.toNat ∧
    (pack3 a b c).toNat < 2^24 := by
  have x := (byte_iff _).mp ha
  have y := (byte_iff _).mp hb
  have z := (byte_iff _).mp hc
  have lt : a.toNat + 256*b.toNat + 65536*c.toNat < 2^24 := by omega
  rw [←canonical,pack3_model,ZMod.val_natCast_of_lt (lt.trans (by decide : 2^24 < Goldilocks.order))]
  exact ⟨rfl,lt⟩

theorem address_iff (full : Goldilocks) (ha : supplied a) (hb : supplied b) :
    supplied (wordHigh .address full (pack2 a b)) ↔
      full.toNat < 2^24 ∧ full.toNat % 2^16 = a.toNat + 256*b.toNat := by
  obtain ⟨eq,lt⟩ := low16 ha hb
  rw [word_iff .address full _ lt,eq]
  rfl

theorem clock_iff (full : Goldilocks) (ha : supplied a) (hb : supplied b) (hc : supplied c) :
    supplied (wordHigh .clock full (pack3 a b c)) ↔
      full.toNat < 2^32 ∧ full.toNat % 2^24 = a.toNat + 256*b.toNat + 65536*c.toNat := by
  obtain ⟨eq,lt⟩ := low24 ha hb hc
  rw [word_iff .clock full _ lt,eq]
  rfl

/-- The complete four-byte check used for a CPU step, memory difference
or a final timestamp. Each low byte is supplied by its own XOR lookup. -/
def Clock (x : Goldilocks) :=
  ∃ a b c, supplied a ∧ supplied b ∧ supplied c ∧
    supplied (wordHigh .clock x (pack3 a b c))

theorem clock_lt {x : Goldilocks} (h : Clock x) : x.toNat < 2^32 := by
  obtain ⟨_,_,_,ha,hb,hc,hi⟩ := h
  exact ((clock_iff x ha hb hc).mp hi).1

theorem next_time {step : Goldilocks} (h : step.toNat < 2^32) :
    (step + 1).toNat = step.toNat + 1 := by
  have eq : (step + 1).toZMod = ((step.toNat + 1 : ℕ) : GoldilocksField) := by
    rw [Goldilocks.toZMod_add,Goldilocks.toZMod_one,Nat.cast_add,Nat.cast_one]
    rfl
  rw [←canonical,eq,ZMod.val_natCast_of_lt (by unfold Goldilocks.order; omega)]

def Prior (prev : Goldilocks) :=
  prev = 0 ∨ ∃ step : Goldilocks, Clock step ∧ prev = step + 1

theorem prior_le {prev : Goldilocks} (h : Prior prev) : prev.toNat ≤ 2^32 := by
  rcases h with rfl | ⟨step,checked,rfl⟩
  · decide
  · have lt := clock_lt checked
    rw [next_time lt]
    omega

/-- Conversion of the modular clock relation to ordinary natural numbers. -/
theorem difference (step prev dt : GoldilocksField) (old : prev.val ≤ 2^32)
    (small : dt.val < 2^32) (eq : dt = step - prev) :
    step.val = prev.val + dt.val := by
  have lt : prev.val + dt.val < Goldilocks.order :=
    (Nat.add_lt_add_of_le_of_lt old small).trans (by decide : 2^32 + 2^32 < Goldilocks.order)
  have modEq : step = ((prev.val + dt.val : ℕ) : GoldilocksField) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,eq]
    abel
  have h := congrArg ZMod.val modEq
  rwa [ZMod.val_natCast_of_lt lt] at h

theorem ordering {step prev : Goldilocks} (old : prev.toNat ≤ 2^32)
    (small : (step - prev).toNat < 2^32) :
    step.toNat = prev.toNat + (step - prev).toNat ∧
      prev.toNat ≤ step.toNat ∧ (step - prev).toNat = step.toNat - prev.toNat := by
  have h := difference step.toZMod prev.toZMod (step-prev).toZMod
    (by rw [canonical]; exact old) (by rw [canonical]; exact small) (Goldilocks.toZMod_sub _ _)
  rw [canonical,canonical,canonical] at h
  exact ⟨h,by omega,by omega⟩

/-- At the maximal step the next time is exactly 2^32. It is still
canonical in Goldilocks. A separate final check below rules it out. -/
theorem edge {step memPrev dt tsNew : Goldilocks} (old : Prior memPrev)
    (cpu : Clock step) (delta : dt = step - memPrev) (checked : Clock dt)
    (next : tsNew = step + 1) :
    step.toNat = memPrev.toNat + dt.toNat ∧ dt.toNat = step.toNat - memPrev.toNat ∧
    memPrev.toNat ≤ step.toNat ∧ tsNew.toNat = step.toNat + 1 ∧
    memPrev.toNat < tsNew.toNat ∧ tsNew.toNat ≤ 2^32 ∧ Prior tsNew := by
  subst dt
  subst tsNew
  have h := clock_lt cpu
  obtain ⟨eq,le,sub⟩ := ordering (step := step) (prior_le old) (clock_lt checked)
  have tick := next_time h
  exact ⟨eq,sub,le,tick,by omega,by omega,.inr ⟨step,cpu,rfl⟩⟩

theorem final_edge {step memPrev tsNew : Goldilocks} (old : Prior memPrev)
    (cpu : Clock step) (checked : Clock (step - memPrev))
    (next : tsNew = step + 1) (final : Clock tsNew) :
    memPrev.toNat < tsNew.toNat ∧ tsNew.toNat < 2^32 ∧ step.toNat < 2^32 - 1 := by
  obtain ⟨_,_,_,tick,lt,_,_⟩ := edge old cpu rfl checked next
  have finish := clock_lt final
  exact ⟨lt,finish,by omega⟩

end Cryptix.CertiAkita.WideLimb
