import CryptixProofs.CertiAkita.DirectTraceReceipt
import CryptixProofs.CertiAkita.DirectDensePrice

/-!
# Break-even sizes for the trace route

These are acceptance thresholds for a prospective terminal, not an
admission of a new parameter set. All unimplemented reductions and
framing must still be charged. A row has 256 base-field coefficients,
a selector response has 64 signed terms per block and input digits
have absolute value at most eight. The illustrative wire omits one
inner image and one partial, replacing them by separate 64-byte
bindings. A four-byte nonce precedes the packed signed response.
-/

namespace Cryptix.CertiAkita.Direct.TraceLine.Budget

def bits (b : Nat) := Nat.log2 (2*8*64*b) + 1
def payload (b m : Nat) := 2*64 + 4 + 2*256*16*(b-1) + 32*m*bits b
def slots (b m : Nat) := b*m*256
def packet (a : Profile) (cost b m : Nat) := subtotal a + cost + payload b m

/-- The suggested 8,192-digit target, including both restored-block
bindings. The aggregate 24,000 bytes is a design allocation only. -/
theorem example_gate :
    slots 2 16 = 8192 ∧ bits 2 = 12 ∧ payload 2 16 = 14468 ∧
    packet .a26 24000 2 16 = 92261 ∧
    packet .a27 24000 2 16 = 92325 ∧
    packet .c30 24000 2 16 = 99192 ∧
    99999-packet .c30 24000 2 16 = 807 := by decide +kernel

theorem remaining (cost : Nat) :
    (packet .a26 cost 2 16 < 100000 ↔ cost ≤ 31738) ∧
    (packet .a27 cost 2 16 < 100000 ↔ cost ≤ 31674) ∧
    (packet .c30 cost 2 16 < 100000 ↔ cost ≤ 24807) := by
  have size := example_gate.2.2.1
  obtain ⟨ac,bc,cc,_⟩ := measured
  unfold packet
  omega

theorem response_room (b : Nat) :
    2*8*64*b+1 ≤ 2^bits b := by
  exact Nat.succ_le_of_lt Nat.lt_log2_self

theorem best20 {b m cost : Nat} (pos : 0 < b) (budget : 20000 ≤ cost) :
    (packet .a26 cost b m < 100000 → slots b m ≤ 23552) ∧
    (packet .a27 cost b m < 100000 → slots b m ≤ 23552) ∧
    (packet .c30 cost b m < 100000 → slots b m ≤ 14336) := by
  have w1 : bits 1 = 11 := by decide +kernel
  have w2 : bits 2 = 12 := by decide +kernel
  have w3 : bits 3 = 12 := by decide +kernel
  have w4 : bits 4 = 13 := by decide +kernel
  obtain ⟨ac,bc,cc,_⟩ := measured
  unfold packet payload slots
  by_cases large : 5 ≤ b
  · omega
  have cases : b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
  rcases cases with h|h|h|h <;> subst b <;> simp only [w1,w2,w3,w4] <;> omega

theorem sharp20 :
    slots 2 46 = 23552 ∧ packet .a26 20000 2 46 < 100000 ∧
    packet .a27 20000 2 46 < 100000 ∧ slots 2 28 = 14336 ∧
    packet .c30 20000 2 28 < 100000 := by decide +kernel

/-- At least one response entry per position coefficient and one
full inner and partial row per block. Ignore all digit expansion. -/
def Carries (before after : Nat) :=
  ∃ d m b, 256 ≤ d ∧ before ≤ d*m*b ∧ d*m + 2*d*b ≤ after

theorem carry_volume {before after : Nat} (h : Carries before after) :
    2048*before ≤ after^2 := by
  obtain ⟨d,m,b,size,room,carry⟩ := h
  have first : 2048*before ≤ (8*d)*(d*m*b) :=
    Nat.mul_le_mul (by omega) room
  rw [show 8*d*(d*m*b) = 4*(d*m)*(2*d*b) by ring] at first
  have square : 4*(d*m)*(2*d*b) ≤ (d*m + 2*d*b)^2 := by
    nlinarith only [sq_nonneg ((d:ℤ)*m - 2*d*b)]
  exact first.trans (square.trans (Nat.pow_le_pow_left carry 2))

/-- When keeping the second output's exact degree, position count
and block order, even completely skipping its zero blocks leaves
too much state for a single further carry to meet the example. -/
theorem need_change {a : Profile} {b first second : Nat}
    (room : Second.active a ≤ 1024*256*b)
    (cost : 1024*256 + 2*1024*b ≤ first)
    (next : Carries first second) :
    26900 < second := by
  have live : 11608064 ≤ Second.active a := by cases a <;> decide +kernel
  have sq := carry_volume next
  by_contra bad
  have lim := Nat.pow_le_pow_left (show second ≤ 26900 by omega) 2
  omega

end Cryptix.CertiAkita.Direct.TraceLine.Budget
