import CryptixProofs.CertiAkita.DirectTerminalBudget

/-!
# A lower bound for the old dense continuation including its messages

Even an optimistic one-bit-per-response-slot terminal cannot fit a
120,000-byte whole packet in this family. This theorem assumes the
same five-digit response, 32-plane T and E images, both binary paths
and the same range and product wires at each extra step. It does not
restrict a redesigned trace schedule.
-/

namespace Cryptix.CertiAkita.Direct.Budget.Dense

def price (n : Nat) :=
  256 + header n + Reduction.sumSize n + (36 + 68*(n+2))

theorem price_eq (n : Nat) : price n = 1020 + 464*n := by
  unfold price header Reduction.sumSize Reduction.span Reduction.stride
  simp only [Reduction.Phase.degree]
  omega

def raw (m b : Nat) := 5*1024*m + 32*1536*b

/-- Main digits occupy four range columns, the binary suffix another
column with its rows following the last main group. -/
inductive Chain : Nat → Nat → Nat → Nat → Prop
  | start (live : Nat) : Chain live 0 live 0
  | more {live steps before bytes : Nat} (prev : Chain live steps before bytes)
      (m b n : Nat) (room : before ≤ 1024*m*b)
      (wire : raw m b / 4 + 73728 ≤ 2^n) :
      Chain live (steps+1) (raw m b + 73728) (bytes + price n)

def floor : Nat → Nat
  | 0 => 11608064
  | 1 => 3400000
  | 2 => 1880000
  | 3 => 1420000
  | _ => 1120000

theorem floor_min (n : Nat) : 1120000 ≤ floor n := by
  unfold floor
  split <;> decide

theorem floor_step (n : Nat) :
    (floor (n+1)-73728)^2 ≤ 983040*floor n := by
  match n with
  | 0 | 1 | 2 | 3 => decide +kernel
  | _+4 => exact (show (1120000-73728:Nat)^2 ≤ 983040*1120000 by decide +kernel)

theorem volume_bound {steps before m b : Nat}
    (large : floor steps ≤ before) (room : before ≤ 1024*m*b) :
    floor (steps+1) ≤ raw m b + 73728 := by
  have prod : 983040 * (1024*m*b) ≤ (raw m b)^2 := by
    unfold raw
    have ident : 983040 * (1024*m*b) = 4*(5*1024*m)*(32*1536*b) := by ring
    rw [ident]
    nlinarith only [sq_nonneg ((5*1024*(m:ℤ)) - (32*1536*(b:ℤ)))]
  have sq := (floor_step steps).trans ((Nat.mul_le_mul_left 983040 (large.trans room)).trans prod)
  by_contra bad
  have strict : raw m b < floor (steps+1)-73728 := by omega
  exact (not_lt.mpr sq) (Nat.pow_lt_pow_left strict (by decide))

theorem costs {a : Profile} {k live paid : Nat}
    (path : Chain (Second.active a) k live paid) :
    floor k ≤ live ∧ 9836*k ≤ paid := by
  induction path with
  | start =>
    exact ⟨by cases a <;> decide +kernel,le_rfl⟩
  | @more k before bytes prev m b n room wire ih =>
    have big := volume_bound ih.1 room
    have min := (floor_min _).trans big
    have count : 19 ≤ n := by
      by_contra bad
      have lim := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 18 by omega)
      omega
    rw [price_eq]
    exact ⟨big,by omega⟩

/-- AM-GM for t and e bytes and the response. Even the response
coefficient width is relaxed to one bit. -/
theorem terminal {b slots live bytes : Nat} (room : live ≤ slots*b)
    (encoding : 8*8192*(b-1)+slots ≤ 8*bytes) :
    4096*live ≤ (bytes+8192)^2 := by
  have h : 65536*b+slots ≤ 8*(bytes+8192) := by omega
  have up := Nat.pow_le_pow_left h 2
  have id : 64*(4096*(slots*b)) = 4*(65536*b)*slots := by ring
  have am : 4*(65536*b)*slots ≤ (65536*b+slots)^2 := by
    nlinarith only [sq_nonneg ((65536*(b:ℤ)) - (slots:ℤ))]
  rw [← id] at am
  rw [mul_pow] at up
  have le := Nat.mul_le_mul_left 4096 room
  omega

private theorem trade (k t : Nat) (sq : 4096*floor k ≤ (t+8192)^2) : 97000 ≤ 9836*k+t := by
  have step (x y : Nat) (large : 4096*x ≤ (t+8192)^2)
      (room : (y+8192)^2 ≤ 4096*x) : y ≤ t := by
    by_contra bad
    exact (not_lt.mpr (room.trans large))
      (Nat.pow_lt_pow_left (show t+8192 < y+8192 by omega) (by decide))
  match k with
  | 0 => have := step _ 97000 sq (by decide +kernel);omega
  | 1 => have := step _ 87164 sq (by decide +kernel);omega
  | 2 => have := step _ 77328 sq (by decide +kernel);omega
  | 3 => have := step _ 67492 sq (by decide +kernel);omega
  | k+4 =>
    have := step 1120000 57656 sq (by decide +kernel)
    omega

theorem lower_bound {a : Profile} {k live paid b slots d t : Nat}
    (path : Chain (Second.active a) k live paid)
    (room : live ≤ slots*b) (minimum : 256 ≤ d)
    (encoding : 8*(2*d*16)*(b-1)+slots ≤ 8*t) :
    97000 ≤ paid+t ∧
    (match a with | .a26 => 150053 | .a27 => 150117 | .c30 => 156952) ≤ subtotal a + paid + t := by
  obtain ⟨large,already⟩ := costs path
  have bits := Nat.mul_le_mul_right (b-1) (show 8*8192 ≤ 8*(2*d*16) by omega)
  have sq := terminal (large.trans room) (bytes := t) (by omega)
  have need := trade k t sq
  refine ⟨by omega,?_⟩
  obtain ⟨s,u,v,_⟩ := measured
  cases a <;> simp only [s,u,v] <;> omega

end Cryptix.CertiAkita.Direct.Budget.Dense
