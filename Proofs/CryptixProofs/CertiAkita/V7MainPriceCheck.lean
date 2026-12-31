import CryptixProofs.CertiAkita.V7MainPrice

/-!
# Checked dynamic-key envelope for five v7 field draws

Use the key-selected degree ceiling and the one-shard public bounds.
The shape and arithmetic checks below suffice for the stated price.
They do not authenticate the key or check a particular proof.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.MainPrice

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec.Stark
open Index (dynamicBounds)

set_option exponentiation.threshold 1024

def check (sys : System5) : Bool :=
  Profile.prepared sys dynamicBounds &&
  decide (sys.circuits.size ≤ 62) &&
  PinPrice.lengthCheck sys 219 &&
  decide (Admissible.constraintBound (Profile.capped sys) 5 ≤ 2904) &&
  decide (Admissible.zetaBound (Profile.capped sys) ≤ 14495514624)

structure Receipt (sys : System5) : Prop where
  prepared : Profile.prepared sys dynamicBounds = true
  circuits : sys.circuits.size ≤ 62
  length : Admissible.lenBound sys dynamicBounds ≤ 219
  constraint : constraintBound (Profile.capped sys) 5 ≤ 2904
  point : zetaBound (Profile.capped sys) ≤ 14495514624

theorem check_iff (sys : System5) : check sys = true ↔ Receipt sys := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,PinPrice.length_check_iff]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
    exact ⟨a,b,c,d,e⟩
  · intro h
    exact ⟨⟨⟨⟨h.prepared,h.circuits⟩,h.length⟩,h.constraint⟩,h.point⟩

variable {sys : System5}

theorem Receipt.coset (ok : Receipt sys) :
    cosetBound (Profile.capped sys) ≤ 2130303778816 := by
  have shape := ((Profile.prepared_iff ..).mp ok.prepared).1
  have degree : (Profile.schedule sys).maximum + sys.fri.logBlowup ≤ 32 := by
    rw [shape.1,Schedule.maximum_eq]
    exact Schedule.height_le _
  rw [← Admissible.cosetBound_eq,Admissible.cosetBound]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ok.circuits)
    (Nat.pow_le_pow_right (by decide : 0 < 2) degree)).trans_eq (by decide)

def limit : ℕ := 2559800537886

theorem Receipt.numerator (ok : Receipt sys) : tally sys dynamicBounds ≤ limit := by
  have len := ok.length
  have count := ok.constraint
  have point := ok.point
  have cosets := ok.coset
  have lookup : Admissible.rowItemBound dynamicBounds = 2^29+1 := rfl
  have scale : Admissible.lenBound (Profile.capped sys) dynamicBounds =
      Admissible.lenBound sys dynamicBounds := rfl
  simp only [tally,lookup,scale,Admissible.constraintBound_eq,Admissible.zetaBound_eq,
    Admissible.cosetBound_eq,show dynamicBounds.rows = 2^30 from rfl,limit]
  omega

def allowance : ℝ := 1220609/2^40

theorem tight {n : ℕ} (h : n ≤ limit) : coefficient n ≤ allowance := by
  calc
    _ ≤ coefficient limit := by unfold coefficient;gcongr
    _ ≤ allowance := by norm_num [coefficient,limit,allowance,Goldilocks.order]

theorem priced {b : BatchBounds} {Q N : ℕ} (fits : tally sys b ≤ limit)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    total sys b Q ≤ allowance * WireHash.share N :=
  (estimate cost cap).trans (mul_le_mul_of_nonneg_right (tight fits) (sq_nonneg _))

theorem bounded {Q N : ℕ} (checked : check sys = true)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    total sys dynamicBounds Q ≤ 1220609/2^40 * WireHash.share N :=
  priced ((check_iff sys).mp checked).numerator cost cap

end Cryptix.CertiAkita.V7.MainPrice
