import CryptixProofs.CertiAkita.V7MainPriceCheck

/-!
# Remaining physical live allowance after the five field draws

The remaining allowance deducts the actual linked and chain prices.
The numerical corollaries specialize to the checked one-shard gate.
The live event estimate still has to connect these prices and the
remaining terms to the physical verifier. No such implication is
assumed from the arithmetic gate alone.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.MainPrice

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Index (dynamicBounds)
open WireHash (share LiveLimit InnerLimit Table)

def remaining (sys : System5) (b : BatchBounds) (Q N : ℕ) :=
  193/256 * share N - total sys b Q

variable {sys : System5} {b : BatchBounds} {Q N : ℕ} {r : ℝ}

theorem remaining_eq :
    remaining sys b Q N = PinPrice.remaining sys b Q N -
      Qrom.Chain.price Q 5 (alphaRate sys) - Qrom.Chain.price Q 6 (zetaRate sys) := by
  rw [remaining,total,PinPrice.remaining,sub_add_eq_sub_sub,sub_add_eq_sub_sub]

theorem allocation_iff :
    total sys b Q + r ≤ 193/256 * share N ↔ r ≤ remaining sys b Q N := by
  rw [remaining,le_sub_iff_add_le',add_comm]

theorem allocate (h : r ≤ remaining sys b Q N) :
    total sys b Q + r ≤ 193/256 * share N := allocation_iff.mpr h

theorem room (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    (193/256 - coefficient (tally sys b)) * share N ≤ remaining sys b Q N := by
  unfold remaining
  linarith only [estimate (sys := sys) (b := b) cost cap]

theorem dynamic_room (checked : check sys = true)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    (193/256 - 1220609/2^40) * share N ≤ remaining sys dynamicBounds Q N := by
  unfold remaining
  linarith only [bounded checked cost cap]

theorem three_quarters (checked : check sys = true)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    3/4 * share N ≤ remaining sys dynamicBounds Q N :=
  le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    (dynamic_room checked cost cap)

variable {extra : ℕ} {vk : Digest64} {outside : Table}

theorem live (enough : r ≤ remaining sys b Q N)
    (covered : LiveLimit sys extra b vk outside Q (total sys b Q + r)) :
    LiveLimit sys extra b vk outside Q (193/256 * share N) :=
  fun U _ attempt A => (covered U attempt A).trans (allocate enough)

theorem with_abort (cost : Q+101 ≤ N) (enough : r ≤ remaining sys b Q N)
    (covered : LiveLimit sys extra b vk outside Q (total sys b Q + r)) :
    InnerLimit sys b vk extra outside Q (194/256 * share N) :=
  WireHash.with_abort sys extra b vk outside Q cost (live enough covered)

end Cryptix.CertiAkita.V7.MainPrice
