import CryptixProofs.CertiAkita.V7PinPriceDynamic

/-!
# Allocating the rest of the physical live-batch bound

Subtract the three actual prefix prices from the live allowance.
The dynamic check yields a simple lower bound on what remains.
The live-batch inequality is an explicit premise and must cover
the actual physical verifier including its prefix events.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PinPrice

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Index (dynamicBounds)
open WireHash (share LiveLimit InnerLimit Table)

def remaining (sys : System5) (b : BatchBounds) (Q N : ℕ) :=
  193/256 * share N - total sys b Q

variable {sys : System5} {b : BatchBounds} {Q N : ℕ} {r : ℝ}

theorem allocation_iff :
    total sys b Q + r ≤ 193/256 * share N ↔ r ≤ remaining sys b Q N := by
  rw [remaining,le_sub_iff_add_le',add_comm]

theorem allocate (h : r ≤ remaining sys b Q N) :
    total sys b Q + r ≤ 193/256 * share N := allocation_iff.mpr h

theorem generic_room (prepared : Profile.prepared sys b = true)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    48/256 * share N ≤ remaining sys b Q N := by
  unfold remaining
  linarith only [bounded prepared cost cap]

theorem dynamic_room (checked : lengthCheck sys 219 = true)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    (193/256 - 266/2^31) * share N ≤ remaining sys dynamicBounds Q N := by
  unfold remaining
  linarith only [dynamic219_checked checked cost cap]

theorem nonnegative (prepared : Profile.prepared sys b = true)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) : 0 ≤ remaining sys b Q N :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 48/256) (sq_nonneg _)).trans (generic_room prepared cost cap)

variable {extra : ℕ} {vk : Digest64} {outside : Table}

theorem live (room : r ≤ remaining sys b Q N)
    (covered : LiveLimit sys extra b vk outside Q (total sys b Q + r)) :
    LiveLimit sys extra b vk outside Q (193/256 * share N) :=
  fun U _ attempt A => (covered U attempt A).trans (allocate room)

theorem with_abort (cost : Q+101 ≤ N) (room : r ≤ remaining sys b Q N)
    (covered : LiveLimit sys extra b vk outside Q (total sys b Q + r)) :
    InnerLimit sys b vk extra outside Q (194/256 * share N) :=
  WireHash.with_abort sys extra b vk outside Q cost (live room covered)

end Cryptix.CertiAkita.V7.PinPrice
