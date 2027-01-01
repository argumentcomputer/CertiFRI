import CryptixProofs.CertiAkita.QuadSuccessorProductReplay
import Cryptix.CertiAkita.QuadSuccessorTransport

/-!
# Wire budget after the single-opening reduction

Widths below are for the tested unsliced geometry and dense
degree-nine and degree-three messages. This is a bound on that
layout, not a general lower bound on an Akita proof.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Budget

open QuadRoot (Profile)

def dense (n : ℕ) := RangeSum.span .range n + RangeSum.span .square n

theorem dense_size (n : ℕ) : dense n = 328+392*n := by
  unfold dense RangeSum.span RangeSum.stride
  simp only [RangeSum.Phase.degree]
  omega

def count (a : Profile) (request : ℕ) :=
  request + extra a + dense (dimension a) + Fusion.size a

theorem initA :
    77620 + extra .nv32 + dense (dimension .nv32) = 88904 ∧
    count .nv32 77620 = 90912 ∧ 99999 - count .nv32 77620 = 9087 := by
  decide +kernel

theorem synthetic : count .nv30 68164 = 80992 := by decide +kernel

/-- Only the unsliced B image planes and D coordinate planes.
Response and binary digits would add to this number. -/
def nextImages (a : Profile) (planes : ℕ) := (4+2)*blocks a*256*planes

theorem next_width {n planes : ℕ} (full : QuadField.p ≤ 16^planes)
    (fits : nextImages .nv32 planes ≤ 2^n) : 25 ≤ n := by
  have minimum : 32 ≤ planes := by
    by_contra h
    have upper := Nat.pow_le_pow_right (by decide : 0 < 16) (show planes ≤ 31 by omega)
    exact (show 16^31 < QuadField.p by decide +kernel).not_ge (full.trans upper)
  by_contra h
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 24 by omega)
  have lo : nextImages .nv32 32 ≤ nextImages .nv32 planes := Nat.mul_le_mul_left _ minimum
  exact (show 2^24 < nextImages .nv32 32 by decide +kernel).not_ge (lo.trans (fits.trans upper))

theorem repeated_range_over_cap {n planes : ℕ} (full : QuadField.p ≤ 16^planes)
    (fits : nextImages .nv32 planes ≤ 2^n) :
    101040 ≤ count .nv32 77620 + dense n := by
  rw [initA.2.1,dense_size]
  have := next_width full fits
  omega

def repeated (n : ℕ) := 256 + (264 + 4*n) + dense n + (4+68*n+32)

/-- Even when the signed prefix fits the compact transport, repeating
the same costs would leave at most 332 bytes for the terminal proof. -/
theorem compact_room {n planes : ℕ} (full : QuadField.p ≤ 16^planes)
    (fits : nextImages .nv32 planes ≤ 2^n) :
    count .nv32 77620 - Transport.saved = 87183 ∧
    99667 ≤ count .nv32 77620 - Transport.saved + repeated n := by
  rw [initA.2.1,Transport.bytes.2.2,repeated,dense_size]
  have := next_width full fits
  omega

theorem over_if_26 {n : ℕ} (h : 26 ≤ n) :
    100000 ≤ count .nv32 77620 - Transport.saved + repeated n := by
  rw [initA.2.1,Transport.bytes.2.2,repeated,dense_size]
  omega

/-- The physical size of a single live sum-check query, counting
the four-byte work nonce but no grinding trials on the verifier. -/
theorem sum_blocks (q : RangeSum.Query) (ok : q.live) :
    LinkCoin.Calls.blocks (RangeSum.addr q ok) =
      (q.header.packet.size + extra q.header.profile + q.previous.size + 643 +
        32*q.stage.target.length + 32*q.cursor.point.length + 32*q.terms.length)/128 + 1 := by
  change ((LinkDigest.payload q.parts).size-1)/128+1 = _
  rw [RangeSum.payload_size _ ok]
  omega

theorem product_blocks (z : Fusion.KeyData) :
    LinkCoin.Calls.blocks (Fusion.addr z) =
      (z.prior.packet.bundle.packet.size + z.prior.packet.bundle.extension.size +
        z.prior.packet.proof.size + 276 + 32*z.point.length)/128 + 1 := by
  change ((LinkDigest.payload z.parts).size-1)/128+1 = _
  simp only [LinkDigest.payload,Fusion.KeyData.parts,Fusion.Prior.parts,List.foldl,
    LinkDigest.put_size,ByteArray.size_empty,coordinates_size,QuadField.encode_size,
    Fp128.le_size,List.length_map,QuadRoot.Packet.size]
  omega

end Cryptix.CertiAkita.QuadSuccessor.Radix16.Budget
