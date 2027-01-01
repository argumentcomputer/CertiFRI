import CryptixProofs.CertiAkita.LinkCoinCallsCover
import CryptixProofs.CertiAkita.LinkCoinCallsBlocks

/-!
# Digest input budget for one linked transcript

Count both blocks per sign coordinate and all sixteen candidate
digests per field coordinate, including unused trials. The smaller
profile has half as many sign positions on each axis. Repeated inputs
are charged once in the support bound. These theorems price neither
multiple nonce attempts nor calls outside the link transcript.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin.Calls

open Cryptix.CertiFRI
open LinkDigest (Space)
open LinkPath (Hash)
open LinkWire (Transcript)

private theorem estimate (nv bytes inputs compressions : ℕ)
    (selected : nv = 30 ∨ nv = 32) (size : bytes ≤ 2^20)
    (count : inputs ≤ 131 + 4*2^(nv/2) + 17*nv)
    (cost : compressions ≤ (379+bytes)/128 + 272 + 4*2^(nv/2) + 17*nv) :
    inputs ≤ 262819 ∧ compressions ≤ 271154 ∧
      (nv = 30 → inputs ≤ 131713 ∧ compressions ≤ 140048) := by
  rcases selected with rfl | rfl
  · rw [show 2^(30/2) = (32768 : ℕ) by decide] at count cost
    omega
  · rw [show 2^(32/2) = (65536 : ℕ) by decide] at count cost
    omega

variable {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64}
  {t : Transcript}

theorem budget (h : Receipt H nv ctx root air wire t) :
    (support h).card ≤ 262819 ∧ work h ≤ 271154 ∧
      (nv = 30 → (support h).card ≤ 131713 ∧ work h ≤ 140048) :=
  estimate nv air.size _ _ h.selected h.airBound (card_le h) (work_le h)

theorem reachable (h : Receipt H nv ctx root air wire t) :
    ∃ xs : Finset Space, Covers h xs ∧ xs.card ≤ 262819 ∧
      (∑ a ∈ xs, blocks a) ≤ 271154 ∧
      (nv = 30 → xs.card ≤ 131713 ∧ (∑ a ∈ xs, blocks a) ≤ 140048) :=
  ⟨support h,covered h,budget h⟩

end Cryptix.CertiAkita.LinkCoin.Calls
