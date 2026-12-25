import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinnedMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt3JohnsonPinned133

/-!
# Tight `(3 / 4) / 2 ^ 133` Multi-Arity Pinned Soundness over `GoldilocksExt3` (EP1)

Tightens the variable-arity pinned batch verifier soundness for Endpoint 1
(`FriParams.compact400KBBalanced`: `logBlowup = 4`, `logFinalPolyLen = 8`, `maxLogArity = 3`,
`numQueries = 58`, `commitPowBits = 0`, `queryPowBits = 28`) over `GoldilocksExt3`
(`|Fp3Model| = Goldilocks.order ^ 3`) from `(3 / 4) / 2 ^ 128` to `(3 / 4) / 2 ^ 133`,
providing the exact `133`-bit round-by-round soundness error required for 64-bit QROM-Q1
post-quantum security over 32-byte `Digest` (`|Digest| = 2 ^ 256`).

Also provides the height- and challenge-guarded variable-arity opening state `pinPcsMultiH`
(mirroring `pinPcsBinH`), the `d ≥ D0` sharp-minimum-degree multi-arity Johnson profile
helper `rbrSound_pcsTensorMulti_johnson_log_of_profile_bits_minDeg`, and the decoded-key
fixed-trace 133-bit soundness machinery supporting arbitrary `sys.maxLogDegree` (including real
decoded EP1 keys with `sys.maxLogDegree = 28`).

## Agreement & Bounds

* Agreement `θ = 289 / 1024`, blowup `B = 16`:
  * Exact Johnson list size `(289 / 1024 - 1 / 16) / ((289 / 1024) ^ 2 - 1 / 16) < 14`, so
    `L = 13` (`Nat.choose 13 2 = 78`).
  * Query error `(289 / 1024) ^ 58 / 2 ^ 28 ≤ (3 / 4) / 2 ^ 133`.
  * Tier-2 logarithmic-scaling batching/folding bounds hold for `Hmax = 27` (`traceLogDeg ≤ 23`)
    and `Kmax = 14` (`Rmax = 8`, `Lmax = 45`, `LJ_ub = 10`), and using `d ≥ 256` from
    `logFinalPolyLen = 8` (`Lmax = 37`), all the way up to `Kmax = 32`.

## Contents

1. **Multi-arity PCS bound at `(3 / 4) / 2 ^ E` (including sharp `d ≥ D0` minimum-degree bound):**
   * `curveListCoeff_le_of_ratio_minDeg`
   * `rbrSound_pcsTensorMulti_johnson_log_of_profile_bits_minDeg`
   * `rbrSound_pcsTensorMulti_johnson_log_of_profile_133`
   * `rbrSound_pcsTensorMulti_compact400KBBalanced_289_133`
   * `rbrSound_pcsTensorMulti_compact400KBBalanced_289_133_k32`
2. **Pinned multi-arity shard PCS & full state `RbrSound` at `(3 / 4) / 2 ^ 133`:**
   * `div_card_le_133`, `roundErrJ_le_133`, `roundErrP_ep1_le_133`
   * `rbrSound_pcsTensorPMulti_compact400KBBalanced_289_133`
   * `rbrSound_sdoomedPinnedMulti_ep1_289_133`
3. **Classical ROM Multi-Arity Pinned Soundness at `(3 / 4) / 2 ^ 133`:**
   * `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133`
   * `soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133_digest32`
4. **Height/Challenge-Guarded `pinPcsMultiH` & Decoded-Key Soundness (Arbitrary `sys.maxLogDegree`):**
   * `pinPcsMultiH`, `pinPcsStep_multiH_of_pcs`, `pinPcsStep_multiH_ep1Balanced_289_133_k`,
     `pinPcsStep_multiH_ep1Balanced_289_133`
   * `sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH`, `sdoomedPinnedFamMultiH`,
     `keyedFamily_sdoomedPinnedFamMultiH`
   * `verifyBatchPinnedMultiPrunedSpongeJ_good_maxLogDeg`,
     `soundness_pinnedFixed_multi_133_sq`, `pinningOk_of_133`,
     `soundness_pinnedFixed_ep1Balanced_289_133_sq`
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

/-! ## 1. Multi-Arity PCS Bound at `(3 / 4) / 2 ^ E` (`θ = 289 / 1024`, `Hmax = 27`) -/

section MultiPcs133

/-- Sharp minimum-degree (`D0 ≤ d`, `2 ≤ D0`) uniform linear-in-`d` bound on
`CurveListCAProof.curveListCoeff (B * d) d A` when `A = ⌈(p / q) * (B * d)⌉₊` lies above the
Johnson threshold `q ^ 2 < B * p ^ 2`. Taking `D0 = 2 ^ logFinalPolyLen` (e.g. `D0 = 256` for
Endpoint 1 `logFinalPolyLen = 8`) eliminates the `d = 2` factor-of-`2` slack in `gsDegY`. -/
theorem curveListCoeff_le_of_ratio_minDeg {n d A B D0 p q Rmax Lmax : ℕ}
    (hD0 : 2 ≤ D0) (hd : D0 ≤ d) (hB : 2 ≤ B) (hn : n = B * d) (hq : 0 < q)
    (hgap : q ^ 2 < B * p ^ 2)
    (hA_lo : p * n ≤ q * A) (hA_hi : q * (A - 1) < p * n) (hA_le : A ≤ n) (hA_pos : 1 ≤ A)
    (hR : (2 * q ^ 2) / (B * p ^ 2 - q ^ 2) + 1 ≤ Rmax)
    (hL : ((D0 - 1) * (2 * D0 * q ^ 2 * p * B + 2 * q ^ 3) +
        D0 ^ 2 * (B * p ^ 2 - q ^ 2) * p * B) /
      ((D0 - 1) * D0 * (B * p ^ 2 - q ^ 2) * q) ≤ Lmax) :
    CurveListCAProof.curveListCoeff n d A ≤ curveListRatioBound B Rmax Lmax * d := by
  have hd2 : 2 ≤ d := hD0.trans hd
  have hd0 : d ≠ 0 := by omega
  have hd1 : d ≠ 1 := by omega
  have hd_pos : 0 < d := by omega
  have hn_pos : 0 < n := by rw [hn]; positivity
  unfold CurveListCAProof.curveListCoeff curveListRatioBound
  rw [ite_eq_right hd0, ite_eq_right hd1]
  set Δ := B * p ^ 2 - q ^ 2 with hΔ_def
  have hΔ_pos : 0 < Δ := Nat.sub_pos_of_lt hgap
  have hden_lb : Δ * d * n ≤ q ^ 2 * (A ^ 2 - n * (d - 1)) := by
    have hsq : p ^ 2 * n ^ 2 ≤ q ^ 2 * A ^ 2 := by
      calc p ^ 2 * n ^ 2 = (p * n) ^ 2 := by ring
        _ ≤ (q * A) ^ 2 := Nat.pow_le_pow_left hA_lo 2
        _ = q ^ 2 * A ^ 2 := by ring
    have hpn2 : p ^ 2 * n ^ 2 = B * p ^ 2 * d * n := by rw [hn]; ring
    have hnd1 : q ^ 2 * (n * (d - 1)) ≤ q ^ 2 * d * n := by
      calc q ^ 2 * (n * (d - 1)) = q ^ 2 * (d - 1) * n := by ring
        _ ≤ q ^ 2 * d * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_left (q ^ 2) (Nat.sub_le d 1))
    have hadd : Δ * d * n + q ^ 2 * (n * (d - 1)) ≤ q ^ 2 * A ^ 2 := by
      have hsum : Δ * d * n + q ^ 2 * d * n = B * p ^ 2 * d * n := by
        have h1 : Δ + q ^ 2 = B * p ^ 2 := Nat.sub_add_cancel (le_of_lt hgap)
        calc Δ * d * n + q ^ 2 * d * n = (Δ + q ^ 2) * d * n := by ring
          _ = B * p ^ 2 * d * n := by rw [h1]
      calc Δ * d * n + q ^ 2 * (n * (d - 1))
          ≤ Δ * d * n + q ^ 2 * d * n := Nat.add_le_add_left hnd1 _
        _ = B * p ^ 2 * d * n := hsum
        _ = p ^ 2 * n ^ 2 := hpn2.symm
        _ ≤ q ^ 2 * A ^ 2 := hsq
    rw [Nat.mul_sub_left_distrib]
    exact Nat.le_sub_of_add_le hadd
  set r0 := (2 * (d - 1) * n) / (A ^ 2 - n * (d - 1))
  have hr0_mul : r0 * Δ * d ≤ 2 * q ^ 2 * (d - 1) := by
    have h1 : r0 * (A ^ 2 - n * (d - 1)) ≤ 2 * (d - 1) * n := Nat.div_mul_le_self _ _
    have h2 : (r0 * Δ * d) * n ≤ (2 * q ^ 2 * (d - 1)) * n := by
      calc (r0 * Δ * d) * n = r0 * (Δ * d * n) := by ring
        _ ≤ r0 * (q ^ 2 * (A ^ 2 - n * (d - 1))) := Nat.mul_le_mul_left r0 hden_lb
        _ = q ^ 2 * (r0 * (A ^ 2 - n * (d - 1))) := by ring
        _ ≤ q ^ 2 * (2 * (d - 1) * n) := Nat.mul_le_mul_left (q ^ 2) h1
        _ = (2 * q ^ 2 * (d - 1)) * n := by ring
    exact Nat.le_of_mul_le_mul_right h2 hn_pos
  have hr_le : CurveListCAProof.gsMult n d A ≤ Rmax := by
    have hr0_le : r0 * Δ ≤ 2 * q ^ 2 := by
      have h1 : (r0 * Δ) * d ≤ (2 * q ^ 2) * d :=
        hr0_mul.trans (Nat.mul_le_mul_left (2 * q ^ 2) (Nat.sub_le d 1))
      exact Nat.le_of_mul_le_mul_right h1 hd_pos
    have hr0_div : r0 ≤ (2 * q ^ 2) / Δ := (Nat.le_div_iff_mul_le hΔ_pos).mpr hr0_le
    show r0 + 1 ≤ Rmax
    omega
  have hL_le : CurveListCAProof.gsDegY n d A ≤ Lmax := by
    have hqA_le : q * A ≤ p * B * d + q := by
      have h1 : q * A = q * (A - 1) + q := by
        calc q * A = q * ((A - 1) + 1) := by rw [Nat.sub_add_cancel hA_pos]
          _ = q * (A - 1) + q := by ring
      rw [h1, hn] at *
      have h2 : q * (A - 1) ≤ p * (B * d) := le_of_lt hA_hi
      calc q * (A - 1) + q ≤ p * (B * d) + q := Nat.add_le_add_right h2 q
        _ = p * B * d + q := by ring
    have hpart1 : D0 * (r0 * Δ * q * A) ≤ (2 * D0 * q ^ 2 * p * B + 2 * q ^ 3) * (d - 1) := by
      have h1 : (D0 * (r0 * Δ * q * A)) * d ≤
          (2 * D0 * q ^ 2 * p * B + 2 * q ^ 3) * (d - 1) * d := by
        have h2q : D0 * (2 * q ^ 2 * (d - 1) * q) ≤ 2 * q ^ 3 * (d - 1) * d := by
          calc D0 * (2 * q ^ 2 * (d - 1) * q) = (2 * q ^ 3 * (d - 1)) * D0 := by ring
            _ ≤ (2 * q ^ 3 * (d - 1)) * d := Nat.mul_le_mul_left _ hd
        calc (D0 * (r0 * Δ * q * A)) * d = D0 * ((r0 * Δ * d) * (q * A)) := by ring
          _ ≤ D0 * ((2 * q ^ 2 * (d - 1)) * (p * B * d + q)) :=
              Nat.mul_le_mul_left D0 (Nat.mul_le_mul hr0_mul hqA_le)
          _ = 2 * D0 * q ^ 2 * p * B * (d - 1) * d + D0 * (2 * q ^ 2 * (d - 1) * q) := by ring
          _ ≤ 2 * D0 * q ^ 2 * p * B * (d - 1) * d + 2 * q ^ 3 * (d - 1) * d :=
              Nat.add_le_add_left h2q _
          _ = (2 * D0 * q ^ 2 * p * B + 2 * q ^ 3) * (d - 1) * d := by ring
      exact Nat.le_of_mul_le_mul_right h1 hd_pos
    have hpart2 : (D0 - 1) * (Δ * q * (A - 1)) ≤ D0 * Δ * p * B * (d - 1) := by
      have hd_ratio : (D0 - 1) * d ≤ D0 * (d - 1) := by
        zify [show 1 ≤ D0 by omega, show 1 ≤ d by omega]
        nlinarith
      have h1 : q * (A - 1) ≤ p * B * d := by
        rw [hn] at hA_hi
        calc q * (A - 1) ≤ p * (B * d) := le_of_lt hA_hi
          _ = p * B * d := by ring
      calc (D0 - 1) * (Δ * q * (A - 1))
          = (D0 - 1) * (Δ * (q * (A - 1))) := by ring
        _ ≤ (D0 - 1) * (Δ * (p * B * d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left Δ h1)
        _ = (Δ * p * B) * ((D0 - 1) * d) := by ring
        _ ≤ (Δ * p * B) * (D0 * (d - 1)) := Nat.mul_le_mul_left _ hd_ratio
        _ = D0 * Δ * p * B * (d - 1) := by ring
    have hDX_eq : CurveListCAProof.gsDegX n d A = r0 * A + (A - 1) := by
      unfold CurveListCAProof.gsDegX CurveListCAProof.gsMult
      show (r0 + 1) * A - 1 = r0 * A + (A - 1)
      rw [Nat.add_mul, one_mul, Nat.add_sub_assoc hA_pos]
    have hDX_mul : ((D0 - 1) * D0 * Δ * q) * CurveListCAProof.gsDegX n d A ≤
        ((D0 - 1) * (2 * D0 * q ^ 2 * p * B + 2 * q ^ 3) + D0 ^ 2 * Δ * p * B) * (d - 1) := by
      rw [hDX_eq]
      calc ((D0 - 1) * D0 * Δ * q) * (r0 * A + (A - 1))
          = (D0 - 1) * (D0 * (r0 * Δ * q * A)) + D0 * ((D0 - 1) * (Δ * q * (A - 1))) := by ring
        _ ≤ (D0 - 1) * ((2 * D0 * q ^ 2 * p * B + 2 * q ^ 3) * (d - 1)) +
              D0 * (D0 * Δ * p * B * (d - 1)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hpart1) (Nat.mul_le_mul_left _ hpart2)
        _ = ((D0 - 1) * (2 * D0 * q ^ 2 * p * B + 2 * q ^ 3) + D0 ^ 2 * Δ * p * B) * (d - 1) := by
            ring
    have hLY_eq : CurveListCAProof.gsDegY n d A = CurveListCAProof.gsDegX n d A / (d - 1) := by
      unfold CurveListCAProof.gsDegY
      rw [ite_eq_right (by omega)]
    have hLY_mul : CurveListCAProof.gsDegY n d A * ((D0 - 1) * D0 * Δ * q) ≤
        (D0 - 1) * (2 * D0 * q ^ 2 * p * B + 2 * q ^ 3) + D0 ^ 2 * Δ * p * B := by
      have h1 : (CurveListCAProof.gsDegY n d A * ((D0 - 1) * D0 * Δ * q)) * (d - 1) ≤
          ((D0 - 1) * (2 * D0 * q ^ 2 * p * B + 2 * q ^ 3) + D0 ^ 2 * Δ * p * B) * (d - 1) := by
        have hdiv : CurveListCAProof.gsDegY n d A * (d - 1) ≤ CurveListCAProof.gsDegX n d A := by
          rw [hLY_eq]; exact Nat.div_mul_le_self _ _
        calc (CurveListCAProof.gsDegY n d A * ((D0 - 1) * D0 * Δ * q)) * (d - 1)
            = ((D0 - 1) * D0 * Δ * q) * (CurveListCAProof.gsDegY n d A * (d - 1)) := by ring
          _ ≤ ((D0 - 1) * D0 * Δ * q) * CurveListCAProof.gsDegX n d A := Nat.mul_le_mul_left _ hdiv
          _ ≤ ((D0 - 1) * (2 * D0 * q ^ 2 * p * B + 2 * q ^ 3) + D0 ^ 2 * Δ * p * B) * (d - 1) :=
              hDX_mul
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    have hden_pos : 0 < (D0 - 1) * D0 * Δ * q := by
      have hD0m : 0 < D0 - 1 := by omega
      have hD0p : 0 < D0 := by omega
      positivity
    exact ((Nat.le_div_iff_mul_le hden_pos).mpr hLY_mul).trans hL
  set r := CurveListCAProof.gsMult n d A
  set D_X := CurveListCAProof.gsDegX n d A
  set L_Y := CurveListCAProof.gsDegY n d A
  set D_Z1 := (r + 1) * L_Y
  set Zmax := (Rmax + 1) * Lmax
  have hDZ1_le : D_Z1 ≤ Zmax :=
    Nat.mul_le_mul (Nat.add_le_add_right hr_le 1) hL_le
  have hDX_le : D_X ≤ Rmax * B * d := by
    have h1 : D_X ≤ r * A := Nat.sub_le _ 1
    calc D_X ≤ r * A := h1
      _ ≤ Rmax * n := Nat.mul_le_mul hr_le hA_le
      _ = Rmax * B * d := by rw [hn]; ring
  have hterm1 : (2 * L_Y + 1) * D_X ≤ ((2 * Lmax + 1) * Rmax * B) * d := by
    calc (2 * L_Y + 1) * D_X ≤ (2 * Lmax + 1) * (Rmax * B * d) :=
          Nat.mul_le_mul (by omega) hDX_le
      _ = ((2 * Lmax + 1) * Rmax * B) * d := by ring
  have hB3_le : ((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1 ≤
      (((Lmax ^ 2 + 4 * Lmax + 4) + 2 * Lmax * (Lmax ^ 2 + 4 * Lmax + 1)) * Zmax) * d := by
    have hq1 : L_Y ^ 2 + 4 * L_Y + 4 ≤ (Lmax ^ 2 + 4 * Lmax + 4) * d := by
      have hsq : L_Y ^ 2 ≤ Lmax ^ 2 := Nat.pow_le_pow_left hL_le 2
      have hle : L_Y ^ 2 + 4 * L_Y + 4 ≤ Lmax ^ 2 + 4 * Lmax + 4 := by omega
      exact hle.trans (Nat.le_mul_of_pos_right _ hd_pos)
    have hq2 : 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1) ≤
        2 * Lmax * (Lmax ^ 2 + 4 * Lmax + 1) * d := by
      have hsq : L_Y ^ 2 ≤ Lmax ^ 2 := Nat.pow_le_pow_left hL_le 2
      have hm1 : 2 * L_Y * (L_Y ^ 2 + 4 * L_Y + 1) ≤ 2 * Lmax * (Lmax ^ 2 + 4 * Lmax + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      calc 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)
          = (2 * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * d := by ring
        _ ≤ (2 * Lmax * (Lmax ^ 2 + 4 * Lmax + 1)) * d := Nat.mul_le_mul_right d hm1
    calc ((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1
        ≤ ((Lmax ^ 2 + 4 * Lmax + 4) * d + 2 * Lmax * (Lmax ^ 2 + 4 * Lmax + 1) * d) * Zmax :=
          Nat.mul_le_mul (Nat.add_le_add hq1 hq2) hDZ1_le
      _ = (((Lmax ^ 2 + 4 * Lmax + 4) + 2 * Lmax * (Lmax ^ 2 + 4 * Lmax + 1)) * Zmax) * d := by ring
  have hB4_le : (4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y) ≤
      ((4 * Lmax + 2) * Zmax + B * (Zmax + Lmax)) * d := by
    have h1 : (4 * L_Y + 2) * D_Z1 ≤ ((4 * Lmax + 2) * Zmax) * d :=
      (Nat.mul_le_mul (by omega) hDZ1_le).trans (Nat.le_mul_of_pos_right _ hd_pos)
    have h2 : n * (D_Z1 + L_Y) ≤ (B * (Zmax + Lmax)) * d := by
      rw [hn]
      calc B * d * (D_Z1 + L_Y) = (B * (D_Z1 + L_Y)) * d := by ring
        _ ≤ (B * (Zmax + Lmax)) * d :=
          Nat.mul_le_mul_right d (Nat.mul_le_mul_left B (Nat.add_le_add hDZ1_le hL_le))
    calc (4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y)
        ≤ ((4 * Lmax + 2) * Zmax) * d + (B * (Zmax + Lmax)) * d := Nat.add_le_add h1 h2
      _ = ((4 * Lmax + 2) * Zmax + B * (Zmax + Lmax)) * d := by ring
  have hterm2 : 2 * D_Z1 + L_Y * max
      (((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1)
      ((4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y)) ≤
      (2 * Zmax + Lmax * max
        (((Lmax ^ 2 + 4 * Lmax + 4) + 2 * Lmax * (Lmax ^ 2 + 4 * Lmax + 1)) * Zmax)
        ((4 * Lmax + 2) * Zmax + B * (Zmax + Lmax))) * d := by
    have h2Z : 2 * D_Z1 ≤ (2 * Zmax) * d :=
      (Nat.mul_le_mul_left 2 hDZ1_le).trans (Nat.le_mul_of_pos_right _ hd_pos)
    have hmax_le : max
        (((L_Y ^ 2 + 4 * L_Y + 4) + 2 * d * L_Y * (L_Y ^ 2 + 4 * L_Y + 1)) * D_Z1)
        ((4 * L_Y + 2) * D_Z1 + n * (D_Z1 + L_Y)) ≤
        max (((Lmax ^ 2 + 4 * Lmax + 4) + 2 * Lmax * (Lmax ^ 2 + 4 * Lmax + 1)) * Zmax)
          ((4 * Lmax + 2) * Zmax + B * (Zmax + Lmax)) * d := by
      rw [max_le_iff]
      exact ⟨hB3_le.trans (Nat.mul_le_mul_right d (le_max_left _ _)),
        hB4_le.trans (Nat.mul_le_mul_right d (le_max_right _ _))⟩
    calc 2 * D_Z1 + L_Y * max _ _
        ≤ (2 * Zmax) * d + Lmax * (max _ _ * d) :=
          Nat.add_le_add h2Z (Nat.mul_le_mul hL_le hmax_le)
      _ = (2 * Zmax + Lmax * max _ _) * d := by ring
  refine max_le ?_ ?_
  · exact hterm1.trans (Nat.mul_le_mul_right d
      ((le_max_left _ _).trans (le_max_right _ _)))
  · exact hterm2.trans (Nat.mul_le_mul_right d
      ((le_max_right _ _).trans (le_max_right _ _)))

/-- Profile-driven Tier-2 `E`-bit Johnson `RbrSound` for multi-arity tensor FRI over `Fp3Model`
(`εmax = (3 / 4) / 2 ^ E`), exploiting the minimum degree `D0 ≤ 2 ^ params.logFinalPolyLen`
(`2 ≤ D0`) for sharp Guruswami–Sudan `Lmax` bounds. -/
theorem rbrSound_pcsTensorMulti_johnson_log_of_profile_bits_minDeg
    (E lb D0 p q Rmax Lmax LJ_ub Hmax Kmax : ℕ)
    (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (hbl : params.logBlowup = lb) (hlb : 1 ≤ lb)
    (hD0 : 2 ≤ D0) (hD0_le : D0 ≤ 2 ^ params.logFinalPolyLen)
    (hmax : logMaxHeight params.logBlowup shape ≤ Hmax) (hmax32 : Hmax ≤ 32)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + params.logFinalHeight = logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ Kmax)
    (hKpos : 1 ≤ Kmax)
    (hq : ((p : ℝ) / q) ^ params.numQueries / 2 ^ params.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ E)
    (hq_pos : 0 < q) (hpq : p ≤ q) (hgap_nat : q ^ 2 < 2 ^ lb * p ^ 2)
    (hR : (2 * q ^ 2) / (2 ^ lb * p ^ 2 - q ^ 2) + 1 ≤ Rmax)
    (hL : ((D0 - 1) * (2 * D0 * q ^ 2 * p * 2 ^ lb + 2 * q ^ 3) +
        D0 ^ 2 * (2 ^ lb * p ^ 2 - q ^ 2) * p * 2 ^ lb) /
      ((D0 - 1) * D0 * (2 ^ lb * p ^ 2 - q ^ 2) * q) ≤ Lmax)
    (hLJ : (((p : ℝ) / q - (1 / 2 : ℝ) ^ lb) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ lb)) * (1 - (p : ℝ) / q) ≤ LJ_ub)
    (hKM_exact : (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (LJ_ub + 1)) *
      2 ^ (Hmax + Kmax) ≤ 2 ^ lb * Goldilocks.order ^ 3)
    (hα_exact : 4 * 2 ^ E * Kmax *
      (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (2 * LJ_ub)) * 2 ^ Hmax ≤
      3 * 2 ^ lb * Goldilocks.order ^ 3) :
    let wf := goldilocksExt3_wellFormed params shape (hmax.trans hmax32)
    let hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel params shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti params arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift (tensorCoordMulti params shape arities)
          ((p : ℝ) / q) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ E) := by
  intro wf hsum P
  set H := logMaxHeight params.logBlowup shape
  set B : ℕ := 2 ^ lb
  have hB2 : 2 ≤ B := calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ lb := Nat.pow_le_pow_right two_pos hlb
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have hq2_pos : 0 < q ^ 2 := pow_pos hq_pos 2
    simp at hgap_nat
  have hθ0 : (0 : ℝ) < (p : ℝ) / q := div_pos (Nat.cast_pos.mpr hp_pos) (Nat.cast_pos.mpr hq_pos)
  have hθ1 : (p : ℝ) / q ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hq_pos)]
    exact_mod_cast hpq
  have hgap : (1 / 2 : ℝ) ^ params.logBlowup < ((p : ℝ) / q) ^ 2 := by
    rw [hbl, div_pow, one_pow, div_pow]
    have hgap_r : ((q : ℝ) ^ 2) < (2 : ℝ) ^ lb * (p : ℝ) ^ 2 := by exact_mod_cast hgap_nat
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm ((p : ℝ) ^ 2)]
    exact hgap_r
  set Cd := curveListRatioBound B Rmax Lmax
  set cT : ℝ := ((Cd : ℝ) / (B : ℝ)) * (2 : ℝ) ^ H
  have hcT0 : 0 ≤ cT := by positivity
  have hcoeff_level : ∀ (c k : ℕ), c ≤ arities.sum → 2 ≤ k →
      CurveListCAProof.curveListThreshold (2 ^ (H - c))
        (2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - c)⌉₊ k ≤
      (k - 1) * (Cd * (2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen)) := by
    intro c k hc hk2
    set nc : ℕ := 2 ^ (H - c)
    set dc : ℕ := 2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen
    set Ac : ℕ := ⌈((p : ℝ) / q) * (nc : ℝ)⌉₊
    have hH_eq : H = arities.sum + lb + params.logFinalPolyLen := by
      unfold FriParams.logFinalHeight at hsum_eq; rw [hbl] at hsum_eq; omega
    have hnc_eq : nc = B * dc := by
      dsimp only [nc, dc, B]; rw [← pow_add, ← pow_add]; congr 1; omega
    have hdc_D0 : D0 ≤ dc := by
      calc D0 ≤ 2 ^ params.logFinalPolyLen := hD0_le
        _ = 1 * 2 ^ params.logFinalPolyLen := (one_mul _).symm
        _ ≤ 2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen :=
            Nat.mul_le_mul_right _ (Nat.one_le_pow _ 2 two_pos)
    have hnc_pos : 0 < nc := pow_pos two_pos _
    have hprod_pos : (0 : ℝ) < ((p : ℝ) / q) * (nc : ℝ) :=
      mul_pos hθ0 (Nat.cast_pos.mpr hnc_pos)
    have hAc_pos : 1 ≤ Ac := Nat.ceil_pos.mpr hprod_pos
    have hAc_le : Ac ≤ nc := by
      apply Nat.ceil_le.mpr
      calc ((p : ℝ) / q) * (nc : ℝ) ≤ 1 * (nc : ℝ) :=
            mul_le_mul_of_nonneg_right hθ1 (Nat.cast_nonneg _)
        _ = (nc : ℝ) := one_mul _
    have hAc_lo : p * nc ≤ q * Ac := by
      have h1 : ((p : ℝ) / q) * (nc : ℝ) ≤ (Ac : ℝ) := Nat.le_ceil _
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (p : ℝ) * (nc : ℝ) ≤ (q : ℝ) * (Ac : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hq_r.le
        field_simp [hq_r.ne'] at this; linarith
      exact_mod_cast h2
    have hAc_hi : q * (Ac - 1) < p * nc := by
      have h1 : (Ac : ℝ) < ((p : ℝ) / q) * (nc : ℝ) + 1 := Nat.ceil_lt_add_one hprod_pos.le
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (q : ℝ) * ((Ac - 1 : ℕ) : ℝ) < (p : ℝ) * (nc : ℝ) := by
        rw [Nat.cast_sub hAc_pos, Nat.cast_one]
        have hsub : (Ac : ℝ) - 1 < ((p : ℝ) / q) * (nc : ℝ) := by linarith
        have := mul_lt_mul_of_pos_left hsub hq_r
        field_simp [hq_r.ne'] at this; linarith
      exact_mod_cast h2
    have hnat1 := CurveListCAProof.curveListThreshold_le_mul_coeff nc dc Ac k hk2
    have hnat2 := curveListCoeff_le_of_ratio_minDeg hD0 hdc_D0 hB2 hnc_eq hq_pos hgap_nat
      hAc_lo hAc_hi hAc_le hAc_pos hR hL
    have hnc_cast : ((nc : ℕ) : ℝ) = (2 : ℝ) ^ (H - c) := by dsimp only [nc]; push_cast; rfl
    rw [← hnc_cast]
    exact hnat1.trans (Nat.mul_le_mul_left (k - 1) hnat2)
  have hT_batch : ∀ j ≤ arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℝ) ≤ cT := by
    intro j _
    have hc : cumLogArity arities j ≤ arities.sum := cumLogArity_le_sum arities j
    have hnat := hcoeff_level (cumLogArity arities j) 2 hc le_rfl
    have hdj_le : B * (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen) ≤
        2 ^ H := by
      have hH_eq : H = arities.sum + lb + params.logFinalPolyLen := by
        unfold FriParams.logFinalHeight at hsum_eq; rw [hbl] at hsum_eq; omega
      dsimp only [B]; rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) := by
      simpa only [Nat.reduceSub, one_mul, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hBdj : (B : ℝ) *
        ((2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) ≤
        (2 : ℝ) ^ H := by exact_mod_cast hdj_le
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    refine hcast.trans ?_
    dsimp only [cT]
    rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
    calc (Cd : ℝ) * _ * (B : ℝ) = (Cd : ℝ) * ((B : ℝ) * _) := by ring
      _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
  have hT_fold : ∀ i < arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) : ℝ) ≤ cT := by
    intro i hi
    have hc1 : cumLogArity arities (i + 1) ≤ arities.sum := cumLogArity_le_sum arities (i + 1)
    have h2le : 2 ≤ 2 ^ arities.getD i 1 + 1 := by
      have : 1 ≤ 2 ^ arities.getD i 1 := Nat.one_le_pow _ 2 two_pos; omega
    have hnat := hcoeff_level (cumLogArity arities (i + 1)) (2 ^ arities.getD i 1 + 1) hc1 h2le
    have hcum_s : cumLogArity arities (i + 1) = cumLogArity arities i + arities.getD i 1 := by
      have hs := P.cum_succ hi
      simpa only [P, modelParamsMulti, Compiled.MultiParams.cum, Compiled.MultiParams.logArity,
        List.getD_eq_getElem _ _ hi] using hs
    have hmd : 2 ^ arities.getD i 1 *
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen) =
        2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    have hdj_le : B * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen) ≤
        2 ^ H := by
      have hH_eq : H = arities.sum + lb + params.logFinalPolyLen := by
        unfold FriParams.logFinalHeight at hsum_eq; rw [hbl] at hsum_eq; omega
      dsimp only [B]; rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hnat' : CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) ≤
        Cd * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen) := by
      rw [Nat.add_sub_cancel] at hnat
      calc _ ≤ 2 ^ arities.getD i 1 *
              (Cd * (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)) :=
            hnat
        _ = Cd * (2 ^ arities.getD i 1 *
              (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)) := by
            ring
        _ = Cd * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen) := by
            rw [hmd]
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) := by
      exact_mod_cast hnat'
    have hBdj : (B : ℝ) *
        ((2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) ≤
        (2 : ℝ) ^ H := by exact_mod_cast hdj_le
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    refine hcast.trans ?_
    dsimp only [cT]
    rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
    calc (Cd : ℝ) * _ * (B : ℝ) = (Cd : ℝ) * ((B : ℝ) * _) := by ring
      _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hord_pos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    have : 0 < Goldilocks.order := by unfold Goldilocks.order; decide
    positivity
  have hLJ' : (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
      (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤ (LJ_ub : ℝ) * (2 : ℝ) ^ H := by
    rw [hbl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLJ (by positivity)
  have h2H : (2 : ℝ) ^ H ≤ (2 : ℝ) ^ Hmax := by
    exact_mod_cast Nat.pow_le_pow_right two_pos hmax
  have hKM : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1) *
    (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
    (Goldilocks.order : ℝ) ^ 3 := by
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ Hmax := by exact_mod_cast Nat.one_le_pow Hmax 2 two_pos
    have hpowK : (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
        (2 : ℝ) ^ Kmax := by exact_mod_cast Nat.pow_le_pow_right two_pos hk
    have hbase_nn : 0 ≤ ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one))) hBpos.le
    have hsum1 : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1 ≤
        (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
      have hdiv : ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ) =
          (Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ) + 1 := by field_simp [hBpos.ne']; ring
      have hsumH : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1 ≤
          ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ H + 1 := by
        dsimp only [cT]; linarith
      have hmulH : ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ H ≤
          ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ Hmax :=
        mul_le_mul_of_nonneg_left h2H
          (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le) (Nat.cast_nonneg _))
      rw [hdiv]
      linarith
    have hprod1 : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1) *
        (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
        (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ (Hmax + Kmax) := by
      calc _ ≤ ((((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ Hmax) *
            (2 : ℝ) ^ Kmax :=
            mul_le_mul hsum1 hpowK (by positivity) (mul_nonneg hbase_nn (by positivity))
        _ = (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ (Hmax + Kmax) := by
            rw [mul_assoc, pow_add]
    refine hprod1.trans ?_
    have hKM_r : ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) * (2 : ℝ) ^ (Hmax + Kmax) ≤
        (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hKM_exact
    rw [div_mul_eq_mul_div, div_le_iff₀ hBpos, mul_comm ((Goldilocks.order : ℝ) ^ 3)]
    exact hKM_r
  have hα_frac : (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) /
      ((Goldilocks.order : ℝ) ^ 3) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ E := by
    rw [div_le_div_iff₀ hord_pos (by positivity)]
    have hα_r : (4 : ℝ) * (2 : ℝ) ^ E * (Kmax : ℝ) *
        ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) * (2 : ℝ) ^ Hmax ≤
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hα_exact
    have hmul : (4 * (B : ℝ)) *
        ((Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) *
          (2 : ℝ) ^ E) =
        4 * (2 : ℝ) ^ E * (Kmax : ℝ) * ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) *
          (2 : ℝ) ^ Hmax := by
      field_simp [hBpos.ne']
    have hrhs : (4 * (B : ℝ)) * ((3 / 4 : ℝ) * (Goldilocks.order : ℝ) ^ 3) =
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by ring
    exact le_of_mul_le_mul_left (by rw [hmul, hrhs]; exact hα_r) (by positivity)
  have hcoeff_nn : 0 ≤ (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax :=
    mul_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
      hBpos.le) (by positivity)
  have hεα : ((tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
      (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 3 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ E := by
    have hcomb2 : cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
      have hdiv : ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ) =
          (Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ) := by field_simp [hBpos.ne']
      have h2LJ : 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤ 2 * (LJ_ub : ℝ) * (2 : ℝ) ^ H := by
        rw [mul_assoc]; linarith
      have h1 : cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
          ((Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ)) * (2 : ℝ) ^ H := by
        dsimp only [cT]; linarith
      rw [hdiv]
      exact h1.trans (mul_le_mul_of_nonneg_left h2H
        (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le)
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
    have hk_r : ((tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) ≤
        (Kmax : ℝ) := by exact_mod_cast hk
    have hnum : ((tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
        (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) ≤
        (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) := by
      calc _ ≤ ((tensorNumChallenges (maxWidth shape) +
              tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
            ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) :=
            mul_le_mul_of_nonneg_left hcomb2 (Nat.cast_nonneg _)
        _ ≤ (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) :=
            mul_le_mul_of_nonneg_right hk_r hcoeff_nn
    exact (div_le_div_of_nonneg_right hnum hord_pos.le).trans hα_frac
  have hεβ : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 3 / 2 ^ params.commitPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ E := by
    have hLJ_nn : 0 ≤ (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) := by
      have hnum_nn : 0 ≤ (p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup := by
        have h1 : ((p : ℝ) / q) ^ 2 ≤ (p : ℝ) / q := by nlinarith
        linarith
      have hden_pos : 0 < ((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup := sub_pos.mpr hgap
      have h1m : 0 ≤ 1 - (p : ℝ) / q := sub_nonneg.mpr hθ1
      positivity
    have hK1 : (1 : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast hKpos
    have hnum : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
        (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) := by
      have hdiv : ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ) =
          (Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ) := by field_simp [hBpos.ne']
      have h1 : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
          ((Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ)) * (2 : ℝ) ^ H := by
        have hLJ_nn2 : (0 : ℝ) ≤ (LJ_ub : ℝ) * (2 : ℝ) ^ H :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
        dsimp only [cT]; linarith
      have h2 : ((Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ)) * (2 : ℝ) ^ H ≤
          (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
        rw [hdiv]
        exact mul_le_mul_of_nonneg_left h2H
          (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le)
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      calc _ ≤ (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax :=
            h1.trans h2
        _ = 1 * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) := by
            rw [one_mul]
        _ ≤ (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) :=
            mul_le_mul_of_nonneg_right hK1 hcoeff_nn
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ params.commitPowBits := by
      exact_mod_cast Nat.one_le_pow params.commitPowBits 2 two_pos
    exact (div_le_self (div_nonneg (by linarith) hord_pos.le) hpow1).trans
      ((div_le_div_of_nonneg_right hnum hord_pos.le).trans hα_frac)
  exact rbrSound_pcsTensorMulti_johnson_log params shape arities (hmax.trans hmax32) hpos
    hsum_eq hθ0 hθ1 hgap hcT0 hT_batch hT_fold hKM hεα hεβ hq

/-- Profile-driven Tier-2 `133`-bit Johnson `RbrSound` for multi-arity tensor FRI over
`Fp3Model` (`εmax = (3 / 4) / 2 ^ 133`). -/
theorem rbrSound_pcsTensorMulti_johnson_log_of_profile_133
    (lb p q Rmax Lmax LJ_ub Hmax Kmax : ℕ)
    (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (hbl : params.logBlowup = lb) (hlb : 1 ≤ lb)
    (hmax : logMaxHeight params.logBlowup shape ≤ Hmax) (hmax32 : Hmax ≤ 32)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + params.logFinalHeight = logMaxHeight params.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ Kmax)
    (hKpos : 1 ≤ Kmax)
    (hq : ((p : ℝ) / q) ^ params.numQueries / 2 ^ params.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133)
    (hq_pos : 0 < q) (hpq : p ≤ q) (hgap_nat : q ^ 2 < 2 ^ lb * p ^ 2)
    (hR : (2 * q ^ 2) / (2 ^ lb * p ^ 2 - q ^ 2) + 1 ≤ Rmax)
    (hL : (2 * q ^ 2 * p * 2 ^ lb + q ^ 3 + 2 * (2 ^ lb * p ^ 2 - q ^ 2) * p * 2 ^ lb) /
      ((2 ^ lb * p ^ 2 - q ^ 2) * q) ≤ Lmax)
    (hLJ : (((p : ℝ) / q - (1 / 2 : ℝ) ^ lb) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ lb)) * (1 - (p : ℝ) / q) ≤ LJ_ub)
    (hKM_exact : (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (LJ_ub + 1)) *
      2 ^ (Hmax + Kmax) ≤ 2 ^ lb * Goldilocks.order ^ 3)
    (hα_exact : 4 * 2 ^ 133 * Kmax *
      (curveListRatioBound (2 ^ lb) Rmax Lmax + 2 ^ lb * (2 * LJ_ub)) * 2 ^ Hmax ≤
      3 * 2 ^ lb * Goldilocks.order ^ 3) :
    let wf := goldilocksExt3_wellFormed params shape (hmax.trans hmax32)
    let hsum : arities.sum ≤ logMaxHeight params.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel params shape arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti params arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift (tensorCoordMulti params shape arities)
          ((p : ℝ) / q) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
  intro wf hsum P
  set H := logMaxHeight params.logBlowup shape
  set B : ℕ := 2 ^ lb
  have hB2 : 2 ≤ B := calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ lb := Nat.pow_le_pow_right two_pos hlb
  have hp_pos : 0 < p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have hq2_pos : 0 < q ^ 2 := pow_pos hq_pos 2
    simp at hgap_nat
  have hθ0 : (0 : ℝ) < (p : ℝ) / q := div_pos (Nat.cast_pos.mpr hp_pos) (Nat.cast_pos.mpr hq_pos)
  have hθ1 : (p : ℝ) / q ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hq_pos)]
    exact_mod_cast hpq
  have hgap : (1 / 2 : ℝ) ^ params.logBlowup < ((p : ℝ) / q) ^ 2 := by
    rw [hbl, div_pow, one_pow, div_pow]
    have hgap_r : ((q : ℝ) ^ 2) < (2 : ℝ) ^ lb * (p : ℝ) ^ 2 := by exact_mod_cast hgap_nat
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm ((p : ℝ) ^ 2)]
    exact hgap_r
  set Cd := curveListRatioBound B Rmax Lmax
  set cT : ℝ := ((Cd : ℝ) / (B : ℝ)) * (2 : ℝ) ^ H
  have hcT0 : 0 ≤ cT := by positivity
  have hcoeff_level : ∀ (c k : ℕ), c ≤ arities.sum → 2 ≤ k →
      CurveListCAProof.curveListThreshold (2 ^ (H - c))
        (2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - c)⌉₊ k ≤
      (k - 1) * (Cd * (2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen)) := by
    intro c k hc hk2
    set nc : ℕ := 2 ^ (H - c)
    set dc : ℕ := 2 ^ (arities.sum - c) * 2 ^ params.logFinalPolyLen
    set Ac : ℕ := ⌈((p : ℝ) / q) * (nc : ℝ)⌉₊
    have hH_eq : H = arities.sum + lb + params.logFinalPolyLen := by
      unfold FriParams.logFinalHeight at hsum_eq; rw [hbl] at hsum_eq; omega
    have hnc_eq : nc = B * dc := by
      dsimp only [nc, dc, B]; rw [← pow_add, ← pow_add]; congr 1; omega
    have hdc_pos : 1 ≤ dc := Nat.mul_pos (pow_pos two_pos _) (pow_pos two_pos _)
    have hnc_pos : 0 < nc := pow_pos two_pos _
    have hprod_pos : (0 : ℝ) < ((p : ℝ) / q) * (nc : ℝ) :=
      mul_pos hθ0 (Nat.cast_pos.mpr hnc_pos)
    have hAc_pos : 1 ≤ Ac := Nat.ceil_pos.mpr hprod_pos
    have hAc_le : Ac ≤ nc := by
      apply Nat.ceil_le.mpr
      calc ((p : ℝ) / q) * (nc : ℝ) ≤ 1 * (nc : ℝ) :=
            mul_le_mul_of_nonneg_right hθ1 (Nat.cast_nonneg _)
        _ = (nc : ℝ) := one_mul _
    have hAc_lo : p * nc ≤ q * Ac := by
      have h1 : ((p : ℝ) / q) * (nc : ℝ) ≤ (Ac : ℝ) := Nat.le_ceil _
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (p : ℝ) * (nc : ℝ) ≤ (q : ℝ) * (Ac : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 hq_r.le
        field_simp [hq_r.ne'] at this; linarith
      exact_mod_cast h2
    have hAc_hi : q * (Ac - 1) < p * nc := by
      have h1 : (Ac : ℝ) < ((p : ℝ) / q) * (nc : ℝ) + 1 := Nat.ceil_lt_add_one hprod_pos.le
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have h2 : (q : ℝ) * ((Ac - 1 : ℕ) : ℝ) < (p : ℝ) * (nc : ℝ) := by
        rw [Nat.cast_sub hAc_pos, Nat.cast_one]
        have hsub : (Ac : ℝ) - 1 < ((p : ℝ) / q) * (nc : ℝ) := by linarith
        have := mul_lt_mul_of_pos_left hsub hq_r
        field_simp [hq_r.ne'] at this; linarith
      exact_mod_cast h2
    have hnat1 := CurveListCAProof.curveListThreshold_le_mul_coeff nc dc Ac k hk2
    have hnat2 := curveListCoeff_le_of_ratio hdc_pos hB2 hnc_eq hq_pos hgap_nat
      hAc_lo hAc_hi hAc_le hAc_pos hR hL
    have hnc_cast : ((nc : ℕ) : ℝ) = (2 : ℝ) ^ (H - c) := by dsimp only [nc]; push_cast; rfl
    rw [← hnc_cast]
    exact hnat1.trans (Nat.mul_le_mul_left (k - 1) hnat2)
  have hT_batch : ∀ j ≤ arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℝ) ≤ cT := by
    intro j _
    have hc : cumLogArity arities j ≤ arities.sum := cumLogArity_le_sum arities j
    have hnat := hcoeff_level (cumLogArity arities j) 2 hc le_rfl
    have hdj_le : B * (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen) ≤
        2 ^ H := by
      have hH_eq : H = arities.sum + lb + params.logFinalPolyLen := by
        unfold FriParams.logFinalHeight at hsum_eq; rw [hbl] at hsum_eq; omega
      dsimp only [B]; rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities j))
        (2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities j)⌉₊ 2 : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) := by
      simpa only [Nat.reduceSub, one_mul, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hBdj : (B : ℝ) *
        ((2 ^ (arities.sum - cumLogArity arities j) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) ≤
        (2 : ℝ) ^ H := by exact_mod_cast hdj_le
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    refine hcast.trans ?_
    dsimp only [cT]
    rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
    calc (Cd : ℝ) * _ * (B : ℝ) = (Cd : ℝ) * ((B : ℝ) * _) := by ring
      _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
  have hT_fold : ∀ i < arities.length,
      (CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) : ℝ) ≤ cT := by
    intro i hi
    have hc1 : cumLogArity arities (i + 1) ≤ arities.sum := cumLogArity_le_sum arities (i + 1)
    have h2le : 2 ≤ 2 ^ arities.getD i 1 + 1 := by
      have : 1 ≤ 2 ^ arities.getD i 1 := Nat.one_le_pow _ 2 two_pos; omega
    have hnat := hcoeff_level (cumLogArity arities (i + 1)) (2 ^ arities.getD i 1 + 1) hc1 h2le
    have hcum_s : cumLogArity arities (i + 1) = cumLogArity arities i + arities.getD i 1 := by
      have hs := P.cum_succ hi
      simpa only [P, modelParamsMulti, Compiled.MultiParams.cum, Compiled.MultiParams.logArity,
        List.getD_eq_getElem _ _ hi] using hs
    have hmd : 2 ^ arities.getD i 1 *
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen) =
        2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    have hdj_le : B * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen) ≤
        2 ^ H := by
      have hH_eq : H = arities.sum + lb + params.logFinalPolyLen := by
        unfold FriParams.logFinalHeight at hsum_eq; rw [hbl] at hsum_eq; omega
      dsimp only [B]; rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    have hnat' : CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) ≤
        Cd * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen) := by
      rw [Nat.add_sub_cancel] at hnat
      calc _ ≤ 2 ^ arities.getD i 1 *
              (Cd * (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)) :=
            hnat
        _ = Cd * (2 ^ arities.getD i 1 *
              (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)) := by
            ring
        _ = Cd * (2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen) := by
            rw [hmd]
    have hcast : ((CurveListCAProof.curveListThreshold (2 ^ (H - cumLogArity arities (i + 1)))
        (2 ^ (arities.sum - cumLogArity arities (i + 1)) * 2 ^ params.logFinalPolyLen)
        ⌈((p : ℝ) / q) * (2 : ℝ) ^ (H - cumLogArity arities (i + 1))⌉₊
        (2 ^ arities.getD i 1 + 1) : ℕ) : ℝ) ≤
        (Cd : ℝ) * ((2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) := by
      exact_mod_cast hnat'
    have hBdj : (B : ℝ) *
        ((2 ^ (arities.sum - cumLogArity arities i) * 2 ^ params.logFinalPolyLen : ℕ) : ℝ) ≤
        (2 : ℝ) ^ H := by exact_mod_cast hdj_le
    have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
    refine hcast.trans ?_
    dsimp only [cT]
    rw [div_mul_eq_mul_div, le_div_iff₀ hBpos]
    calc (Cd : ℝ) * _ * (B : ℝ) = (Cd : ℝ) * ((B : ℝ) * _) := by ring
      _ ≤ (Cd : ℝ) * (2 : ℝ) ^ H := mul_le_mul_of_nonneg_left hBdj (Nat.cast_nonneg _)
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hord_pos : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    have : 0 < Goldilocks.order := by unfold Goldilocks.order; decide
    positivity
  have hLJ' : (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
      (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤ (LJ_ub : ℝ) * (2 : ℝ) ^ H := by
    rw [hbl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hLJ (by positivity)
  have h2H : (2 : ℝ) ^ H ≤ (2 : ℝ) ^ Hmax := by
    exact_mod_cast Nat.pow_le_pow_right two_pos hmax
  have hKM : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
      ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1) *
    (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
    (Goldilocks.order : ℝ) ^ 3 := by
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ Hmax := by exact_mod_cast Nat.one_le_pow Hmax 2 two_pos
    have hpowK : (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
        (2 : ℝ) ^ Kmax := by exact_mod_cast Nat.pow_le_pow_right two_pos hk
    have hbase_nn : 0 ≤ ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ) :=
      div_nonneg (add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one))) hBpos.le
    have hsum1 : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1 ≤
        (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
      have hdiv : ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ) =
          (Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ) + 1 := by field_simp [hBpos.ne']; ring
      have hsumH : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1 ≤
          ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ H + 1 := by
        dsimp only [cT]; linarith
      have hmulH : ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ H ≤
          ((Cd : ℝ) / (B : ℝ) + (LJ_ub : ℝ)) * (2 : ℝ) ^ Hmax :=
        mul_le_mul_of_nonneg_left h2H
          (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le) (Nat.cast_nonneg _))
      rw [hdiv]
      linarith
    have hprod1 : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) + 1) *
        (2 : ℝ) ^ (tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape)) ≤
        (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ (Hmax + Kmax) := by
      calc _ ≤ ((((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ Hmax) *
            (2 : ℝ) ^ Kmax :=
            mul_le_mul hsum1 hpowK (by positivity) (mul_nonneg hbase_nn (by positivity))
        _ = (((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) / (B : ℝ)) * (2 : ℝ) ^ (Hmax + Kmax) := by
            rw [mul_assoc, pow_add]
    refine hprod1.trans ?_
    have hKM_r : ((Cd : ℝ) + (B : ℝ) * ((LJ_ub : ℝ) + 1)) * (2 : ℝ) ^ (Hmax + Kmax) ≤
        (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hKM_exact
    rw [div_mul_eq_mul_div, div_le_iff₀ hBpos, mul_comm ((Goldilocks.order : ℝ) ^ 3)]
    exact hKM_r
  have hα_frac : (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) /
      ((Goldilocks.order : ℝ) ^ 3) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
    rw [div_le_div_iff₀ hord_pos (by positivity)]
    have hα_r : (4 : ℝ) * (2 : ℝ) ^ 133 * (Kmax : ℝ) *
        ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) * (2 : ℝ) ^ Hmax ≤
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by exact_mod_cast hα_exact
    have hmul : (4 * (B : ℝ)) *
        ((Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) *
          (2 : ℝ) ^ 133) =
        4 * (2 : ℝ) ^ 133 * (Kmax : ℝ) * ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) *
          (2 : ℝ) ^ Hmax := by
      field_simp [hBpos.ne']
    have hrhs : (4 * (B : ℝ)) * ((3 / 4 : ℝ) * (Goldilocks.order : ℝ) ^ 3) =
        3 * (B : ℝ) * (Goldilocks.order : ℝ) ^ 3 := by ring
    exact le_of_mul_le_mul_left (by rw [hmul, hrhs]; exact hα_r) (by positivity)
  have hcoeff_nn : 0 ≤ (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax :=
    mul_nonneg (div_nonneg (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
      hBpos.le) (by positivity)
  have hεα : ((tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
      (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 3 ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
    have hcomb2 : cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
        (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
      have hdiv : ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ) =
          (Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ) := by field_simp [hBpos.ne']
      have h2LJ : 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤ 2 * (LJ_ub : ℝ) * (2 : ℝ) ^ H := by
        rw [mul_assoc]; linarith
      have h1 : cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
          ((Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ)) * (2 : ℝ) ^ H := by
        dsimp only [cT]; linarith
      rw [hdiv]
      exact h1.trans (mul_le_mul_of_nonneg_left h2H
        (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le)
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
    have hk_r : ((tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) ≤
        (Kmax : ℝ) := by exact_mod_cast hk
    have hnum : ((tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
        (cT + 2 * (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) ≤
        (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) := by
      calc _ ≤ ((tensorNumChallenges (maxWidth shape) +
              tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) : ℕ) : ℝ) *
            ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) :=
            mul_le_mul_of_nonneg_left hcomb2 (Nat.cast_nonneg _)
        _ ≤ (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) :=
            mul_le_mul_of_nonneg_right hk_r hcoeff_nn
    exact (div_le_div_of_nonneg_right hnum hord_pos.le).trans hα_frac
  have hεβ : (cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H)) /
      (Goldilocks.order : ℝ) ^ 3 / 2 ^ params.commitPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
    have hLJ_nn : 0 ≤ (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
        (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) := by
      have hnum_nn : 0 ≤ (p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup := by
        have h1 : ((p : ℝ) / q) ^ 2 ≤ (p : ℝ) / q := by nlinarith
        linarith
      have hden_pos : 0 < ((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup := sub_pos.mpr hgap
      have h1m : 0 ≤ 1 - (p : ℝ) / q := sub_nonneg.mpr hθ1
      positivity
    have hK1 : (1 : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast hKpos
    have hnum : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
          (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
        ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
        (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) := by
      have hdiv : ((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ) =
          (Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ) := by field_simp [hBpos.ne']
      have h1 : cT + (((p : ℝ) / q - (1 / 2 : ℝ) ^ params.logBlowup) /
            (((p : ℝ) / q) ^ 2 - (1 / 2 : ℝ) ^ params.logBlowup)) *
          ((1 - (p : ℝ) / q) * (2 : ℝ) ^ H) ≤
          ((Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ)) * (2 : ℝ) ^ H := by
        have hLJ_nn2 : (0 : ℝ) ≤ (LJ_ub : ℝ) * (2 : ℝ) ^ H :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
        dsimp only [cT]; linarith
      have h2 : ((Cd : ℝ) / (B : ℝ) + 2 * (LJ_ub : ℝ)) * (2 : ℝ) ^ H ≤
          (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax := by
        rw [hdiv]
        exact mul_le_mul_of_nonneg_left h2H
          (add_nonneg (div_nonneg (Nat.cast_nonneg _) hBpos.le)
            (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      calc _ ≤ (((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax :=
            h1.trans h2
        _ = 1 * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) := by
            rw [one_mul]
        _ ≤ (Kmax : ℝ) * ((((Cd : ℝ) + (B : ℝ) * (2 * (LJ_ub : ℝ))) / (B : ℝ)) * (2 : ℝ) ^ Hmax) :=
            mul_le_mul_of_nonneg_right hK1 hcoeff_nn
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ params.commitPowBits := by
      exact_mod_cast Nat.one_le_pow params.commitPowBits 2 two_pos
    exact (div_le_self (div_nonneg (by linarith) hord_pos.le) hpow1).trans
      ((div_le_div_of_nonneg_right hnum hord_pos.le).trans hα_frac)
  exact rbrSound_pcsTensorMulti_johnson_log params shape arities (hmax.trans hmax32) hpos
    hsum_eq hθ0 hθ1 hgap hcT0 hT_batch hT_fold hKM hεα hεβ hq

/-- Query-phase bound at `θ = 289 / 1024`, `58` queries, and `28`-bit query PoW:
`(289 / 1024) ^ 58 / 2 ^ 28 ≤ (3 / 4) / 2 ^ 133`. -/
private theorem johnson_289_1024_compact400KB_le_133 :
    ((289 : ℝ) / 1024) ^ FriParams.compact400KBBalanced.numQueries /
      2 ^ FriParams.compact400KBBalanced.queryPowBits ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ 133 := by
  dsimp only [FriParams.compact400KBBalanced]
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

/-- **100% Unconditional `133`-Bit Johnson `RbrSound` for `FriParams.compact400KBBalanced`**
(`θ = 289 / 1024`, `logMaxHeight 4 shape ≤ 27`, `kCol + kOpen ≤ 14`) for ANY valid variable-arity
folding schedule `arities`, with round error literally `(3 / 4) / 2 ^ 133` and ZERO unproven
assumptions. -/
theorem rbrSound_pcsTensorMulti_compact400KBBalanced_289_133 (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.compact400KBBalanced.logBlowup shape ≤ 27)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.compact400KBBalanced.logFinalHeight =
      logMaxHeight FriParams.compact400KBBalanced.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.compact400KBBalanced.logBlowup shape) ≤ 14) :
    let wf := goldilocksExt3_wellFormed FriParams.compact400KBBalanced shape
      (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.compact400KBBalanced.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.compact400KBBalanced shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.compact400KBBalanced arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti FriParams.compact400KBBalanced shape arities)
          (289 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMulti_johnson_log_of_profile_133 4 289 1024 8 45 10 27 14
      FriParams.compact400KBBalanced shape arities rfl (by decide) hmax (by decide) hpos hsum_eq
      hk (by decide) johnson_289_1024_compact400KB_le_133
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

/-- **100% Unconditional `133`-Bit Johnson `RbrSound` for `FriParams.compact400KBBalanced`**
(`θ = 289 / 1024`, `logMaxHeight 4 shape ≤ 27`, `kCol + kOpen ≤ 32`) using the sharp
`d ≥ 256` (`logFinalPolyLen = 8`) Guruswami–Sudan bound (`Rmax = 8, Lmax = 37, LJ_ub = 10`). -/
theorem rbrSound_pcsTensorMulti_compact400KBBalanced_289_133_k32 (shape : ClaimShape)
    (arities : List ℕ)
    (hmax : logMaxHeight FriParams.compact400KBBalanced.logBlowup shape ≤ 27)
    (hpos : ∀ a ∈ arities, 0 < a)
    (hsum_eq : arities.sum + FriParams.compact400KBBalanced.logFinalHeight =
      logMaxHeight FriParams.compact400KBBalanced.logBlowup shape)
    (hk : tensorNumChallenges (maxWidth shape) +
        tensorNumChallenges (maxOpeningsPerHeight
          FriParams.compact400KBBalanced.logBlowup shape) ≤ 32) :
    let wf := goldilocksExt3_wellFormed FriParams.compact400KBBalanced shape
      (hmax.trans (by decide))
    let hsum : arities.sum ≤ logMaxHeight FriParams.compact400KBBalanced.logBlowup shape := by omega
    let P := modelParamsMulti goldilocksExt3_fieldModel FriParams.compact400KBBalanced shape
      arities wf hpos hsum
    RbrSound (P.rounds + 2)
      (grindDoomed (powBitsMulti FriParams.compact400KBBalanced arities)
        (PcsRbr.doomedTensorMulti P.ldt P.shift
          (tensorCoordMulti FriParams.compact400KBBalanced shape arities)
          (289 / 1024) P.queries))
      (fun _ => (3 / 4 : ℝ) / (2 : ℝ) ^ 133) := by
  simpa only [Nat.cast_ofNat] using
    rbrSound_pcsTensorMulti_johnson_log_of_profile_bits_minDeg 133 4 256 289 1024 8 37 10 27 32
      FriParams.compact400KBBalanced shape arities rfl (by decide) (by decide) (by decide)
      hmax (by decide) hpos hsum_eq hk (by decide) johnson_289_1024_compact400KB_le_133
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)
      (by unfold curveListRatioBound Goldilocks.order; norm_num)

end MultiPcs133

/-! ## 2. Pinned Multi-Arity Shard PCS & Full State `RbrSound` at `(3 / 4) / 2 ^ 133` (`L = 13`) -/

section PinnedErr133

variable {D : Type} [Inhabited D] [DecidableEq D]

/-- A ratio `X / |Fp3Model|` is at most `(3 / 4) / 2 ^ 133` when
`4 * 2 ^ 133 * X ≤ 3 * Goldilocks.order ^ 3`. -/
theorem div_card_le_133 {X : ℕ}
    (h : 4 * 2 ^ 133 * X ≤ 3 * Goldilocks.order ^ 3) :
    (X : ℝ) / (Fintype.card Fp3Model : ℝ) ≤ (3 / 4 : ℝ) / 2 ^ 133 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  rw [hcard, div_le_div_iff₀ hP (by positivity)]
  have hr : ((4 * 2 ^ 133 * X : ℕ) : ℝ) ≤ ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hr
  linarith

set_option maxRecDepth 4000 in
omit [Inhabited D] [DecidableEq D] in
/-- Every Johnson-regime round error over `GoldilocksExt3` is at most `(3 / 4) / 2 ^ 133`,
provided `L * (constraintBound - 1)` and `L * zetaBound + cosetBound` fit under
`(3 / 4) * p ^ 3 / 2 ^ 133`. -/
theorem roundErrJ_le_133 (sys : System Goldilocks D) (L : ℕ)
    (hC : 4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrJ starkModel sys L ((3 / 4 : ℝ) / 2 ^ 133) i ≤ (3 / 4 : ℝ) / 2 ^ 133 := by
  have hcard : (Fintype.card Fp3Model : ℝ) = (Goldilocks.order : ℝ) ^ 3 := by
    rw [Fp3Model.card_fp3Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 3 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < (2 : ℝ) ^ 133 := by positivity
  unfold roundErrJ
  split_ifs with h01 h2 h3
  · positivity
  · rw [starkModel_extData_d, hcard, mul_div_assoc', div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at h
    linarith
  · rw [hcard, mul_div_assoc', ← add_div, div_le_div_iff₀ hP hT]
    have h : ((4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) : ℕ) : ℝ) ≤
        ((3 * Goldilocks.order ^ 3 : ℕ) : ℝ) := by exact_mod_cast hZ
    push_cast at h
    linarith
  · exact le_rfl

omit [Inhabited D] [DecidableEq D] in
/-- **Endpoint 1 (`L = 13`, `C(13, 2) = 78`) round errors of the pinned state function at
`(3 / 4) / 2 ^ 133`.** -/
theorem roundErrP_ep1_le_133 (sys : System Goldilocks D) (B : Bounds)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (i : ℕ) :
    roundErrP starkModel sys B 13 ((3 / 4 : ℝ) / 2 ^ 133) i ≤ (3 / 4 : ℝ) / 2 ^ 133 :=
  roundErrP_le_133 sys B 13 hC hZ hβ hγ (by rw [show Nat.choose 13 2 = 78 by decide]; exact hpin) i

end PinnedErr133

section PinnedMultiPcs133

variable {D : Type} [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}

omit [Inhabited D] [DecidableEq D] in
/-- **The `133`-bit multi-arity tensor PCS bound at the pinned shape for
`FriParams.compact400KBBalanced` (`θ = 289 / 1024`)**, for every supported shard of a system with
`sys.maxLogDegree ≤ 23` (so `logMaxHeight ≤ 27`) and `kCol + kOpen ≤ 14` on supported pinned
shapes. -/
theorem rbrSound_pcsTensorPMulti_compact400KBBalanced_289_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalanced) (hcap : 0 < sys.fri.maxLogArity)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model) (hs : SupportedP starkModel sys v) :
    RbrSound ((hs.paramsMulti hcap).rounds + 2)
      (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) (289 / 1024)
          (hs.paramsMulti hcap).queries))
      fun _ => (3 / 4 : ℝ) / 2 ^ 133 := by
  refine rbrSound_pcsTensorPMulti_of_nonempty hcap (by positivity) (by norm_num) v hs
    fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hmax : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ 27 := by
    have hh := hs.height
    omega
  have hkv : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤ 14 := by
    rw [hlb]; exact hk v hs
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_compact400KBBalanced_289_133 _ _ hmax (scheduleOfShape_pos hcap)
    hsum_eq hkv

/-- **Direct `133`-bit `RbrSound` of the full pinned multi-arity batch state function**
`sdoomedPinnedL ... (289 / 1024) ... (pinPcs true ...)` over `GoldilocksExt3` for Endpoint 1
(`FriParams.compact400KBBalanced`, `L = 13`), with uniform round error `(3 / 4) / 2 ^ 133`.
Plugs directly into `Cryptix.CertiFRI.Qrom.v6_compressed_oracle_64bit_pq` for 64-bit QROM-Q1 soundness. -/
theorem rbrSound_sdoomedPinnedMulti_ep1_289_133 (sys : System Goldilocks D)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (V : Variant Goldilocks GoldilocksExt3 D) (B : Bounds)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) (r : ℕ) :
    RbrSound r
      (fun (i : ℕ)
          (t : Transcript (IMsg Goldilocks GoldilocksExt3 D Fp3Model)
            (UTensorChal Fp3Model fslots slots width) i) =>
        sdoomedPinnedL starkModel sys V (289 / 1024) B
          (pinPcs true starkModel sys (289 / 1024)) t.msgs (chalsOf t))
      (fun _ => (3 / 4 : ℝ) / 2 ^ 133) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  have hstep : PinPcsStep
      (pinPcs (fslots := fslots) (slots := slots) (width := width) true starkModel sys (289 / 1024))
      ((3 / 4 : ℝ) / 2 ^ 133) :=
    pinPcsStep (multiArity := true) (by positivity) hfslots
      (by rw [hfri]; exact hslots) hwidth (by rw [hfri]; exact Nat.zero_le _)
      (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega)
      ⟨hcap, fun v hs =>
        rbrSound_pcsTensorPMulti_compact400KBBalanced_289_133 sys hfri hcap hdeg hk v hs⟩
  intro i _ t m hd
  have h := fractionLE_sdoomedPinnedL (M := starkModel) (sys := sys) (V := V) (θ := 289 / 1024)
    (B := B) (L := 13) (by positivity) (by norm_num) (by norm_num)
    (by rw [hlb]; norm_num) (by rw [hlb]; norm_num) hfslots hstep
    ((length_chalsOfT t).trans t.length_msgs.symm) m hd
  exact h.mono_right (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin t.msgs.length)

end PinnedMultiPcs133

/-! ## 3. Classical ROM Multi-Arity Pinned Soundness at `(3 / 4) / 2 ^ 133` -/

section PinnedMultiStark133

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : Bounds)

/-- **Constraints, pinning and lookup balance for the variable-arity pinned batch verifier at
Endpoint 1 `FriParams.compact400KBBalanced` (`θ = 289 / 1024`, `L = 13`) over `GoldilocksExt3`**,
with tightened per-query error `(3 / 4) / 2 ^ 133`: the probability that
`verifyBatchTensorMultiArityPinned` (pruned paths, incremental sponge) accepts a batch within the
bounds for which no choice of one tuple per pair (shard, active circuit), each in its Johnson ball,
satisfying every constraint and taking at `z₀` the values the verifier absorbed, has balanced
lookup messages over the whole batch is at most
`N · (3 / 4) / 2 ^ 133 + 3 N ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133 (s₀ : D)
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q) (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (289 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      (Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ s₀ starkModel sys (289 / 1024) B
    hcap hplain Fp3Model.two_ne_zero hmainW hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hlb]; norm_num) (L := 13) (by rw [hlb]; norm_num)
    (by positivity) hfslots (by rw [hfri]; exact hslots) (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega) hwidth
    (fun v hs => rbrSound_pcsTensorPMulti_compact400KBBalanced_289_133 sys hfri hcap hdeg hk v hs)
    (roundErrP_ep1_le_133 sys B hC hZ hβ hγ hpin)
    (by positivity) hadv attempt

/-- **The `133`-bit variable-arity pinned batch verifier at Endpoint 1
`FriParams.compact400KBBalanced` (`θ = 289 / 1024`, `L = 13`) with the 32-byte digest (`Digest`),
literal 128-bit bound**: `≤ N / 2 ^ 128` for `N = Q + S_max · shardQueries` with
`6 N ≤ 2 ^ 128`. -/
theorem soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133_digest32
    (s₀ : Digest) (sys : System Goldilocks Digest)
    (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hk : ∀ (v : ShardView Goldilocks GoldilocksExt3 Digest Fp3Model), SupportedP starkModel sys v →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight 4 (v.pshape starkModel sys)) ≤ 14)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N) (hNp : N < Goldilocks.order)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width) A}
    {Q : ℕ} (hadv : adv.QueryBound Q)
    (hQ : 6 * (Q + B.shards * shardQueriesPinnedSponge sys B 32) ≤ 2 ^ 128)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 Digest) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f (attempt out.1) = true ∧
            BatchCoveredPinned sys B (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (289 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B true adv attempt) [] ≤
      ((Q + B.shards * shardQueriesPinnedSponge sys B 32 : ℕ) : ℝ) / 2 ^ 128 := by
  refine le_trans
    (soundness_verifyBatchTensorMultiArityPinnedPrunedSpongeJ_ep1_289_133 B s₀ sys hfri hdeg hk
      hplain hmainW hfixed hheightOk hN hNp hC hZ hβ hγ hpin hfslots hslots hwidth hadv attempt) ?_
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat]
  refine (Budget128.mul_add_le_mul_add (Nat.cast_nonneg _) ?_).trans
    (Budget128.digest32_budget_nat hQ)
  norm_num

end PinnedMultiStark133

/-! ## 4. Height/Challenge-Guarded `pinPcsMultiH` & Decoded-Key Soundness (`sys.maxLogDegree` Arbitrary)

Decoded EP1 wire keys (`Key.toPinnedSystem`) set `sys.maxLogDegree := twoAdicity - logBlowup = 28`.
To make the 133-bit multi-arity soundness and QROM theorems non-vacuous on real decoded keys (while
enforcing the 133-bit PCS domain cap `logMaxHeight ≤ Hmax` and challenge cap `kCol + kOpen ≤ Kmax`),
we guard the variable-arity opening state with `pinPcsMultiH` (mirroring `pinPcsBinH`) and filter
the batch variant via `maxLogDegVariant sys B N Dmax`. -/

section KeyedMulti133

variable {D : Type} [Inhabited D] [DecidableEq D]

/-- Height- and challenge-guarded variable-arity opening state: enforces `PcsDoomedPM` on shards
with `logMaxHeight ≤ Hmax` and `kCol + kOpen ≤ Kmax`, and is vacuous outside. -/
def pinPcsMultiH {fslots slots width : ℕ} (sys : System Goldilocks D) (Hmax Kmax : ℕ) (θ : ℝ) :
    PinPcsState starkModel sys fslots slots width :=
  fun z0 v hs msgs chals =>
    logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ Hmax →
    tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤
        Kmax →
    ∀ hcap : 0 < sys.fri.maxLogArity, PcsDoomedPM msgs chals θ z0 hs hcap

/-- **One round of `pinPcsMultiH`**, from any variable-arity tensor PCS `RbrSound` bound valid on
shards with `logMaxHeight ≤ Hmax` and `kCol + kOpen ≤ Kmax` (regardless of `sys.maxLogDegree`). -/
theorem pinPcsStep_multiH_of_pcs {fslots slots width : ℕ} (sys : System Goldilocks D)
    (Hmax Kmax : ℕ) {θ εpcs : ℝ} (hcap : 0 < sys.fri.maxLogArity) (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hpcs : ∀ (v : ShardView Goldilocks GoldilocksExt3 D Fp3Model)
        (hs : SupportedP starkModel sys v),
      logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ Hmax →
      tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤
          Kmax →
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (pinTensorCoordMulti starkModel sys hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs) :
    PinPcsStep
      (pinPcsMultiH (fslots := fslots) (slots := slots) (width := width) sys Hmax Kmax θ)
      εpcs := by
  intro z0 v hs msgs chals m hm hc hprev
  have hnone : FractionLE (fun _ : UTensorAns Fp3Model fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  by_cases hH : logMaxHeight sys.fri.logBlowup (v.pshape starkModel sys) ≤ Hmax
  swap
  · exact hnone.mono_left fun c hc' => hc' fun hH' _ _ => absurd hH' hH
  by_cases hK : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤
        Kmax
  swap
  · exact hnone.mono_left fun c hc' => hc' fun _ hK' _ => absurd hK' hK
  have hpcsV := hpcs v hs hH hK
  have hlen : (msgs ++ [m]).length = msgs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  rcases Nat.lt_or_ge (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti starkModel sys hs hcap) θ (hs.paramsMulti hcap).queries) j
        (pcsTPM msgs chals z0 hs hcap j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensorMulti_zero _ _ _ _ _ _)
      · exact (pcsDoomedPM_iff (by omega)).mp (hprev (by omega) hH hK hcap)
    have hbits : powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys)) j ≤
        width := by
      unfold powBitsMulti; split_ifs <;> omega
    have hfslots_v : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤
          fslots :=
      hs.cap.trans hfslots
    have hfpos : 0 < fslots := lt_of_lt_of_le (by decide) hfslots
    have hbound := fractionLE_pcsChalTensorMulti (fslots := fslots) (slots := slots)
      (width := width) (hs.paramsMulti hcap) (maxWidth (v.pshape starkModel sys))
      (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys))
      (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape starkModel sys))) j hfslots_v hfpos
      hslots hbits (hs.two.trans hwidth)
      (hpcsV j (by omega) (pcsTPM msgs chals z0 hs hcap j) (pcsMsgPM (msgs ++ [m]) z0 hs hcap j)
        hdoom)
    refine hbound.mono_left fun c hc' hgd => hc' fun _ _ _ => ?_
    refine (pcsDoomedPM_iff (n := j + 1) (by omega)).mpr ?_
    rw [pcsTPM_append_succ z0 hs hcap m c hj' (hc.trans hj')]
    exact hgd
  · refine hnone.mono_left fun c hc' => hc' fun _ _ _ => ?_
    refine (pcsDoomedPM_iff (n := (hs.paramsMulti hcap).rounds + 2) (by omega)).mpr ?_
    rw [pcsTPM_append z0 hs hcap m c ((hs.paramsMulti hcap).rounds + 2) (by omega) (by omega)]
    exact (pcsDoomedPM_iff (by omega)).mp (hprev (by omega) hH hK hcap)

/-- **One round of `pinPcsMultiH` for Endpoint 1 `FriParams.compact400KBBalanced`**
(`θ = 289 / 1024`, `Hmax = 27`, any `Kmax ≤ 32`) has error at most `(3 / 4) / 2 ^ 133` for EVERY
system with `sys.fri = FriParams.compact400KBBalanced` (regardless of `sys.maxLogDegree`, including
real decoded EP1 keys with `sys.maxLogDegree = 28`). -/
theorem pinPcsStep_multiH_ep1Balanced_289_133_k {fslots slots width : ℕ}
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    {Kmax : ℕ} (hK : Kmax ≤ 32)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : 59 ≤ slots)
    (hwidth : 32 ≤ width) :
    PinPcsStep
      (pinPcsMultiH (fslots := fslots) (slots := slots) (width := width) sys 27 Kmax (289 / 1024))
      ((3 / 4 : ℝ) / 2 ^ 133) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  refine pinPcsStep_multiH_of_pcs sys 27 Kmax hcap (by positivity) hfslots
    (by rw [hfri]; exact hslots) hwidth (by rw [hfri]; exact Nat.zero_le _)
    (by rw [hfri]; dsimp only [FriParams.compact400KBBalanced]; omega)
    fun v hs hH hKv => ?_
  refine rbrSound_pcsTensorPMulti_of_nonempty hcap (by positivity) (by norm_num) v hs fun hne => ?_
  have hvalid := scheduleValid_scheduleOfShape hcap hne hs.final
  have hsum_eq := (scheduleValid_iff.mp hvalid).2.1
  have hKv32 : tensorNumChallenges (maxWidth (v.pshape starkModel sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape starkModel sys)) ≤
        32 := hKv.trans hK
  cases sys
  dsimp only at hfri
  subst hfri
  exact rbrSound_pcsTensorMulti_compact400KBBalanced_289_133_k32 _ _ hH (scheduleOfShape_pos hcap)
    hsum_eq hKv32

/-- **One round of `pinPcsMultiH` for Endpoint 1 `FriParams.compact400KBBalanced`**
(`θ = 289 / 1024`, `Hmax = 27`, `Kmax = 14`) has error at most `(3 / 4) / 2 ^ 133` for EVERY
system with `sys.fri = FriParams.compact400KBBalanced` (regardless of `sys.maxLogDegree`, including
real decoded EP1 keys with `sys.maxLogDegree = 28`). -/
theorem pinPcsStep_multiH_ep1Balanced_289_133 {fslots slots width : ℕ}
    (sys : System Goldilocks D) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hslots : 59 ≤ slots)
    (hwidth : 32 ≤ width) :
    PinPcsStep
      (pinPcsMultiH (fslots := fslots) (slots := slots) (width := width) sys 27 14 (289 / 1024))
      ((3 / 4 : ℝ) / 2 ^ 133) :=
  pinPcsStep_multiH_ep1Balanced_289_133_k sys hfri (by decide) hfslots hslots hwidth

omit [Inhabited D] [DecidableEq D] in
private theorem maxLogDegVariant_dec0_spec' {sys : System Goldilocks D} {B : Bounds} {N Dmax : ℕ}
    {m : RawMsg Goldilocks GoldilocksExt3 D} {pre : BatchPreamble Goldilocks D}
    (h : (maxLogDegVariant sys B N Dmax).dec0 m = some pre) :
    (batchVariant (EF := GoldilocksExt3) sys B N).dec0 m = some pre ∧
      ∀ hdr ∈ pre.headers, ∀ pos < (activeIndices hdr.active).length,
        hdr.logDegrees.getD pos 0 ≤ Dmax := by
  unfold maxLogDegVariant at h
  dsimp only at h
  cases hbv : (batchVariant (EF := GoldilocksExt3) sys B N).dec0 m with
  | none => simp [hbv] at h
  | some pre' =>
    rw [hbv] at h
    dsimp only at h
    split_ifs at h with hdeg
    cases h
    exact ⟨rfl, hdeg⟩

omit [Inhabited D] [DecidableEq D] in
private theorem maxLogDegVariant_dec0_eq' {sys : System Goldilocks D} {B : Bounds} {N Dmax : ℕ}
    {m : RawMsg Goldilocks GoldilocksExt3 D} {pre : BatchPreamble Goldilocks D}
    (hbv : (batchVariant (EF := GoldilocksExt3) sys B N).dec0 m = some pre)
    (hdeg : ∀ hdr ∈ pre.headers, ∀ pos < (activeIndices hdr.active).length,
        hdr.logDegrees.getD pos 0 ≤ Dmax) :
    (maxLogDegVariant sys B N Dmax).dec0 m = some pre := by
  unfold maxLogDegVariant
  simp only [hbv, ite_eq_left hdeg]

/-- Under `maxLogDegVariant sys B N Dmax`, `pinPcsMultiH ... (Dmax + sys.fri.logBlowup) Kmax`
implies `pinPcsMulti` whenever every fixed trace has `Nat.log2 preprocessedHeight ≤ Dmax` and
`kCol + kOpen ≤ Kmax`. -/
theorem sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH {fslots slots width : ℕ}
    (sys : System Goldilocks D) (B : Bounds) (N Dmax Kmax : ℕ) (θ : ℝ)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ Dmax)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ Kmax)
    (msgs : List (IMsg Goldilocks GoldilocksExt3 D Fp3Model))
    (chals : List (UTensorAns Fp3Model fslots slots width)) :
    sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N Dmax) θ B
      (pinPcsMultiH sys (Dmax + sys.fri.logBlowup) Kmax θ) msgs chals →
    sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N Dmax) θ B
      (pinPcsMulti starkModel sys θ) msgs chals := by
  rintro ⟨hpref, hsh⟩
  refine ⟨hpref, fun pre hdec hpre h3 hdr hh hs hcf => ?_⟩
  obtain ⟨h1, h2⟩ := hsh pre hdec hpre h3 hdr hh hs hcf
  refine ⟨h1, fun h4 => ⟨(h2 h4).1, fun h5 hck hcap => ?_⟩⟩
  have hdeg := (maxLogDegVariant_dec0_spec' hdec).2 hdr (Array.mem_of_getElem? hh)
  have hH : logMaxHeight sys.fri.logBlowup ((tViewOf starkModel (shiftP msgs) (chals.drop 1) hdr).pshape
      starkModel sys) ≤ Dmax + sys.fri.logBlowup :=
    logMaxHeight_starkShapePinned_le_of_bounds sys 3 sys.fri.logBlowup Dmax hdeg hpreH
  have hK := tensorChallenges_pshape_le_of_bounds sys hk _ hs
  exact (h2 h4).2 h5 hck hH hK hcap

/-- Under `maxLogDegVariant sys B N Dmax`, `pinPcsMultiH ... (Dmax + sys.fri.logBlowup) 32`
implies `pinPcsMulti` using `SupportedP.cap` directly (no static `hk` hypothesis needed). -/
theorem sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 {fslots slots width : ℕ}
    (sys : System Goldilocks D) (B : Bounds) (N Dmax : ℕ) (θ : ℝ)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ Dmax)
    (msgs : List (IMsg Goldilocks GoldilocksExt3 D Fp3Model))
    (chals : List (UTensorAns Fp3Model fslots slots width)) :
    sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N Dmax) θ B
      (pinPcsMultiH sys (Dmax + sys.fri.logBlowup) 32 θ) msgs chals →
    sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N Dmax) θ B
      (pinPcsMulti starkModel sys θ) msgs chals := by
  rintro ⟨hpref, hsh⟩
  refine ⟨hpref, fun pre hdec hpre h3 hdr hh hs hcf => ?_⟩
  obtain ⟨h1, h2⟩ := hsh pre hdec hpre h3 hdr hh hs hcf
  refine ⟨h1, fun h4 => ⟨(h2 h4).1, fun h5 hck hcap => ?_⟩⟩
  have hdeg := (maxLogDegVariant_dec0_spec' hdec).2 hdr (Array.mem_of_getElem? hh)
  have hH : logMaxHeight sys.fri.logBlowup ((tViewOf starkModel (shiftP msgs) (chals.drop 1) hdr).pshape
      starkModel sys) ≤ Dmax + sys.fri.logBlowup :=
    logMaxHeight_starkShapePinned_le_of_bounds sys 3 sys.fri.logBlowup Dmax hdeg hpreH
  exact (h2 h4).2 h5 hck hH hs.cap hcap

/-- The family of `maxLogDegVariant` variable-arity pinned states over `sys.withFixedCommit d`. -/
def sdoomedPinnedFamMultiH {fslots slots width : ℕ} (sys : System Goldilocks D)
    (Dmax Kmax : ℕ) (θ : ℝ) (B : Bounds) (N : ℕ) (d : D)
    (msgs : List (IMsg Goldilocks GoldilocksExt3 D Fp3Model))
    (chals : List (UTensorAns Fp3Model fslots slots width)) : Prop :=
  sdoomedPinnedL starkModel (sys.withFixedCommit d)
    (maxLogDegVariant (sys.withFixedCommit d) B N Dmax) θ B
    (pinPcsMultiH (sys.withFixedCommit d) (Dmax + sys.fri.logBlowup) Kmax θ) msgs chals

/-- `sdoomedPinnedFamMultiH` is keyed by `fixedKeyOf`. -/
theorem keyedFamily_sdoomedPinnedFamMultiH {fslots slots width : ℕ} (sys : System Goldilocks D)
    (Dmax Kmax : ℕ) (θ : ℝ) (B : Bounds) (N : ℕ) :
    KeyedFamily (sdoomedPinnedFamMultiH (fslots := fslots) (slots := slots) (width := width)
      sys Dmax Kmax θ B N) (fixedKeyOf (EF := GoldilocksExt3) sys) where
  nil := fixedKeyOf_nil sys
  vacuous d msgs chals hk := by
    refine ⟨fun pre hdec _ _ _ =>
        absurd (fixedKeyOf_of_dec0 sys B N (maxLogDegVariant_dec0_spec' hdec).1) hk,
      fun pre hdec _ => ?_⟩
    refine absurd (fixedKeyOf_of_dec0 sys B N (maxLogDegVariant_dec0_spec' hdec).1) ?_
    unfold rawAt
    rw [getElem?_shiftP_zero]
    exact hk

/-- Deterministic pruned-sponge variable-arity batch soundness in a good log of `sdoomedPinnedL`
with `maxLogDegVariant sys B N Dmax` and `pinPcsMultiH sys (Dmax + sys.fri.logBlowup) Kmax θ`,
given any implication from `pinPcsMultiH` to `pinPcsMulti` under `maxLogDegVariant`. -/
theorem verifyBatchPinnedMultiPrunedSpongeJ_good_maxLogDeg_of_imp {fslots slots width : ℕ}
    (s₀ : D) (sys : System Goldilocks D) (Dmax Kmax : ℕ) (θ : ℝ) (B : Bounds)
    (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : Fp3Model) = (b : Fp3Model) → a = b)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (himp : ∀ msgs (chals : List (UTensorAns Fp3Model fslots slots width)),
      sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N Dmax) θ B
        (pinPcsMultiH sys (Dmax + sys.fri.logBlowup) Kmax θ) msgs chals →
      sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N Dmax) θ B
        (pinPcsMulti starkModel sys θ) msgs chals)
    {l : Log (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N Dmax) θ B
        (pinPcsMultiH sys (Dmax + sys.fri.logBlowup) Kmax θ)) s₀
      (pinnedSpongeMaxSteps B 32) l)
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : PAttemptPruned Goldilocks GoldilocksExt3 D)
    {l₀ : Log (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompPinnedSponge s₀ starkModel sys B true
      (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned
      (a.batch.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f a = true)
    (hcov : BatchCoveredPinned sys B a)
    (hdegD : ∀ hdr ∈ a.batch.preamble.headers,
      ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax) :
    ¬ BatchViolatesPinnedJ s₀ starkModel sys θ l f a := by
  set fFS := spongeToFS s₀ f
  set chal := uChallengerTensor fFS starkModel.toFieldModel
  set pre := a.batch.preamble
  set m0 : RawMsg Goldilocks GoldilocksExt3 D := batchFirstMessage sys pre
  set pm : RawMsg Goldilocks GoldilocksExt3 D := pinnedMessage a.pinned
  have hacc' := hacc
  simp only [batchPinnedPrunedSpongeAccepts, verifyBatchPinned,
    Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨⟨hne, hszb⟩, hpinsOk⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc'
  have hsz : pre.headers.size = a.batch.proofs.size := beq_iff_eq.mp hszb
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, a.batch.proofs[i]? = some proof :=
    fun i hdr hh => ⟨a.batch.proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  have hshardOk : ∀ (i : ℕ) (hdr : ShardHeader Goldilocks D)
      (proof : Proof Goldilocks GoldilocksExt3 D (PrunedPaths D) (PrunedPaths D)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      shardOkPinned true (prunedMmcs (inputHasher starkModel.toFieldModel (hasherOf fFS)))
        (prunedMmcs (friHasher starkModel.toFieldModel (hasherOf fFS))) chal sys
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.2
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).1
        (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1
        (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 i hdr
        (a.pinned.getD i #[]) proof = true := fun i hdr proof hh hp => by
    refine hall ((hdr, proof), i) ?_
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, hp⟩
  have hparts : ∀ (i : ℕ) (hdr : ShardHeader Goldilocks D)
      (proof : Proof Goldilocks GoldilocksExt3 D (PrunedPaths D) (PrunedPaths D)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees := by
    intro i hdr proof hh hp
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  have hpre : PreOk sys B pre := by
    refine ⟨hcov.covered.shards, fun h hh => ?_, hcov.covered.messages, hcov.covered.message_len⟩
    obtain ⟨k, hk'⟩ := Array.mem_iff_getElem?.mp hh
    obtain ⟨proof, hproof⟩ := hproofOf k h hk'
    obtain ⟨hshape', hactive', -, hlogs'⟩ := hparts k h proof hk' hproof
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.covered.claims h hh).1
      (hcov.covered.claims h hh).2
  have hdec : (maxLogDegVariant sys B N Dmax).dec0 m0 = some pre :=
    maxLogDegVariant_dec0_eq' (batchVariant_dec0 (EF := GoldilocksExt3) starkModel.base hN hcast hpre)
      hdegD
  have hdigs := digestsIn_batchFirstMessageS (EF := GoldilocksExt3) sys pre
  have hm0 := digestsIn_batchFirstMessage_le (EF := GoldilocksExt3) sys B hcov.covered.shards
  have hpinsAll : pinsOk sys pre a.pinned = true := hpinsOk
  have h0 : 0 < pre.headers.size := Nat.pos_of_ne_zero hne
  obtain ⟨proof0, hproof0⟩ := hproofOf 0 _ (Array.getElem?_eq_getElem h0)
  have hpm : pm ≠ [] := by
    obtain ⟨hshape0, hactive0, -⟩ := hparts 0 _ _ (Array.getElem?_eq_getElem h0) hproof0
    have hne0 : activeIndices proof0.active ≠ [] := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro hnil
      have := h.1.1.1.1.1.1.1.1.1.2
      rw [hnil] at this
      exact absurd this (by decide)
    have hact0 : proof0.active.size = sys.circuits.size := by
      have h := hshape0
      simp only [Stark.shapeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      exact h.1.1.1.1.1.1.1.1.1.1.2
    exact pinnedMessage_ne_nil hpinsAll (Array.getElem_mem h0) (hactive0 ▸ hact0)
      (hactive0 ▸ hne0) hmainW
  have hpmd : digestsIn pm = [] := digestsIn_pinnedMessage a.pinned
  have hpinsShard : ∀ i hdr, pre.headers[i]? = some hdr →
      shardPinsOk sys hdr.active (a.pinned.getD i #[]) = true := by
    intro i hdr hh
    have hp := hpinsAll
    simp only [pinsOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
    obtain ⟨hpsz, hpall⟩ := hp
    have hi : i < pre.headers.size := (Array.getElem?_eq_some_iff.mp hh).1
    have hpi : a.pinned[i]? = some (a.pinned.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
    refine hpall (hdr, a.pinned.getD i #[]) (List.mem_iff_getElem?.mpr ⟨i, ?_⟩)
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨hh, hpi⟩
  have hone : ∀ (i : ℕ) (hdr : ShardHeader Goldilocks D)
      (proof : Proof Goldilocks GoldilocksExt3 D (PrunedPaths D) (PrunedPaths D)),
      pre.headers[i]? = some hdr → a.batch.proofs[i]? = some proof →
      ¬ ConstraintFailJW starkModel sys (PinOk sys (starkModel.ext.toModel
            (pinnedChalsOf s₀ starkModel sys f a).1) (pinVals starkModel (a.pinned.getD i #[]))) θ
          (starkModel.baseRows (spongeCommittedRow l))
          proof.active proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
          (starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.1)
          (starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.2)
          (starkModel.ext.toModel (claimsAccumulator (pinnedChalsOf s₀ starkModel sys f a).2.1
            (pinnedChalsOf s₀ starkModel sys f a).2.2 hdr.claims).2)
          (proof.intermediateAccumulators.map starkModel.ext.toModel) ∧
        logMaxHeight sys.fri.logBlowup
            (starkShape sys starkModel.extData.d proof.active proof.logDegrees) ≤ 32 ∧
        PinnedTranscript
          (sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N Dmax) θ B
            (pinPcsMultiH sys (Dmax + sys.fri.logBlowup) Kmax θ))
          m0 pm l
          (starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).1)
          (starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.1)
          (starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.2) := by
    intro i hdr proof hh hp
    have hi : i < B.shards :=
      lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hh).1 hcov.covered.shards
    have hk' : (a.batch.proofs.toList.take B.shards)[i]? = some proof := by
      rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hp
    obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
      outcome_shardsCompPinnedSponge s₀ starkModel sys B true _ _ _ _ 0 hout i hk'
    rw [Nat.zero_add] at hcomp
    set next := nextMsgPinned (fslots := fslots) (slots := slots) (width := width) true
      starkModel sys (proof.withPaths #[] #[]) m0 pm [observeNat i] (a.pinned.getD i #[])
    set ms := fun j => next j (fsTranscriptA fFS next j)
    obtain ⟨hz, hβ, hγ, hs⟩ := pinnedChallenges_ufree starkModel fFS m0 pm (ms := ms) rfl rfl hpm
      (by
        show [Observation.ext (rep starkModel (tLastField (fsTranscriptA fFS next 2)))] = _
        rw [tLastField_fsTranscriptA_S fFS next 1]; rfl)
    have hs' := hs.observe fFS starkModel.toFieldModel (observeNat i)
    have h := hshardOk i hdr proof hh hp
    simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hshape, hactive⟩, hstage1⟩, hlogs⟩, hcl, hcheck⟩ := h
    have hshardIdx : (maxLogDegVariant sys B N Dmax).shard
        (.ext (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
          UStateTensor.init m0)).2 pm)).2.1 :: ([observeNat i] ++ secondMessage proof)) = i := by
      dsimp only [maxLogDegVariant]
      exact batchVariant_shard starkModel.base sys B hcast _ (hi.le.trans hN.shards) _
    have hpinsP : shardPinsOk sys proof.active (a.pinned.getD i #[]) = true := by
      rw [← hactive]; exact hpinsShard i hdr hh
    refine shard_goodPinnedMultiSponge s₀ starkModel sys θ B hcap (maxLogDegVariant sys B N Dmax)
      hfixed hheightOk hθρ hθ1 himp
      sdoomedPinnedL_nil hgood hf proof m0 pm [observeNat i]
      (a.pinned.getD i #[]) hm0 hpmd (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).1
      (lookupChallenges chal (chal.observeAll (chal.sampleExt (chal.observeAll
        UStateTensor.init m0)).2 pm)).2.1 _
      (chal.sampleExt (chal.observeAll UStateTensor.init m0)).1 (hdr := hdr)
      (by rw [hshardIdx]; exact hh)
      (by rw [hshardIdx, pinsOf_pinnedMessage hpinsAll]) hpinsP hactive hstage1 hlogs
      (by
        rw [hdigs, ← hstage1]
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hh), rfl⟩))
      (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
      hshape _ hz hβ hγ hs' rfl hcheck
  obtain ⟨hdr0, hh0⟩ : ∃ hdr0, pre.headers[0]? = some hdr0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  obtain ⟨-, -, msgs, chals, hPm, hml, hcl3, hraw0, hraw1, hcom0, hzf, hβf, hγf⟩ :=
    hone 0 hdr0 proof0 hh0 hproof0
  have htwoPairs : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ 32 := by
    intro q hq
    obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, -, hlogs⟩ := hparts _ _ _ hh hproof
    obtain ⟨-, htwo, -⟩ := hone _ _ _ hh hproof
    rw [hactive] at hp
    rw [hlogs]
    exact (height_le_logMaxHeight_of_mem (d := starkModel.extData.d) hp).trans htwo
  have hpd := hPm.1 pre (by rw [hraw0]; exact hdec) hpre hcov.rows htwoPairs
  rw [hraw1, pinsOf_pinnedMessage hpinsAll] at hpd
  have htake : (chals.take 3).map (·.field) =
      [tFieldAt chals 0, tFieldAt chals 1, tFieldAt chals 2] := by
    match chals, hcl3 with
    | c0 :: c1 :: c2 :: rest, _ => rfl
  rw [htake, hzf, hβf, hγf] at hpd
  have hd : PinnedDoomed starkModel sys (starkModel.baseRows (spongeCommittedRow l)) θ pre
      (batchPinVals starkModel a.pinned)
      [starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).1,
        starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.1,
        starkModel.ext.toModel (pinnedChalsOf s₀ starkModel sys f a).2.2] := by
    refine (pinnedDoomed_congr (fun hdr hh => ?_) (fun root hroot => ?_) _ _).mp hpd
    · refine baseRows_congr starkModel ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hh, rfl⟩)
    · refine baseRows_congr starkModel ?_
      rw [hcom0]
      refine ite_eq_left ?_
      rw [hdigs, hroot]
      exact List.mem_append_left _ List.mem_cons_self
  exact fun hviol => hviol (exists_balanced_of_pinnedChecks Fp3Model.two_ne_zero hplain a.pinned hsz
    (fun i hdr proof hh hp => by
      obtain ⟨hshape, hactive, hstage1, hlogs⟩ := hparts i hdr proof hh hp
      have h := hshardOk i hdr proof hh hp
      simp only [shardOkPinned, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hres, htwo, -⟩ := hone i hdr proof hh hp
      exact ⟨hshape, hactive, hstage1, hlogs, h.2.1, htwo, hres⟩)
    hd hmsgs hzero)

/-- Deterministic pruned-sponge variable-arity batch soundness in a good log of `sdoomedPinnedL`
with `maxLogDegVariant sys B N Dmax` and `pinPcsMultiH sys (Dmax + sys.fri.logBlowup) Kmax θ`.
Works for arbitrary `sys.maxLogDegree` (including real decoded EP1 keys with `sys.maxLogDegree = 28`). -/
theorem verifyBatchPinnedMultiPrunedSpongeJ_good_maxLogDeg {fslots slots width : ℕ}
    (s₀ : D) (sys : System Goldilocks D) (Dmax Kmax : ℕ) (θ : ℝ) (B : Bounds)
    (hcap : 0 < sys.fri.maxLogArity)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ Dmax)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ Kmax)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : Fp3Model) = (b : Fp3Model) → a = b)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N Dmax) θ B
        (pinPcsMultiH sys (Dmax + sys.fri.logBlowup) Kmax θ)) s₀
      (pinnedSpongeMaxSteps B 32) l)
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : PAttemptPruned Goldilocks GoldilocksExt3 D)
    {l₀ : Log (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompPinnedSponge s₀ starkModel sys B true
      (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned
      (a.batch.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f a = true)
    (hcov : BatchCoveredPinned sys B a)
    (hdegD : ∀ hdr ∈ a.batch.preamble.headers,
      ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax) :
    ¬ BatchViolatesPinnedJ s₀ starkModel sys θ l f a :=
  verifyBatchPinnedMultiPrunedSpongeJ_good_maxLogDeg_of_imp s₀ sys Dmax Kmax θ B hcap hplain
    hfixed hheightOk hN hcast hmainW hθρ hθ1
    (sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH sys B N Dmax Kmax θ hpreH hk)
    hgood hf a hout hacc hcov hdegD

/-- Deterministic pruned-sponge variable-arity batch soundness at `Kmax = 32` using `SupportedP.cap`
directly (no static `hk` hypothesis needed). -/
theorem verifyBatchPinnedMultiPrunedSpongeJ_good_maxLogDeg_k32 {fslots slots width : ℕ}
    (s₀ : D) (sys : System Goldilocks D) (Dmax : ℕ) (θ : ℝ) (B : Bounds)
    (hcap : 0 < sys.fri.maxLogArity)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ Dmax)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : Fp3Model) = (b : Fp3Model) → a = b)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width)}
    (hgood : GoodLogSponge
      (sdoomedPinnedL starkModel sys (maxLogDegVariant sys B N Dmax) θ B
        (pinPcsMultiH sys (Dmax + sys.fri.logBlowup) 32 θ)) s₀
      (pinnedSpongeMaxSteps B 32) l)
    {f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : PAttemptPruned Goldilocks GoldilocksExt3 D)
    {l₀ : Log (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompPinnedSponge s₀ starkModel sys B true
      (batchFirstMessage sys a.batch.preamble) (pinnedMessage a.pinned) a.pinned
      (a.batch.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchPinnedPrunedSpongeAccepts s₀ starkModel sys true f a = true)
    (hcov : BatchCoveredPinned sys B a)
    (hdegD : ∀ hdr ∈ a.batch.preamble.headers,
      ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax) :
    ¬ BatchViolatesPinnedJ s₀ starkModel sys θ l f a :=
  verifyBatchPinnedMultiPrunedSpongeJ_good_maxLogDeg_of_imp s₀ sys Dmax 32 θ B hcap hplain
    hfixed hheightOk hN hcast hmainW hθρ hθ1
    (sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 sys B N Dmax θ hpreH)
    hgood hf a hout hacc hcov hdegD

omit [Inhabited D] [DecidableEq D] in
/-- The 133-bit pinning inequalities at list size `L` imply the weaker 128-bit `Admissible.pinningOk`
check at the same list size `L` (used by `pinnedFixedTranscriptSimulationSqM`). -/
theorem pinningOk_of_133 (L : ℕ) (B : BatchBounds) (sys : System Goldilocks D)
    (hC : 4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (L.choose 2 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    (hNp : Admissible.boundsMax sys B < Goldilocks.order) :
    Admissible.pinningOk Goldilocks.order 3 L B sys = true := by
  have hpow : 4 * 2 ^ 128 ≤ 4 * 2 ^ 133 := by decide
  have hch : L * (L - 1) / 2 = L.choose 2 := Nat.choose_two_right L |>.symm
  simp only [Admissible.pinningOk, Admissible.securityOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hNp⟩
  · exact (Nat.mul_le_mul_right _ hpow).trans hC
  · exact (Nat.mul_le_mul_right _ hpow).trans hZ
  · rw [hch]; exact (Nat.mul_le_mul_right _ hpow).trans hpin
  · exact (Nat.mul_le_mul_right _ hpow).trans hβ
  · exact (Nat.mul_le_mul_right _ hpow).trans hγ

/-- **Generic fixed-trace keyed variable-arity pinned batch soundness at `(3 / 4) / 2 ^ 133`,
charging squeeze queries**, given any implication from `pinPcsMultiH` to `pinPcsMulti`. -/
theorem soundness_pinnedFixed_multi_133_sq_of_imp [Fintype D] [Nonempty D] {fslots slots width : ℕ}
    (s₀ : D) (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (Dmax Kmax L : ℕ) (θ : ℝ)
    (hcap : 0 < sys.fri.maxLogArity)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      (L : ℕ) + 1)
    (hstep : ∀ d : D, PinPcsStep
      (pinPcsMultiH (fslots := fslots) (slots := slots) (width := width)
        (sys.withFixedCommit d) (Dmax + sys.fri.logBlowup) Kmax θ)
      ((3 / 4 : ℝ) / 2 ^ 133))
    (hadm : sys.admissible = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hT : fixedTraceOk sys T = true)
    (hC : 4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (L.choose 2 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (himp : ∀ (d : D) msgs (chals : List (UTensorAns Fp3Model fslots slots width)),
      sdoomedPinnedL starkModel (sys.withFixedCommit d)
        (maxLogDegVariant (sys.withFixedCommit d) B.toBounds N Dmax) θ B.toBounds
        (pinPcsMultiH (sys.withFixedCommit d) (Dmax + (sys.withFixedCommit d).fri.logBlowup)
          Kmax θ) msgs chals →
      sdoomedPinnedL starkModel (sys.withFixedCommit d)
        (maxLogDegVariant (sys.withFixedCommit d) B.toBounds N Dmax) θ B.toBounds
        (pinPcsMulti starkModel (sys.withFixedCommit d) θ) msgs chals)
    (hfslots : 32 ≤ fslots) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true ∧
            BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
              (attempt out.1).2 ∧
            (∀ hdr ∈ (attempt out.1).2.batch.preamble.headers,
              ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax) ∧
            statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
              (attempt out.1).2.batch.preamble.messages = true ∧
            ¬ BatchStatementHolds starkModel sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hmainW := Admissible.mainWidthOk_sound hmainOk
  have := fp3Model_charP
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : (1 : ℝ) < θ * 2 ^ sys.fri.logBlowup := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ sys.fri.logBlowup := by positivity
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * (2 : ℝ) ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith
  have hkeyed := keyedFamily_sdoomedPinnedFamMultiH (fslots := fslots) (slots := slots)
    (width := width) sys Dmax Kmax θ B.toBounds N
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := doomedAll (sdoomedPinnedFamMultiH sys Dmax Kmax θ B.toBounds N))
      (r := pinnedSpongeMaxSteps B.toBounds 32) (by positivity)
      (hstep_doomedAll hkeyed (by positivity) fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedPinnedL
          (M := starkModel) (sys := sys.withFixedCommit d)
          (V := maxLogDegVariant (sys.withFixedCommit d) B.toBounds N Dmax)
          (θ := θ) (B := B.toBounds)
          (Pd := pinPcsMultiH (sys.withFixedCommit d) (Dmax + sys.fri.logBlowup) Kmax θ)
          (L := L) (εpcs := (3 / 4 : ℝ) / 2 ^ 133)
          (by positivity) hθ0 hθ1 hgap hL hfslots (hstep d) hlen m hd).mono_right
          (roundErrP_le_133 (sys.withFixedCommit d) B.toBounds L hC hZ hβ hγ hpin msgs.length))
      (queryBound_batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true hadv attempt)
      (queryBoundOn_batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hdegD, hstmt, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [pinnedFixedAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hknown₁ : TreeKnown l₁ r (fixedMats starkModel sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats starkModel sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ starkModel sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats starkModel sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hgood' : GoodLogSponge
      (sdoomedPinnedL starkModel sys' (maxLogDegVariant sys' B.toBounds N Dmax) θ B.toBounds
        (pinPcsMultiH sys' (Dmax + sys'.fri.logBlowup) Kmax θ)) s₀
      (pinnedSpongeMaxSteps B.toBounds 32) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hj := verifyBatchPinnedMultiPrunedSpongeJ_good_maxLogDeg_of_imp s₀ sys' Dmax Kmax θ B.toBounds
    hcap (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) hfixed hheightOk
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
    (Fp3Model.natCast_inj_le hNp) hmainW hθρ hθ1 (himp d) hgood' hf pa hcomp hacc hcov hdegD
  refine hj fun ⟨w, hpairs, _, hbal⟩ => hnot ?_
  have hpre' : PreOk sys' B.toBounds pa.batch.preamble := preOk_of_accepts hacc hcov
  have hpre : PreOk sys B.toBounds pa.batch.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  obtain ⟨S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩ :=
    intBalanced_batchItemsJ_of_checks (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
      (fun q hq => (hpairs q hq).2) hbal hkey hstmt
  refine ⟨w, fun q hq i => ?_, fun q hq hfix i hi => ?_,
    ⟨_, _, _, _, fun q hq => (hpairs q hq).2⟩, S, R, hS, hW, hR, hsum, hperm, hint, hsent⟩
  · exact Polynomial.natDegree_le_iff_degree_le.mpr
      (Order.le_of_lt_succ (by exact_mod_cast (hpairs q hq).1.1 i))
  · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
    exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_accepts hacc hhdr) hθ hp hfix (hpairs q hq).1 i hi

/-- **Generic fixed-trace keyed variable-arity pinned batch soundness at `(3 / 4) / 2 ^ 133`,
charging squeeze queries**, for any `sys` (regardless of `sys.maxLogDegree`, including decoded
EP1 keys with `sys.maxLogDegree = 28`), over all batches whose active trace log-degrees are at
most `Dmax` and static tensor challenge count is at most `Kmax`. -/
theorem soundness_pinnedFixed_multi_133_sq [Fintype D] [Nonempty D] {fslots slots width : ℕ}
    (s₀ : D) (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (Dmax Kmax L : ℕ) (θ : ℝ)
    (hcap : 0 < sys.fri.maxLogArity)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      (L : ℕ) + 1)
    (hstep : ∀ d : D, PinPcsStep
      (pinPcsMultiH (fslots := fslots) (slots := slots) (width := width)
        (sys.withFixedCommit d) (Dmax + sys.fri.logBlowup) Kmax θ)
      ((3 / 4 : ℝ) / 2 ^ 133))
    (hadm : sys.admissible = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hT : fixedTraceOk sys T = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ Dmax)
    (hk : tensorNumChallenges (maxWidthBound sys 3) +
        tensorNumChallenges (9 * sys.circuits.size) ≤ Kmax)
    (hC : 4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (L.choose 2 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true ∧
            BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
              (attempt out.1).2 ∧
            (∀ hdr ∈ (attempt out.1).2.batch.preamble.headers,
              ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax) ∧
            statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
              (attempt out.1).2.batch.preamble.messages = true ∧
            ¬ BatchStatementHolds starkModel sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_pinnedFixed_multi_133_sq_of_imp s₀ sys T B Dmax Kmax L θ hcap hθ0 hθ1 hgap hL
    hstep hadm hmainOk hkey hT hC hZ hβ hγ hpin hN hNp
    (fun d => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH (sys.withFixedCommit d) B.toBounds N
      Dmax Kmax θ hpreH hk)
    hfslots hadv hadvS attempt

/-- **Generic fixed-trace keyed variable-arity pinned batch soundness at `(3 / 4) / 2 ^ 133` for
`Kmax = 32`, charging squeeze queries**, using `SupportedP.cap` directly (no static `hk`
hypothesis needed). -/
theorem soundness_pinnedFixed_multi_133_sq_k32 [Fintype D] [Nonempty D] {fslots slots width : ℕ}
    (s₀ : D) (sys : System Goldilocks D) (T : FixedTrace Goldilocks) (B : BatchBounds)
    (Dmax L : ℕ) (θ : ℝ)
    (hcap : 0 < sys.fri.maxLogArity)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      (L : ℕ) + 1)
    (hstep : ∀ d : D, PinPcsStep
      (pinPcsMultiH (fslots := fslots) (slots := slots) (width := width)
        (sys.withFixedCommit d) (Dmax + sys.fri.logBlowup) 32 θ)
      ((3 / 4 : ℝ) / 2 ^ 133))
    (hadm : sys.admissible = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hT : fixedTraceOk sys T = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ Dmax)
    (hC : 4 * 2 ^ 133 * (L * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (L * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (L.choose 2 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true ∧
            BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
              (attempt out.1).2 ∧
            (∀ hdr ∈ (attempt out.1).2.batch.preamble.headers,
              ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ Dmax) ∧
            statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
              (attempt out.1).2.batch.preamble.messages = true ∧
            ¬ BatchStatementHolds starkModel sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
  soundness_pinnedFixed_multi_133_sq_of_imp s₀ sys T B Dmax 32 L θ hcap hθ0 hθ1 hgap hL
    hstep hadm hmainOk hkey hT hC hZ hβ hγ hpin hN hNp
    (fun d => sdoomedPinnedL_pinPcsMulti_of_pinPcsMultiH_k32 (sys.withFixedCommit d) B.toBounds N
      Dmax θ hpreH)
    hfslots hadv hadvS attempt

/-- **Fixed-trace keyed variable-arity pinned batch soundness at Endpoint 1
`FriParams.compact400KBBalanced` (`θ = 289 / 1024`, `L = 13`, `(3 / 4) / 2 ^ 133`), charging
squeeze queries**, for any `sys` (including real decoded EP1 keys with `sys.maxLogDegree = 28`),
over all batches whose active trace log-degrees are at most `23` (`kCol + kOpen ≤ 32` is enforced
automatically by `SupportedP.cap`, so no static `hk` hypothesis is needed). -/
theorem soundness_pinnedFixed_ep1Balanced_289_133_sq [Fintype D] [Nonempty D]
    {fslots slots width : ℕ} (s₀ : D) (sys : System Goldilocks D) (T : FixedTrace Goldilocks)
    (B : BatchBounds) (hfri : sys.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true) (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order B sys = true) (hT : fixedTraceOk sys T = true)
    (hpreH : ∀ ci, Nat.log2 (sys.circuits.getD ci default).preprocessedHeight ≤ 23)
    (hC : 4 * 2 ^ 133 * (13 * (constraintBound sys 3 - 1)) ≤ 3 * Goldilocks.order ^ 3)
    (hZ : 4 * 2 ^ 133 * (13 * zetaBound sys + cosetBound sys) ≤ 3 * Goldilocks.order ^ 3)
    (hβ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds) ≤ 3 * Goldilocks.order ^ 3)
    (hγ : 4 * 2 ^ 133 * (2 * rowItemBound B.toBounds * lenBound sys B.toBounds) ≤
      3 * Goldilocks.order ^ 3)
    (hpin : 4 * 2 ^ 133 * (78 * B.toBounds.rows) ≤ 3 * Goldilocks.order ^ 3)
    {N : ℕ} (hN : BoundsLE sys B.toBounds N) (hNp : N < Goldilocks.order)
    (hfslots : 32 ≤ fslots) (hslots : 59 ≤ slots) (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            pinnedFixedAccepts s₀ starkModel sys T true f (attempt out.1) = true ∧
            BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
              (attempt out.1).2 ∧
            (∀ hdr ∈ (attempt out.1).2.batch.preamble.headers,
              ∀ pos < (activeIndices hdr.active).length, hdr.logDegrees.getD pos 0 ≤ 23) ∧
            statementOk sys (preambleClaims (attempt out.1).2.batch.preamble)
              (attempt out.1).2.batch.preamble.messages = true ∧
            ¬ BatchStatementHolds starkModel sys T B (attempt out.1).2.batch.preamble)
      (batchExperimentPinnedFixed s₀ starkModel sys T B.toBounds true adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 133) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hcap : 0 < sys.fri.maxLogArity := by rw [hfri]; decide
  have hlb : sys.fri.logBlowup = 4 := by rw [hfri]; rfl
  exact soundness_pinnedFixed_multi_133_sq_k32 s₀ sys T B 23 13 (289 / 1024) hcap
    (by positivity) (by norm_num) (by rw [hlb]; norm_num) (by rw [hlb]; norm_num)
    (fun d => by
      have h27 : 23 + sys.fri.logBlowup = 27 := by omega
      rw [h27]
      exact pinPcsStep_multiH_ep1Balanced_289_133_k (sys.withFixedCommit d) hfri le_rfl
        hfslots hslots hwidth)
    hadm hmainOk hkey hT hpreH hC hZ hβ hγ
    (by rw [show Nat.choose 13 2 = 78 by decide]; exact hpin) hN hNp hfslots hadv hadvS attempt

end KeyedMulti133

end Cryptix.CertiFRI.P3.GoldilocksExt3
