import Mathlib.Algebra.BigOperators.Intervals
import CertiFri.Stark.Zk

/-!
# First facts about the executable `v6-zk` verifier

Lemmas about `CertiFri.Stark.verifyZk` (`CertiFri/Stark/Zk.lean`) that the
soundness proof planned in `docs/v6-zk-verifier.md` (section "Soundness") is
built from. The hiding commitment scheme has its own lemmas next to it
(`CertiFriP3/HidingPruned.lean`: `hidingMmcs_accepts`, `hidingMmcs_query`,
`hidingMmcs_binding`).

## Contents

* `verifyZk_accepts`: what an accepting run of `verifyZk` establishes, check
  by check: the shape, the residual, the grinding witnesses, the claims, the
  out-of-domain point, the tensor cap, the opening proof on the `v6-zk` claims
  and the `v6-zk` constraint checks, with the challenges of the transcript.
* Doubled domains (`claimShape_doubleDomains`, `claimPoints_doubleDomains`,
  `claimValues_doubleDomains`, `widthsUniform_doubleDomains`): doubling the
  domains of the claims changes only the degree bound of each matrix, by one
  in the log; the points, the values and the widths of the claims, and so the
  transcript of the opening proof, are unchanged.
* `openingClaimsZk_unmasked`: for a proof with one active circuit (Endpoint 1),
  the `v6-zk` claims are the `v6` claims with the randomizer appended to the
  quotient round, then doubled.
* `maskDelta_one`: with one active circuit the mask correction is zero in
  every coordinate (as an executable value, `0 + 0`).
* `sum_maskedDelta`: **the masks telescope.** Over any commutative ring, the
  boundary terms `Δ_p = acc_(p+1) - acc_p - [p + 1 < n] U_p + [0 < p] U_(p-1)`
  of the `n` active circuits sum to `acc_n - acc_0`: the masks `U_p` that hide
  the intermediate accumulators cancel in the global lookup balance.

All on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace CertiFri.Exec.Zk

open CertiFri CertiFri.Stark CertiFri.Fri

/-! ## An accepting run -/

section Accepts

variable {σ F EF D : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D]

/-- **What an accepting run of `verifyZk` establishes**, check by check. -/
theorem verifyZk_accepts {zp : ZkParams} {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D}
    {chal : Challenger σ F EF D} {init : σ} {sys : System F D} {claims : Array (Array F)}
    {proof : Proof F EF D inputMmcs.MultiProof friMmcs.MultiProof}
    (h : verifyZk zp inputMmcs friMmcs chal init sys claims proof = true) :
    let lc := lookupChallenges chal (chal.observeAll init (firstMessage sys proof claims))
    let acc := claimsAccumulator lc.1 lc.2.1 claims
    let ch := mainChallenges chal lc.2.2 proof
    shapeOkZk zp sys proof = true ∧ (residual proof == 0) = true
      ∧ powAdmissible zp sys.fri proof.openingProof = true ∧ acc.1 = true
      ∧ zetaOkZk sys proof ch.zeta = true
      ∧ tensorCapOk sys.fri (claimShape (openingClaimsZk sys proof ch.zeta)) = true
      ∧ verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal ch.state sys.fri
          (openingClaimsZk sys proof ch.zeta) proof.openingProof = true
      ∧ constraintsOkZk sys proof lc.1 lc.2.1 acc.2 ch.alpha ch.zeta = true := by
  simp only [verifyZk, checkAfterChallengesZk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hshape, hres⟩, hpow⟩, hacc, ⟨⟨hzeta, hcap⟩, hpcs⟩, hcons⟩ := h
  exact ⟨hshape, hres, hpow, hacc, hzeta, hcap, hpcs, hcons⟩

end Accepts

/-! ## Doubled domains -/

section Double

variable {EF D : Type}

/-- The shape of a matrix with its domain doubled. -/
def MatrixShape.double (s : MatrixShape) : MatrixShape := { s with logDegree := s.logDegree + 1 }

theorem claimShape_doubleDomains (claims : Array (CommitmentOpening EF D)) :
    claimShape (doubleDomains claims) = (claimShape claims).map (·.map MatrixShape.double) := by
  simp [claimShape, doubleDomains, MatrixShape.double, claimedWidth]

theorem claimPoints_doubleDomains (claims : Array (CommitmentOpening EF D)) :
    claimPoints (doubleDomains claims) = claimPoints claims := by
  simp [claimPoints, doubleDomains, List.flatMap_map]

theorem claimValues_doubleDomains (claims : Array (CommitmentOpening EF D)) :
    claimValues (doubleDomains claims) = claimValues claims := by
  simp [claimValues, doubleDomains, List.flatMap_map]

theorem widthsUniform_doubleDomains (claims : Array (CommitmentOpening EF D)) :
    widthsUniform (doubleDomains claims) = widthsUniform claims := by
  simp [widthsUniform, doubleDomains, claimedWidth]

theorem commitments_doubleDomains (claims : Array (CommitmentOpening EF D)) :
    (doubleDomains claims).map (·.commitment) = claims.map (·.commitment) := by
  simp [doubleDomains]

end Double

/-! ## One active circuit -/

section Unmasked

variable {F EF D InputProof CommitProof : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F]
  [ExtensionOps F EF]

/-- **The Endpoint 1 claims.** With one active circuit (no mask), the `v6-zk`
claims are the `v6` claims with the randomizer, opened at `ζ` on the trace
domain, appended to the quotient round, all domains doubled. -/
theorem openingClaimsZk_unmasked (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (zeta : EF) (hm : masked proof = false) :
    openingClaimsZk sys proof zeta =
      doubleDomains ((openingClaims sys proof zeta).modify 2 fun c =>
        { c with matrices := c.matrices.push (matrixOpening (maxLogDegreeOf proof) [zeta]
            (proof.quotientOpened.getD (activeIndices proof.active).length #[])) }) := by
  simp only [openingClaimsZk, hm, Bool.false_eq_true, ↓reduceIte]

/-- With one active circuit the mask correction is zero in every coordinate. -/
theorem maskDelta_one (d : Nat) (row : Array EF) :
    maskDelta d 1 0 row = Array.ofFn (n := d) fun _ => (0 : EF) + 0 := by
  simp [maskDelta]

end Unmasked

/-! ## The masks telescope -/

/-- **The masks telescope.** For `n` active circuits with lookup sums
`acc 0` (entering the first) to `acc n` (leaving the last) and masks
`U 0, …, U (n - 2)`, the boundary terms the `v6-zk` verifier injects
(`circuitOkZk`, `maskDelta`: `Δ_p = acc (p + 1) - acc p - U p + U (p - 1)`, each
mask term present only where that mask exists) sum to `acc n - acc 0`. So the
masks, which hide the intermediate accumulators, drop out of the global lookup
balance; applied coordinate by coordinate to the mask values at the first row. -/
theorem sum_maskedDelta {R : Type} [CommRing R] (n : ℕ) (acc U : ℕ → R) :
    ∑ p ∈ Finset.range n,
        (acc (p + 1) - acc p
          + ((if p + 1 < n then -U p else 0) + (if 0 < p then U (p - 1) else 0)))
      = acc n - acc 0 := by
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (f := acc)]
  suffices h : ∑ p ∈ Finset.range n,
      ((if p + 1 < n then -U p else 0) + (if 0 < p then U (p - 1) else 0)) = 0 by
    rw [h, add_zero]
  cases n with
  | zero => simp
  | succ m =>
    have h1 : ∑ p ∈ Finset.range (m + 1), (if p + 1 < m + 1 then -U p else 0)
        = -∑ p ∈ Finset.range m, U p := by
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mem_range] at hp
      simp [show p + 1 < m + 1 by omega]
    have h2 : ∑ p ∈ Finset.range (m + 1), (if 0 < p then U (p - 1) else 0)
        = ∑ p ∈ Finset.range m, U p := by
      rw [Finset.sum_range_succ']
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl
      intro p _
      simp
    rw [Finset.sum_add_distrib, h1, h2, neg_add_cancel]

/-- The unmasked case of `sum_maskedDelta`: one circuit, no mask. -/
theorem sum_maskedDelta_one {R : Type} [CommRing R] (acc U : ℕ → R) :
    acc 1 - acc 0 + ((if 0 + 1 < 1 then -U 0 else 0) + (if 0 < 0 then U (0 - 1) else 0))
      = acc 1 - acc 0 := by
  simp

end CertiFri.Exec.Zk
