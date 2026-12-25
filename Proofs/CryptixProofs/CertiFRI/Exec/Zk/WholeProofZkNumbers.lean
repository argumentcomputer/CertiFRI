import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkConcreteMain
import CryptixProofs.CertiFRI.Exec.Zk.V6ZkHvzk

/-!
# Numeric bounds on the zero-knowledge loss at the hiding presets

`zkLoss` (`WholeProofZkConcreteMain.lean`) is monotone in every parameter (`zkLoss_mono`), so a
bound at a corner `(LG, QQ, NF, TT, FU)` — first-domain log height `LG`, queries `QQ`, rounds
`NF`, tensor sizes `TT`, grinding fuel `FU` — bounds every key below it (`zkLoss_le_corner`).

At a corner the loss splits as

`saltQN LG NF · (Q₁ + Q₂) / |Salt| + saltKN … / |Salt| + Q₁ / 2^a + c / 2^k + εL`,

where the salt numerators are closed functions of the corner:

* `saltQN LG NF = 2 (NF + 3)(LG + 1) 2^LG`, twice the size of the salt table (the hidden-leaf
  term of the distinguisher's queries and the unpredictability of the first phase);
* `saltKN`: the salt-table collisions `3 U²`, the hidden-leaf term of the prover's own log
  `2 · memoQ · U`, the fixed-tree budget `2 · treeQ LG · U` and the salted freshness terms of
  `epsMemo`.

The remaining constant `c / 2^k` does not depend on the salt. Its main part is the exclusion of
digests with four non-canonical words, `3 B (1 + (2^32 - 1)^4) / 2^256`, with `B` the larger
query count of the memoized and plain provers, which grows with the fuel; the next is the exact
algebraic term `3 / p²`.

The fuel of the shipped prover: its proof-of-work search runs through the field until a witness
passes, so its fuel is not bounded below the order; `fuel < order ≤ 2^64` is the corner `FU = 2^64`
(`*_anyFuel`). The corners `FU = 2^(bits + 7)` are the truncated searches whose failure
probability per search is at most `(1 - 2^-bits)^(2^(bits+7)) ≤ e^-128`.

`perQuery_le_of_saltLen` and `additive_le_of_saltLen` turn `N ≤ saltLen` into the `2^-128`
bounds of the two salt terms, from `X · 2^128 ≤ 2^(8N)` checked at the corner.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof.Numbers

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Zk.WholeProof Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.ChallengerUniform

/-! ## Monotonicity -/

theorem memoQ_mono {q q' fuel fuel' h h' nR nR' T T' : ℕ} (hq : q ≤ q') (hf : fuel ≤ fuel')
    (hh : h ≤ h') (hn : nR ≤ nR') (hT : T ≤ T') :
    memoQ q fuel h nR T ≤ memoQ q' fuel' h' nR' T' := by
  unfold memoQ friOutQ openQ stepQ treeQ
  have : 2 ^ h ≤ 2 ^ h' := Nat.pow_le_pow_right (by norm_num) hh
  gcongr

theorem proverQ_mono {q q' fuel fuel' h h' nR nR' T T' : ℕ} (hq : q ≤ q') (hf : fuel ≤ fuel')
    (hh : h ≤ h') (hn : nR ≤ nR') (hT : T ≤ T') :
    proverQ q fuel h nR T ≤ proverQ q' fuel' h' nR' T' := by
  unfold proverQ friOutQ openQ stepQ treeQ
  have : 2 ^ h ≤ 2 ^ h' := Nat.pow_le_pow_right (by norm_num) hh
  gcongr

/-- The query bound `bK` of the headline: the larger count of the memoized and plain provers. -/
abbrev bMax (q fuel h nR T : ℕ) : ℕ := max (memoQ q fuel h nR T) (proverQ q fuel h nR T)

theorem bMax_mono {q q' fuel fuel' h h' nR nR' T T' : ℕ} (hq : q ≤ q') (hf : fuel ≤ fuel')
    (hh : h ≤ h') (hn : nR ≤ nR') (hT : T ≤ T') : bMax q fuel h nR T ≤ bMax q' fuel' h' nR' T' :=
  max_le_max (memoQ_mono hq hf hh hn hT) (proverQ_mono hq hf hh hn hT)

attribute [local gcongr] qBnd_mono2 epsD_mono epsX_mono

theorem treeQ_mono {h h' : ℕ} (hh : h ≤ h') : treeQ h ≤ treeQ h' := by
  unfold treeQ
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hh)

attribute [local gcongr] treeQ_mono

theorem friM_mono {m m' h h' hF hF' TS TS' nR nR' fuel fuel' : ℕ} (hm : m ≤ m') (hh : h ≤ h')
    (hhF : hF ≤ hF') (hT : TS ≤ TS') (hn : nR ≤ nR') (hf : fuel ≤ fuel') :
    friM m h hF TS nR fuel ≤ friM m' h' hF' TS' nR' fuel' := by
  unfold friM stepQ
  gcongr

theorem schedEx_mono' {T T' m m' : ℕ} (hT : T ≤ T') (hm : m ≤ m') : schedEx T m ≤ schedEx T' m' :=
  schedEx_mono hT hm

theorem betaS_mono' {m m' h h' : ℕ} (hm : m ≤ m') (hh : h ≤ h') : betaS m h ≤ betaS m' h' := by
  unfold betaS
  gcongr

theorem deltaZ_mono {M M' : ℕ} (h : M ≤ M') : deltaZ M ≤ deltaZ M' := by
  unfold deltaZ
  gcongr

theorem deltaS_mono {k k' M M' C C' : ℕ} (hk : k ≤ k') (hM : M ≤ M') (hC : C ≤ C') :
    deltaS k M C ≤ deltaS k' M' C' := by
  have := rejectProb_nonneg ChallengerState.rejectionFuel
  unfold deltaS
  gcongr

theorem deltaP_mono {f f' M M' : ℕ} (hf : f ≤ f') (hM : M ≤ M') : deltaP f M ≤ deltaP f' M' := by
  unfold deltaP powEB
  gcongr

theorem epsP_mono {k k' M M' C C' : ℕ} (hk : k ≤ k') (hM : M ≤ M') (hC : C ≤ C') :
    epsP k M C ≤ epsP k' M' C' := by
  unfold epsP
  gcongr
  exact deltaS_mono hk hM hC

attribute [local gcongr] friM_mono schedEx_mono' betaS_mono' deltaZ_mono deltaS_mono deltaP_mono
  epsP_mono

theorem epsStark_mono {m m' h h' LS LS' NN NN' : ℕ} (hm : m ≤ m') (hh : h ≤ h') (hL : LS ≤ LS')
    (hN : NN ≤ NN') : epsStark m h LS NN ≤ epsStark m' h' LS' NN' := by
  unfold epsStark
  gcongr

theorem epsFri_mono {m m' h h' LSF LSF' NNF NNF' hF hF' nR nR' TS TS' fuel fuel' q q' : ℕ}
    (hm : m ≤ m') (hh : h ≤ h') (hL : LSF ≤ LSF') (hN : NNF ≤ NNF') (hhF : hF ≤ hF')
    (hn : nR ≤ nR') (hT : TS ≤ TS') (hf : fuel ≤ fuel') (hq : q ≤ q') :
    epsFri m h LSF NNF hF nR TS fuel q ≤ epsFri m' h' LSF' NNF' hF' nR' TS' fuel' q' := by
  have hfm := friM_mono hm hh hhF hT hn hf
  have hb := betaS_mono' hm hh
  have ht := treeQ_mono hh
  unfold epsFri
  generalize friM m h hF TS nR fuel = F at *
  generalize friM m' h' hF' TS' nR' fuel' = F' at *
  generalize betaS m h = b at *
  generalize betaS m' h' = b' at *
  generalize treeQ h = t at *
  generalize treeQ h' = t' at *
  have := qBnd_nonneg (8 * fuel + 8) F
  have := qBnd_nonneg extQ F
  have := epsX_nonneg F
  have : (0 : ℝ) ≤ LSF * (F / (Fintype.card Wire.Salt : ℝ)) + NNF * (F / Fintype.card Digest) :=
    by positivity
  gcongr

theorem epsMemo_mono {q q' fuel fuel' h h' LS LS' NN NN' hF hF' LSF LSF' NNF NNF' nR nR' TS
      TS' : ℕ} (hq : q ≤ q') (hf : fuel ≤ fuel') (hh : h ≤ h') (hL : LS ≤ LS') (hN : NN ≤ NN')
    (hhF : hF ≤ hF') (hLF : LSF ≤ LSF') (hNF : NNF ≤ NNF') (hn : nR ≤ nR') (hT : TS ≤ TS') :
    epsMemo q fuel h LS NN hF LSF NNF nR TS ≤ epsMemo q' fuel' h' LS' NN' hF' LSF' NNF' nR' TS' :=
  add_le_add (epsStark_mono le_rfl hh hL hN) (epsFri_mono le_rfl hh hLF hNF hhF hn hT hf hq)

theorem epsLay_mono {nF nF' H H' L L' B B' : ℕ} (hn : nF ≤ nF') (hH : H ≤ H') (hL : L ≤ L')
    (hB : B ≤ B') : epsLay nF H L B ≤ epsLay nF' H' L' B' := by
  unfold epsLay
  gcongr

theorem epsHid_mono {Q2 Q2' M M' nF nF' H H' L L' B B' : ℕ} {ε ε' : ℝ} (hQ : Q2 ≤ Q2')
    (hM : M ≤ M') (hn : nF ≤ nF') (hH : H ≤ H') (hL : L ≤ L') (hB : B ≤ B') (hε : ε ≤ ε') :
    epsHid Q2 M nF H L B ε ≤ epsHid Q2' M' nF' H' L' B' ε' := by
  have := epsLay_mono hn hH hL hB
  unfold epsHid hiddenLoss
  gcongr

theorem lawLoss_mono {f f' k k' Mz Mz' MS MS' MP MP' C C' : ℕ} (hf : f ≤ f') (hk : k ≤ k')
    (hz : Mz ≤ Mz') (hS : MS ≤ MS') (hP : MP ≤ MP') (hC : C ≤ C') :
    lawLoss f k Mz MS MP C ≤ lawLoss f' k' Mz' MS' MP' C' := by
  unfold lawLoss
  gcongr

theorem algBad_mono {k k' : ℕ} (hk : k ≤ k') : algBad k ≤ algBad k' := by
  unfold algBad
  gcongr

attribute [local gcongr] epsMemo_mono epsLay_mono epsHid_mono lawLoss_mono algBad_mono

/-- **`zkLoss` is monotone in every parameter.** -/
theorem zkLoss_mono {lg lg' q q' nRd nRd' TS TS' C1 C1' kOpen kOpen' fuel fuel' nF nF' B B'
      hfix hfix' Q1 Q1' Q2 Q2' : ℕ} {εL εL' : ℝ}
    (hlg : lg ≤ lg') (hq : q ≤ q') (hR : nRd ≤ nRd') (hTS : TS ≤ TS') (hC : C1 ≤ C1')
    (hk : kOpen ≤ kOpen') (hfu : fuel ≤ fuel') (hF : nF ≤ nF') (hB : B ≤ B') (hfx : hfix ≤ hfix')
    (hQ1 : Q1 ≤ Q1') (hQ2 : Q2 ≤ Q2') (hε : εL ≤ εL') :
    zkLoss lg q nRd TS C1 kOpen fuel nF B hfix Q1 Q2 εL ≤
      zkLoss lg' q' nRd' TS' C1' kOpen' fuel' nF' B' hfix' Q1' Q2' εL' := by
  have hp : 2 ^ lg ≤ 2 ^ lg' := Nat.pow_le_pow_right (by norm_num) hlg
  have hm := memoQ_mono hq hfu hlg hR hTS
  have ht := treeQ_mono hlg
  have htf := treeQ_mono hfx
  unfold zkLoss
  gcongr

/-- **The loss of a key below a corner is at most the loss at the corner**, with `B` at most the
query bound of the key and `hfix ≤ lg`. -/
theorem zkLoss_le_corner {lg q nRd TS C1 kOpen fuel nF B hfix Q1 Q2 : ℕ} {εL : ℝ}
    (LG QQ NF TT FU : ℕ) (hlg : lg ≤ LG) (hq : q ≤ QQ) (hR : nRd ≤ NF) (hF : nF ≤ NF)
    (hTS : TS ≤ TT) (hC : C1 ≤ TT) (hk : kOpen ≤ TT) (hfu : fuel ≤ FU) (hfx : hfix ≤ lg)
    (hB : B ≤ bMax q fuel lg nRd TS) :
    zkLoss lg q nRd TS C1 kOpen fuel nF B hfix Q1 Q2 εL ≤
      zkLoss LG QQ NF TT TT TT FU NF (bMax QQ FU LG NF TT) LG Q1 Q2 εL :=
  zkLoss_mono hlg hq hR hTS hC hk hfu hF (hB.trans (bMax_mono hq hfu hlg hR hTS))
    (hfx.trans hlg) le_rfl le_rfl le_rfl

/-! ## The salt numerators -/

/-- The salt table `(NF + 3) · (LG + 1) · 2^LG`. -/
abbrev saltU (LG NF : ℕ) : ℕ := (NF + 3) * (LG + 1) * 2 ^ LG

/-- **The per-query salt numerator**: the coefficient of `(Q₁ + Q₂) / |Salt|`. -/
def saltQN (LG NF : ℕ) : ℕ := 2 * saltU LG NF

/-- **The additive salt numerator** at the corner `(LG, QQ, NF, TT, FU)`: the salted freshness
terms of the six `epsMemo`, the salt-table collisions, the hidden-leaf term of the memoized
prover's log and the fixed-tree budget. -/
def saltKN (LG QQ NF TT FU : ℕ) : ℕ :=
  6 * (3 * (2 * 2 ^ LG) * (3 * treeQ LG + 4 * extQ) +
      NF * (2 * 2 ^ LG) * friM 0 LG LG TT NF FU) +
    3 * (saltU LG NF * saltU LG NF) + 2 * memoQ QQ FU LG NF TT * saltU LG NF +
    2 * treeQ LG * saltU LG NF

/-- The rejection probabilities of the challenger are below `2^-200`. -/
theorem rejectProb_le {n : ℕ} (hn : 7 ≤ n) : rejectProb n ≤ 1 / 2 ^ 200 := by
  rw [rejectProb_eq]
  have h0 : (0 : ℝ) ≤ rejectRate := by unfold rejectRate; norm_num
  have h1 : rejectRate ≤ 1 := by unfold rejectRate; norm_num
  calc rejectRate ^ n ≤ rejectRate ^ 7 := pow_le_pow_of_le_one h0 h1 hn
    _ ≤ 1 / 2 ^ 200 := by unfold rejectRate; norm_num

/-- The two rejection probabilities in the loss. -/
theorem rejectProbs_le :
    rejectProb ChallengerState.rejectionFuel ≤ 1 / 2 ^ 200 ∧
      rejectProb (ChallengerState.rejectionFuel - 3) ≤ 1 / 2 ^ 200 :=
  ⟨rejectProb_le (by decide), rejectProb_le (by decide)⟩

/-! ## The corners -/

/-- The salt length as a size: `|Salt| = 2^(8 · saltLen)`. -/
theorem card_wireSalt : (Fintype.card Wire.Salt : ℝ) = 2 ^ (8 * DomainSep.saltLen) := by
  rw [show Fintype.card Wire.Salt = 2 ^ (8 * DomainSep.saltLen) from Exec.card_salt]
  push_cast; rfl

/-- The evaluation of `zkLoss` at a corner: the rejection probabilities are below `2^-200`, the
salt size stays a variable `S`, and the rest is rational arithmetic. -/
macro "zk_corner" q1:ident q2:ident : tactic => `(tactic| (
  obtain ⟨hr1, hr2⟩ := rejectProbs_le
  have hr1' := rejectProb_nonneg ChallengerState.rejectionFuel
  have hr2' := rejectProb_nonneg (ChallengerState.rejectionFuel - 3)
  unfold zkLoss epsHid hiddenLoss epsMemo epsStark epsFri betaS epsLay algBad lawLoss epsP
    deltaZ deltaS deltaP epsD epsX schedEx qBnd powEB
  rw [card_wireSalt, card_digest]
  generalize rejectProb ChallengerState.rejectionFuel = r1 at *
  generalize rejectProb (ChallengerState.rejectionFuel - 3) = r2 at *
  have hS : (0 : ℝ) < 2 ^ (8 * DomainSep.saltLen) := by positivity
  generalize (2 : ℝ) ^ (8 * DomainSep.saltLen) = S at *
  simp only [saltQN, saltKN, saltU, bMax, memoQ, proverQ, friOutQ, openQ, stepQ, treeQ, friM,
    extQ, ChallengerState.rejectionFuel, N3, Goldilocks.order, max_def]
  norm_num
  have ht : 0 ≤ S⁻¹ := inv_nonneg.mpr hS.le
  have h1 : 0 ≤ ($q1 : ℝ) * S⁻¹ := mul_nonneg (Nat.cast_nonneg _) ht
  have h2 : 0 ≤ ($q2 : ℝ) * S⁻¹ := mul_nonneg (Nat.cast_nonneg _) ht
  have h3 : 0 ≤ ($q1 : ℝ) := Nat.cast_nonneg _
  simp only [div_eq_mul_inv] at *
  linarith))

/-! ### Truncated searches, fuel `2^(bits + 7)` -/

/-- `ultraCompact400KBZk` (55 queries, 30-bit query proof of work), fuel `2^37`, first domain
`2^30`, 6 rounds. -/
theorem corner_ultra_30 (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 30 55 6 64 64 64 (2 ^ 37) 6 (bMax 55 (2 ^ 37) 30 6 64) 30 Q1 Q2 εL ≤
      saltQN 30 6 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 30 55 6 64 (2 ^ 37) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 200 + 81 / 2 ^ 86 +
        εL := by
  zk_corner Q1 Q2

/-- `ultraCompact400KBZk`, fuel `2^37`, first domain `2^31`, 19 rounds. -/
theorem corner_ultra_31 (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 31 55 19 64 64 64 (2 ^ 37) 19 (bMax 55 (2 ^ 37) 31 19 64) 31 Q1 Q2 εL ≤
      saltQN 31 19 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 31 55 19 64 (2 ^ 37) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 200 + 65 / 2 ^ 83 +
        εL := by
  zk_corner Q1 Q2

/-- `compact400KBBalanced` (58 queries, 28-bit query proof of work), fuel `2^35`, first domain
`2^30`, 6 rounds. -/
theorem corner_balanced_30 (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 30 58 6 64 64 64 (2 ^ 35) 6 (bMax 58 (2 ^ 35) 30 6 64) 30 Q1 Q2 εL ≤
      saltQN 30 6 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 30 58 6 64 (2 ^ 35) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 200 + 119 / 2 ^ 87 +
        εL := by
  zk_corner Q1 Q2

/-- `compact400KBBalanced`, fuel `2^35`, first domain `2^31`, 19 rounds. -/
theorem corner_balanced_31 (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 31 58 19 64 64 64 (2 ^ 35) 19 (bMax 58 (2 ^ 35) 31 19 64) 31 Q1 Q2 εL ≤
      saltQN 31 19 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 31 58 19 64 (2 ^ 35) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 200 + 79 / 2 ^ 84 +
        εL := by
  zk_corner Q1 Q2

/-- `compact400KBFast` (62 queries, 24-bit query proof of work), fuel `2^31`, first domain
`2^30`, 6 rounds. -/
theorem corner_fast_30 (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 30 62 6 64 64 64 (2 ^ 31) 6 (bMax 62 (2 ^ 31) 30 6 64) 30 Q1 Q2 εL ≤
      saltQN 30 6 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 30 62 6 64 (2 ^ 31) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 200 + 111 / 2 ^ 87 +
        εL := by
  zk_corner Q1 Q2

/-- `compact400KBFast`, fuel `2^31`, first domain `2^31`, 19 rounds. -/
theorem corner_fast_31 (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 31 62 19 64 64 64 (2 ^ 31) 19 (bMax 62 (2 ^ 31) 31 19 64) 31 Q1 Q2 εL ≤
      saltQN 31 19 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 31 62 19 64 (2 ^ 31) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 200 + 67 / 2 ^ 84 +
        εL := by
  zk_corner Q1 Q2

/-! ### The shipped search, any fuel below the order (`FU = 2^64`) -/

/-- `ultraCompact400KBZk`, any fuel, first domain `2^30`, 6 rounds. -/
theorem corner_ultra_30_anyFuel (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 30 55 6 64 64 64 (2 ^ 64) 6 (bMax 55 (2 ^ 64) 30 6 64) 30 Q1 Q2 εL ≤
      saltQN 30 6 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 30 55 6 64 (2 ^ 64) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 180 + 65 / 2 ^ 60 +
        εL := by
  zk_corner Q1 Q2

/-- `ultraCompact400KBZk`, any fuel, first domain `2^31`, 19 rounds. -/
theorem corner_ultra_31_anyFuel (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 31 55 19 64 64 64 (2 ^ 64) 19 (bMax 55 (2 ^ 64) 31 19 64) 31 Q1 Q2 εL ≤
      saltQN 31 19 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 31 55 19 64 (2 ^ 64) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 178 + 72 / 2 ^ 57 +
        εL := by
  zk_corner Q1 Q2

/-- `compact400KBBalanced`, any fuel, first domain `2^30`, 6 rounds. -/
theorem corner_balanced_30_anyFuel (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 30 58 6 64 64 64 (2 ^ 64) 6 (bMax 58 (2 ^ 64) 30 6 64) 30 Q1 Q2 εL ≤
      saltQN 30 6 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 30 58 6 64 (2 ^ 64) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 180 + 65 / 2 ^ 60 +
        εL := by
  zk_corner Q1 Q2

/-- `compact400KBBalanced`, any fuel, first domain `2^31`, 19 rounds. -/
theorem corner_balanced_31_anyFuel (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 31 58 19 64 64 64 (2 ^ 64) 19 (bMax 58 (2 ^ 64) 31 19 64) 31 Q1 Q2 εL ≤
      saltQN 31 19 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 31 58 19 64 (2 ^ 64) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 178 + 72 / 2 ^ 57 +
        εL := by
  zk_corner Q1 Q2

/-- `compact400KBFast`, any fuel, first domain `2^30`, 6 rounds. -/
theorem corner_fast_30_anyFuel (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 30 62 6 64 64 64 (2 ^ 64) 6 (bMax 62 (2 ^ 64) 30 6 64) 30 Q1 Q2 εL ≤
      saltQN 30 6 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 30 62 6 64 (2 ^ 64) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 180 + 65 / 2 ^ 60 +
        εL := by
  zk_corner Q1 Q2

/-- `compact400KBFast`, any fuel, first domain `2^31`, 19 rounds. -/
theorem corner_fast_31_anyFuel (Q1 Q2 : ℕ) (εL : ℝ) :
    zkLoss 31 62 19 64 64 64 (2 ^ 64) 19 (bMax 62 (2 ^ 64) 31 19 64) 31 Q1 Q2 εL ≤
      saltQN 31 19 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 31 62 19 64 (2 ^ 64) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 178 + 72 / 2 ^ 57 +
        εL := by
  zk_corner Q1 Q2

/-! ## The presets at the shipped fuel -/

theorem fuel_le_of_lt_order {fuel : ℕ} (h : fuel < Goldilocks.order) : fuel ≤ 2 ^ 64 := by
  unfold Goldilocks.order at h; omega

/-- **The loss at `ultraCompact400KBZk` for every key with a first domain of at most `2^31`
points, at most 19 rounds, tensor sizes at most 64 and any fuel below the order.** -/
theorem zkLoss_ultra_le {lg q nRd TS C1 kOpen fuel nF B hfix Q1 Q2 : ℕ} {εL : ℝ}
    (hlg : lg ≤ 31) (hq : q ≤ 55) (hR : nRd ≤ 19) (hF : nF ≤ 19) (hTS : TS ≤ 64) (hC : C1 ≤ 64)
    (hk : kOpen ≤ 64) (hfu : fuel < Goldilocks.order) (hfx : hfix ≤ lg)
    (hB : B ≤ bMax q fuel lg nRd TS) :
    zkLoss lg q nRd TS C1 kOpen fuel nF B hfix Q1 Q2 εL ≤
      saltQN 31 19 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 31 55 19 64 (2 ^ 64) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 178 + 72 / 2 ^ 57 +
        εL :=
  (zkLoss_le_corner 31 55 19 64 (2 ^ 64) hlg hq hR hF hTS hC hk (fuel_le_of_lt_order hfu) hfx
    hB).trans (corner_ultra_31_anyFuel Q1 Q2 εL)

/-- **The loss at `compact400KBBalanced`**, under the conditions of `zkLoss_ultra_le`. -/
theorem zkLoss_balanced_le {lg q nRd TS C1 kOpen fuel nF B hfix Q1 Q2 : ℕ} {εL : ℝ}
    (hlg : lg ≤ 31) (hq : q ≤ 58) (hR : nRd ≤ 19) (hF : nF ≤ 19) (hTS : TS ≤ 64) (hC : C1 ≤ 64)
    (hk : kOpen ≤ 64) (hfu : fuel < Goldilocks.order) (hfx : hfix ≤ lg)
    (hB : B ≤ bMax q fuel lg nRd TS) :
    zkLoss lg q nRd TS C1 kOpen fuel nF B hfix Q1 Q2 εL ≤
      saltQN 31 19 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 31 58 19 64 (2 ^ 64) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 178 + 72 / 2 ^ 57 +
        εL :=
  (zkLoss_le_corner 31 58 19 64 (2 ^ 64) hlg hq hR hF hTS hC hk (fuel_le_of_lt_order hfu) hfx
    hB).trans (corner_balanced_31_anyFuel Q1 Q2 εL)

/-- **The loss at `compact400KBFast`**, under the conditions of `zkLoss_ultra_le`. -/
theorem zkLoss_fast_le {lg q nRd TS C1 kOpen fuel nF B hfix Q1 Q2 : ℕ} {εL : ℝ}
    (hlg : lg ≤ 31) (hq : q ≤ 62) (hR : nRd ≤ 19) (hF : nF ≤ 19) (hTS : TS ≤ 64) (hC : C1 ≤ 64)
    (hk : kOpen ≤ 64) (hfu : fuel < Goldilocks.order) (hfx : hfix ≤ lg)
    (hB : B ≤ bMax q fuel lg nRd TS) :
    zkLoss lg q nRd TS C1 kOpen fuel nF B hfix Q1 Q2 εL ≤
      saltQN 31 19 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * DomainSep.saltLen) +
        saltKN 31 62 19 64 (2 ^ 64) / 2 ^ (8 * DomainSep.saltLen) + Q1 / 2 ^ 178 + 72 / 2 ^ 57 +
        εL :=
  (zkLoss_le_corner 31 62 19 64 (2 ^ 64) hlg hq hR hF hTS hC hk (fuel_le_of_lt_order hfu) hfx
    hB).trans (corner_fast_31_anyFuel Q1 Q2 εL)

/-! ## The salt length as a checked choice -/

set_option maxRecDepth 4000 in
/-- **A salt term is below `2^-128` per unit** once `8 · saltLen` covers `128` bits plus the
numerator: from `X · 2^128 ≤ 2^(8N)` and `N ≤ s`. -/
theorem saltTerm_le {X N s : ℕ} (hX : X * 2 ^ 128 ≤ 2 ^ (8 * N)) (hN : N ≤ s) {Q : ℝ}
    (hQ : 0 ≤ Q) : (X : ℝ) * Q / 2 ^ (8 * s) ≤ Q / 2 ^ 128 := by
  have h1 : X * 2 ^ 128 ≤ 2 ^ (8 * s) := hX.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (X : ℝ) * 2 ^ 128 ≤ 2 ^ (8 * s) := by exact_mod_cast h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hQ]

/-- The per-query salt numerator needs `21` bytes at a first domain of `2^30` and 6 rounds, and
`20` do not. -/
theorem saltQN_30_6 :
    saltQN 30 6 * 2 ^ 128 ≤ 2 ^ (8 * 21) ∧ ¬ saltQN 30 6 * 2 ^ 128 ≤ 2 ^ (8 * 20) := by
  norm_num [saltQN, saltU]

/-- The per-query salt numerator needs `22` bytes at a first domain of `2^31` and 19 rounds. -/
theorem saltQN_31_19 :
    saltQN 31 19 * 2 ^ 128 ≤ 2 ^ (8 * 22) ∧ ¬ saltQN 31 19 * 2 ^ 128 ≤ 2 ^ (8 * 21) := by
  norm_num [saltQN, saltU]

/-- The additive salt numerators at fuel `2^(bits + 7)`: `27` bytes at `2^30` and 6 rounds,
`28` at `2^31` and 19 rounds. -/
theorem saltKN_trunc :
    (saltKN 30 55 6 64 (2 ^ 37) * 2 ^ 128 ≤ 2 ^ (8 * 27) ∧
        ¬ saltKN 30 55 6 64 (2 ^ 37) * 2 ^ 128 ≤ 2 ^ (8 * 26)) ∧
      (saltKN 31 55 19 64 (2 ^ 37) * 2 ^ 128 ≤ 2 ^ (8 * 28) ∧
        ¬ saltKN 31 55 19 64 (2 ^ 37) * 2 ^ 128 ≤ 2 ^ (8 * 27)) ∧
      saltKN 30 58 6 64 (2 ^ 35) * 2 ^ 128 ≤ 2 ^ (8 * 27) ∧
      saltKN 31 58 19 64 (2 ^ 35) * 2 ^ 128 ≤ 2 ^ (8 * 28) ∧
      saltKN 30 62 6 64 (2 ^ 31) * 2 ^ 128 ≤ 2 ^ (8 * 27) ∧
      saltKN 31 62 19 64 (2 ^ 31) * 2 ^ 128 ≤ 2 ^ (8 * 28) := by
  norm_num [saltKN, saltU, memoQ, friOutQ, openQ, stepQ, treeQ, friM, extQ,
    ChallengerState.rejectionFuel]

/-- The additive salt numerators at any fuel: `30` bytes at `2^30` and 6 rounds, `31` at
`2^31` and 19 rounds, and one byte less does not suffice. -/
theorem saltKN_anyFuel :
    (saltKN 30 62 6 64 (2 ^ 64) * 2 ^ 128 ≤ 2 ^ (8 * 30) ∧
        ¬ saltKN 30 55 6 64 (2 ^ 64) * 2 ^ 128 ≤ 2 ^ (8 * 29)) ∧
      (saltKN 31 62 19 64 (2 ^ 64) * 2 ^ 128 ≤ 2 ^ (8 * 31) ∧
        ¬ saltKN 31 55 19 64 (2 ^ 64) * 2 ^ 128 ≤ 2 ^ (8 * 30)) := by
  norm_num [saltKN, saltU, memoQ, friOutQ, openQ, stepQ, treeQ, friM, extQ,
    ChallengerState.rejectionFuel]

/-- `saltKN` grows with the queries. -/
theorem saltKN_mono_q {LG q q' NF TT FU : ℕ} (hq : q ≤ q') :
    saltKN LG q NF TT FU ≤ saltKN LG q' NF TT FU := by
  unfold saltKN
  gcongr
  exact memoQ_mono hq le_rfl le_rfl le_rfl le_rfl

/-- **The salt terms of the shipped presets at any fuel, for a salt of at least `31` bytes**:
the per-query term is at most `(Q₁ + Q₂) / 2^128` and the additive term at most `2^-128`, at a
first domain of at most `2^31` points and at most 19 rounds. -/
theorem saltTerms_le_of_saltLen {s q : ℕ} (hs : 31 ≤ s) (hq : q ≤ 62) (Q1 Q2 : ℕ) :
    saltQN 31 19 * ((Q1 : ℝ) + Q2) / 2 ^ (8 * s) ≤ ((Q1 : ℝ) + Q2) / 2 ^ 128 ∧
      (saltKN 31 q 19 64 (2 ^ 64) : ℝ) / 2 ^ (8 * s) ≤ 1 / 2 ^ 128 := by
  refine ⟨saltTerm_le saltQN_31_19.1 (by omega) (by positivity), ?_⟩
  have h := saltTerm_le (X := saltKN 31 q 19 64 (2 ^ 64)) (N := 31) (s := s)
    ((Nat.mul_le_mul_right _ (saltKN_mono_q hq)).trans saltKN_anyFuel.2.1) hs zero_le_one
  simpa using h

/-- The per-query check holds at the current salt length. -/
theorem saltLen_perQuery : 22 ≤ DomainSep.saltLen := by decide

end Cryptix.CertiFRI.Zk.WholeProof.Numbers
