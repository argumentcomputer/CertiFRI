import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkFinal

/-!
# Zero knowledge of the whole hiding single proof, with a scaled first folding challenge

The algebraic sample of a record may read the first folding challenge `β₀` scaled by a nonzero
constant `u` (`scaleβ`): a FRI layout whose round `0` lives on the coset `u · D` folds with
`β₀ · u`. Scaling is a bijection of the sample space, so a uniform sample stays uniform
(`avg_comp_scaleβ`) and the bad-record bound keeps its loss (`wholeBadBound_memo_scaled`).
`nizk_hidingSingle_final_scaled` is `nizk_hidingSingle_final` with `toAlg (toC cl c)` equal to
`scaleβ u (algSampleRC kOpen c)`, at the same loss.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.HidingHeightsMask
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## Scaling the first folding challenge -/

section Scale

variable {k : ℕ}

/-- The algebraic sample with its first folding challenge `β₀` multiplied by `u`. -/
def scaleβ (u : Fp3Model) (s : DecodeZk.AlgSample k) : DecodeZk.AlgSample k :=
  (s.1, s.2.1, s.2.2.1, u * s.2.2.2)

theorem scaleβ_inv_scaleβ {u : Fp3Model} (hu : u ≠ 0) (s : DecodeZk.AlgSample k) :
    scaleβ u⁻¹ (scaleβ u s) = s := by
  simp only [scaleβ, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

theorem scaleβ_scaleβ_inv {u : Fp3Model} (hu : u ≠ 0) (s : DecodeZk.AlgSample k) :
    scaleβ u (scaleβ u⁻¹ s) = s := by
  simp only [scaleβ, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]

/-- For `u ≠ 0`, `scaleβ u` is a permutation of the sample space. -/
def scaleβEquiv {u : Fp3Model} (hu : u ≠ 0) : DecodeZk.AlgSample k ≃ DecodeZk.AlgSample k where
  toFun := scaleβ u
  invFun := scaleβ u⁻¹
  left_inv := scaleβ_inv_scaleβ hu
  right_inv := scaleβ_scaleβ_inv hu

/-- A uniform sample scaled by `u ≠ 0` is uniform. -/
theorem avg_comp_scaleβ {u : Fp3Model} (hu : u ≠ 0) (f : DecodeZk.AlgSample k → ℝ) :
    avg (fun s => f (scaleβ u s)) = avg f :=
  avg_equiv (scaleβEquiv hu) f

end Scale

/-! ## The bad-record bound -/

section Bad

variable {nF H L B : ℕ} {Cf : Type}

/-- **The bad-record bound with a scaled first folding challenge**: `wholeBadBound_memo` for an
algebraic sample equal to `scaleβ u` of the challenges' sample, `u ≠ 0`. The law of the stream
run's sample is read through `scaleβ u⁻¹`, which gives the challenges' sample, against the test
`f ∘ scaleβ u`, whose uniform average is that of `f`. -/
theorem wholeBadBound_memo_scaled {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (pk : ProvingKey)
    (fuel : ℕ) (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Good : Cf → Prop)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) → Good x)
    (Mz MS MP C1 Qc : ℕ) (hfuel : fuel < Goldilocks.order) {u : Fp3Model} (hu : u ≠ 0)
    (htoAlg : ∀ cl c, toAlg (toC cl c) = scaleβ u (algSampleRC kOpen c)) {N : ℕ}
    (hQ : ∀ (cl : ByteZk.Claims) (σ : SaltRnd nF H L),
      (hidingSingleProofO pk dummy (saltsOf σ) cl fuel).QueryBound N) (hNB : N ≤ B)
    (hM : ∀ salts cl, (preZO pk dummy salts cl).QueryBound Mz) (hMS : Mz + extQ ≤ MS)
    (hMP : MS + (C1 + kOpen) * extQ + Qc ≤ MP)
    (hshape : ∀ x z, 2 ≤ Fri.tensorNumChallenges (mwOf pk dummy x z) ∧
      Fri.tensorNumChallenges (mwOf pk dummy x z) ≤ C1 ∧
      Fri.tensorNumChallenges (moOf pk dummy x z) = kOpen ∧
      (Fri.claimValues (clOf pk dummy x z)).toList ≠ [])
    (hround : ∀ x z,
      1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk dummy x z))).length)
    (hQc : ∀ (salts : HidingSalts) x z (t : Fri.TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
        [dummy.friRound (mkSR dummy x z).ch t #[] 0] (salts.fri 0)).QueryBound Qc) :
    WholeBadBound pk fuel dummy toC Good nF H L B
      (ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
        lawLoss fuel kOpen Mz MS MP C1) := by
  refine wholeBadBound_of_law oR pk fuel dummy toC toAlg Good hgood fun cl₀ cl f hf0 hf1 => ?_
  have h := streamAlgLaw_memo pk dummy fuel kOpen Mz MS MP C1 Qc hfuel (toC cl₀)
    (fun x => scaleβ u⁻¹ (toAlg x))
    (fun c => by simp only [htoAlg, scaleβ_inv_scaleβ hu]) hQ hNB hM hMS hMP hshape hround hQc cl
    (fun a => f (scaleβ u a)) (fun a => hf0 _) (fun a => hf1 _)
  simp only [streamChalMO_eq, scaleβ_scaleβ_inv hu, avg_comp_scaleβ hu] at h
  exact h

end Bad

/-! ## Zero knowledge -/

section Main

variable {n w S P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

open Classical in
/-- `nizk_hidingSingle` with the algebraic sample `scaleβ u` of the challenges' sample, `u ≠ 0`,
at the same loss. -/
theorem nizk_hidingSingle_scaled (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) {εL : ℝ} (hεL : 0 ≤ εL) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF wd : ℕ} {εl εh : ℝ} (hεl : 0 ≤ εl) (hεh : 0 ≤ εh)
    {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Mz MS MP C1 Qc : ℕ)
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hdlL : ∀ cl c v, DimsLe pk (lay cl c v) hD nR TS)
    (hB : memoQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hBD : proverQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) →
      FriGoodAt C₀ NumOf rd dec rs Q Pq sc x)
    {u : Fp3Model} (hu : u ≠ 0)
    (htoAlg : ∀ cl c, toAlg (toC cl c) = scaleβ u (algSampleRC kOpen c))
    (hM : ∀ salts cl, (preZO pk dummy salts cl).QueryBound Mz) (hMS : Mz + extQ ≤ MS)
    (hMP : MS + (C1 + kOpen) * extQ + Qc ≤ MP)
    (hshD : ∀ x z, 2 ≤ Fri.tensorNumChallenges (mwOf pk dummy x z) ∧
      Fri.tensorNumChallenges (mwOf pk dummy x z) ≤ C1 ∧
      Fri.tensorNumChallenges (moOf pk dummy x z) = kOpen ∧
      (Fri.claimValues (clOf pk dummy x z)).toList ≠ [])
    (hround : ∀ x z,
      1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk dummy x z))).length)
    (hQc : ∀ (salts : HidingSalts) x z (t : Fri.TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
        [dummy.friRound (mkSR dummy x z).ch t #[] 0] (salts.fri 0)).QueryBound Qc)
    (hrep : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt →
      LayReproducesP C₀ NumOf pk algOf toC dec (friV rs cw Q Pq sc er) lay st.1 wt)
    (hdimR : ∀ wt r cl c v,
      ClaimShapeEq pk (algOf wt r) (lay cl c v) ∧ SameDimsK pk (algOf wt r) (lay cl c v))
    (hdimD : ∀ cl c v, ClaimShapeEq pk dummy (lay cl c v) ∧ SameDimsK pk dummy (lay cl c v))
    (hfl : LayoutFresh C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) nF H L B εl)
    (hag : FreshAgree C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) M H₁ H₂)
    (hhid : HiddenUnhit C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) M H₁ H₂ Q2
      εh)
    {W : KStmt → DomainSep.KeyedInput → Finset Digest} {Ok : HidingAlg → Prop}
    (hK : CodeKeysFrom pk fuel W Ok nF H L) (hok : ∀ wt r, Ok (algOf wt r))
    (hokL : ∀ cl c v, Ok (lay cl c v)) (hw : ∀ st x, (W st x).card ≤ wd)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProve C₀ pk fuel algOf nF H L) -
      simGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)|
      ≤ ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS + εl + εh) +
          ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
              lawLoss fuel kOpen Mz MS MP C1) +
            (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD))))) +
        (treeQ hfix + Q1 : ℕ) *
          ((memoQ pk.pub.sys.fri.numQueries fuel hD nR TS * ((wd : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) +
            (B * ((wd : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)))) := by
  have hq : ∀ st wt ρ, (wholeProve C₀ pk fuel algOf nF H L st wt ρ).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st wt ρ =>
    qb_hidingSingleProveMOWith (hdl wt ρ.1) (saltsOf ρ.2) st.1 fuel st.2
  have hqD : ∀ st (σ : SaltRnd nF H L), (codeK pk fuel st dummy (saltsOf σ)).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st σ =>
    qb_hidingSingleProveMOWith hdlD (saltsOf σ) st.1 fuel st.2
  have hqL : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound
        (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st c v σ =>
    qb_hidingSingleProveMOWith (hdlL st.1 c v) (saltsOf σ) st.1 fuel st.2
  have hcov : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt →
      Cover (saltedMats pk.fixed pk.fixedSalt) st.2 := fun _ _ h => h.2.1
  have hbad := wholeBadBound_memo_scaled (nF := nF) (H := H) (L := L) oR pk fuel dummy toC toAlg
    (FriGoodAt C₀ NumOf rd dec rs Q Pq sc) hgood Mz MS MP C1 Qc hfuel hu htoAlg
    (fun cl σ => qb_hidingSingleProofO hdlD (saltsOf σ) cl fuel) hBD hM hMS hMP hshD hround hQc
  have hε0 := epsMemo_nonneg pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS
  have hb0 : 0 ≤ ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
      lawLoss fuel kOpen Mz MS MP C1 := by
    have h1 : 0 ≤ ByteZk.algBad kOpen := by unfold ByteZk.algBad; positivity
    have h2 : (0 : ℝ) ≤ 2 / (Goldilocks.order : ℝ) ^ 3 := by positivity
    have := lawLoss_nonneg fuel kOpen Mz MS MP C1
    linarith
  have hBG := streamBGLaw_of_dims (nF := nF) (H := H) (L := L) pk fuel dummy hdlD hBD
  have hδBG : 0 ≤ deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD) := by
    have := hBG #[] (fun _ => 0) (fun _ => le_rfl) (fun _ => zero_le_one)
    simpa only [avg_const, zero_add] using this
  have hu : ∀ M' : ℕ, (0 : ℝ) ≤ M' * ((wd : ℝ) / Fintype.card Digest) +
      ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) := fun _ => by positivity
  exact nizk_hidingSingle_parts C₀ NumOf hC hR rd hread claimsOf εL pk fuel algOf dummy toC dec
    rs cw Q Pq sc er lay (fun cl c v => algPartAt pk (lay cl c v) c) M H₁ H₂ ms hq hB
    (fun st wt hRel => algRealizesRunP_of_reproduces C₀ NumOf pk fuel algOf st toC dec _ lay wt
      (hrep st wt hRel))
    (fun st => layOpensP_algPartAt C₀ NumOf pk fuel st toC dec lay) hdimR hdimD
    (realFresh_of_shape _ C₀ pk fuel algOf hq hB hfuel hH hL hms hnR hcov)
    (dummyFresh_of_shape _ pk fuel dummy hqD hB hfuel hH hL hmsD hnR hcov)
    hfl hag hhid hbad hBG
    (proverUnpredictable_of_keys C₀ _ pk hcov fuel algOf hK hok hq hw)
    (simUnpredictable_of_keys C₀ NumOf rd _ pk hcov fuel dummy toC dec _ lay hK hokL hqL hB hw)
    (by linarith) (hu _) (hu _) hh A1 A2 hA1 hA2

open Classical in
/-- `nizk_hidingSingle_disch` with the algebraic sample `scaleβ u` of the challenges' sample,
`u ≠ 0`, at the same loss. -/
theorem nizk_hidingSingle_disch_scaled (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) {εL : ℝ} (hεL : 0 ≤ εL) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF : ℕ} {εh : ℝ} (hεh : 0 ≤ εh)
    {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Mz MS MP C1 Qc : ℕ)
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hdlL : ∀ cl c v, DimsLe pk (lay cl c v) hD nR TS)
    (hB : memoQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hBD : proverQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hmsL : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) →
      FriGoodAt C₀ NumOf rd dec rs Q Pq sc x)
    {u : Fp3Model} (hu : u ≠ 0)
    (htoAlg : ∀ cl c, toAlg (toC cl c) = scaleβ u (algSampleRC kOpen c))
    (hM : ∀ salts cl, (preZO pk dummy salts cl).QueryBound Mz) (hMS : Mz + extQ ≤ MS)
    (hMP : MS + (C1 + kOpen) * extQ + Qc ≤ MP)
    (hshD : ∀ x z, 2 ≤ Fri.tensorNumChallenges (mwOf pk dummy x z) ∧
      Fri.tensorNumChallenges (mwOf pk dummy x z) ≤ C1 ∧
      Fri.tensorNumChallenges (moOf pk dummy x z) = kOpen ∧
      (Fri.claimValues (clOf pk dummy x z)).toList ≠ [])
    (hround : ∀ x z,
      1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk dummy x z))).length)
    (hQc : ∀ (salts : HidingSalts) x z (t : Fri.TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
        [dummy.friRound (mkSR dummy x z).ch t #[] 0] (salts.fri 0)).QueryBound Qc)
    (hrep : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt →
      LayReproducesP C₀ NumOf pk algOf toC dec (friV rs cw Q Pq sc er) lay st.1 wt)
    (hdimR : ∀ wt r cl c v,
      ClaimShapeEq pk (algOf wt r) (lay cl c v) ∧ SameDimsK pk (algOf wt r) (lay cl c v))
    (hdimD : ∀ cl c v, ClaimShapeEq pk dummy (lay cl c v) ∧ SameDimsK pk dummy (lay cl c v))
    (hobsR : ∀ wt r cl c v, ObsEmptyEq pk (algOf wt r) (lay cl c v))
    (hobsD : ∀ cl c v, ObsEmptyEq pk dummy (lay cl c v))
    (hhid : HiddenUnhit C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel algOf dummy toC
      dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c)
      (agreeLogP (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf pk fuel algOf dummy toC dec
        (friV rs cw Q Pq sc er) lay)
      (hidP₁ (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf pk fuel algOf dummy toC dec
        (friV rs cw Q Pq sc er) lay)
      (hidP₂ (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf pk fuel algOf dummy toC dec
        (friV rs cw Q Pq sc er) lay) Q2 εh)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProve C₀ pk fuel algOf nF H L) -
      simGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)|
      ≤ ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            ((((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)) +
              ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
              B * (((1 + (2 ^ 32 - 1) ^ 4 : ℕ) : ℝ) / Fintype.card Digest)) + εh) +
          ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
              lawLoss fuel kOpen Mz MS MP C1) +
            (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD))))) +
        (treeQ hfix + Q1 : ℕ) *
          ((memoQ pk.pub.sys.fri.numQueries fuel hD nR TS *
                (((2 : ℕ) : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) +
            (B * (((2 : ℕ) : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)))) := by
  have hqL : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound
        (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st c v σ =>
    qb_hidingSingleProveMOWith (hdlL st.1 c v) (saltsOf σ) st.1 fuel st.2
  have hfl := layoutFresh_wholeRel C₀ NumOf claimsOf εL pk fuel hfuel algOf dummy toC dec
    (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) hmsL hnR hqL hB
  have hag := freshAgree_holds (nF := nF) (H := H) (L := L) (B := B)
    (wholeRel C₀ NumOf claimsOf pk toC εL) C₀ NumOf pk fuel algOf dummy toC dec
    (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c)
    fun s wt _ => ⟨fun r c v => hobsR wt r s.1 c v, fun c v => hobsD s.1 c v⟩
  have hεl : (0 : ℝ) ≤ (((nF + 3) * H * L) * ((nF + 3) * H * L) : ℕ) *
      (1 / (Fintype.card Wire.Salt : ℝ)) + ((B * B : ℕ) : ℝ) * (1 / Fintype.card Digest) +
      B * (((1 + (2 ^ 32 - 1) ^ 4 : ℕ) : ℝ) / Fintype.card Digest) := by positivity
  exact nizk_hidingSingle_scaled C₀ NumOf hC hR rd hread claimsOf hεL pk fuel algOf dummy
    toC dec rs cw
    Q Pq sc er lay _ _ _ ms hεl hεh oR toAlg Mz MS MP C1 Qc hdl hdlD hdlL hB hBD hfuel hH hL hnR
    hms hmsD hgood hu htoAlg hM hMS hMP hshD hround hQc hrep hdimR hdimD hfl hag hhid
    (codeKeysFrom_memo pk fuel hnR) hms hmsL (fun _ x => card_Wset_le _ x) hh A1 A2 hA1 hA2

open Classical in
/-- **Zero knowledge of the whole hiding single proof, with every layout-hybrid residual
discharged and a scaled first folding challenge**: `nizk_hidingSingle_final` with the algebraic
sample `scaleβ u` of the challenges' sample, `u ≠ 0`, at the same loss. -/
theorem nizk_hidingSingle_final_scaled (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (claimsOf : WitBG n w P → ByteZk.Claims) {εL : ℝ} (hεL : 0 ≤ εL) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {Q1 Q2 hfix hD nR TS h LS NN hF LSF NNF : ℕ}
    {kOpen : ℕ} (oR : Fin (2 ^ kOpen)) (toAlg : Cf → DecodeZk.AlgSample kOpen)
    (Mz MS MP C1 Qc : ℕ)
    (hdl : ∀ wt r, DimsLe pk (algOf wt r) hD nR TS) (hdlD : DimsLe pk dummy hD nR TS)
    (hdlL : ∀ cl c v, DimsLe pk (lay cl c v) hD nR TS)
    (hB : memoQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hBD : proverQ pk.pub.sys.fri.numQueries fuel hD nR TS ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L) (hnR : nR ≤ nF)
    (hms : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS)
    (hmsD : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS)
    (hmsL : ∀ cl c v, MemoShape pk (lay cl c v) H L h LS NN hF LSF NNF nR TS)
    (hgood : ∀ x, ¬ (DecodeZk.AlgBad oR (toAlg x) ∨ DecodeZk.BetaBad (toAlg x)) →
      FriGoodAt C₀ NumOf rd dec rs Q Pq sc x)
    {u : Fp3Model} (hu : u ≠ 0)
    (htoAlg : ∀ cl c, toAlg (toC cl c) = scaleβ u (algSampleRC kOpen c))
    (hM : ∀ salts cl, (preZO pk dummy salts cl).QueryBound Mz) (hMS : Mz + extQ ≤ MS)
    (hMP : MS + (C1 + kOpen) * extQ + Qc ≤ MP)
    (hshD : ∀ x z, 2 ≤ Fri.tensorNumChallenges (mwOf pk dummy x z) ∧
      Fri.tensorNumChallenges (mwOf pk dummy x z) ≤ C1 ∧
      Fri.tensorNumChallenges (moOf pk dummy x z) = kOpen ∧
      (Fri.claimValues (clOf pk dummy x z)).toList ≠ [])
    (hround : ∀ x z,
      1 ≤ (Fri.scheduleOfShape pk.pub.sys.fri (Fri.claimShape (clOf pk dummy x z))).length)
    (hQc : ∀ (salts : HidingSalts) x z (t : Fri.TensorSchedule Ext),
      (saltedCommitO .v6ZkSingle saltedExt3EntriesBytes
        [dummy.friRound (mkSR dummy x z).ch t #[] 0] (salts.fri 0)).QueryBound Qc)
    (hrep : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt →
      LayReproducesP C₀ NumOf pk algOf toC dec (friV rs cw Q Pq sc er) lay st.1 wt)
    (hdimR : ∀ wt r cl c v,
      ClaimShapeEq pk (algOf wt r) (lay cl c v) ∧ SameDimsK pk (algOf wt r) (lay cl c v))
    (hdimD : ∀ cl c v, ClaimShapeEq pk dummy (lay cl c v) ∧ SameDimsK pk dummy (lay cl c v))
    (hobsR : ∀ wt r cl c v, ObsEmptyEq pk (algOf wt r) (lay cl c v))
    (hobsD : ∀ cl c v, ObsEmptyEq pk dummy (lay cl c v))
    (hgen : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt → ∀ r c,
      GenOk pk (algOf wt r)
        (lay st.1 c (viewAtP C₀ NumOf toC dec (friV rs cw Q Pq sc er) st.1 wt c r)) c
        ((algOf wt r).opened c.stark) nF H L)
    (hrows : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt → ∀ r c,
      RoundRowsAgree pk (algOf wt r)
        (lay st.1 c (viewAtP C₀ NumOf toC dec (friV rs cw Q Pq sc er) st.1 wt c r)) c)
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) (hA1 : ∀ d, (A1 d).QueryBound Q1)
    (hA2 : ∀ st π, (A2 st π).QueryBound Q2) :
    |realGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProve C₀ pk fuel algOf nF H L) -
      simGame (wholeRel C₀ NumOf claimsOf pk toC εL) (keyedA1 ms A1) A2
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B)|
      ≤ ((epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS +
            epsLay nF H L B +
            epsHid Q2 (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) nF H L B
              (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS)) +
          ((ByteZk.algBad kOpen + 2 / (Goldilocks.order : ℝ) ^ 3 +
              lawLoss fuel kOpen Mz MS MP C1) +
            (εL + (deltaZ (treeQ hD) + deltaZ (treeQ hD + extQ) + epsD (treeQ hD))))) +
        (treeQ hfix + Q1 : ℕ) *
          ((memoQ pk.pub.sys.fri.numQueries fuel hD nR TS *
                (((2 : ℕ) : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) +
            (B * (((2 : ℕ) : ℝ) / Fintype.card Digest) +
              ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ)))) := by
  have hq : ∀ st wt ρ, (wholeProve C₀ pk fuel algOf nF H L st wt ρ).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st wt ρ =>
    qb_hidingSingleProveMOWith (hdl wt ρ.1) (saltsOf ρ.2) st.1 fuel st.2
  have hqD : ∀ st (σ : SaltRnd nF H L), (codeK pk fuel st dummy (saltsOf σ)).QueryBound
      (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st σ =>
    qb_hidingSingleProveMOWith hdlD (saltsOf σ) st.1 fuel st.2
  have hqL : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound
        (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) := fun st c v σ =>
    qb_hidingSingleProveMOWith (hdlL st.1 c v) (saltsOf σ) st.1 fuel st.2
  have hcov : ∀ st wt, wholeRel C₀ NumOf claimsOf pk toC εL st wt →
      Cover (saltedMats pk.fixed pk.fixedSalt) st.2 := fun _ _ h => h.2.1
  have hhid := hiddenUnhit_agree (B := B) C₀ NumOf (wholeRel C₀ NumOf claimsOf pk toC εL) pk fuel
    algOf dummy toC dec (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c)
    (Q2 := Q2) hrep hobsR hobsD hgen
    (fun st wt hrel r c => openedAgree_of_rows pk _ _ c (hgen st wt hrel r c)
      (hrep st wt hrel c r) (hrows st wt hrel r c))
    (fun st wt r σ => hq st wt (r, σ))
    (realFresh_of_shape _ C₀ pk fuel algOf hq hB hfuel hH hL hms hnR hcov)
    (dummyFresh_of_shape _ pk fuel dummy hqD hB hfuel hH hL hmsD hnR hcov)
    (layoutFresh_wholeRel C₀ NumOf claimsOf εL pk fuel hfuel algOf dummy toC dec
      (friV rs cw Q Pq sc er) lay (fun cl c v => algPartAt pk (lay cl c v) c) hmsL hnR hqL hB)
  have hεh : 0 ≤ epsHid Q2 (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) nF H L B
      (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS) := by
    unfold epsHid
    have := hiddenLoss_nonneg Q2 (memoQ pk.pub.sys.fri.numQueries fuel hD nR TS) ((nF + 3) * H * L)
    have := epsMemo_nonneg pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS
    have := epsLay_nonneg nF H L B
    positivity
  exact nizk_hidingSingle_disch_scaled C₀ NumOf hC hR rd hread claimsOf hεL pk fuel algOf dummy
    toC dec
    rs cw Q Pq sc er lay ms hεh oR toAlg Mz MS MP C1 Qc hdl hdlD hdlL hB hBD hfuel hH hL hnR hms
    hmsD hmsL hgood hu htoAlg hM hMS hMP hshD hround hQc hrep hdimR hdimD hobsR hobsD hhid hh A1 A2
    hA1 hA2

end Main

end Cryptix.CertiFRI.Zk.WholeProof
