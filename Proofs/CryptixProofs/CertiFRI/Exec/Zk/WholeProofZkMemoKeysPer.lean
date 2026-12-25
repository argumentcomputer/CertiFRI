import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybridPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoKeys

/-!
# Unpredictable keys of the prover and of the simulator, per-circuit widths and slices

`proverUnpredictable_of_keys` and `simUnpredictable_of_keys` of `WholeProofZkMemoKeys.lean` for
the model `HCircuitPer`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.ByteZk (progRun progRun_queryBind_of_lookup progRun_queryBind_of_fresh)
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial
open Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Zk.HidingHeights hiding accs assemble colCore cols colView coreAcc coreCols coreHyb
  coreHyb_uniform coreMask corePre corePre_coreHyb coreSlices coreSlices_coreHyb FriRest HChal
  HCore HGood HHonest HRand HShapeOk HView hyb1 hyb1_eq_hyb2 hyb2 hyb2_eq_assemble lift1
  lift1_agree lift1_spec lift2 lift2_agree lift2_spec maskAcc_uniform maskCore mask_eval_uniform
  masks maskView mem_MPts_c mem_MPts_lm mem_ptSetL_gx mem_ptSetL_x MPts natDegree_realW_lt
  natDegree_simW_lt natDegree_witW_lt Opn pow_ne_one_of_mem_ptSetL Pre ptSetL ptView quot
  quot_mul_den Rand real_eq_hyb1 realPre realView realW roll_agree rollDeg rollPts simFri simW
  slices sliceView tailCore top_residue tvCol_uniform UVec witW xAcc xCols xMasks XRand xSlices zg
open Cryptix.CertiFRI.Zk.HidingHeightsMask hiding assembleM coreAccM coreColsM coreHybM coreHyb_uniformM
  coreMaskAt coreMaskM corePre_coreHybM corePreM coreSlices_coreHybM coreSlicesM HCoreM HGoodM
  hyb1_eq_hyb2M hyb2_eq_assembleM lift1_agreeM lift2_agreeM maskAcc_uniformM maskCoreM
  mask_eval_uniformM mem_MPtsP_c mem_MPtsP_lm MPtsP MPtsP_subset numAtM_coreMaskAt
  pow_ne_one_of_mem_ptSetLM ReadsOnly real_eq_hyb1M roll_agreeM top_residueM tvCol_uniformM
open Cryptix.CertiFRI.Zk.HidingHeightsPer Cryptix.CertiFRI.Zk.HidingHeightsPerMask

section Unpred

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]

/-- **Where the keys of the memoized code come from** (named, deterministic). For every
statement whose table covers the fixed tree, every algebraic part with `Ok` (trees that fit the
salt table) and every salt table: every query of every outcome of the memoized code from the
empty log carries, at a position `W st x` fixes, a digest answered earlier in the log (node
inputs: the left child; transcript inputs: the state's leading digest, or the stage-1 root in
the first message), or a salt of the table (salted leaf inputs). -/
def CodeKeysFrom (pk : ProvingKey) (fuel : ℕ) (W : KStmt → DomainSep.KeyedInput → Finset Digest)
    (Ok : HidingAlg → Prop) (nF H L : ℕ) : Prop :=
  ∀ (st : KStmt) (alg : HidingAlg) (σ : SaltRnd nF H L),
    Cover (saltedMats pk.fixed pk.fixedSalt) st.2 → Ok alg →
      QOK (AnsOr (W st) (SaltHit σ)) (codeK pk fuel st alg (saltsOf σ)) []

/-- **`ProverUnpredictable` of the whole prover from `CodeKeysFrom`**, for any relation whose
statements carry a covering table, at `N · w / |Digest| + (nF + 3) · H · L / |Salt|`. -/
theorem proverUnpredictable_of_keys (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    {W : KStmt → DomainSep.KeyedInput → Finset Digest} {Ok : HidingAlg → Prop} {N wd : ℕ}
    (hK : CodeKeysFrom pk fuel W Ok nF H L) (hok : ∀ wt r, Ok (algOf wt r))
    (hq : ∀ st wt ρ, (wholeProve C₀ pk fuel algOf nF H L st wt ρ).QueryBound N)
    (hw : ∀ st x, (W st x).card ≤ wd) :
    ProverUnpredictable Rel (wholeProve C₀ pk fuel algOf nF H L)
      (N * ((wd : ℝ) / Fintype.card Digest) +
        ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) := by
  intro st wt hR x
  have hpt : ∀ ρ : Rand C₀ WR × SaltRnd nF H L,
      prob (fun _ P => x ∈ P.keys) (wholeProve C₀ pk fuel algOf nF H L st wt ρ) [] ≤
        N * ((wd : ℝ) / Fintype.card Digest) + DecodeZk.ind (SaltHit ρ.2 x) := fun ρ => by
    refine (prob_mem_keys_le_of_QOK (W st) (SaltHit ρ.2) (hq st wt ρ)
      (hK st (algOf wt ρ.1) ρ.2 (hcov st wt hR) (hok wt ρ.1)) x).trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
    exact_mod_cast hw st x
  have hs : avg (fun ρ : Rand C₀ WR × SaltRnd nF H L => DecodeZk.ind (SaltHit ρ.2 x)) =
      avg (fun σ : SaltRnd nF H L => DecodeZk.ind (SaltHit σ x)) := by
    rw [avg_prod]
    show avg (fun _ : Rand C₀ WR => avg (fun σ : SaltRnd nF H L => DecodeZk.ind (SaltHit σ x))) =
      _
    exact avg_const _
  refine (avg_mono hpt).trans ?_
  rw [avg_add, avg_const, hs]
  exact add_le_add le_rfl (avg_saltHit_le x)

/-- **`SimUnpredictable` of the simulator from `CodeKeysFrom`**, at
`B · w / |Digest| + (nF + 3) · H · L / |Salt|`. -/
theorem simUnpredictable_of_keys (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2)
    (fuel : ℕ) (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) {β : Type}
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    {W : KStmt → DomainSep.KeyedInput → Finset Digest} {Ok : HidingAlg → Prop} {N wd : ℕ}
    (hK : CodeKeysFrom pk fuel W Ok nF H L) (hok : ∀ cl c v, Ok (lay cl c v))
    (hq : ∀ st c v (σ : SaltRnd nF H L),
      (codeK pk fuel st (lay st.1 c v) (saltsOf σ)).QueryBound N) (hNB : N ≤ B)
    (hw : ∀ st x, (W st x).card ≤ wd) :
    SimUnpredictable Rel (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B)
      (B * ((wd : ℝ) / Fintype.card Digest) +
        ((nF + 3) * H * L : ℕ) * (1 / (Fintype.card Wire.Salt : ℝ))) := by
  classical
  intro st wt hR x
  rw [← avg_indicator, avg_ite_eq_avg_ind]
  have hpt : ∀ ρ' : (∀ y : Cf, HCoreM rd (dec y)) × SaltRnd nF H L × (Fin B → Digest),
      DecodeZk.ind (x ∈ (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B st
        ρ').2.keys) ≤
        DecodeZk.ind (∃ i, ρ'.2.2 i ∈ W st x) + DecodeZk.ind (SaltHit ρ'.2.1 x) := fun ρ' =>
    ind_mem_keys_progRun_le (W st) (SaltHit ρ'.2.1) (hq st _ _ ρ'.2.1) hNB
      (hK st _ ρ'.2.1 (hcov st wt hR) (hok _ _ _)) x ρ'.2.2
  refine (avg_mono hpt).trans ?_
  have e1 : avg (fun ρ' : (∀ y : Cf, HCoreM rd (dec y)) × SaltRnd nF H L × (Fin B → Digest) =>
      DecodeZk.ind (∃ i, ρ'.2.2 i ∈ W st x)) =
      avg (fun ω : Fin B → Digest => DecodeZk.ind (∃ i, ω i ∈ W st x)) := by
    rw [avg_prod]
    show avg (fun _ : ∀ y : Cf, HCoreM rd (dec y) =>
      avg (fun q : SaltRnd nF H L × (Fin B → Digest) => DecodeZk.ind (∃ i, q.2 i ∈ W st x))) = _
    rw [avg_const, avg_prod]
    show avg (fun _ : SaltRnd nF H L =>
      avg (fun ω : Fin B → Digest => DecodeZk.ind (∃ i, ω i ∈ W st x))) = _
    exact avg_const _
  have e2 : avg (fun ρ' : (∀ y : Cf, HCoreM rd (dec y)) × SaltRnd nF H L × (Fin B → Digest) =>
      DecodeZk.ind (SaltHit ρ'.2.1 x)) =
      avg (fun σ : SaltRnd nF H L => DecodeZk.ind (SaltHit σ x)) := by
    rw [avg_prod]
    show avg (fun _ : ∀ y : Cf, HCoreM rd (dec y) =>
      avg (fun q : SaltRnd nF H L × (Fin B → Digest) => DecodeZk.ind (SaltHit q.1 x))) = _
    rw [avg_const, avg_prod]
    show avg (fun σ : SaltRnd nF H L =>
      avg (fun _ : Fin B → Digest => DecodeZk.ind (SaltHit σ x))) = _
    exact congrArg avg (funext fun σ => avg_const _)
  rw [avg_add, e1, e2]
  exact add_le_add (avg_ind_exists_mem_le (W st x) B |>.trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hw st x)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) (avg_saltHit_le x)

end Unpred

end Cryptix.CertiFRI.Zk.WholeProofPer
