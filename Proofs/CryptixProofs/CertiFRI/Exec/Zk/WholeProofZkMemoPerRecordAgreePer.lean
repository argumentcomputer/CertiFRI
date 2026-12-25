import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybridPer
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoPerRecordAgree

/-!
# Fresh runs agree outside the keys they do not share, per-circuit widths and slices

`freshAgree_holds` of `WholeProofZkMemoPerRecordAgree.lean` for the model `HCircuitPer`. The
argument reads the circuit only through the view the layout receives, so it does not read the
widths or the slice counts.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.Program
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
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

section AgreeP

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- All three stream runs are fresh. -/
def GoodP (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (s : KStmt) (wt : WitBG n w P)
    (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : Prop :=
  ProgFresh (wholeProve C₀ pk fuel algOf nF H L s wt (r, σ)) [] (List.ofFn ω) ∧
    ProgFresh (codeK pk fuel s dummy (saltsOf σ)) [] (List.ofFn ω) ∧
    ProgFresh (codeK pk fuel s (layAlg C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω)
      (saltsOf σ)) [] (List.ofFn ω)

/-- The middle log: the entries the real and the layout run share. -/
noncomputable def agreeLogP (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (pk : ProvingKey)
    (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (s : KStmt) (wt : WitBG n w P)
    (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) : Log ByteAns :=
  agreeLog (realRun C₀ pk fuel algOf s wt r σ ω).2
    (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).2

/-- The hidden keys of the real run: its keys outside the middle log, when all runs are fresh. -/
def hidP₁ (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (s : KStmt) (wt : WitBG n w P)
    (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) (x : DomainSep.KeyedInput) :
    Prop :=
  GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay s wt r σ ω ∧
    x ∈ (realRun C₀ pk fuel algOf s wt r σ ω).2.keys ∧
    x ∉ (agreeLogP C₀ NumOf pk fuel algOf dummy toC dec V lay s wt r σ ω).keys

/-- The hidden keys of the layout run. -/
def hidP₂ (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (s : KStmt) (wt : WitBG n w P)
    (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) (x : DomainSep.KeyedInput) :
    Prop :=
  GoodP C₀ NumOf pk fuel algOf dummy toC dec V lay s wt r σ ω ∧
    x ∈ (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).2.keys ∧
    x ∉ (agreeLogP C₀ NumOf pk fuel algOf dummy toC dec V lay s wt r σ ω).keys

/-- **`FreshAgree`** at the middle log `agreeLogP` and the hidden keys `hidP₁`, `hidP₂`, for
engines whose opened values and final polynomials are empty together. -/
theorem freshAgree_holds (Rel : KStmt → WitBG n w P → Prop)
    (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R)
    (NumOf : Cf → NumFam n w P) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (hobs : ∀ s wt, Rel s wt →
      (∀ r c v, ObsEmptyEq pk (algOf wt r) (lay s.1 c v)) ∧
        ∀ c v, ObsEmptyEq pk dummy (lay s.1 c v)) :
    FreshAgree (nF := nF) (H := H) (L := L) (B := B) C₀ NumOf Rel pk fuel algOf dummy toC dec V
      lay pub (agreeLogP C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₁ C₀ NumOf pk fuel algOf dummy toC dec V lay)
      (hidP₂ C₀ NumOf pk fuel algOf dummy toC dec V lay) := by
  intro s wt hprem r σ ω hfr hfd hfl
  obtain ⟨hrel, hreal, hlayo, hab, hdb⟩ := hprem
  obtain ⟨hoa, hod⟩ := hobs s wt hrel
  set c := streamChal pk fuel dummy s.1 σ ω with hc
  set v := viewAtP C₀ NumOf toC dec V s.1 wt c r with hv
  set a := algOf wt r with ha
  set b := lay s.1 c v with hb
  have hbl : layAlg C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω = b := rfl
  rw [hbl] at hfl
  have fa := progFresh_proofMO_of_code pk fuel s a (saltsOf σ) hfr
  have fd := progFresh_proofMO_of_code pk fuel s dummy (saltsOf σ) hfd
  have fb := progFresh_proofMO_of_code pk fuel s b (saltsOf σ) hfl
  obtain ⟨hshab, hdab⟩ := hab r c v
  obtain ⟨hshdb, hddb⟩ := hdb c v
  -- the challenges
  have cd : runChalOf (logOracle (progRun (hidingSingleProofMOWith pk dummy (saltsOf σ) s.1 fuel
      s.2) [] (List.ofFn ω)).2) pk dummy (saltsOf σ) s.1 fuel = c :=
    streamChal_eq_memo pk fuel dummy s σ ω
  have cb : runChalOf (logOracle (progRun (hidingSingleProofMOWith pk b (saltsOf σ) s.1 fuel
      s.2) [] (List.ofFn ω)).2) pk b (saltsOf σ) s.1 fuel = c :=
    (chal_eq_of_fresh pk hddb hshdb (hod c v) (saltsOf σ) s fuel _ fd fb).symm.trans cd
  have ca : runChalOf (logOracle (progRun (hidingSingleProofMOWith pk a (saltsOf σ) s.1 fuel
      s.2) [] (List.ofFn ω)).2) pk a (saltsOf σ) s.1 fuel = c :=
    (chal_eq_of_fresh pk hdab hshab (hoa r c v) (saltsOf σ) s fuel _ fa fb).trans cb
  -- the algebraic parts and the proofs
  have alb := hlayo c v _ (saltsOf σ) cb
  have ala := hreal r (logOracle (progRun (hidingSingleProofMOWith pk a (saltsOf σ) s.1 fuel
    s.2) [] (List.ofFn ω)).2) (saltsOf σ)
  rw [ca] at ala
  rw [proofK_progRun] at alb ala
  obtain ⟨hres, -, -⟩ := Skel.progRun (skel_hidingSingleProofMOWith pk hdab hshab (hoa r c v)
    (saltsOf σ) s.1 fuel s.2) [] [] (List.ofFn ω) fa fb
  have hpf := hres (ala.trans alb.symm)
  -- the logs
  have nd₁ := nodupKeys_progRun _ [] _ hfr List.nodupKeys_nil
  have nd₂ := nodupKeys_progRun _ [] _ hfl List.nodupKeys_nil
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · show (progRun (codeK pk fuel s a (saltsOf σ)) [] (List.ofFn ω)).1 =
      (progRun (codeK pk fuel s b (saltsOf σ)) [] (List.ofFn ω)).1
    rw [progRun_codeK, progRun_codeK, proofK_progRun, proofK_progRun, hpf]
  · exact dlookup_agree nd₁ (agreeLog_sublist_left _ _) fun h => hx ⟨⟨hfr, hfd, hfl⟩, h⟩
  · exact dlookup_agree nd₂ (agreeLog_sublist_right _ _) fun h => hx ⟨⟨hfr, hfd, hfl⟩, h⟩

end AgreeP

end Cryptix.CertiFRI.Zk.WholeProofPer
