import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybrid
import CryptixProofs.CertiFRI.Exec.Zk.HidingHvzkHeightsPerMask
import CryptixProofs.CertiFRI.Exec.Zk.HidingHeightsAveragedPer

/-!
# The whole prover, the simulator and the hybrid step, with per-circuit widths and slices

The objects and the hybrid step of `WholeProofHybrid.lean` for the model `HCircuitPer`: circuit
`c` has its own column width `w c` and its own number `S c` of quotient slices, so the witness
holds `w c` traces for circuit `c` (`Wit n w P`), the numerators read the columns of their own
circuit (`NumFam n w P`), and the honest and simulated views open `Fin (S c) × Fin d` slice
values per circuit. Only the objects that read the model are restated; the bytes of the prover,
the stream runs, the salts and the losses are those of `WholeProofHybrid.lean`.

* `FriGood`: the FRI conditions of `hiding_hvzk_heights_per_fri`.
* `algGap_mask`, `algGap_maskP`: the per-mask algebraic gap from
  `hiding_hvzk_heights_per_fri_mask`.
* `hvzk_of_layHybrid`, `layHybridClose_of_parts`, `avg_badAtP_le`: the hybrid step, whose proof
  does not read the widths or the slice counts.
-/

namespace Cryptix.CertiFRI.Zk.WholeProofPer

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.ByteZk (progRun expect_eq_avg_progRun)
open Cryptix.CertiFRI.Zk.HidingProver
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
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial Module

/-! ## The FRI conditions -/

section FriGood

variable {F K : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F]
variable {d n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ}

/-- The conditions of `hiding_hvzk_heights_per_fri` on the folding schedule `rs`, the query
sets `Q`, `Pq` and the rescalings `s`. -/
structure FriGood (C : HCircuitPer F K d n w S P R) (ch : HChal C WR) (rs : List (ℕ × K))
    (Q : ℕ → Set K) (Pq : ℕ → Finset K) (s : Fin R → K) : Prop where
  hlen : rs.length = R
  hrs : ∀ p ∈ rs, 0 < p.1
  hA : 2 ≤ mrArity rs 0
  hQP : ∀ j i, j < i → i ≤ R → ∀ y ∈ Q j, y ^ mrSeg rs j i ∈ Pq i
  hxQ : ∀ k, algebraMap F K (ch.xs 0 k) ∈ Q 0
  hβ : (conjQuot F ch.ζ).eval (mrChal rs 0) ≠ 0
  hinj : Set.InjOn (fun ρ => ρ ^ mrArity rs 0) {ρ | ρ ∈ (conjQuot F ch.ζ).roots}
  hdisj : ∀ ρ ∈ (conjQuot F ch.ζ).roots, ρ ^ mrArity rs 0 ∉ Pq 1
  hD : finrank F K + ch.mq 0 + 1 ≤ 2 * C.N 0
  hEdeg : mrArity rs 0 * (finrank F K - 1 + (Pq 1).card) + 1 < 2 * C.N 0 - 1
  hPt : ∀ k : Fin R, ∀ y ∈ Pq ((k : ℕ) + 1), s k * y ∈ rollPts ch k
  hnW : ∀ k : Fin R, (rollDeg C k - 1) * mrSeg rs 0 ((k : ℕ) + 1) < 2 * C.N 0 - 1

end FriGood

/-! ## The witness and the prover -/

section Defs

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- The traces of every circuit, `w c` columns for circuit `c`, and the initial accumulators. -/
abbrev Wit (n : ℕ) (w : Fin n → ℕ) (P : ℕ) : Type :=
  ((c : Fin n) → Fin (w c) → GoldilocksField[X]) × (Fin P → Fp3Model)

/-- The witness at every pair of stage-2 challenges `(β, γ)`, read in `Fp3Model`. -/
abbrev WitBG (n : ℕ) (w : Fin n → ℕ) (P : ℕ) : Type := Fp3Model → Fp3Model → Wit n w P

/-- The witness at the stage-2 challenges of the run challenges `c`. -/
noncomputable def witAt (wt : WitBG n w P) (c : RunChal) : Wit n w P :=
  wt (GoldilocksExt3.toModel c.stark.beta) (GoldilocksExt3.toModel c.stark.gamma)

/-- **The keyed prover**: the bytes of the memoized prover on the algebraic part `algOf wt r`,
the salt tapes `saltsOf σ` and the table of the statement. -/
def wholeProve (C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (nF H L : ℕ) :
    KStmt → WitBG n w P → Rand C WR × SaltRnd nF H L → OracleComp ByteAns ByteArray :=
  fun s wt ρ => codeK pk fuel s (algOf wt ρ.1) (saltsOf ρ.2)

end Defs

section Residual

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} {β : Type}

/-- **Freshness of the keyed prover's stream run**: for every statement with a witness, the
programmed keyed prover repeats a query with probability at most `ε`. -/
def RealFresh (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, Rel s wt →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C WR =>
      DecodeZk.ind (¬ ProgFresh (wholeProve C pk fuel algOf nF H L s wt (r, σω.1)) []
        (List.ofFn σω.2)))) ≤ ε

/-- **Freshness of the stream run on `dummy`** at every statement with a witness. -/
def DummyFresh (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, Rel s wt → avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
    DecodeZk.ind (¬ ProgFresh (codeK pk fuel s dummy (saltsOf σω.1)) [] (List.ofFn σω.2))) ≤ ε


end Residual

section Gap

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR : ℕ} {Cf : Type}

/-- Good records for the per-mask simulator: `HGoodM` and the FRI conditions. -/
def FriGoodAtM (C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (dec : Cf → HChal C WR) (rs : Cf → List (ℕ × Fp3Model))
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (s : Cf → Fin R → Fp3Model)
    (x : Cf) : Prop :=
  HGoodM rd C (dec x) ∧ FriGood C (dec x) (rs x) (Q x) (Pq x) (s x)

/-- **The per-mask algebraic gap**: on a good record with an honest witness the honest and the
per-mask simulated views have the same law (`hiding_hvzk_heights_per_fri_mask`); otherwise both
tests lie in `[0, 1]`. -/
theorem algGap_mask (C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (hC : HShapeOk C)
    (hR : 0 < R) (rd : Fin n → Fin P → Prop) [DecidableRel rd] (hread : ReadsOnly C rd)
    (dec : Cf → HChal C WR) (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model)
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (s : Cf → Fin R → Fp3Model)
    {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β) (x : Cf) (wt : Wit n w P)
    (T : HView (dec x) β → ℝ) (hT0 : ∀ v, 0 ≤ T v) (hT1 : ∀ v, T v ≤ 1) :
    |avg (fun r : Rand C WR => T (realView C (dec x) (friV rs cw Q Pq s er x) wt.1 wt.2 r)) -
      avg (fun core : HCoreM rd (dec x) =>
        T (assembleM rd (dec x) (friV rs cw Q Pq s er x) core))| ≤
      DecodeZk.ind (¬ (FriGoodAtM C rd dec rs Q Pq s x ∧ HHonest C wt.1 wt.2)) := by
  by_cases hg : FriGoodAtM C rd dec rs Q Pq s x ∧ HHonest C wt.1 wt.2
  · obtain ⟨⟨hG, hF⟩, hw⟩ := hg
    have hmass := fun y => hiding_hvzk_heights_per_fri_mask (rd := rd) hC hG hw hread hF.hlen hR
      hF.hrs hF.hA (cw x) (Q x) (Pq x) hF.hQP hF.hxQ hF.hβ hF.hinj hF.hdisj hF.hD hF.hEdeg (s x)
      hF.hPt hF.hnW y
    have heq := Zk.Hiding.avg_comp_eq_of_unifMass hmass
      (fun v => T (v.1, v.2.1, er x v.2.2))
    have e : avg (fun r : Rand C WR => T (realView C (dec x) (friV rs cw Q Pq s er x) wt.1 wt.2 r))
        = avg (fun core : HCoreM rd (dec x) =>
          T (assembleM rd (dec x) (friV rs cw Q Pq s er x) core)) :=
      heq
    rw [e, sub_self, abs_zero]
    exact DecodeZk.ind_nonneg _
  · have h1 : DecodeZk.ind (¬ (FriGoodAtM C rd dec rs Q Pq s x ∧ HHonest C wt.1 wt.2)) = 1 := by
      unfold DecodeZk.ind
      simp [hg]
    rw [h1, abs_le]
    have a0 := le_avg_of_le (R := Rand C WR)
      (fun r => hT0 (realView C (dec x) (friV rs cw Q Pq s er x) wt.1 wt.2 r))
    have a1 := avg_le_of_le (R := Rand C WR)
      (fun r => hT1 (realView C (dec x) (friV rs cw Q Pq s er x) wt.1 wt.2 r))
    have b0 := le_avg_of_le (R := HCoreM rd (dec x))
      (fun core => hT0 (assembleM rd (dec x) (friV rs cw Q Pq s er x) core))
    have b1 := avg_le_of_le (R := HCoreM rd (dec x))
      (fun core => hT1 (assembleM rd (dec x) (friV rs cw Q Pq s er x) core))
    constructor <;> linarith

end Gap

section Fresh

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ}

/-- **`RealFresh` from the shape of the algebraic parts**, for a relation whose statements carry
a table covering the fixed tree. -/
theorem realFresh_of_shape (Rel : KStmt → WitBG n w P → Prop)
    (C : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C WR → HidingAlg) {N h LS NN hF LSF NNF nR TS : ℕ}
    (hq : ∀ st wt ρ, (wholeProve C pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L)
    (hs : ∀ wt r, MemoShape pk (algOf wt r) H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2) :
    RealFresh Rel C pk fuel algOf nF H L B
      (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS) := by
  intro st wt hR
  refine (avg_swap3 (fun (r : Rand C WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) =>
    DecodeZk.ind (¬ ProgFresh (wholeProve C pk fuel algOf nF H L st wt (r, σ)) []
      (List.ofFn ω)))).symm.trans_le ?_
  rw [avg_prod]
  refine (avg_mono fun r => ?_).trans (le_of_eq (avg_const _))
  refine le_of_eq_of_le (congrArg avg (funext fun σ => avg_not_progFresh_eq_nfP _
    (hq st wt (r, σ)) hNB)) ?_
  exact avg_nfP_codeK_le pk (algOf wt r) st fuel hfuel hH hL (hs wt r) hnR (hcov st wt hR)

/-- **`DummyFresh` from the shape of the dummy.** -/
theorem dummyFresh_of_shape (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) {N h LS NN hF LSF NNF nR TS : ℕ}
    (hq : ∀ st (σ : SaltRnd nF H L), (codeK pk fuel st dummy (saltsOf σ)).QueryBound N)
    (hNB : N ≤ B) (hfuel : fuel < Goldilocks.order) (hH : 0 < H) (hL : 0 < L)
    (hs : MemoShape pk dummy H L h LS NN hF LSF NNF nR TS) (hnR : nR ≤ nF)
    (hcov : ∀ st wt, Rel st wt → Cover (saltedMats pk.fixed pk.fixedSalt) st.2) :
    DummyFresh Rel pk fuel dummy nF H L B
      (epsMemo pk.pub.sys.fri.numQueries fuel h LS NN hF LSF NNF nR TS) := by
  intro st wt hR
  have e : ∀ σ : SaltRnd nF H L, avg (fun ω : Fin B → Digest =>
      DecodeZk.ind (¬ ProgFresh (codeK pk fuel st dummy (saltsOf σ)) [] (List.ofFn ω))) =
      nfP (codeK pk fuel st dummy (saltsOf σ)) [] := fun σ =>
    avg_not_progFresh_eq_nfP _ (hq st σ) hNB
  calc avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        DecodeZk.ind (¬ ProgFresh (codeK pk fuel st dummy (saltsOf σω.1)) []
          (List.ofFn σω.2)))
      = avg (fun σ : SaltRnd nF H L => avg (fun ω : Fin B → Digest =>
          DecodeZk.ind (¬ ProgFresh (codeK pk fuel st dummy (saltsOf σ)) []
            (List.ofFn ω)))) := avg_prod _
    _ = avg (fun σ : SaltRnd nF H L => nfP (codeK pk fuel st dummy (saltsOf σ)) []) :=
        congrArg avg (funext e)
    _ ≤ _ := avg_nfP_codeK_le pk dummy st fuel hfuel hH hL hs hnR (hcov st wt hR)

end Fresh

section Game

variable {n : ℕ} {w : Fin n → ℕ} {P : ℕ}

/-- **The first phase of the keyed game**: key generation keeping the node table of the fixed
tree over `ms`, then the adversary on the generated root; the statement is the adversary's
claims with the table. -/
def keyedA1 (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St)) :
    OracleComp ByteAns (KStmt × WitBG n w P × St) :=
  (HidingProverKeyed.keygenTableOf ms).bind fun dt =>
    (A1 dt.1).bind fun z => .pure ((z.1, dt.2), z.2.1, z.2.2)

/-- Key generation makes at most `treeQ hfix` queries, `hfix` a bound on the fixed tree's height. -/

theorem qb_keyedA1 (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) {St : Type}
    (A1 : Digest → OracleComp ByteAns (ByteZk.Claims × WitBG n w P × St)) {hfix Q1 : ℕ}
    (hh : Merkle.maxLogHeight (dimsOf ms).toList ≤ hfix) (hA1 : ∀ d, (A1 d).QueryBound Q1) :
    (keyedA1 ms A1).QueryBound (treeQ hfix + Q1) :=
  (qb_keygenTableOf ms hh).bind fun dt =>
    ((hA1 dt.1).bind fun _ => queryBound_pure _ 0).mono (by omega)

end Game

section Circ

variable {n : ℕ} {w S : Fin n → ℕ} {P R : ℕ} {Cf : Type}

/-- The numerators of the circuits, as `HCircuit.Num`. -/
abbrev NumFam (n : ℕ) (w : Fin n → ℕ) (P : ℕ) : Type :=
  (c : Fin n) → (Fin P → Fp3Model) →
    MvPolynomial ((Fin (w c) ⊕ Fin (w c)) ⊕ (Fin P × Fin 3)) Fp3Model[X]

/-- **The circuit of the record `x`**: the shape of `C₀` with the numerators `NumOf x`. -/
def circOf (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)
    (x : Cf) : HCircuitPer GoldilocksField Fp3Model 3 n w S P R :=
  { C₀ with Num := NumOf x }

/-- The shape conditions do not read the numerators. -/
theorem hShapeOk_circOf {C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R} (hC : HShapeOk C₀)
    (NumOf : Cf → NumFam n w P) (x : Cf) : HShapeOk (circOf C₀ NumOf x) :=
  ⟨hC.prime, hC.denMonic, hC.S_pos, hC.N_pos, hC.g_ne, hC.g_pow, hC.g_N⟩

end Circ

/-! ## The simulator, the runs and the named obligations -/

section PerRecord

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} {β : Type}
variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- The honest view at the record `toC cl c`, for the circuit of that record and the witness at
the `(β, γ)` of `c`. -/
noncomputable def viewAtP (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β) (cl : ByteZk.Claims)
    (wt : WitBG n w P) (c : RunChal) (r : Rand C₀ WR) : HView (dec (toC cl c)) β :=
  realView (circOf C₀ NumOf (toC cl c)) (dec (toC cl c)) (V (toC cl c)) (witAt wt c).1
    (witAt wt c).2 r

/-- **The simulator.** From the statement `s = (cl, fx)`, a per-mask core sample for every
record, the salt table and `B` digests: read the challenges `c` of the stream run on `dummy`,
lay the per-mask simulated view at the record `toC cl c` out as an algebraic part, output the
bytes and the programmed log of the memoized code on it. -/
noncomputable def wholeProofSim (rd : Fin n → Fin P → Prop) [DecidableRel rd] (pk : ProvingKey)
    (fuel : ℕ) (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (nF H L B : ℕ) :
    KStmt → ((∀ x : Cf, HCoreM rd (dec x)) × SaltRnd nF H L × (Fin B → Digest)) →
      ByteArray × Log ByteAns :=
  fun s ρ =>
    let c := streamChal pk fuel dummy s.1 ρ.2.1 ρ.2.2
    progRun (codeK pk fuel s (lay s.1 c (assembleM rd (dec (toC s.1 c)) (V (toC s.1 c))
      (ρ.1 (toC s.1 c)))) (saltsOf ρ.2.1)) [] (List.ofFn ρ.2.2)

/-- **The algebraic part of the proof is the image of the honest view at the run's
challenges.** For every oracle `G`, salt tapes and randomness `r`, the algebraic part of the
memoized proof on `algOf wt r` is `pub cl c (viewAtP … cl wt c r)`, `c` the run's challenges and
the witness at the run's `(β, γ)`. -/
def AlgRealizesRun (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (s : KStmt) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (wt : WitBG n w P) : Prop :=
  ∀ (r : Rand C₀ WR) (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts),
    algPartOf (proofK G pk fuel s (algOf wt r) salts) =
      pub s.1 (runChalOf G pk (algOf wt r) salts s.1 fuel)
        (viewAtP C₀ NumOf toC dec V s.1 wt (runChalOf G pk (algOf wt r) salts s.1 fuel) r)

/-- **The layout of a view opens that view**: if the run on `lay cl c v` draws the challenges
`c`, the algebraic part of its proof is `pub cl c v`. -/
def LayOpens (pk : ProvingKey) (fuel : ℕ) (s : KStmt) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart) : Prop :=
  ∀ c v (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts),
    runChalOf G pk (lay s.1 c v) salts s.1 fuel = c →
      algPartOf (proofK G pk fuel s (lay s.1 c v) salts) = pub s.1 c v

/-- The premises of the layout hybrid at the statement `s` and the witness `wt`: the relation,
the realization of the honest proof by its view, the layout opening its view, claims of the same
shape and equal dimensions. -/
def CompPremises (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (s : KStmt) (wt : WitBG n w P) : Prop :=
  Rel s wt ∧ AlgRealizesRun C₀ NumOf pk fuel algOf s toC dec V pub wt ∧
    LayOpens C₀ NumOf pk fuel s toC dec lay pub ∧
    (∀ r c v, ClaimShapeEq pk (algOf wt r) (lay s.1 c v) ∧
      SameDimsK pk (algOf wt r) (lay s.1 c v)) ∧
    (∀ c v, ClaimShapeEq pk dummy (lay s.1 c v) ∧ SameDimsK pk dummy (lay s.1 c v))

/-- The programmed run of the whole prover. -/
def realRun (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (s : KStmt) (wt : WitBG n w P) (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    ByteArray × Log ByteAns :=
  progRun (codeK pk fuel s (algOf wt r) (saltsOf σ)) [] (List.ofFn ω)

/-- The layout of the honest view at the challenges of the stream run on `dummy`. -/
noncomputable def layAlg (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (s : KStmt) (wt : WitBG n w P) (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    HidingAlg :=
  lay s.1 (streamChal pk fuel dummy s.1 σ ω)
    (viewAtP C₀ NumOf toC dec V s.1 wt (streamChal pk fuel dummy s.1 σ ω) r)

/-- The programmed run of the memoized code on the layout of the honest view. -/
noncomputable def layRun (pk : ProvingKey) (fuel : ℕ) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (s : KStmt) (wt : WitBG n w P) (r : Rand C₀ WR) (σ : SaltRnd nF H L) (ω : Fin B → Digest) :
    ByteArray × Log ByteAns :=
  progRun (codeK pk fuel s (layAlg C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω)
    (saltsOf σ)) [] (List.ofFn ω)

/-- **The layout hybrid.** Under the premises, every distinguisher with at most `Q2` queries
separates the programmed whole prover from the programmed memoized code on the layout of the
honest view (both averaged over salts, answers and algebraic randomness) by at most `ε`. -/
def LayHybridClose (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (nF H L B Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ D : ByteArray → OracleComp ByteAns Bool, (∀ π, (D π).QueryBound Q2) →
      |avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
          expect accept (D (realRun C₀ pk fuel algOf s wt r σω.1 σω.2).1)
            (realRun C₀ pk fuel algOf s wt r σω.1 σω.2).2)) -
        avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
          expect accept (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).2))| ≤ ε

/-- **Freshness of the layout run**: under the premises, the programmed memoized code on the
layout of the honest view repeats a query with probability at most `ε`. -/
def LayoutFresh (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (nF H L B : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
      DecodeZk.ind (¬ ProgFresh (codeK pk fuel s
        (layAlg C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2) (saltsOf σω.1)) []
        (List.ofFn σω.2)))) ≤ ε

/-- **Fresh runs agree outside hidden keys** (deterministic). Under the premises, when the
programmed whole prover, the programmed code on `dummy` and the programmed code on the layout
all have fresh queries, the real and the layout run output the same bytes, and their logs agree
with the middle log `M` outside the keys `H₁`, resp. `H₂`. Expected instance: `M` the real log
without the entries of the unopened salted leaves, `H₁`, `H₂` the keys of the unopened salted
leaves of the two runs. -/
def FreshAgree (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) : Prop :=
  ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ r σ ω, ProgFresh (codeK pk fuel s (algOf wt r) (saltsOf σ)) [] (List.ofFn ω) →
      ProgFresh (codeK pk fuel s dummy (saltsOf σ)) [] (List.ofFn ω) →
      ProgFresh (codeK pk fuel s (layAlg C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω)
        (saltsOf σ)) [] (List.ofFn ω) →
      (realRun C₀ pk fuel algOf s wt r σ ω).1 =
          (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).1 ∧
        (∀ x, ¬ H₁ s wt r σ ω x →
          (realRun C₀ pk fuel algOf s wt r σ ω).2.dlookup x = (M s wt r σ ω).dlookup x) ∧
        (∀ x, ¬ H₂ s wt r σ ω x →
          (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σ ω).2.dlookup x =
            (M s wt r σ ω).dlookup x)

/-- **The hidden keys stay unqueried.** Under the premises, a distinguisher with at most `Q2`
queries, run on the bytes of the layout run from the middle log `M`, ends with a key of `H₁` in
its log, plus the same for `H₂`, with average probability at most `ε`. -/
def HiddenUnhit (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey) (fuel : ℕ)
    (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) (Q2 : ℕ) (ε : ℝ) : Prop :=
  ∀ s wt, CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub s wt →
    ∀ D : ByteArray → OracleComp ByteAns Bool, (∀ π, (D π).QueryBound Q2) →
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        prob (fun _ L' => ∃ x ∈ L'.keys, H₁ s wt r σω.1 σω.2 x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2) +
          prob (fun _ L' => ∃ x ∈ L'.keys, H₂ s wt r σω.1 σω.2 x)
            (D (layRun C₀ NumOf pk fuel dummy toC dec V lay s wt r σω.1 σω.2).1)
            (M s wt r σω.1 σω.2))) ≤ ε

/-- **The relation**: the witness publishes the claims, the statement's table covers the fixed
tree, and the witness is honest at all but a fraction `εL` of the pairs `(β, γ)`, for the circuit
of every record `toC cl c` with `c` at those `(β, γ)`. -/
def wholeRel (claimsOf : WitBG n w P → ByteZk.Claims) (pk : ProvingKey)
    (toC : ByteZk.Claims → RunChal → Cf) (εL : ℝ) : KStmt → WitBG n w P → Prop :=
  fun s wt => claimsOf wt = s.1 ∧ Cover (saltedMats pk.fixed pk.fixedSalt) s.2 ∧
    avg (fun bg : Fp3Model × Fp3Model => DecodeZk.ind (¬ ∀ c : RunChal,
      (GoldilocksExt3.toModel c.stark.beta, GoldilocksExt3.toModel c.stark.gamma) = bg →
        HHonest (circOf C₀ NumOf (toC s.1 c)) (wt bg.1 bg.2).1 (wt bg.1 bg.2).2)) ≤ εL

end PerRecord

/-! ## The algebraic gap at a record and the composition -/

section Compose

variable {n : ℕ} {w S : Fin n → ℕ} {P R WR nF H L B : ℕ} {Cf : Type} [Fintype Cf] [DecidableEq Cf]
variable (C₀ : HCircuitPer GoldilocksField Fp3Model 3 n w S P R) (NumOf : Cf → NumFam n w P)

/-- Good records: `HGoodM` and the FRI conditions, for the circuit of the record. -/
def FriGoodAt (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model)
    (x : Cf) : Prop :=
  HGoodM rd (circOf C₀ NumOf x) (dec x) ∧
    FriGood (circOf C₀ NumOf x) (dec x) (rs x) (Q x) (Pq x) (sc x)

/-- The indicator of a bad record or a dishonest witness at the claims `cl` and the
challenges `c`. -/
noncomputable def badAtP (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) (wt : WitBG n w P)
    (cl : ByteZk.Claims) (c : RunChal) : ℝ :=
  DecodeZk.ind (¬ (FriGoodAt C₀ NumOf rd dec rs Q Pq sc (toC cl c) ∧
    HHonest (circOf C₀ NumOf (toC cl c)) (witAt wt c).1 (witAt wt c).2))

omit [Fintype Cf] [DecidableEq Cf] in
/-- **The per-mask algebraic gap at a record**, for the circuit of the record. -/
theorem algGap_maskP (hC : HShapeOk C₀) (hR : 0 < R) (rd : Fin n → Fin P → Prop)
    [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR) (rs : Cf → List (ℕ × Fp3Model))
    (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model) (Pq : Cf → ℕ → Finset Fp3Model)
    (sc : Cf → Fin R → Fp3Model) {β : Type} (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (x : Cf) (wt : Wit n w P) (T : HView (dec x) β → ℝ) (hT0 : ∀ v, 0 ≤ T v)
    (hT1 : ∀ v, T v ≤ 1) :
    |avg (fun r : Rand C₀ WR =>
        T (realView (circOf C₀ NumOf x) (dec x) (friV rs cw Q Pq sc er x) wt.1 wt.2 r)) -
      avg (fun core : HCoreM rd (dec x) =>
        T (assembleM rd (dec x) (friV rs cw Q Pq sc er x) core))| ≤
      DecodeZk.ind (¬ (FriGoodAt C₀ NumOf rd dec rs Q Pq sc x ∧
        HHonest (circOf C₀ NumOf x) wt.1 wt.2)) :=
  algGap_mask (circOf C₀ NumOf x) (hShapeOk_circOf hC NumOf x) hR rd (hread x)
    (Cf := Unit) (fun _ => dec x) (fun _ => rs x) (fun _ => cw x) (fun _ => Q x)
    (fun _ => Pq x) (fun _ => sc x) (fun _ => er x) () wt T hT0 hT1

/-- **The whole prover against the simulator, from the layout hybrid.** If the whole prover
makes at most `N ≤ B` queries, then under the premises every distinguisher with at most `Q2`
queries separates the lazily sampled prover from `wholeProofSim` by at most the layout hybrid's
`ε` plus the average, over salts and answers, of `badAtP` at the challenges of the stream run on
`dummy`: the lazily sampled prover is its programmed run on `B` uniform answers
(`expect_eq_avg_progRun`); the layout run of the honest view and the simulator differ, at fixed
salts and answers, only in the law of the view at the record `toC cl c` (`algGap_maskP`). -/
theorem hvzk_of_layHybrid (Rel : KStmt → WitBG n w P → Prop) (hC : HShapeOk C₀) (hR : 0 < R)
    (rd : Fin n → Fin P → Prop) [DecidableRel rd] (hread : ∀ x, ReadsOnly (circOf C₀ NumOf x) rd)
    (pk : ProvingKey) (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg)
    (dummy : HidingAlg) (toC : ByteZk.Claims → RunChal → Cf)
    (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (cw : Cf → ℕ → Fp3Model) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {β : Type}
    (er : (x : Cf) → FriPart (rs x) (Q x) (Pq x) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    {N Q2 : ℕ} {ε : ℝ}
    (hq : ∀ st wt ρ, (wholeProve C₀ pk fuel algOf nF H L st wt ρ).QueryBound N) (hNB : N ≤ B)
    (hhyb : LayHybridClose C₀ NumOf Rel pk fuel algOf dummy toC dec (friV rs cw Q Pq sc er)
      lay pub nF H L B Q2 ε)
    (st : KStmt) (wt : WitBG n w P)
    (hprem : CompPremises C₀ NumOf Rel pk fuel algOf dummy toC dec (friV rs cw Q Pq sc er) lay
      pub st wt)
    (D : ByteArray → OracleComp ByteAns Bool) (hD : ∀ π, (D π).QueryBound Q2) :
    |avg (fun ρ : Rand C₀ WR × SaltRnd nF H L => expect (fun π P => expect accept (D π) P)
        (wholeProve C₀ pk fuel algOf nF H L st wt ρ) []) -
      avg (fun ρ' => expect accept
        (D (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B
          st ρ').1)
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec (friV rs cw Q Pq sc er) lay nF H L B
          st ρ').2)| ≤
      ε + avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        badAtP C₀ NumOf rd toC dec rs Q Pq sc wt st.1
          (streamChal pk fuel dummy st.1 σω.1 σω.2)) := by
  set V := friV rs cw Q Pq sc er with hV
  let T : (σω : SaltRnd nF H L × (Fin B → Digest)) →
      HView (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) β → ℝ := fun σω v =>
    expect accept (D (progRun (codeK pk fuel st
        (lay st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2) v) (saltsOf σω.1)) []
        (List.ofFn σω.2)).1)
      (progRun (codeK pk fuel st (lay st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2) v)
        (saltsOf σω.1)) [] (List.ofFn σω.2)).2
  have hT0 : ∀ σω v, 0 ≤ T σω v := fun _ _ => expect_nonneg_of accept_nonneg _ _
  have hT1 : ∀ σω v, T σω v ≤ 1 := fun _ _ => expect_le_one_of accept_le_one _ _
  have hreal : avg (fun ρ : Rand C₀ WR × SaltRnd nF H L =>
      expect (fun π P => expect accept (D π) P) (wholeProve C₀ pk fuel algOf nF H L st wt ρ)
        []) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        expect accept (D (realRun C₀ pk fuel algOf st wt r σω.1 σω.2).1)
          (realRun C₀ pk fuel algOf st wt r σω.1 σω.2).2)) := by
    have e : ∀ ρ : Rand C₀ WR × SaltRnd nF H L,
        expect (fun π P => expect accept (D π) P) (wholeProve C₀ pk fuel algOf nF H L st wt ρ)
          [] = avg (fun ω : Fin B → Digest =>
            expect accept (D (realRun C₀ pk fuel algOf st wt ρ.1 ρ.2 ω).1)
              (realRun C₀ pk fuel algOf st wt ρ.1 ρ.2 ω).2) := fun ρ =>
      expect_eq_avg_progRun (fun π P => expect accept (D π) P) _ N B (hq st wt ρ) hNB []
    refine (congrArg avg (funext e)).trans ?_
    exact avg_swap3 (fun r σ ω => expect accept (D (realRun C₀ pk fuel algOf st wt r σ ω).1)
      (realRun C₀ pk fuel algOf st wt r σ ω).2)
  have hsim : avg (fun ρ' : (∀ x : Cf, HCoreM rd (dec x)) × SaltRnd nF H L × (Fin B → Digest) =>
      expect accept (D (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B st
        ρ').1)
        (wholeProofSim C₀ NumOf rd pk fuel dummy toC dec V lay nF H L B st ρ').2) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        avg (fun core : HCoreM rd (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) =>
          T σω (assembleM rd (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2)))
            (V (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) core))) := by
    refine (avg_prod _).trans ((avg_comm _).trans (congrArg avg (funext fun σω => ?_)))
    exact avg_pi_eval (F := fun x => HCoreM rd (dec x))
      (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))
      (fun core => T σω (assembleM rd (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2)))
        (V (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) core))
  have hlayT : avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
      expect accept (D (layRun C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2).1)
        (layRun C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2).2)) =
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
        T σω (viewAtP C₀ NumOf toC dec V st.1 wt (streamChal pk fuel dummy st.1 σω.1 σω.2)
          r))) :=
    rfl
  have hgap : |avg (fun σω : SaltRnd nF H L × (Fin B → Digest) => avg (fun r : Rand C₀ WR =>
      T σω (viewAtP C₀ NumOf toC dec V st.1 wt (streamChal pk fuel dummy st.1 σω.1 σω.2) r))) -
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        avg (fun core : HCoreM rd (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) =>
          T σω (assembleM rd (dec (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2)))
            (V (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) core)))| ≤
      avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
        badAtP C₀ NumOf rd toC dec rs Q Pq sc wt st.1
          (streamChal pk fuel dummy st.1 σω.1 σω.2)) :=
    (abs_avg_sub_le_avg _ _).trans (avg_mono fun σω =>
      algGap_maskP C₀ NumOf hC hR rd hread dec rs cw Q Pq sc er
        (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))
        (witAt wt (streamChal pk fuel dummy st.1 σω.1 σω.2)) (T σω) (hT0 σω) (hT1 σω))
  have hh := hhyb st wt hprem D hD
  rw [hlayT] at hh
  rw [hreal, hsim]
  exact (abs_sub_le _ _ _).trans (add_le_add hh hgap)

omit [Fintype Cf] [DecidableEq Cf] in
/-- **The layout hybrid from freshness, agreement and hidden keys.** -/
theorem layHybridClose_of_parts (Rel : KStmt → WitBG n w P → Prop) (pk : ProvingKey)
    (fuel : ℕ) (algOf : WitBG n w P → Rand C₀ WR → HidingAlg) (dummy : HidingAlg)
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    {β : Type} (V : (x : Cf) → Fp3Model[X] → (Fin R → Fp3Model[X]) → β)
    (lay : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → HidingAlg)
    (pub : (cl : ByteZk.Claims) → (c : RunChal) → HView (dec (toC cl c)) β → AlgPart)
    (M : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) → Log ByteAns)
    (H₁ H₂ : KStmt → WitBG n w P → Rand C₀ WR → SaltRnd nF H L → (Fin B → Digest) →
      DomainSep.KeyedInput → Prop) {Q2 : ℕ} {εr εd εl εh : ℝ}
    (hfr : RealFresh Rel C₀ pk fuel algOf nF H L B εr)
    (hfd : DummyFresh Rel pk fuel dummy nF H L B εd)
    (hfl : LayoutFresh C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B εl)
    (hag : FreshAgree C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub M H₁ H₂)
    (hhid : HiddenUnhit C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub M H₁ H₂ Q2 εh) :
    LayHybridClose C₀ NumOf Rel pk fuel algOf dummy toC dec V lay pub nF H L B Q2
      (εr + εd + εl + εh) := by
  intro st wt hprem D hD
  have key := abs_avg_accept_sub_le₂ D
    (fun (σω : SaltRnd nF H L × (Fin B → Digest)) (r : Rand C₀ WR) =>
      realRun C₀ pk fuel algOf st wt r σω.1 σω.2)
    (fun σω r => layRun C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2)
    (fun σω r => M st wt r σω.1 σω.2) (fun σω r => H₁ st wt r σω.1 σω.2)
    (fun σω r => H₂ st wt r σω.1 σω.2)
    (fun σω r =>
      ProgFresh (wholeProve C₀ pk fuel algOf nF H L st wt (r, σω.1)) [] (List.ofFn σω.2) ∧
      ProgFresh (codeK pk fuel st dummy (saltsOf σω.1)) [] (List.ofFn σω.2) ∧
      ProgFresh (codeK pk fuel st (layAlg C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2)
        (saltsOf σω.1)) [] (List.ofFn σω.2))
    (fun σω r hs => hag st wt hprem r σω.1 σω.2 hs.1 hs.2.1 hs.2.2)
  refine key.trans ?_
  have hbad := avg_ind_and3_le (a := εr) (b := εd) (c := εl)
    (fun (σω : SaltRnd nF H L × (Fin B → Digest)) (r : Rand C₀ WR) =>
      ProgFresh (wholeProve C₀ pk fuel algOf nF H L st wt (r, σω.1)) [] (List.ofFn σω.2))
    (fun σω _ => ProgFresh (codeK pk fuel st dummy (saltsOf σω.1)) [] (List.ofFn σω.2))
    (fun σω r => ProgFresh (codeK pk fuel st
      (layAlg C₀ NumOf pk fuel dummy toC dec V lay st wt r σω.1 σω.2) (saltsOf σω.1)) []
      (List.ofFn σω.2))
    (hfr st wt hprem.1) (by simpa only [avg_const] using hfd st wt hprem.1) (hfl st wt hprem)
  have hhid' := hhid st wt hprem D hD
  exact (add_le_add hbad hhid').trans_eq (by ring)

omit [Fintype Cf] [DecidableEq Cf] in
/-- **The bad records and the dishonest witnesses of the stream run**: at most the bad-record
bound plus the dishonest fraction plus the law error of `(β, γ)`. -/
theorem avg_badAtP_le (claimsOf : WitBG n w P → ByteZk.Claims) (pk : ProvingKey) (fuel : ℕ)
    (dummy : HidingAlg) (rd : Fin n → Fin P → Prop) [DecidableRel rd]
    (toC : ByteZk.Claims → RunChal → Cf) (dec : (x : Cf) → HChal (circOf C₀ NumOf x) WR)
    (rs : Cf → List (ℕ × Fp3Model)) (Q : Cf → ℕ → Set Fp3Model)
    (Pq : Cf → ℕ → Finset Fp3Model) (sc : Cf → Fin R → Fp3Model) {εL εbad δBG : ℝ}
    (hbad : WholeBadBound pk fuel dummy toC (FriGoodAt C₀ NumOf rd dec rs Q Pq sc) nF H L B
      εbad)
    (hBG : StreamBGLaw pk fuel dummy nF H L B δBG) (st : KStmt) (wt : WitBG n w P)
    (hR : wholeRel C₀ NumOf claimsOf pk toC εL st wt) :
    avg (fun σω : SaltRnd nF H L × (Fin B → Digest) =>
      badAtP C₀ NumOf rd toC dec rs Q Pq sc wt st.1
        (streamChal pk fuel dummy st.1 σω.1 σω.2)) ≤
      εbad + (εL + δBG) := by
  let f : Fp3Model × Fp3Model → ℝ := fun bg => DecodeZk.ind (¬ ∀ c : RunChal,
    (GoldilocksExt3.toModel c.stark.beta, GoldilocksExt3.toModel c.stark.gamma) = bg →
      HHonest (circOf C₀ NumOf (toC st.1 c)) (wt bg.1 bg.2).1 (wt bg.1 bg.2).2)
  have hf0 : ∀ a, 0 ≤ f a := fun a => DecodeZk.ind_nonneg _
  have hf1 : ∀ a, f a ≤ 1 := fun a => by
    show DecodeZk.ind _ ≤ 1
    unfold DecodeZk.ind
    split <;> norm_num
  have hpt : ∀ σω : SaltRnd nF H L × (Fin B → Digest),
      badAtP C₀ NumOf rd toC dec rs Q Pq sc wt st.1
          (streamChal pk fuel dummy st.1 σω.1 σω.2) ≤
        DecodeZk.ind (¬ FriGoodAt C₀ NumOf rd dec rs Q Pq sc
          (toC st.1 (streamChal pk fuel dummy st.1 σω.1 σω.2))) +
        f (GoldilocksExt3.toModel (streamChal pk fuel dummy st.1 σω.1 σω.2).stark.beta,
          GoldilocksExt3.toModel (streamChal pk fuel dummy st.1 σω.1 σω.2).stark.gamma) := by
    intro σω
    refine (DecodeZk.ind_mono fun h => ?_).trans (DecodeZk.ind_or_le _ _)
    rcases not_and_or.mp h with h | h
    · exact Or.inl h
    · exact Or.inr fun hall => h (hall _ rfl)
  have h1 := hbad st.1
  have h2 := hBG st.1 f hf0 hf1
  have h3 : avg f ≤ εL := hR.2.2
  refine (avg_mono hpt).trans ?_
  rw [avg_add]
  linarith

end Compose

end Cryptix.CertiFRI.Zk.WholeProofPer
