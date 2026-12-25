import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteFaithful
import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteSizes
import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteInputShape
import Cryptix.CertiFRI.P3.ZkCompleteChecks

/-!
# The named components of the honest engine from runnable key checks

Every component of `EngineComponents` for the honest engine `engN`, except the constraints at
`ζ`, from the runnable key check `completeKeyB` (`Cryptix/CertiFRI/P3/ZkCompleteChecks.lean`) on the zero
opened values of the layout, the honest widths, fixed sizes of the opened fixed traces and fixed
traces of the claimed dimensions.

* The checks of `Cryptix/CertiFRI/P3/ZkCompleteChecks.lean` are the named conditions: `shapeRefOk_eq`,
  `capRefOk_eq`, `singleChecksKey_eq`, `wireKeyOk_eq`, `widthsOk_of`, `batchesNonempty_of`,
  `roundWidths_of`, `paramsOk_of`, `nestBounded_of_sizes`.
* The honest values: a row of folding round `i` has `2 ^ a_i` values (`size_friRound_valsN`),
  the final polynomial has `Dg` coefficients (`size_finalPoly_engN`), the round matrices have
  the dimensions of the schedule (`roundDims_engN`).
* The wire bounds read the input batches through the claim shape (`zkSingleWireOk_of_shape`): a
  committed matrix has the dimensions its claim gives (`InputShapeOk`), and its opened rows have
  its width, so a bound on the claim shape bounds them. The rows of a matrix past its height,
  which no opening reads, are not bounded.
* `engineRest_engN`: the components other than the constraints; `engineComponents_engN`:
  `EngineComponents` given the constraints at good `ζ`.
-/

namespace Cryptix.CertiFRI.Zk.HidingComplete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.P3.ZkConcreteChecks (logDegs logMax sched)
open Cryptix.CertiFRI.P3.ZkCompleteChecks (OpenedB zeroOpenedB shardB shapeB claimShapeB capB
  batchWidthsB widthsB fixedB nonemptyB roundWidthsB paramsB singleChecksB wireB nestSizesB nestB
  shapeBoundB boundsB completeKeyB)
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)
open Polynomial

/-- `2 ^ 64`. -/
local notation "u64cap" => (18446744073709551616 : ℕ)

/-! ## The runnable checks are the named conditions -/

section Links

/-- The four groups of opened values. -/
def toB (op : Opened) : OpenedB := ⟨op.quotient, op.preprocessed, op.stage1, op.stage2⟩

variable (pub : SinglePublic)

theorem shapeRef_eq (op₀ : Opened) :
    shapeRef pub op₀ = claimShapeB pub.sys pub.active pub.logDegrees (toB op₀) := rfl

theorem capRefOk_eq (op₀ : Opened) :
    capRefOk pub op₀ = capB pub.sys pub.active pub.logDegrees (toB op₀) := rfl

theorem shapeRefOk_eq (hp : HidingParams) (op₀ : Opened) (nA : ℕ) :
    shapeRefOk hp pub op₀ nA = shapeB pub.sys pub.active pub.logDegrees hp nA (toB op₀) :=
  shapeOkZk_congr hp pub.sys rfl rfl
    (by simp [refShard, shardWith, shardB, refRunAccs]) rfl rfl rfl rfl

theorem singleChecksKey_eq (Pf : Profile) (claims : Claims) :
    singleChecksKey Pf pub claims = singleChecksB pub.sys pub.active Pf claims := rfl

theorem wireKeyOk_eq (N : ℕ) : wireKeyOk pub N = wireB pub.sys pub.active pub.logDegrees N :=
  rfl

theorem widthsOk_of (op₀ : Opened) (W : AlgWidths)
    (h : widthsB pub.sys pub.active pub.logDegrees (toB op₀) W.stage1 W.stage2 W.quotient =
      true) : WidthsOk pub W op₀ := by
  simp only [widthsB, batchWidthsB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem batchesNonempty_of (h : nonemptyB pub.sys pub.active pub.logDegrees = true) :
    BatchesNonempty pub := by
  intro b hb he
  have h' := List.all_eq_true.mp h b (List.mem_range.mpr hb)
  change (!((pubLogDegrees pub).getD b []).isEmpty) = true at h'
  rw [he] at h'
  exact absurd h' (by decide)

theorem roundWidths_of (Wr : ℕ → ℕ) (h : roundWidthsB pub.sys pub.active pub.logDegrees Wr = true) :
    ∀ i < (pubSchedule pub).length, Wr i = 2 ^ (pubSchedule pub).getD i 1 := by
  intro i hi
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

/-- The FRI parameters the completeness proof reads. -/
structure ParamsOk (D : ℕ) : Prop where
  queries : pub.sys.fri.numQueries ≠ 0
  arity : pub.sys.fri.maxLogArity ≠ 0
  finLe : ∀ d ∈ (pubLogDegrees pub).flatten, pub.sys.fri.logFinalPolyLen ≤ d
  height : pubLogMaxHeight pub ≤ 32
  finLen : D = pub.sys.fri.finalPolyLen

theorem paramsOk_of (D : ℕ) (h : paramsB pub.sys pub.active pub.logDegrees D = true) :
    ParamsOk pub D := by
  simp only [paramsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hq, ha⟩, hf⟩, hn⟩, hD⟩ := h
  exact ⟨hq, ha, hf, hn, hD⟩

/-- Nested lengths at most `N`, from the check on their sizes. -/
theorem nestBounded_of_nestB {N : ℕ} {x : Array (Array (Array Ext))} (h : nestB N x = true) :
    NestBounded N x := by
  simp only [nestB, nestSizesB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨by simpa using h.1, fun y hy => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hy
  have h2 := Array.all_eq_true.mp h.2 k (by simpa using hk)
  simp only [Array.getElem_map, Bool.and_eq_true, decide_eq_true_eq] at h2
  refine ⟨by simpa using h2.1, fun z hz => ?_⟩
  obtain ⟨t, ht, rfl⟩ := Array.mem_iff_getElem.mp hz
  have h3 := Array.all_eq_true.mp h2.2 t (by simpa using ht)
  simpa using h3

theorem nestBounded_of_sizes {N : ℕ} {x y : Array (Array (Array Ext))}
    (hxy : x.map (·.map Array.size) = y.map (·.map Array.size)) (h : nestB N y = true) :
    NestBounded N x := by
  refine nestBounded_of_nestB ?_
  unfold nestB at h ⊢
  rw [hxy]
  exact h

end Links

/-! ## The wire bounds through the claim shape -/

section Wire

variable (G : DomainSep.KeyedInput → Digest)

/-- The lengths of the claim shape are at most `N`: the batches, the widths and the log heights
of the committed matrices. -/
def ShapeBounded (lb N : ℕ) (shape : ClaimShape) : Prop :=
  ∀ l ∈ shape, l.length ≤ N ∧ ∀ m ∈ l, m.width ≤ N ∧ m.logDegree + lb ≤ N

/-- **The algebraic part is bounded by `N`** outside the input batches: its accumulators, its
opened values, the log-heights of its round matrices and the length of its final polynomial. -/
structure AlgBoundedR (a : HidingAlg) (N : ℕ) : Prop where
  accs : ∀ β γ, (a.accs β γ).size ≤ N
  opened : ∀ ch, NestBounded N (a.opened ch).quotient ∧ NestBounded N (a.opened ch).preprocessed
    ∧ NestBounded N (a.opened ch).stage1 ∧ NestBounded N (a.opened ch).stage2
  friRound : ∀ ch sched betas i, (a.friRound ch sched betas i).logHeight ≤ N
  finalPoly : ∀ ch sched betas, (a.finalPoly ch sched betas).size ≤ N

theorem length_of_batchDims {lb : ℕ} {l : List MatrixShape} {ms : List (Matrix Goldilocks)}
    (h : batchDims lb l = dimsOf ms) : ms.length = l.length := by
  have := congrArg Array.size h
  simpa [batchDims, dimsOf] using this.symm

theorem exists_shape_of_mem {lb : ℕ} {l : List MatrixShape} {ms : List (Matrix Goldilocks)}
    (h : batchDims lb l = dimsOf ms) {M : Matrix Goldilocks} (hM : M ∈ ms) :
    ∃ m ∈ l, M.width = m.width ∧ M.logHeight = m.logDegree + lb := by
  have h' := congrArg Array.toList h
  simp only [batchDims, dimsOf, List.toList_toArray] at h'
  have hmem : (⟨M.width, M.logHeight⟩ : Dimensions) ∈
      l.map fun m => (⟨m.width, m.logDegree + lb⟩ : Dimensions) := by
    rw [h']
    exact List.mem_map_of_mem (f := fun M : Matrix Goldilocks =>
      (⟨M.width, M.logHeight⟩ : Dimensions)) hM
  obtain ⟨m, hm, he⟩ := List.mem_map.mp hmem
  exact ⟨m, hm, (congrArg Dimensions.width he).symm, (congrArg Dimensions.logHeight he).symm⟩

theorem logHeight_le_maxLogHeight {ms : List (Matrix Goldilocks)} {M : Matrix Goldilocks}
    (hM : M ∈ ms) : M.logHeight ≤ Merkle.maxLogHeight (dimsOf ms).toList := by
  rw [Merkle.maxLogHeight_dimsOf]
  exact le_foldr_max (List.mem_map_of_mem (f := fun M : Matrix Goldilocks => M.logHeight) hM)

/-- The opening of an input batch fits the wire format when it has at most `N` matrices, of
log-height at most `N`, and its opened rows have at most `N` values. -/
theorem batchOpeningWireOk_of_rows (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (b : List (Matrix Goldilocks) × SaltTape) {N : ℕ} (hl : b.1.length ≤ N)
    (hh : ∀ M ∈ b.1, M.logHeight ≤ N)
    (hr : ∀ i ∈ inputIdx params shape indices b.1, ∀ row ∈ rowsAt b.1 i, row.size ≤ N)
    (hc : (N + 1) * (params.numQueries + 1) < u64cap) :
    BatchOpeningWireOk HidingPathsWireOk (inputOpening G params shape indices b) := by
  obtain ⟨hN, hq, hNq⟩ := caps_of hc
  refine ⟨⟨?_, fun x hx => ?_⟩, ?_⟩
  · show ((inputIdx params shape indices b.1).map (rowsAt b.1)).size < u64cap
    rw [Array.size_map, inputIdx, Array.size_ofFn]
    exact hq
  · obtain ⟨i, hi, rfl⟩ := Array.mem_map.mp hx
    refine ⟨?_, fun row hrw => ⟨lt_of_le_of_lt (hr i hi row hrw) (by omega), fun _ _ => trivial⟩⟩
    rw [Merkle.size_rowsAt]
    exact lt_of_le_of_lt hl (by omega)
  · refine hidingPathsWireOk_hidingProofOf _ _ _ _ (N := N) hh hN ?_ ?_
    · rw [inputIdx, Array.size_ofFn]
      exact hq
    · rw [inputIdx, Array.size_ofFn]
      exact hNq

variable (pk : ProvingKey) (a : HidingAlg) (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

/-- **The honest single proof fits the wire format**, under any oracle, when the key passes the
runnable wire check, the input batches have the claimed shapes (`InputShapeOk`), the claim
shape is bounded by `N` and so is the rest of the algebraic part. -/
theorem zkSingleWireOk_of_shape {N : ℕ} (hk : wireKeyOk pk.pub N = true)
    (hin : InputShapeOk G pk a salts claims fuel)
    (hsh : ShapeBounded pk.pub.sys.fri.logBlowup N (claimShape (honestClaims G pk a salts claims)))
    (ha : AlgBoundedR a N) :
    ZkSingleWireOk (hidingSingleProofOf G pk a salts claims fuel) := by
  simp only [wireKeyOk, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem,
    List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨hc, hact⟩, hld⟩, hld8⟩, hsl⟩, hsa⟩ := hk
  obtain ⟨hN, hq, -⟩ := caps_of hc
  have hN' : N < u64cap := by omega
  have hsched : (scheduleOfShape pk.pub.sys.fri
      (claimShape (honestClaims G pk a salts claims))).length < u64cap := by
    have := honestArities_eq G pk a salts claims
    unfold honestArities at this
    rw [this]
    exact hsl
  refine ⟨⟨hact, fun _ _ => trivial⟩, ⟨?_, fun _ _ => trivial⟩, ⟨hld, hld8⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [(opened_honest G pk a salts claims fuel).2.2.2.2]
    exact lt_of_le_of_lt (ha.accs _ _) hN'
  · refine ⟨?_, fun _ _ => trivial⟩
    rw [commitPhaseCommits_honest, HidingProver.honestFri, size_friOut_commits]
    exact hsched
  · refine ⟨?_, fun _ _ => trivial⟩
    rw [commitPhaseWitnesses_honest, HidingProver.honestFri, size_friOut_witnesses]
    exact hsched
  · rw [inputOpenings_honest]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [List.size_toArray, List.length_map]
      exact lt_of_le_of_lt (length_inputBatches_le pk a salts _) (by norm_num)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hx)
      obtain ⟨hlen, hdims, -, hrow, hidx⟩ := hin
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
      have hd := hdims k hk
      have hks : k < (claimShape (honestClaims G pk a salts claims)).length := hlen ▸ hk
      have hsk := hsh _ (List.getElem_mem hks)
      rw [List.getD_eq_getElem _ _ hks] at hd
      refine batchOpeningWireOk_of_rows G _ _ _ _ ?_ ?_ ?_ hc
      · rw [length_of_batchDims hd]
        exact hsk.1
      · intro M hM
        obtain ⟨m, hm, -, he⟩ := exists_shape_of_mem hd hM
        rw [he]
        exact (hsk.2 m hm).2
      · intro i hi row hrw
        simp only [rowsAt, List.mem_toArray, List.mem_map] at hrw
        obtain ⟨M, hM, rfl⟩ := hrw
        obtain ⟨m, hm, hw, -⟩ := exists_shape_of_mem hd hM
        rw [hrow _ (List.getElem_mem hk) M hM _ (shiftRight_lt_two_pow
          (hidx _ (List.getElem_mem hk) i hi) (logHeight_le_maxLogHeight hM)), hw]
        exact (hsk.2 m hm).1
  · rw [commitPhaseOpenings_honest]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [List.size_toArray, List.length_map, List.length_range]
      exact hsched
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hx)
      rw [List.mem_range] at hi
      refine commitPhaseStepWireOk_roundOpening G _ _ _ _ _ _ (N := N) ?_ ?_ hc
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hsa _ (honestArities_eq G pk a salts claims ▸ List.getElem_mem hi)
      · unfold roundMatrix
        exact ha.friRound _ _ _ _
  · refine ⟨?_, fun _ _ => trivial⟩
    rw [finalPoly_honest, HidingProver.honestFri, finalPoly_friOut]
    exact lt_of_le_of_lt (ha.finalPoly _ _ _) hN'
  · rw [(opened_honest G pk a salts claims fuel).2.2.1]
    exact roundOk_of ((ha.opened _).1) hN'
  · rw [(opened_honest G pk a salts claims fuel).2.2.2.1]
    exact roundOk_of ((ha.opened _).2.1) hN'
  · rw [(opened_honest G pk a salts claims fuel).1]
    exact roundOk_of ((ha.opened _).2.2.1) hN'
  · rw [(opened_honest G pk a salts claims fuel).2.1]
    exact roundOk_of ((ha.opened _).2.2.2) hN'

end Wire

/-! ## The honest engine -/

section Engine

variable {n w S P R WR kOpen mw mo nR : ℕ}
  (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey)
  (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (Dg : ℕ)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR)
  (salts : HidingSalts) (fuel : ℕ)

/-- The zero opened values of the layout are `zeroOpenedB` at the column widths, `S * 3`
slice columns per circuit, `P * 3` mask and `WR` randomizer columns. -/
theorem toB_zeroRef :
    toB (zeroRef (S := S) (P := P) (WR := WR) cl pre) =
      zeroOpenedB n P WR (fun c => (cl c).main.length) (fun c => (cl c).stage2.length)
        (fun _ => S * 3) (pre refRun.ch) := rfl

/-- A row of folding round `i` of the honest content has `2 ^ a_i` values. -/
theorem size_friRound_valsN (ch : StarkChal) (sc : TensorSchedule Ext) (betas : Array Ext)
    (i j : ℕ) :
    ((valsN pk C₀ numAt cl pre L Dg fx claimsOf wt r).friRound ch sc betas i j).size =
      2 ^ (pubSchedule pk.pub).getD i 1 := by
  simp [valsN, honestValsN, AlgValues.pubLast, honestVals, honestFri3, arityAt]

/-- The honest final polynomial has `Dg` coefficients. -/
theorem size_finalPoly_engN (ch : StarkChal) (sc : TensorSchedule Ext) (betas : Array Ext) :
    ((engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r).finalPoly ch sc betas).size = Dg := by
  rw [engN_eq]
  simp [algOf, valsN, honestValsN, AlgValues.pubLast, honestVals, honestFin3]

/-- **The round matrices of the engine have the dimensions of the schedule** when the widths of
the rounds are `2 ^ a_i`. -/
theorem roundDims_engN (c : RunChal)
    (hW : ∀ i < (pubSchedule pk.pub).length, W.round i = 2 ^ (pubSchedule pk.pub).getD i 1) :
    RoundDims pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) c := by
  rw [engN_eq]
  exact roundDims_algOf hW fun i hi j _ => by
    rw [size_friRound_valsN, hW i hi]

/-- **The engine is bounded by `N`** outside its input batches, when the published sums, the
first domain, the final polynomial and the zero opened values are. -/
theorem algBoundedR_engN {N : ℕ} (hpre : PreFixed pre) (hacc : P + 1 ≤ N)
    (hlm : pubLogMaxHeight pk.pub ≤ N) (hD : Dg ≤ N)
    (hq : nestB N (toB (zeroRef (S := S) (P := P) (WR := WR) cl pre)).q = true)
    (hpp : nestB N (toB (zeroRef (S := S) (P := P) (WR := WR) cl pre)).pp = true)
    (h1 : nestB N (toB (zeroRef (S := S) (P := P) (WR := WR) cl pre)).s1 = true)
    (h2 : nestB N (toB (zeroRef (S := S) (P := P) (WR := WR) cl pre)).s2 = true) :
    AlgBoundedR (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) N := by
  refine ⟨fun β γ => ?_, fun ch => ?_, fun ch sc betas i => ?_, fun ch sc betas => ?_⟩
  · rw [engN_eq]
    show ((valsN pk C₀ numAt cl pre L Dg fx claimsOf wt r).accs β γ).size ≤ N
    rw [size_accs_honestN]
    exact hacc
  · have h := sizes_honest3 pk C₀ numAt cl pre L (recSc pk.pub R) Dg fx claimsOf hpre wt r ch
    unfold openedSizes at h
    rw [engN_eq]
    exact ⟨nestBounded_of_sizes (congrArg (·.1) h) hq,
      nestBounded_of_sizes (congrArg (·.2.1) h) hpp,
      nestBounded_of_sizes (congrArg (·.2.2.1) h) h1,
      nestBounded_of_sizes (congrArg (·.2.2.2) h) h2⟩
  · rw [engN_eq]
    show pubLogMaxHeight pk.pub - cumLogArity (pubSchedule pk.pub) (i + 1) ≤ N
    exact (Nat.sub_le _ _).trans hlm
  · rw [size_finalPoly_engN]
    exact hD

/-- The claim shape of the honest proof of the engine is the claim shape of the zero opened
values. -/
theorem claimShape_engN (hpre : PreFixed pre) :
    claimShape (honestClaims G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
      (claimsOf wt)) =
      claimShapeB pk.pub.sys pk.pub.active pk.pub.logDegrees
        (toB (zeroRef (S := S) (P := P) (WR := WR) cl pre)) := by
  rw [engN_eq]
  exact (claimShape_of_sizes pk
    (sizes_honest3 pk C₀ numAt cl pre L (recSc pk.pub R) Dg fx claimsOf hpre wt r _) _ refRun).trans
    (shapeRef_eq pk.pub _)

theorem shapeBounded_of (lb N : ℕ) (shape : ClaimShape)
    (h : shapeBoundB lb N shape = true) :
    ShapeBounded lb N shape := by
  intro l hl
  have := List.all_eq_true.mp h l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact ⟨this.1, fun m hm => this.2 m hm⟩

/-- **The components of the honest engine other than the constraints**: the size checks, the
wire bounds, the STARK shape, the input shapes and `FaithfulQueries`, from the runnable key
check on the zero opened values of the layout, the honest widths, fixed sizes of the opened
fixed traces and fixed traces of the claimed dimensions. -/
theorem engineRest_engN (Pf : Profile) (hfri : pk.pub.sys.fri = Pf.fri) {N : ℕ} (hpre : PreFixed pre)
    (hW : HonestWidths cl S P WR W)
    (hkey : completeKeyB pk.pub.sys pk.pub.active pk.pub.logDegrees Pf (claimsOf wt)
      pk.pub.key.hidingParams W.stage1 W.stage2 W.quotient W.round P Dg N
      (toB (zeroRef (S := S) (P := P) (WR := WR) cl pre)) = true)
    (hfix : FixedOk pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :
    let a := engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r
    Pf.singleChecksZk pk.pub.sys (claimsOf wt) (hidingSingleProofOf G pk a salts (claimsOf wt)
        fuel) = true ∧
      ZkSingleWireOk (hidingSingleProofOf G pk a salts (claimsOf wt) fuel) ∧
      StarkShapeOk G pk a salts (claimsOf wt) fuel pk.pub.key.hidingParams ∧
      InputShapeOk G pk a salts (claimsOf wt) fuel ∧
      FaithfulQueries G pk a salts (claimsOf wt) fuel := by
  intro a
  simp only [completeKeyB, Bool.and_eq_true] at hkey
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsc, hwire⟩, hshape⟩, hcap⟩, hwd⟩, hne⟩, hrw⟩, hpar⟩, hbd⟩ := hkey
  simp only [boundsB, Bool.and_eq_true, decide_eq_true_eq] at hbd
  obtain ⟨⟨⟨⟨⟨⟨⟨hlm, hsh⟩, hacc⟩, hq⟩, hpp⟩, h1⟩, h2⟩, hD⟩ := hbd
  have hp := paramsOk_of pk.pub Dg hpar
  have hss : StarkShapeOk G pk a salts (claimsOf wt) fuel pk.pub.key.hidingParams :=
    starkShapeOk_engN G pk C₀ numAt cl pre L W Dg fx claimsOf wt r salts fuel hpre
      ((shapeRefOk_eq _ _ _ _).trans hshape) hcap
  have hin : InputShapeOk G pk a salts (claimsOf wt) fuel :=
    inputShapeOk_engN G pk C₀ numAt cl pre L W Dg fx claimsOf wt r salts fuel hpre hW
      (widthsOk_of _ _ _ hwd) (batchesNonempty_of _ hne) hfix
  refine ⟨singleChecksZk_honest_of Pf G pk a salts _ fuel hfri hsc,
    zkSingleWireOk_of_shape G pk a salts _ fuel hwire hin ?_
      (algBoundedR_engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r hpre hacc hlm hD hq hpp h1
        h2), hss, hin, ?_⟩
  · rw [claimShape_engN G pk C₀ numAt cl pre L W Dg fx claimsOf wt r salts hpre]
    exact shapeBounded_of _ _ _ hsh
  · exact faithfulQueries_of G pk a salts _ fuel hss hin
      (roundDims_engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r _
        (roundWidths_of pk.pub W.round hrw))
      hp.queries hp.arity hp.finLe hp.height
      (fun ch sc betas => (size_finalPoly_engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r ch sc
        betas).trans hp.finLen)

/-- **`EngineComponents` for the honest engine**, given the constraints at good `ζ`. -/
theorem engineComponents_engN (Pf : Profile) (den : Ext → Ext → Prop) (hfri : pk.pub.sys.fri = Pf.fri) {N : ℕ}
    (hpre : PreFixed pre) (hW : HonestWidths cl S P WR W)
    (hkey : completeKeyB pk.pub.sys pk.pub.active pk.pub.logDegrees Pf (claimsOf wt)
      pk.pub.key.hidingParams W.stage1 W.stage2 W.quotient W.round P Dg N
      (toB (zeroRef (S := S) (P := P) (WR := WR) cl pre)) = true)
    (hfix : FixedOk pk (zeroRef (S := S) (P := P) (WR := WR) cl pre))
    (hcons : ZetaGood G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt)
        fuel →
      DenGood G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt) den →
      ConstraintsOk G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt)
        fuel) :
    EngineComponents Pf den G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
      (claimsOf wt) fuel := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    engineRest_engN G pk C₀ numAt cl pre L W Dg fx claimsOf wt r salts fuel Pf hfri hpre hW hkey hfix
  exact ⟨h1, h2, h3, hcons, h4, h5⟩

end Engine

/-! ## The hypotheses on the layout are satisfiable -/

section Satisfiable

variable {n w : ℕ}

/-- **The honest widths**: the main and lookup columns of each circuit, the `P * 3` mask
columns, `S * 3` slice columns per circuit, the `WR` randomizer columns, and rounds of
`2 ^ a_i` values. -/
def honestW (cl : Fin n → ColLayout w) (S P WR : ℕ) (pub : SinglePublic) : AlgWidths where
  stage1 j := if h : j < n then (cl ⟨j, h⟩).main.length else 0
  stage2 j := if h : j < n then (cl ⟨j, h⟩).stage2.length else if j = n then P * 3 else 0
  quotient j := if j < n then S * 3 else if j = n then WR else 0
  round i := 2 ^ (pubSchedule pub).getD i 1

theorem honestWidths_honestW (cl : Fin n → ColLayout w) (S P WR : ℕ) (pub : SinglePublic) :
    HonestWidths cl S P WR (honestW cl S P WR pub) :=
  fun _ => ⟨rfl, rfl, rfl⟩

theorem roundWidthsB_honestW (cl : Fin n → ColLayout w) (S P WR : ℕ) (pub : SinglePublic) :
    roundWidthsB pub.sys pub.active pub.logDegrees (honestW cl S P WR pub).round = true :=
  List.all_eq_true.mpr fun _ _ => beq_self_eq_true _

/-- **`FixedOk` for fixed traces on the layout of batch `3`**: rows of the widths `wd`, which
are those of the claims of reference, in a nonempty batch. -/
theorem fixedOk_of_layBatch (pk : ProvingKey) (op₀ : Opened) (wd : ℕ → ℕ)
    (rows : ℕ → ℕ → Array Goldilocks) (hf : pk.fixed = layBatch pk.pub 3 wd rows)
    (hb : fixedB pk.pub.sys pk.pub.active pk.pub.logDegrees (toB op₀) wd = true)
    (hr : ∀ j < ((pubLogDegrees pk.pub).getD 3 []).length, ∀ i < 2 ^ hgtOf pk.pub 3 j,
      (rows j i).size = wd j) :
    FixedOk pk op₀ := by
  intro _
  simp only [fixedB, batchWidthsB, Bool.and_eq_true, beq_iff_eq] at hb
  have hn : (pubLogDegrees pk.pub).getD 3 [] ≠ [] := by
    intro he
    have h' := hb.2
    change (!((pubLogDegrees pk.pub).getD 3 []).isEmpty) = true at h'
    rw [he] at h'
    exact absurd h' (by decide)
  rw [hf]
  exact ⟨batchDims_layBatch _ _ _ _ _ (logDegrees_shapeRef _ _ 3) hb.1, layBatch_ne_nil hn,
    rows_layBatch hr⟩

/-- On fixed traces of the key-level facts `KeyOk3` laid out with widths `wd`, the rows have
the widths when the fixed polynomials number `wd j`. -/
theorem fixedOk_of_keyOk3 {S P R : ℕ} {C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R}
    {pk : ProvingKey} {pre : StarkChal → Array (Array (Array Ext))}
    {fp : ℕ → List GoldilocksField[X]} (hk : KeyOk3 C₀ pk pre fp) (op₀ : Opened)
    (hfp : ∀ wd rows, pk.fixed = layBatch pk.pub 3 wd rows →
      fixedB pk.pub.sys pk.pub.active pk.pub.logDegrees (toB op₀) wd = true ∧
        ∀ j < ((pubLogDegrees pk.pub).getD 3 []).length, (fp j).length = wd j) :
    FixedOk pk op₀ := by
  obtain ⟨wd, rows, hf, hrows⟩ := hk.fixLay
  obtain ⟨hb, hl⟩ := hfp wd rows hf
  refine fixedOk_of_layBatch pk op₀ wd rows hf hb fun j hj i hi => ?_
  rw [hrows j hj i hi, size_ldeRow, hl j hj]

end Satisfiable

end Cryptix.CertiFRI.Zk.HidingComplete
