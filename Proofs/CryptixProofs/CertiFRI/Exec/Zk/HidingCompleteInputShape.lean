import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteChain

/-!
# The input shape and the STARK shape of the honest proof on the layout

The named components `StarkShapeOk` and `InputShapeOk` of the honest single proof read only the
sizes of what the prover commits to and opens:

* the shape check `shapeOkZk` reads the key, the number of published sums and the sizes of the
  opened values (`shapeOkZk_congr`); the tensor cap reads the claim shape, which the sizes of the
  opened values fix (`claimShape_of_sizes`). Both are therefore checks on a proof of reference
  built from these sizes (`shapeRefOk`, `capRefOk`);
* on the layout (`algOf`) the committed input batches have the heights of the claims by
  construction; their widths are those of `AlgWidths`, and their rows have these widths when the
  content does (`RowsSized`). The query indices lie in the first domain, so the shifted indices
  lie inside every batch.

## Main results

* `starkShapeOk_of_sizes`, `starkShapeOk_pubLast`: `StarkShapeOk` for any algebraic part whose
  opened values and published sums have fixed sizes;
* `inputShapeOk_algOf`: `InputShapeOk` for any content on the layout;
* `starkShapeOk_engN`, `inputShapeOk_engN`: both for the honest engine `engN`.
-/

namespace Cryptix.CertiFRI.Zk.HidingComplete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-! ## The shape check reads only sizes -/

section ShapeCongr

theorem getD_map_sizes {O O' : Array (Array (Array Ext))}
    (h : O.map (·.map Array.size) = O'.map (·.map Array.size)) (i : ℕ) :
    (O.getD i #[]).map Array.size = (O'.getD i #[]).map Array.size := by
  have h' := congrArg (fun A => A[i]?) h
  simp only [Array.getElem?_map] at h'
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  rcases hO : O[i]? with _ | x <;> rcases hO' : O'[i]? with _ | y <;> simp_all

theorem size_eq_of_map_sizes {O O' : Array (Array (Array Ext))}
    (h : O.map (·.map Array.size) = O'.map (·.map Array.size)) : O.size = O'.size := by
  simpa using congrArg Array.size h

theorem rowsOk_congr {r r' : Array (Array Ext)} (h : r.map Array.size = r'.map Array.size)
    (c w : ℕ) : rowsOk r c w = rowsOk r' c w := by
  have hs : r.size = r'.size := by simpa using congrArg Array.size h
  have ha : r.all (·.size == w) = r'.all (·.size == w) := by
    have := congrArg (fun A => A.all (· == w)) h
    simpa [Array.all_map, Function.comp_def] using this
  unfold rowsOk
  rw [ha, hs]

theorem rowsOk_getD_congr {O O' : Array (Array (Array Ext))}
    (h : O.map (·.map Array.size) = O'.map (·.map Array.size)) (i c w : ℕ) :
    rowsOk (O.getD i #[]) c w = rowsOk (O'.getD i #[]) c w :=
  rowsOk_congr (getD_map_sizes h i) c w

theorem rowsOk_preprocessedRows_congr (sys : System Goldilocks Digest) {p p' : ZkShardProof}
    (h : p.preprocessedOpened.map (·.map Array.size) =
      p'.preprocessedOpened.map (·.map Array.size)) (ci c w : ℕ) :
    rowsOk (preprocessedRows sys p ci) c w = rowsOk (preprocessedRows sys p' ci) c w := by
  rcases hs : sys.preprocessedIndices.getD ci none with _ | slot
  · simp only [preprocessedRows, hs]
  · simp only [preprocessedRows, hs]
    exact rowsOk_getD_congr h slot c w

/-- **The shape check reads only sizes**: the key, the activation bitmap, the log degrees, the
number of published sums and the sizes of the opened values. -/
theorem shapeOkZk_congr (hp : HidingParams) (sys : System Goldilocks Digest)
    {p p' : ZkShardProof} (ha : p.active = p'.active) (hl : p.logDegrees = p'.logDegrees)
    (hacc : p.intermediateAccumulators.size = p'.intermediateAccumulators.size)
    (hq : p.quotientOpened.map (·.map Array.size) = p'.quotientOpened.map (·.map Array.size))
    (hpp : p.preprocessedOpened.map (·.map Array.size) =
      p'.preprocessedOpened.map (·.map Array.size))
    (h1 : p.stage1Opened.map (·.map Array.size) = p'.stage1Opened.map (·.map Array.size))
    (h2 : p.stage2Opened.map (·.map Array.size) = p'.stage2Opened.map (·.map Array.size)) :
    shapeOkZk hp sys p = shapeOkZk hp sys p' := by
  unfold shapeOkZk
  simp only [ha, hl, hacc, size_eq_of_map_sizes hq, size_eq_of_map_sizes hpp,
    size_eq_of_map_sizes h1, size_eq_of_map_sizes h2, rowsOk_getD_congr hq,
    rowsOk_getD_congr h1, rowsOk_getD_congr h2, rowsOk_preprocessedRows_congr sys hpp]

end ShapeCongr

/-! ## The proof of reference -/

section Ref

/-- A STARK run of reference publishing `nA` zero sums. -/
def refRunAccs (nA : ℕ) : StarkRun := { refRun with accs := Array.replicate nA 0 }

/-- The shard proof of reference: the public data, `nA` published sums and the opened values
`op₀`. -/
def refShard (pub : SinglePublic) (op₀ : Opened) (nA : ℕ) : ZkShardProof :=
  shardWith pub (refRunAccs nA) op₀ emptyFri

/-- **The shape check on the proof of reference**: a check on the key, the number of published
sums and the sizes of `op₀`. -/
def shapeRefOk (hp : HidingParams) (pub : SinglePublic) (op₀ : Opened) (nA : ℕ) : Bool :=
  shapeOkZk hp pub.sys (refShard pub op₀ nA)

/-- The claim shape of opened values of the sizes of `op₀`. -/
abbrev shapeRef (pub : SinglePublic) (op₀ : Opened) : ClaimShape :=
  claimShape (claimsOfRun pub refRun op₀)

/-- **The tensor cap on the claim shape of reference.** -/
def capRefOk (pub : SinglePublic) (op₀ : Opened) : Bool :=
  tensorCapOk pub.sys.fri (shapeRef pub op₀)

end Ref

/-! ## `StarkShapeOk` -/

section Stark

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (a : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ) (hp : HidingParams)

/-- The shape check of the honest proof is the shape check of reference, when the opened values
have the sizes of `op₀` and the engine publishes `nA` sums. -/
theorem shapeOkZk_honest_of_sizes {op₀ : Opened} {nA : ℕ}
    (hV : ∀ ch, openedSizes (a.opened ch) = openedSizes op₀)
    (hA : ∀ β γ, (a.accs β γ).size = nA) :
    shapeOkZk hp pk.pub.sys (hidingSingleProofOf G pk a salts claims fuel) =
      shapeRefOk hp pk.pub op₀ nA := by
  obtain ⟨fp, hfp⟩ : ∃ fp, hidingSingleProofOf G pk a salts claims fuel =
      shardWith pk.pub (starkRun G pk a salts claims)
        (a.opened (starkRun G pk a salts claims).ch) fp := ⟨_, rfl⟩
  rw [hfp]
  have h := hV (starkRun G pk a salts claims).ch
  unfold openedSizes at h
  refine shapeOkZk_congr hp _ rfl rfl ?_ (congrArg (·.1) h) (congrArg (·.2.1) h)
    (congrArg (·.2.2.1) h) (congrArg (·.2.2.2) h)
  show (a.accs _ _).size = (Array.replicate nA (0 : Ext)).size
  rw [hA, Array.size_replicate]

/-- **`StarkShapeOk` from sizes**: for opened values of the sizes of `op₀`, `nA` published sums
of which the last is `0`, the shape check and the tensor cap of reference. -/
theorem starkShapeOk_of_sizes {op₀ : Opened} {nA : ℕ}
    (hV : ∀ ch, openedSizes (a.opened ch) = openedSizes op₀)
    (hA : ∀ β γ, (a.accs β γ).size = nA) (hres : ∀ β γ, (a.accs β γ).back?.getD 0 = 0)
    (hshape : shapeRefOk hp pk.pub op₀ nA = true) (hcap : capRefOk pk.pub op₀ = true) :
    StarkShapeOk G pk a salts claims fuel hp := by
  unfold StarkShapeOk
  refine ⟨?_, ?_, ?_⟩
  · rw [shapeOkZk_honest_of_sizes G pk a salts claims fuel hp hV hA]
    exact hshape
  · unfold Stark.residual
    show (a.accs _ _).back?.getD 0 = 0
    exact hres _ _
  · rw [show claimShape (honestClaims G pk a salts claims) = shapeRef pk.pub op₀ from
      claimShape_of_sizes pk (hV _) _ _]
    exact hcap

/-- **`StarkShapeOk` with the public last sum**: the residual is the public `0`. -/
theorem starkShapeOk_pubLast {op₀ : Opened} {nA : ℕ}
    (hV : ∀ ch, openedSizes (a.opened ch) = openedSizes op₀)
    (hA : ∀ β γ, (a.accs β γ).size + 1 = nA)
    (hshape : shapeRefOk hp pk.pub op₀ nA = true) (hcap : capRefOk pk.pub op₀ = true) :
    StarkShapeOk G pk a.pubLast salts claims fuel hp :=
  starkShapeOk_of_sizes G pk a.pubLast salts claims fuel hp hV
    (fun β γ => by
      show ((a.accs β γ).push 0).size = nA
      rw [Array.size_push, hA])
    (fun β γ => back_push_zero _) hshape hcap

end Stark

/-! ## Batches of the claimed dimensions -/

section Batches

/-- The body of `InputShapeOk`, for a claim shape, query indices and input batches. -/
def InputShapeOf (params : FriParams) (shape : ClaimShape) (indices : Array ℕ)
    (bs : List (List (Matrix Goldilocks) × SaltTape)) : Prop :=
  shape.length = bs.length ∧
    (∀ b (hb : b < bs.length),
      batchDims params.logBlowup (shape.getD b []) = dimsOf bs[b].1) ∧
    (∀ b ∈ bs, b.1 ≠ []) ∧
    (∀ b ∈ bs, ∀ M ∈ b.1, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width) ∧
    (∀ b ∈ bs, ∀ i ∈ inputIdx params shape indices b.1,
      i < 2 ^ Merkle.maxLogHeight (dimsOf b.1).toList)

/-- Batch `b` of the claims fits the matrices `ms`: the claimed dimensions, a matrix, rows of
their widths, no taller than `L`. -/
def BatchOk (lb L : ℕ) (shape : ClaimShape) (b : ℕ) (ms : List (Matrix Goldilocks)) : Prop :=
  batchDims lb (shape.getD b []) = dimsOf ms ∧ ms ≠ [] ∧
    (∀ M ∈ ms, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width) ∧
    Merkle.maxLogHeight (dimsOf ms).toList ≤ L

/-- A shifted query index of the first domain lies inside a batch no taller than it. -/
theorem lt_of_mem_inputIdx {params : FriParams} {shape : ClaimShape} {indices : Array ℕ}
    {ms : List (Matrix Goldilocks)}
    (hidx : ∀ t, indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape)
    (hms : Merkle.maxLogHeight (dimsOf ms).toList ≤ logMaxHeight params.logBlowup shape)
    {i : ℕ} (hi : i ∈ inputIdx params shape indices ms) :
    i < 2 ^ Merkle.maxLogHeight (dimsOf ms).toList := by
  unfold inputIdx at hi
  rw [Array.mem_def, Array.toList_ofFn, List.mem_ofFn] at hi
  obtain ⟨t, rfl⟩ := hi
  exact shiftRight_lt_two_pow (hidx t) hms

theorem inputShapeOf_of_batchOk {params : FriParams} {shape : ClaimShape} {indices : Array ℕ}
    {bs : List (List (Matrix Goldilocks) × SaltTape)} (hlen : shape.length = bs.length)
    (hok : ∀ b (hb : b < bs.length),
      BatchOk params.logBlowup (logMaxHeight params.logBlowup shape) shape b bs[b].1)
    (hidx : ∀ t, indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape) :
    InputShapeOf params shape indices bs := by
  unfold InputShapeOf
  refine ⟨hlen, fun b hb => (hok b hb).1, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hok k hk).2.1
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hok k hk).2.2.1
  · intro x hx i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact lt_of_mem_inputIdx hidx (hok k hk).2.2.2 hi

theorem mem_flatten_of_mem_getD' {α : Type} {L : List (List α)} {b : ℕ} {k : α}
    (h : k ∈ L.getD b []) : k ∈ L.flatten := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hb : L[b]? with
  | none => simp [hb] at h
  | some l =>
    rw [hb, Option.getD_some] at h
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlt, h⟩

/-- The claimed dimensions of a batch are no taller than the first domain. -/
theorem maxLogHeight_batchDims_le (lb : ℕ) (shape : ClaimShape) (b : ℕ) :
    Merkle.maxLogHeight (batchDims lb (shape.getD b [])).toList ≤ logMaxHeight lb shape := by
  have key : ∀ l : List MatrixShape, (∀ m ∈ l, m.logDegree + lb ≤ logMaxHeight lb shape) →
      Merkle.maxLogHeight (l.map fun m => (⟨m.width, m.logDegree + lb⟩ : Dimensions)) ≤
        logMaxHeight lb shape := by
    intro l hl
    induction l with
    | nil => exact Nat.zero_le _
    | cons m l ih =>
      show max (m.logDegree + lb) _ ≤ _
      exact max_le (hl m List.mem_cons_self) (ih fun m' hm' => hl m' (List.mem_cons_of_mem _ hm'))
  unfold batchDims
  rw [List.toList_toArray]
  refine key _ fun m hm => ?_
  exact le_foldr_max (List.mem_map_of_mem (f := fun m : MatrixShape => m.logDegree + lb)
    (mem_flatten_of_mem_getD' hm))

theorem getD_map_nil {α β : Type} (L : List (List α)) (g : α → β) (b : ℕ) :
    (L.map (List.map g)).getD b [] = (L.getD b []).map g := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[b]? <;> rfl

theorem claimLogDegrees_eq_map {EF D : Type} (claims : Array (CommitmentOpening EF D)) :
    claimLogDegrees claims = (claimShape claims).map (List.map (·.logDegree)) := by
  simp [claimLogDegrees, claimShape, Function.comp_def]

/-- The log degrees of batch `b` of the claims are those of the public data. -/
theorem logDegrees_shapeRef (pub : SinglePublic) (op₀ : Opened) (b : ℕ) :
    ((shapeRef pub op₀).getD b []).map (·.logDegree) = (pubLogDegrees pub).getD b [] := by
  rw [← claimLogDegrees_claimsOfRun pub refRun op₀, claimLogDegrees_eq_map, getD_map_nil]

/-- The layout of batch `b` has the claimed dimensions, when its widths are the claimed ones. -/
theorem batchDims_layBatch {T : Type} (pub : SinglePublic) (b : ℕ) (wd : ℕ → ℕ)
    (rows : ℕ → ℕ → Array T) (l : List MatrixShape)
    (hd : l.map (·.logDegree) = (pubLogDegrees pub).getD b [])
    (hw : l.map (·.width) = (List.range ((pubLogDegrees pub).getD b []).length).map wd) :
    batchDims pub.sys.fri.logBlowup l = dimsOf (layBatch pub b wd rows) := by
  unfold batchDims dimsOf layBatch
  rw [List.map_map]
  congr 1
  have hlen : l.length = ((pubLogDegrees pub).getD b []).length := by
    simpa using congrArg List.length hd
  apply List.ext_getElem
  · simpa using hlen
  · intro i h1 h2
    have e1 := List.getElem_of_eq hw (by simpa using h1)
    have e2 := List.getElem_of_eq hd (by simpa using h1)
    simp only [List.getElem_map, List.getElem_range] at e1 e2 ⊢
    have hi : i < ((pubLogDegrees pub).getD b []).length := by simpa [hlen] using h1
    rw [List.getD_eq_getElem?_getD] at hi
    simp [e1, e2, List.getElem?_eq_getElem hi]

theorem rows_layBatch {pub : SinglePublic} {b : ℕ} {wd : ℕ → ℕ}
    {rows : ℕ → ℕ → Array Goldilocks}
    (h : ∀ j < ((pubLogDegrees pub).getD b []).length, ∀ i < 2 ^ hgtOf pub b j,
      (rows j i).size = wd j) :
    ∀ M ∈ layBatch pub b wd rows, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width := by
  intro M hM i hi
  unfold layBatch at hM
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
  exact h j (List.mem_range.mp hj) i hi

end Batches

/-! ## `InputShapeOk` on the layout -/

section Layout

/-- The widths of the layout are those the claims of reference give, batch by batch. -/
def WidthsOk (pub : SinglePublic) (W : AlgWidths) (op₀ : Opened) : Prop :=
  ((shapeRef pub op₀).getD 0 []).map (·.width) =
      (List.range ((pubLogDegrees pub).getD 0 []).length).map W.stage1 ∧
    ((shapeRef pub op₀).getD 1 []).map (·.width) =
      (List.range ((pubLogDegrees pub).getD 1 []).length).map W.stage2 ∧
    ((shapeRef pub op₀).getD 2 []).map (·.width) =
      (List.range ((pubLogDegrees pub).getD 2 []).length).map W.quotient

/-- Every input batch of the layout has a matrix. -/
def BatchesNonempty (pub : SinglePublic) : Prop :=
  ∀ b < 3, (pubLogDegrees pub).getD b [] ≠ []

/-- The committed fixed traces, if any, have the dimensions of batch `3` of the claims of
reference, a matrix, and rows of their widths. -/
def FixedOk (pk : ProvingKey) (op₀ : Opened) : Prop :=
  pk.pub.sys.preprocessedCommit.isSome = true →
    batchDims pk.pub.sys.fri.logBlowup ((shapeRef pk.pub op₀).getD 3 []) = dimsOf pk.fixed ∧
      pk.fixed ≠ [] ∧ ∀ M ∈ pk.fixed, ∀ i < 2 ^ M.logHeight, (M.row i).size = M.width

/-- The rows of the content have the widths `W`, on the rows of the layout. -/
def RowsSized (pub : SinglePublic) (W : AlgWidths) (V : AlgValues) : Prop :=
  (∀ j < ((pubLogDegrees pub).getD 0 []).length, ∀ i < 2 ^ hgtOf pub 0 j,
      (V.stage1 j i).size = W.stage1 j) ∧
    (∀ β γ, ∀ j < ((pubLogDegrees pub).getD 1 []).length, ∀ i < 2 ^ hgtOf pub 1 j,
      (V.stage2 β γ j i).size = W.stage2 j) ∧
    (∀ β γ α, ∀ j < ((pubLogDegrees pub).getD 2 []).length, ∀ i < 2 ^ hgtOf pub 2 j,
      (V.quotient β γ α j i).size = W.quotient j)

variable (pk : ProvingKey) (W : AlgWidths) (V : AlgValues)

theorem batchOk_layBatch (op₀ : Opened) (b : ℕ) (wd : ℕ → ℕ) (rows : ℕ → ℕ → Array Goldilocks)
    (hw : ((shapeRef pk.pub op₀).getD b []).map (·.width) =
      (List.range ((pubLogDegrees pk.pub).getD b []).length).map wd)
    (hn : (pubLogDegrees pk.pub).getD b [] ≠ [])
    (hr : ∀ j < ((pubLogDegrees pk.pub).getD b []).length, ∀ i < 2 ^ hgtOf pk.pub b j,
      (rows j i).size = wd j) :
    BatchOk pk.pub.sys.fri.logBlowup
      (logMaxHeight pk.pub.sys.fri.logBlowup (shapeRef pk.pub op₀)) (shapeRef pk.pub op₀) b
      (layBatch pk.pub b wd rows) := by
  refine ⟨batchDims_layBatch _ _ _ _ _ (logDegrees_shapeRef _ _ b) hw, layBatch_ne_nil hn,
    rows_layBatch hr, ?_⟩
  rw [logMaxHeight_claimsOfRun]
  exact maxLogHeight_layBatch_le _ _ _ _

theorem batchOk_fixed (op₀ : Opened) (hfix : FixedOk pk op₀)
    (hs : pk.pub.sys.preprocessedCommit.isSome = true) :
    BatchOk pk.pub.sys.fri.logBlowup
      (logMaxHeight pk.pub.sys.fri.logBlowup (shapeRef pk.pub op₀)) (shapeRef pk.pub op₀) 3
      pk.fixed := by
  obtain ⟨hd, hn, hr⟩ := hfix hs
  refine ⟨hd, hn, hr, ?_⟩
  rw [← hd]
  exact maxLogHeight_batchDims_le _ _ _

/-- **The input shape on the layout**, for a claim shape of reference, query indices in the first
domain, widths of the claims, a matrix in every batch, rows of their widths and fixed traces of
the claimed dimensions. -/
theorem inputShapeOf_algOf (salts : HidingSalts) (ch : StarkChal) (op₀ : Opened)
    (shape : ClaimShape) (indices : Array ℕ) (hsh : shape = shapeRef pk.pub op₀)
    (hidx : ∀ t, indices.getD t 0 < 2 ^ logMaxHeight pk.pub.sys.fri.logBlowup shape)
    (hwd : WidthsOk pk.pub W op₀) (hne : BatchesNonempty pk.pub) (hfix : FixedOk pk op₀)
    (hrows : RowsSized pk.pub W V) :
    InputShapeOf pk.pub.sys.fri shape indices (inputBatches pk (algOf pk.pub W V) salts ch) := by
  subst hsh
  obtain ⟨hw0, hw1, hw2⟩ := hwd
  obtain ⟨hr0, hr1, hr2⟩ := hrows
  rcases hpc : pk.pub.sys.preprocessedCommit with _ | c
  · have hbs : inputBatches pk (algOf pk.pub W V) salts ch =
        [(layBatch pk.pub 0 W.stage1 V.stage1, salts.stage1),
          (layBatch pk.pub 1 W.stage2 (V.stage2 ch.beta ch.gamma), salts.stage2),
          (layBatch pk.pub 2 W.quotient (V.quotient ch.beta ch.gamma ch.alpha),
            salts.quotient)] := by
      unfold inputBatches
      rw [hpc]
      rfl
    rw [hbs]
    refine inputShapeOf_of_batchOk ?_ ?_ hidx
    · simp [shapeRef, claimShape, claimsOfRun, openingClaimsZk, hpc]
    · intro b hb
      match b, hb with
      | 0, _ => exact batchOk_layBatch pk _ 0 _ _ hw0 (hne 0 (by omega)) hr0
      | 1, _ => exact batchOk_layBatch pk _ 1 _ _ hw1 (hne 1 (by omega)) (hr1 _ _)
      | 2, _ => exact batchOk_layBatch pk _ 2 _ _ hw2 (hne 2 (by omega)) (hr2 _ _ _)
      | k + 3, hb => exact absurd hb (by simp)
  · have hbs : inputBatches pk (algOf pk.pub W V) salts ch =
        [(layBatch pk.pub 0 W.stage1 V.stage1, salts.stage1),
          (layBatch pk.pub 1 W.stage2 (V.stage2 ch.beta ch.gamma), salts.stage2),
          (layBatch pk.pub 2 W.quotient (V.quotient ch.beta ch.gamma ch.alpha),
            salts.quotient), (pk.fixed, pk.fixedSalt)] := by
      unfold inputBatches
      rw [hpc]
      rfl
    rw [hbs]
    refine inputShapeOf_of_batchOk ?_ ?_ hidx
    · simp [shapeRef, claimShape, claimsOfRun, openingClaimsZk, hpc]
    · intro b hb
      match b, hb with
      | 0, _ => exact batchOk_layBatch pk _ 0 _ _ hw0 (hne 0 (by omega)) hr0
      | 1, _ => exact batchOk_layBatch pk _ 1 _ _ hw1 (hne 1 (by omega)) (hr1 _ _)
      | 2, _ => exact batchOk_layBatch pk _ 2 _ _ hw2 (hne 2 (by omega)) (hr2 _ _ _)
      | 3, _ => exact batchOk_fixed pk _ hfix (by rw [hpc]; rfl)
      | k + 4, hb => exact absurd hb (by simp)

/-- **`InputShapeOk` on the layout**: for content whose opened values have the sizes of `op₀`
and whose rows have the widths `W`, when the widths are those of the claims of reference, every
batch of the layout has a matrix and the fixed traces have the claimed dimensions. -/
theorem inputShapeOk_algOf (G : DomainSep.KeyedInput → Digest) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) {op₀ : Opened}
    (hV : ∀ ch, openedSizes (V.opened ch) = openedSizes op₀)
    (hwd : WidthsOk pk.pub W op₀) (hne : BatchesNonempty pk.pub) (hfix : FixedOk pk op₀)
    (hrows : RowsSized pk.pub W V) :
    InputShapeOk G pk (algOf pk.pub W V) salts claims fuel :=
  inputShapeOf_algOf pk W V salts _ op₀ _ _ (claimShape_of_sizes pk (hV _) _ _)
    (fun t => indices_lt_honest G pk (algOf pk.pub W V) salts claims fuel (t := t))
    hwd hne hfix hrows

end Layout

/-! ## The honest engine -/

section Engine

variable {n w S P R WR kOpen mw mo nR : ℕ}

/-- **The widths of the honest columns**: the main and lookup columns of each circuit, the mask
columns after the lookup columns, the quotient slices of each circuit and the randomizer
columns after them. -/
def HonestWidths (cl : Fin n → ColLayout w) (S P WR : ℕ) (W : AlgWidths) : Prop :=
  ∀ j, W.stage1 j = (if h : j < n then (cl ⟨j, h⟩).main.length else 0) ∧
    W.stage2 j =
      (if h : j < n then (cl ⟨j, h⟩).stage2.length else if j = n then P * 3 else 0) ∧
    W.quotient j = (if j < n then S * 3 else if j = n then WR else 0)

/-- The honest rows have the honest widths. -/
theorem rowsSized_honestVals (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
    (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
    (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
    (pub : SinglePublic) (logMax : ℕ) (cls : ByteZk.Claims) (wt : WitBG n w P)
    (r : Rand C₀ WR) (fri : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext)
    (fin : StarkChal → TensorSchedule Ext → Array Ext → Array Ext) {W : AlgWidths}
    (hW : HonestWidths cl S P WR W) :
    RowsSized pub W (honestVals C₀ numAt cl logMax (hgtOf pub) pre cls wt r fri fin) := by
  refine ⟨fun j _ i _ => ?_, fun β γ j _ i _ => ?_, fun β γ α j _ i _ => ?_⟩
  · rw [(hW j).1]
    simp only [honestVals, size_ldeRow]
    split <;> simp [mainPolys]
  · rw [(hW j).2.1]
    simp only [honestVals, size_ldeRow]
    split_ifs <;> simp [lookPolys, maskPolys, length_flat3]
  · rw [(hW j).2.2]
    simp only [honestVals, size_ldeRow]
    split_ifs <;> simp [slicePolys, randPolys, length_flat3]

theorem rowsSized_pubLast {pub : SinglePublic} {W : AlgWidths} {V : AlgValues}
    (h : RowsSized pub W V) : RowsSized pub W V.pubLast := h

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey)
  (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (Dg : ℕ)
  (fx : Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (pubLogMaxHeight pk.pub) → ℕ →
    Fp3Model[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR)
  (salts : HidingSalts) (fuel : ℕ)

/-- The honest content of the engine `engN`. -/
noncomputable abbrev valsN : AlgValues :=
  honestValsN C₀ numAt cl pre (pubLogMaxHeight pk.pub) (hgtOf pk.pub) (claimsOf wt) wt r
    (honestFri3 pk C₀ numAt L (recSc pk.pub R) fx (claimsOf wt) wt r)
    (honestFin3 pk C₀ numAt L (recSc pk.pub R) Dg fx (claimsOf wt) wt r)

theorem engN_eq :
    engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r =
      algOf pk.pub W (valsN pk C₀ numAt cl pre L Dg fx claimsOf wt r) := rfl

/-- **`StarkShapeOk` for the honest engine**: from the fixed sizes of the opened fixed traces
and the shape check and tensor cap of reference, on the zero opened values of the layout's
columns with `P + 1` published sums. -/
theorem starkShapeOk_engN (hpre : PreFixed pre)
    (hshape : shapeRefOk pk.pub.key.hidingParams pk.pub
      (zeroRef (S := S) (P := P) (WR := WR) cl pre) (P + 1) = true)
    (hcap : capRefOk pk.pub (zeroRef (S := S) (P := P) (WR := WR) cl pre) = true) :
    StarkShapeOk G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt)
      fuel pk.pub.key.hidingParams := by
  rw [engN_eq]
  exact starkShapeOk_of_sizes G pk _ salts (claimsOf wt) fuel _
    (fun ch => sizes_honest3 pk C₀ numAt cl pre L (recSc pk.pub R) Dg fx claimsOf hpre wt r ch)
    (fun β γ => size_accs_honestN C₀ numAt cl pre (pubLogMaxHeight pk.pub) (hgtOf pk.pub)
      (claimsOf wt) wt r _ _ β γ)
    (fun β γ => residual_accs_honestN C₀ numAt cl pre (pubLogMaxHeight pk.pub) (hgtOf pk.pub)
      (claimsOf wt) wt r _ _ β γ) hshape hcap

/-- **`InputShapeOk` for the honest engine**: from the fixed sizes of the opened fixed traces,
the honest widths, the widths of the claims of reference, a matrix in every batch of the layout
and fixed traces of the claimed dimensions. -/
theorem inputShapeOk_engN (hpre : PreFixed pre) (hW : HonestWidths cl S P WR W)
    (hwd : WidthsOk pk.pub W (zeroRef (S := S) (P := P) (WR := WR) cl pre))
    (hne : BatchesNonempty pk.pub)
    (hfix : FixedOk pk (zeroRef (S := S) (P := P) (WR := WR) cl pre)) :
    InputShapeOk G pk (engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt)
      fuel := by
  rw [engN_eq]
  exact inputShapeOk_algOf pk W _ G salts (claimsOf wt) fuel
    (fun ch => sizes_honest3 pk C₀ numAt cl pre L (recSc pk.pub R) Dg fx claimsOf hpre wt r ch)
    hwd hne hfix (rowsSized_pubLast (rowsSized_honestVals C₀ numAt cl pre pk.pub _ _ wt r _ _ hW))

end Engine

end Cryptix.CertiFRI.Zk.HidingComplete
