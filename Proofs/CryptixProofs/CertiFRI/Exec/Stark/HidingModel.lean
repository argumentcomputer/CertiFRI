import CryptixProofs.CertiFRI.Exec.Stark.HidingMmcs
import CryptixProofs.CertiFRI.Theory.MultiArity.CompiledTensor

/-!
# The compiled opening protocol over salted commitments

A salted (hiding) Merkle tree over the matrices of `dims` is the plain tree over `dimsZk sw dims`:
the matrices of `dims` followed by one virtual matrix per height group (`saltDims sw`), whose
row at a leaf is the salt of that leaf, read as `sw` values (`hidingMmcs`,
`hidingMmcs_prunedMmcs_opens`). This file states the compiled multi-arity tensor verifier of the
opening protocol (`Compiled.MultiParams.verifyWithTensor`) over such trees, and reads its
commitments back as commitments to the real matrices.

The commitment reading `unsaltCom sw c` reads the row `i` of matrix `m` of a root committed with the
dimensions `dims` as the row the reading `c` gives for the root committed with the dimensions
`dimsZk sw dims`. Since `dims` is a prefix of `dimsZk sw dims`, the real matrices keep their positions,
and the salt rows are never read. Everything the round-by-round theorems of the opening protocol
consume (`Compiled.MultiParams.read`, `PcsRbr.AcceptsTensorMulti`) is stated for an arbitrary
reading; with `unsaltCom sw (committedRow l)` in place of `committedRow l` they apply unchanged.

## Main definitions

* `saltDims`, `dimsZk`: the salt matrices of a tree and the dimensions of the salted tree.
* `unsaltCom`: the reading of salted commitments as commitments to the real matrices.
* `MultiProofZk`: the proof data of the compiled verifier, with the salt rows of every opening.
* `verifyWithTensorZk`: **the compiled multi-arity tensor verifier over salted commitments**. It is
  `Compiled.MultiParams.verifyWithTensor` with every Merkle check made against `dimsZk` on the
  opened rows followed by their salt rows, and a check that each opening has one row per real
  matrix.
* `modelChecksTensorMultiZk`: what it computes against a hasher.

## Main results

* `queryBound_verifyWithTensorZk`: it makes at most `P.verifierQueries` hash queries, the bound of
  the unsalted verifier: the salt matrices do not change the height of a tree.
* `run_verifyWithTensorZk`: against an oracle `f` it computes
  `modelChecksTensorMultiZk P sw … (hasherOf f) …`.
* `unsaltCom_committedRow_of_opens`, `unsaltCom_committedRow_of_opens_single`: an opening at the
  salted dimensions shows, through `unsaltCom sw (committedRow l)`, the rows of the real matrices.
* `acceptsTensorMulti_of_outcome_verifyWithTensorZk_view`,
  `acceptsTensorMulti_of_outcome_verifyWithTensorZk_view_com`: **an accepting run in a log
  without a collision makes the transcript read through `unsaltCom sw (committedRow l')` accepted**
  (`PcsRbr.AcceptsTensorMulti`), the statements of
  `Compiled.MultiParams.acceptsTensorMulti_of_outcome_verifyWithTensor_view{,_com}` with
  `committedRow l'` replaced by `unsaltCom sw (committedRow l')`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Compiled Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
  Cryptix.CertiFRI.Oracle.MerkleRO Polynomial
open Cryptix.CertiFRI.PcsRbr (TensorChal ChalTensorMulti tensorOfMulti betasOfTensorMulti queriesOfTensorMulti
  claimsOf wordsOf AcceptsTensorMulti pcsInputTensor reducedOpeningTensor)

/-! ## Salted dimensions and the reading of salted commitments -/

section Salted

/-- The salt matrices of a salted tree over the matrices of `dims`, a salt read as `sw` values: one
matrix of width `sw` per height group, tallest first. At `sw = 1` these are the salt matrices of
`hidingMmcs`, whose entries are the salts themselves. -/
def saltDims (sw : ℕ) (dims : Array Dimensions) : Array Dimensions :=
  ((saltGroups dims.toList).map fun h => ({ width := sw, logHeight := h } : Dimensions)).toArray

/-- The dimensions of the salted tree over the matrices of `dims`, a salt read as `sw` values. -/
def dimsZk (sw : ℕ) (dims : Array Dimensions) : Array Dimensions :=
  dims ++ saltDims sw dims

/-- The salt matrices do not change the height of the tree. -/
theorem maxLogHeight_dimsZk (sw : ℕ) (dims : Array Dimensions) :
    Merkle.maxLogHeight (dimsZk sw dims).toList = Merkle.maxLogHeight dims.toList :=
  maxLogHeight_append_saltDims sw dims

/-- The real matrices keep their positions in the salted tree. -/
theorem getElem?_dimsZk {sw : ℕ} {dims : Array Dimensions} {m : ℕ} (hm : m < dims.size) :
    (dimsZk sw dims)[m]? = dims[m]? :=
  Array.getElem?_append_left hm

/-- One matrix of one height has one salt matrix, of that height. -/
theorem saltDims_single (sw : ℕ) (d : Dimensions) : saltDims sw #[d] = #[⟨sw, d.logHeight⟩] := by
  have hg : saltGroups [d] = [d.logHeight] := by
    unfold saltGroups
    simp only [Merkle.maxLogHeight, Nat.max_zero]
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filter_cons, show Merkle.hasHeight [d] d.logHeight = true by
        simp [Merkle.hasHeight]]
    simp only [↓reduceIte, List.cons.injEq, true_and]
    refine List.filter_eq_nil_iff.mpr fun h hh => ?_
    simp only [List.mem_reverse, List.mem_range] at hh
    simp [Merkle.hasHeight]
    omega
  simp only [saltDims, hg]
  rfl

variable {K D : Type}

/-- **The reading of salted commitments as commitments to the real matrices.** The row `i` of
matrix `m` of a root committed with the dimensions `dims` is the row `c` gives for the root
committed with the dimensions `dimsZk sw dims`. -/
def unsaltCom (sw : ℕ) (c : Compiled.Committed K D) : Compiled.Committed K D :=
  fun root dims => c root (dimsZk sw dims)

@[simp] theorem unsaltCom_apply (sw : ℕ) (c : Compiled.Committed K D) (root : D)
    (dims : Array Dimensions) :
    unsaltCom sw c root dims = c root (dimsZk sw dims) := rfl

/-- The reading depends on the reading of a root only through that root. -/
theorem unsaltCom_congr {sw : ℕ} {c c' : Compiled.Committed K D} {root : D}
    (h : c root = c' root) :
    unsaltCom sw c root = unsaltCom sw c' root := by
  funext dims; simp only [unsaltCom_apply, h]

end Salted

/-! ## Openings at salted dimensions -/

section Openings

variable {M' T D : Type} {C : ℕ → Type} [DecidableEq (FSQuery M' C (HashQuery T D))]
  {l : Log (MerkleAnswer M' C T D)} {root : D} {sw : ℕ}

/-- **An opening of a salted tree shows the rows of the real matrices.** In a log without a
collision, an opening of the tree of `dimsZk sw dims` whose rows are rows for the matrices of `dims`
followed by salt rows shows, through `unsaltCom sw (committedRow l)`, the row of each matrix of
`dims` at the row the index addresses. -/
theorem unsaltCom_committedRow_of_opens (hl : ¬ LogCollision hashObs l) {dims : Array Dimensions}
    {index : ℕ} {rows salts : Array (Array T)}
    (h : Opens l root (dimsZk sw dims) index (rows ++ salts)) (hsz : rows.size = dims.size)
    {m : ℕ} {d : Dimensions} (hd : dims[m]? = some d) :
    unsaltCom sw (committedRow l) root dims m
        (index >>> (Merkle.maxLogHeight dims.toList - d.logHeight)) = rows[m]? := by
  have hm : m < dims.size := (Array.getElem?_eq_some_iff.mp hd).1
  have hd' : (dimsZk sw dims)[m]? = some d := by rw [getElem?_dimsZk hm]; exact hd
  have hrow := committedRow_of_opens hl h hd'
  rw [maxLogHeight_dimsZk sw, Array.getElem?_append_left (hsz ▸ hm)] at hrow
  exact hrow

/-- In a log without a collision, a salted opening of a commitment to one matrix shows the
committed row at its index. -/
theorem unsaltCom_committedRow_of_opens_single (hl : ¬ LogCollision hashObs l) {d : Dimensions}
    {index : ℕ} {row : Array T} {salts : Array (Array T)}
    (h : Opens l root (dimsZk sw #[d]) index (#[row] ++ salts)) :
    unsaltCom sw (committedRow l) root #[d] 0 index = some row := by
  have hrow := unsaltCom_committedRow_of_opens hl h rfl (m := 0) (d := d) rfl
  simpa [Merkle.maxLogHeight] using hrow

end Openings

/-! ## The compiled verifier over salted commitments -/

/-- The proof data of the compiled verifier over salted commitments: that of
`Compiled.MultiProof`, and for every opening the salt rows that follow its rows. -/
structure MultiProofZk (F D : Type) (batches queries : ℕ) extends
    Compiled.MultiProof F D batches queries where
  /-- The salt rows of the opening of input batch `b` at query `t`. -/
  inputSalts : Fin batches → Fin queries → Array (Array F)
  /-- The salt rows of the opening of folding round `i` at query `t`. -/
  commitSalts : ℕ → Fin queries → Array (Array F)

section Verifier

variable {F D : Type} [Field F] [DecidableEq F] [DecidableEq D] (P : Compiled.MultiParams F)
  (sw : ℕ)

/-- The salted Merkle checks of the input batches. -/
def inputChecksZk {M' : Type} {C : ℕ → Type} (pf : MultiProofZk F D P.batches P.queries)
    (msg₀ : Msg F D P.batches) (index : Fin P.queries → ℕ) :
    List (OracleComp (MerkleAnswer M' C F D) Bool) :=
  (List.finRange P.batches).map fun b =>
    verifyOpeningsM (msg₀.inputRoots b) (dimsZk sw (P.dims b))
      (Array.ofFn fun t => index t >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
      (Array.ofFn fun t => pf.inputRows b t ++ pf.inputSalts b t) (Array.ofFn (pf.inputPaths b))

/-- The salted Merkle checks of the folding rounds. -/
def commitChecksTensorZk {M' : Type} {C : ℕ → Type} (W M : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W)
    (pf : MultiProofZk F D P.batches P.queries) (msg : ℕ → Msg F D P.batches)
    (r : TensorChal F W M) (β : ℕ → F) (index : Fin P.queries → ℕ) :
    List (OracleComp (MerkleAnswer M' C F D) Bool) :=
  (List.range P.rounds).map fun i =>
    verifyOpeningsM (msg (i + 1)).commitRoot (dimsZk sw (P.commitDims i))
      (Array.ofFn fun t => index t >>> P.cum (i + 1))
      (Array.ofFn fun t =>
        #[P.encRow (P.commitRowTensor W M coord pf.toMultiProof (msg 0) r β (index t) t i)] ++
          pf.commitSalts i t)
      (Array.ofFn (pf.commitPaths i))

/-- Every opening of an input batch has one row per real matrix. -/
def RowsSized (pf : MultiProofZk F D P.batches P.queries) : Prop :=
  ∀ b t, (pf.inputRows b t).size = (P.dims b).size

instance (pf : MultiProofZk F D P.batches P.queries) : Decidable (RowsSized P pf) := by
  unfold RowsSized; infer_instance

/-- **The compiled multi-arity tensor verifier over salted commitments**, making only Merkle hash
queries: the salted input checks, the check that every opening has one row per real matrix, the
final check of `Compiled.MultiParams.verifyWithTensor`, and the salted checks of the folding
rounds. -/
def verifyWithTensorZk {M' : Type} {C : ℕ → Type} (W M : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W)
    (pf : MultiProofZk F D P.batches P.queries) (msg : ℕ → Msg F D P.batches)
    (r : TensorChal F W M) (β : ℕ → F) (index : Fin P.queries → ℕ) :
    OracleComp (MerkleAnswer M' C F D) Bool :=
  (allM (inputChecksZk P sw pf (msg 0) index)).bind fun ok =>
    if ok && decide (RowsSized P pf) &&
        decide (P.FinalCheckTensor W M coord pf.toMultiProof msg r β index) then
      allM (commitChecksTensorZk P sw W M coord pf msg r β index)
    else .pure false

/-- **The salted verifier makes no more hash queries than the unsalted one**: at most
`P.verifierQueries`. -/
theorem queryBound_verifyWithTensorZk {M' : Type} {C : ℕ → Type} (W M : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W)
    (pf : MultiProofZk F D P.batches P.queries) (msg : ℕ → Msg F D P.batches)
    (r : TensorChal F W M) (β : ℕ → F) (index : Fin P.queries → ℕ) :
    (verifyWithTensorZk (M' := M') (C := C) P sw W M coord pf msg r β index).QueryBound
      P.verifierQueries := by
  have hin : (allM (inputChecksZk (M' := M') (C := C) P sw pf (msg 0) index)).QueryBound
      (P.batches * (P.queries * (3 * P.n + 1))) := by
    have h := queryBound_allM (n := P.queries * (3 * P.n + 1))
      (inputChecksZk (M' := M') (C := C) P sw pf (msg 0) index) fun c hc => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
        refine (queryBound_verifyOpeningsM _ _ _ _ _).mono ?_
        rw [Array.size_ofFn, maxLogHeight_dimsZk sw]
        exact Nat.mul_le_mul_left _ (by have := P.height_le b; omega)
    rwa [inputChecksZk, List.length_map, List.length_finRange] at h
  have hcommit :
      (allM (commitChecksTensorZk (M' := M') (C := C) P sw W M coord pf msg r β index)).QueryBound
        (P.rounds * (P.queries * (3 * P.n + 1))) := by
    have h := queryBound_allM (n := P.queries * (3 * P.n + 1))
      (commitChecksTensorZk (M' := M') (C := C) P sw W M coord pf msg r β index) fun c hc => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
        refine (queryBound_verifyOpeningsM _ _ _ _ _).mono ?_
        rw [Array.size_ofFn, maxLogHeight_dimsZk sw]
        refine Nat.mul_le_mul_left _ ?_
        have : Merkle.maxLogHeight (P.commitDims i).toList ≤ P.n := by
          simp only [Compiled.MultiParams.commitDims, List.toList_toArray, Merkle.maxLogHeight]
          omega
        omega
    rwa [commitChecksTensorZk, List.length_map, List.length_range] at h
  refine QueryBound.mono (hin.bind fun ok => ?_)
    (by rw [Compiled.MultiParams.verifierQueries, Nat.add_mul])
  split
  · exact hcommit
  · exact queryBound_pure _ _

/-- What the salted verifier computes against the hasher `H`. -/
def modelChecksTensorMultiZk (W M : ℕ) (coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W)
    (H : MerkleHasher F D) (pf : MultiProofZk F D P.batches P.queries)
    (msg : ℕ → Msg F D P.batches) (r : TensorChal F W M) (β : ℕ → F)
    (index : Fin P.queries → ℕ) : Bool :=
  ((List.finRange P.batches).all fun b =>
      Merkle.verifyOpenings H ((msg 0).inputRoots b) (dimsZk sw (P.dims b))
        (Array.ofFn fun t => index t >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn fun t => pf.inputRows b t ++ pf.inputSalts b t)
        (Array.ofFn (pf.inputPaths b))) &&
    decide (RowsSized P pf) &&
    decide (P.FinalCheckTensor W M coord pf.toMultiProof msg r β index) &&
    (List.range P.rounds).all fun i =>
      Merkle.verifyOpenings H (msg (i + 1)).commitRoot (dimsZk sw (P.commitDims i))
        (Array.ofFn fun t => index t >>> P.cum (i + 1))
        (Array.ofFn fun t =>
          #[P.encRow (P.commitRowTensor W M coord pf.toMultiProof (msg 0) r β (index t) t i)] ++
            pf.commitSalts i t)
        (Array.ofFn (pf.commitPaths i))

/-- **What the salted verifier computes against an oracle.** -/
theorem run_verifyWithTensorZk {M' : Type} {C : ℕ → Type} (W M : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W)
    (f : ∀ x : FSQuery M' C (HashQuery F D), MerkleAnswer M' C F D x)
    (pf : MultiProofZk F D P.batches P.queries) (msg : ℕ → Msg F D P.batches)
    (r : TensorChal F W M) (β : ℕ → F) (index : Fin P.queries → ℕ) :
    (verifyWithTensorZk P sw W M coord pf msg r β index).run f =
      modelChecksTensorMultiZk P sw W M coord (hasherOf f) pf msg r β index := by
  rw [verifyWithTensorZk, run_bind, run_allM, inputChecksZk, List.all_map]
  simp only [Function.comp_def, run_verifyOpeningsM]
  unfold modelChecksTensorMultiZk
  split
  · next h =>
    rw [run_allM, commitChecksTensorZk, List.all_map]
    simp only [Function.comp_def, run_verifyOpeningsM]
    rw [h, Bool.true_and]
  · next h =>
    rw [run_pure, (Bool.not_eq_true _).mp h, Bool.false_and]

end Verifier

/-! ## An accepting run makes the salted transcript accepted -/

section Accepts

variable {F D : Type} [Field F] [DecidableEq F] [DecidableEq D] (P : Compiled.MultiParams F)
  {sw : ℕ}
  {M' : Type} {C : ℕ → Type} [DecidableEq (FSQuery M' C (HashQuery F D))]
  {W M : ℕ} {coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W}
  {pf : MultiProofZk F D P.batches P.queries} {msg : ℕ → Msg F D P.batches}
  {r : TensorChal F W M} {β : ℕ → F} {index : Fin P.queries → ℕ}
  {l l' : Log (MerkleAnswer M' C F D)}

/-- What an accepting run of the salted verifier shows: salted openings of every input batch and
folding round, one row per real matrix in every input opening, and the final check. -/
theorem outcome_verifyWithTensorZk
    (h : Outcome (verifyWithTensorZk P sw W M coord pf msg r β index) l true l') :
    (∀ b t, Opens l' ((msg 0).inputRoots b) (dimsZk sw (P.dims b))
        (index t >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (pf.inputRows b t ++ pf.inputSalts b t)) ∧
      RowsSized P pf ∧
      P.FinalCheckTensor W M coord pf.toMultiProof msg r β index ∧
      ∀ i < P.rounds, ∀ t, Opens l' (msg (i + 1)).commitRoot (dimsZk sw (P.commitDims i))
        (index t >>> P.cum (i + 1))
        (#[P.encRow (P.commitRowTensor W M coord pf.toMultiProof (msg 0) r β (index t) t i)] ++
          pf.commitSalts i t) := by
  obtain ⟨ok, l₁, hin, hrest⟩ := outcome_bind.mp h
  split at hrest
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨rfl, hsized⟩, hfinal⟩ := hcond
    refine ⟨fun b t => ?_, hsized, hfinal, fun i hi t => ?_⟩
    · obtain ⟨la, lb, hrun, hpre⟩ := outcome_allM hin _
        (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
      exact ((opens_of_outcome_ofFn hrun t).of_prefix hpre).of_prefix hrest.prefix
    · obtain ⟨la, lb, hrun, hpre⟩ := outcome_allM hrest _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      exact (opens_of_outcome_ofFn hrun t).of_prefix hpre
  · exact absurd hrest.1 (by simp)

omit [DecidableEq D] [DecidableEq (FSQuery M' C (HashQuery F D))] in
/-- The reduced opening at a query, read from a commitment reading `c` that gives the opened rows
of the matrices the claims are on, is the reduced opening of the opened rows. -/
theorem pcsInputTensor_eq_reducedTensor_of_rows (c : Committed F D) {idx : ℕ} {t : Fin P.queries}
    (hc : ∀ (b : Fin P.batches) (mi : ℕ) (d : Dimensions), (P.dims b)[mi]? = some d →
      c ((msg 0).inputRoots b) (P.dims b) mi (idx >>> (P.n - d.logHeight)) =
        (pf.inputRows b t)[mi]?)
    (hidx : idx < 2 ^ P.n) {j : ℕ} (hj : j ≤ P.rounds) :
    pcsInputTensor P.shift coord (P.claims (msg 0) c) r j
        (pointOfIndex P.ω P.n (P.n - P.cum j) (idx >>> P.cum j)) =
      P.reducedTensor W M coord (msg 0) (P.opened pf.toMultiProof t) r idx j := by
  have hjn : P.cum j ≤ P.n := P.cum_le_n j
  unfold pcsInputTensor reducedOpeningTensor Compiled.MultiParams.reducedTensor quotientAt
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [P.claims_f_apply _ _ k (shiftRight_lt_two_pow hidx hjn)]
  obtain ⟨d, hd, hdh, -⟩ := P.slot_dims j hj k
  have hdh' : d.logHeight = P.n - P.cum j := hdh
  have hrow := hc (P.slot j k).batch (P.slot j k).matrix d hd
  rw [show P.n - d.logHeight = P.cum j by omega] at hrow
  rw [hrow]
  rfl

omit [DecidableEq D] [DecidableEq (FSQuery M' C (HashQuery F D))] in
/-- **A folding round from its committed rows**: when the committed rows `rows` of round `i` hold
the opened `2 ^ a`-entry row `row` at `idx >>> cum (i + 1)`, the word of the round at
`idx >>> cum i` is the entry of `row` there, and its fold is `foldRowMultiM` of `row`. -/
theorem round_of_row {i : ℕ} (hi : i < P.rounds) {idx : ℕ} (hidx : idx < 2 ^ P.n)
    {row : Array F} {rows : ℕ → Option (Array F)}
    (hrow : rows (idx >>> P.cum (i + 1)) = some (P.encRow row)) (β : F) :
    let w := P.commitWord i rows
    w (pointOfIndex P.ω P.n (P.n - P.cum i) (idx >>> P.cum i)) =
        row.getD ((idx >>> P.cum i) % 2 ^ P.logArity i) 0 ∧
      foldAtPow (P.ldt.zeta i) (2 ^ P.logArity i) w β
          (pointOfIndex P.ω P.n (P.n - P.cum i) (idx >>> P.cum i)) =
        foldRowMultiM P.ω P.n (P.logArity i) (P.cum i) (idx >>> (P.cum i + P.logArity i)) β
          row := by
  intro w
  have ha : 0 < P.logArity i := P.logArity_pos hi
  have hcum_succ : P.cum (i + 1) = P.cum i + P.logArity i := P.cum_succ hi
  have hka : P.cum i + P.logArity i ≤ P.n := hcum_succ ▸ P.cum_le_n (i + 1)
  set a := P.logArity i
  set c := P.cum i
  set groupIdx := idx >>> (c + a)
  have hgroup_eq : idx >>> P.cum (i + 1) = groupIdx := by rw [hcum_succ]
  rw [hgroup_eq] at hrow
  have hgroup_lt : groupIdx < 2 ^ (P.n - (c + a)) := shiftRight_lt_two_pow hidx hka
  have hdiv_eq : (idx >>> c) / 2 ^ a = groupIdx := by
    dsimp only [groupIdx]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  have hw_coset : ∀ r < 2 ^ a,
      row.getD r 0 = w (pointOfIndex P.ω P.n (P.n - c) (groupIdx * 2 ^ a + r)) := by
    intro r hr
    have hchild_lt : groupIdx * 2 ^ a + r < 2 ^ (P.n - c) := by
      have hexp : 2 ^ (P.n - c) = 2 ^ (P.n - (c + a)) * 2 ^ a := by
        rw [← pow_add]; congr 1; omega
      rw [hexp]
      have h1 : groupIdx * 2 ^ a + r < groupIdx * 2 ^ a + 2 ^ a := Nat.add_lt_add_left hr _
      have h2 : groupIdx * 2 ^ a + 2 ^ a = (groupIdx + 1) * 2 ^ a := by ring
      have h3 : (groupIdx + 1) * 2 ^ a ≤ 2 ^ (P.n - (c + a)) * 2 ^ a :=
        Nat.mul_le_mul_right _ hgroup_lt
      omega
    have hq : (groupIdx * 2 ^ a + r) / 2 ^ a = groupIdx := by
      rw [Nat.mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, Nat.add_zero]
    have hm : (groupIdx * 2 ^ a + r) % 2 ^ a = r := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    dsimp only [w]
    rw [P.commitWord_apply i _ hchild_lt, hq, hm, hrow, P.entryDec_encRow_getD]
  refine ⟨?_, ?_⟩
  · have hlt_c : idx >>> c < 2 ^ (P.n - c) := shiftRight_lt_two_pow hidx (by omega)
    dsimp only [w]
    rw [P.commitWord_apply i _ hlt_c, hdiv_eq, hrow, P.entryDec_encRow_getD]
  · rw [foldRowMultiM_eq_foldAtPow P.prim ha hka w β row hw_coset]
    have hprim : IsPrimitiveRoot (P.ω ^ 2 ^ (P.n - a)) (2 ^ a) :=
      Domain.isPrimitiveRoot_generator P.prim (by omega)
    have hx_ne : pointOfIndex P.ω P.n (P.n - c) (idx >>> c) ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ (P.prim.ne_zero (by positivity)))
    have hpow_eq :
        pointOfIndex P.ω P.n (P.n - c) (idx >>> c) ^ 2 ^ a =
          pointOfIndex P.ω P.n (P.n - c) (groupIdx * 2 ^ a) ^ 2 ^ a := by
      rw [pointOfIndex_pow_two_pow P.prim (by omega) (by omega),
        pointOfIndex_pow_two_pow P.prim (by omega) (by omega)]
      have hL : (idx >>> c) >>> a = groupIdx := by
        rw [Nat.shiftRight_eq_div_pow]; exact hdiv_eq
      have hR : (groupIdx * 2 ^ a) >>> a = groupIdx := by
        rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos a)]
      rw [hL, hR]
    exact foldAtPow_eq_of_pow_eq hprim (Nat.two_pow_pos a) w β hx_ne hpow_eq

/-- One query of an accepting run of the salted verifier passes the query check of the
multi-arity low-degree test on the transcript read through `unsaltCom sw (committedRow l')`. -/
theorem queryAcceptsMulti_of_outcome_tensorZk
    (hrun : Outcome (verifyWithTensorZk P sw W M coord pf msg r β index) l true l')
    (hl : ¬ LogCollision hashObs l') (t : Fin P.queries) (hindex : index t < 2 ^ P.n)
    (words : ℕ → F → F)
    (hwords : ∀ i ≤ P.rounds,
      words i = (P.read (i + 1) (msg (i + 1)) (unsaltCom sw (committedRow l'))).word) :
    QueryAcceptsMulti P.ldt
      (pcsInputTensor P.shift coord (P.claims (msg 0) (unsaltCom sw (committedRow l'))) r)
      words β (pointOfIndex P.ω P.n P.n (index t)) := by
  obtain ⟨hin, hsized, hfinal, hcommit⟩ := outcome_verifyWithTensorZk P hrun
  have hpow : ∀ j ≤ P.rounds,
      pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog j =
        pointOfIndex P.ω P.n (P.n - P.cum j) (index t >>> P.cum j) := fun j hj => by
    rw [P.ldt_cumLog hj]
    exact pointOfIndex_pow_two_pow P.prim le_rfl (P.cum_le_n j) (index t)
  have hro : ∀ j ≤ P.rounds,
      pcsInputTensor P.shift coord (P.claims (msg 0) (unsaltCom sw (committedRow l'))) r j
          (pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog j) =
        P.reducedTensor W M coord (msg 0) (P.opened pf.toMultiProof t) r (index t) j :=
    fun j hj => by
      rw [hpow j hj]
      refine pcsInputTensor_eq_reducedTensor_of_rows P _ (fun b mi d hd => ?_) hindex hj
      have hmem : d ∈ (P.dims b).toList :=
        List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hd)
      have hle := Merkle.le_maxLogHeight hmem
      have hH := P.height_le b
      have hrow := unsaltCom_committedRow_of_opens hl (hin b t) (hsized b t) hd
      rw [← Nat.shiftRight_add, show P.n - Merkle.maxLogHeight (P.dims b).toList +
        (Merkle.maxLogHeight (P.dims b).toList - d.logHeight) = P.n - d.logHeight by omega]
        at hrow
      exact hrow
  have hround : ∀ i < P.rounds,
      words i (pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog i) =
          P.foldedTensor W M coord pf.toMultiProof (msg 0) r β (index t) t i ∧
        foldAtPow (P.ldt.zeta i) (2 ^ P.ldt.logArity i) (words i) (β i)
            (pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog i) =
          foldRowMultiM P.ω P.n (P.logArity i) (P.cum i)
            (index t >>> (P.cum i + P.logArity i)) (β i)
            (P.commitRowTensor W M coord pf.toMultiProof (msg 0) r β (index t) t i) :=
    fun i hi => by
      obtain ⟨hval, hfold⟩ := round_of_row P hi hindex
        (unsaltCom_committedRow_of_opens_single hl (hcommit i hi t)) (β i)
      rw [hpow i hi.le, hwords i hi.le, P.read_word_of_lt hi]
      refine ⟨hval.trans ?_, hfold⟩
      exact placeRowMultiM_self (Nat.mod_lt _ (Nat.two_pow_pos _)) _ _
  have hlast : words P.rounds (pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog P.rounds) =
      P.foldedTensor W M coord pf.toMultiProof (msg 0) r β (index t) t P.rounds := by
    rw [hpow _ le_rfl, show P.cum P.rounds = P.arities.sum from Fri.cumLogArity_length _,
      hwords _ le_rfl, P.read_word_last, hfinal t, hornerEval_eq_eval]
    rfl
  have hword : ∀ i ≤ P.rounds,
      words i (pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog i) =
        P.foldedTensor W M coord pf.toMultiProof (msg 0) r β (index t) t i := fun i hi => by
    rcases Nat.lt_or_ge i P.rounds with hlt | hge
    · exact (hround i hlt).1
    · obtain rfl : i = P.rounds := le_antisymm hi hge
      exact hlast
  refine ⟨?_, fun i hi => ?_⟩
  · have h0 := hword 0 (Nat.zero_le _)
    have hro0 := hro 0 (Nat.zero_le _)
    rw [MultiLdtInstance.cumLog_zero, pow_zero, pow_one] at h0 hro0
    rw [h0, hro0, P.foldedTensor_zero]
  · rw [hword (i + 1) hi, (hround i hi).2, hro (i + 1) hi, P.foldedTensor_succ]
    rfl

/-- **An accepting run of the salted verifier makes the transcript, read through
`unsaltCom sw (committedRow l')`, accepted.** -/
theorem acceptsTensorMulti_of_outcome_verifyWithTensorZk_view {M'' : Type}
    (view : M'' → Msg F D P.batches)
    (t : Transcript M'' (ChalTensorMulti P.ldt W M P.queries) (P.rounds + 2))
    (hrun : Outcome (verifyWithTensorZk (M' := M') (C := C) P sw W M coord pf
      (fun j => view (msgAt t j)) (tensorOfMulti t) (betasOfTensorMulti t)
      fun k => P.indexOf (queriesOfTensorMulti t k)) l true l')
    (hl : ¬ LogCollision hashObs l') :
    AcceptsTensorMulti P.ldt P.shift coord
      (t.mapIdx fun j m => P.read j (view m) (unsaltCom sw (committedRow l'))) := by
  have hwords : ∀ i ≤ P.rounds,
      wordsOf (t.mapIdx fun j m => P.read j (view m) (unsaltCom sw (committedRow l'))) i =
        (P.read (i + 1) (view (msgAt t (i + 1))) (unsaltCom sw (committedRow l'))).word :=
    fun i hi => PcsRbr.wordsOf_mapIdx _ t (getElem?_msgs t (by omega))
  have hclaims : claimsOf (t.mapIdx fun j m => P.read j (view m) (unsaltCom sw (committedRow l'))) =
      P.claims (view (msgAt t 0)) (unsaltCom sw (committedRow l')) :=
    PcsRbr.claimsOf_mapIdx _ t (getElem?_msgs t (Nat.zero_le _))
  refine ⟨?_, fun k => ?_⟩
  · have h := P.isCodeword_finalWord (view (msgAt t (P.rounds + 1))).finalCoeffs
    rw [← P.read_word_last _ (unsaltCom sw (committedRow l')), ← hwords _ le_rfl] at h
    exact h
  · have hx : queriesOfTensorMulti t k ∈ twoAdicDomain P.ω P.n 0 :=
      Compiled.MultiParams.queriesOfTensorMulti_mem (S := P.ldt) t k
    rw [hclaims, PcsRbr.tensorOfMulti_mapIdx, PcsRbr.betasOfTensorMulti_mapIdx,
      PcsRbr.queriesOfTensorMulti_mapIdx, ← P.pointOfIndex_indexOf hx]
    exact queryAcceptsMulti_of_outcome_tensorZk P hrun hl k (P.indexOf_lt _) _ hwords

omit [DecidableEq F] [DecidableEq D] [DecidableEq (FSQuery M' C (HashQuery F D))] in
private theorem queryAcceptsMulti_of_input_eqZk {S : MultiLdtInstance F}
    {ro ro' words : ℕ → F → F} {β : ℕ → F} {x : F}
    (h : ∀ j ≤ S.rounds, ro' j (x ^ 2 ^ S.cumLog j) = ro j (x ^ 2 ^ S.cumLog j))
    (hq : QueryAcceptsMulti S ro words β x) :
    QueryAcceptsMulti S ro' words β x := by
  refine ⟨?_, fun i hi => ?_⟩
  · have h0 := h 0 (Nat.zero_le _)
    rw [MultiLdtInstance.cumLog_zero, pow_zero, pow_one] at h0
    rw [h0]
    exact hq.1
  · rw [h (i + 1) hi]
    exact hq.2 i hi

omit [DecidableEq D] [DecidableEq (FSQuery M' C (HashQuery F D))] in
private theorem pcsInputTensor_congr_of_rowsZk (msg₀ : Msg F D P.batches)
    (r : TensorChal F W M) {c c' : Committed F D} {idx : ℕ} (hidx : idx < 2 ^ P.n)
    (hc : ∀ (b : Fin P.batches) (mi : ℕ) (d : Dimensions), (P.dims b)[mi]? = some d →
      c (msg₀.inputRoots b) (P.dims b) mi (idx >>> (P.n - d.logHeight)) =
        c' (msg₀.inputRoots b) (P.dims b) mi (idx >>> (P.n - d.logHeight)))
    {j : ℕ} (hj : j ≤ P.rounds) :
    pcsInputTensor P.shift coord (P.claims msg₀ c) r j
        (pointOfIndex P.ω P.n (P.n - P.cum j) (idx >>> P.cum j)) =
      pcsInputTensor P.shift coord (P.claims msg₀ c') r j
        (pointOfIndex P.ω P.n (P.n - P.cum j) (idx >>> P.cum j)) := by
  have hjn : P.cum j ≤ P.n := P.cum_le_n j
  unfold pcsInputTensor reducedOpeningTensor quotientAt
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [P.claims_f_apply _ _ k (shiftRight_lt_two_pow hidx hjn),
    P.claims_f_apply _ _ k (shiftRight_lt_two_pow hidx hjn)]
  obtain ⟨d, hd, hdh, -⟩ := P.slot_dims j hj k
  have hdh' : d.logHeight = P.n - P.cum j := hdh
  have hrow := hc (P.slot j k).batch (P.slot j k).matrix d hd
  rw [show P.n - d.logHeight = P.cum j by omega] at hrow
  rw [hrow]
  rfl

/-- **An accepting run of the salted verifier makes the transcript accepted, with the claims read
from a reading `c` that agrees with `unsaltCom sw (committedRow l')` on the queried rows of the input
batches** (counterpart of
`Compiled.MultiParams.acceptsTensorMulti_of_outcome_verifyWithTensor_view_com`; the STARK chain
takes `c = M.baseRows (unsaltCom sw (committedRow l'))`, which agrees on the rows the executable
verifier opens). -/
theorem acceptsTensorMulti_of_outcome_verifyWithTensorZk_view_com {M'' : Type}
    (view : M'' → Msg F D P.batches)
    (t : Transcript M'' (ChalTensorMulti P.ldt W M P.queries) (P.rounds + 2))
    (hrun : Outcome (verifyWithTensorZk (M' := M') (C := C) P sw W M coord pf
      (fun j => view (msgAt t j)) (tensorOfMulti t) (betasOfTensorMulti t)
      fun k => P.indexOf (queriesOfTensorMulti t k)) l true l')
    (hl : ¬ LogCollision hashObs l') (c : Committed F D)
    (hc : ∀ (b : Fin P.batches) (k : Fin P.queries) (mi : ℕ) (d : Dimensions),
      (P.dims b)[mi]? = some d →
      c ((view (msgAt t 0)).inputRoots b) (P.dims b) mi
          (P.indexOf (queriesOfTensorMulti t k) >>> (P.n - d.logHeight)) =
        unsaltCom sw (committedRow l') ((view (msgAt t 0)).inputRoots b) (P.dims b) mi
          (P.indexOf (queriesOfTensorMulti t k) >>> (P.n - d.logHeight))) :
    AcceptsTensorMulti P.ldt P.shift coord
      (t.mapIdx fun j m =>
        if j = 0 then P.read 0 (view m) c
        else P.read j (view m) (unsaltCom sw (committedRow l'))) := by
  have hwords : ∀ i ≤ P.rounds,
      wordsOf (t.mapIdx fun j m =>
          if j = 0 then P.read 0 (view m) c
          else P.read j (view m) (unsaltCom sw (committedRow l'))) i =
        (P.read (i + 1) (view (msgAt t (i + 1))) (unsaltCom sw (committedRow l'))).word :=
    fun i hi => by
      rw [PcsRbr.wordsOf_mapIdx _ t (getElem?_msgs t (by omega)),
        ite_eq_right (Nat.succ_ne_zero i)]
  have hclaims : claimsOf (t.mapIdx fun j m =>
        if j = 0 then P.read 0 (view m) c
        else P.read j (view m) (unsaltCom sw (committedRow l'))) =
      P.claims (view (msgAt t 0)) c := by
    rw [PcsRbr.claimsOf_mapIdx _ t (getElem?_msgs t (Nat.zero_le _)), ite_eq_left rfl,
      P.read_claims_zero]
  refine ⟨?_, fun k => ?_⟩
  · have h := P.isCodeword_finalWord (view (msgAt t (P.rounds + 1))).finalCoeffs
    rw [← P.read_word_last _ (unsaltCom sw (committedRow l')), ← hwords _ le_rfl] at h
    exact h
  · have hx : queriesOfTensorMulti t k ∈ twoAdicDomain P.ω P.n 0 :=
      Compiled.MultiParams.queriesOfTensorMulti_mem (S := P.ldt) t k
    rw [hclaims, PcsRbr.tensorOfMulti_mapIdx, PcsRbr.betasOfTensorMulti_mapIdx,
      PcsRbr.queriesOfTensorMulti_mapIdx, ← P.pointOfIndex_indexOf hx]
    refine queryAcceptsMulti_of_input_eqZk (fun j hj => ?_)
      (queryAcceptsMulti_of_outcome_tensorZk P hrun hl k (P.indexOf_lt _) _ hwords)
    rw [P.ldt_cumLog hj, pointOfIndex_pow_two_pow P.prim le_rfl (P.cum_le_n j)]
    exact pcsInputTensor_congr_of_rowsZk P _ _ (P.indexOf_lt _)
      (fun b mi d hd => hc b k mi d hd) hj

end Accepts

end Cryptix.CertiFRI.Exec.Stark
