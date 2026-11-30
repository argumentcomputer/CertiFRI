import CertiFriProofs.Theory.MultiArity.CompiledTensor
import CertiFriP3.HidingPruned

/-!
# The compiled multi-arity tensor verifier over hiding commitments

The `v6-zk` commitments (`CertiFri.P3.hidingMmcs`) are Merkle trees over the
*augmented* matrices: the committed matrices, then one width-one salt matrix per
height group (`CertiFri.P3.Hiding.augmentDims`). The real matrices keep their
positions, so a committed row of matrix `m` of a hiding commitment to matrices
of dimensions `dims` is the row of matrix `m` of the tree with dimensions
`augmentDims dims` (`augCom`).

This file is the counterpart of `Compiled.MultiParams.verifyWithTensor`
(`Theory/MultiArity/CompiledTensor.lean`) for such trees:

* `MultiParams.augment`: the same parameters reading the input batches from
  their augmented trees (`augment_claims`: the claims of `P.augment` against
  `c` are those of `P` against `augCom c`).
* `MultiParams.verifyWithTensorHiding`: the Merkle checks of the input batches
  and of the folding rounds are over augmented trees, with the salt rows of the
  folding rounds as extra data; the arithmetic is unchanged.
* `acceptsTensorMulti_of_outcome_verifyWithTensorHiding_view_com`: an accepting
  run in a collision-free log makes the opening protocol accept, every round
  read from the augmented trees (`augCom (committedRow l)`).
-/

namespace CertiFri.Compiled

open Polynomial Oracle OracleComp MerkleRO
open PcsRbr (TensorChal tensorCoordWeight reducedOpeningTensor pcsInputTensor
  ChalTensorMulti tensorOfMulti betasOfTensorMulti queriesOfTensorMulti claimsOf wordsOf
  AcceptsTensorMulti)
open CertiFri.P3.Hiding (augmentDims)

/-- The committed rows of hiding commitments: the rows of the augmented
trees. -/
def augCom {F D : Type} (c : Committed F D) : Committed F D :=
  fun root dims => c root (augmentDims dims)

namespace MultiParams

variable {F D : Type} [Field F] (P : MultiParams F)

/-- The parameters reading the input batches from their augmented trees. -/
def augment : MultiParams F :=
  { P with
    dims := fun b => augmentDims (P.dims b)
    height_le := fun b => by
      rw [P3.Hiding.maxLogHeight_augmentDims]
      exact P.height_le b
    slot_dims := fun j hj k => by
      obtain ⟨d, hd, hh, hc⟩ := P.slot_dims j hj k
      exact ⟨d, P3.Hiding.augmentDims_getElem? hd, hh, hc⟩ }

theorem augment_claims [DecidableEq F] (msg : Msg F D P.batches) (c : Committed F D) :
    P.augment.claims msg c = P.claims msg (augCom c) := rfl

section VerifierHiding

variable [DecidableEq F] [DecidableEq D]

/-- The Merkle checks of the input batches over hiding commitments: the
augmented rows, opened in the augmented trees. -/
def inputChecksHiding {M' : Type} {C : ℕ → Type} (pf : MultiProof F D P.batches P.queries)
    (msg₀ : Msg F D P.batches) (index : Fin P.queries → ℕ) :
    List (OracleComp (MerkleAnswer M' C F D) Bool) :=
  (List.finRange P.batches).map fun b =>
    verifyOpeningsM (msg₀.inputRoots b) (augmentDims (P.dims b))
      (Array.ofFn fun t =>
        index t >>> (P.n - Merkle.maxLogHeight (augmentDims (P.dims b)).toList))
      (Array.ofFn (pf.inputRows b)) (Array.ofFn (pf.inputPaths b))

/-- The Merkle checks of the folding rounds over hiding commitments: the row of
the round, then its salt rows, opened in the augmented tree. -/
def commitChecksHiding {M' : Type} {C : ℕ → Type} (W M : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W)
    (pf : MultiProof F D P.batches P.queries) (salts : ℕ → Fin P.queries → Array (Array F))
    (msg : ℕ → Msg F D P.batches) (r : TensorChal F W M) (β : ℕ → F)
    (index : Fin P.queries → ℕ) : List (OracleComp (MerkleAnswer M' C F D) Bool) :=
  (List.range P.rounds).map fun i =>
    verifyOpeningsM (msg (i + 1)).commitRoot (augmentDims (P.commitDims i))
      (Array.ofFn fun t => index t >>> P.cum (i + 1))
      (Array.ofFn fun t => #[P.commitRowTensor W M coord pf (msg 0) r β (index t) t i] ++ salts i t)
      (Array.ofFn (pf.commitPaths i))

/-- **Compiled multi-arity tensor verifier over hiding commitments**, making
only Merkle hash queries. The input rows of `pf` are the augmented rows. -/
def verifyWithTensorHiding {M' : Type} {C : ℕ → Type} (W M : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W)
    (pf : MultiProof F D P.batches P.queries) (salts : ℕ → Fin P.queries → Array (Array F))
    (msg : ℕ → Msg F D P.batches) (r : TensorChal F W M) (β : ℕ → F)
    (index : Fin P.queries → ℕ) : OracleComp (MerkleAnswer M' C F D) Bool :=
  (allM (P.inputChecksHiding pf (msg 0) index)).bind fun ok =>
    if ok && decide (P.FinalCheckTensor W M coord pf msg r β index) then
      allM (P.commitChecksHiding W M coord pf salts msg r β index)
    else .pure false

theorem queryBound_verifyWithTensorHiding {M' : Type} {C : ℕ → Type} (W M : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W)
    (pf : MultiProof F D P.batches P.queries) (salts : ℕ → Fin P.queries → Array (Array F))
    (msg : ℕ → Msg F D P.batches) (r : TensorChal F W M) (β : ℕ → F)
    (index : Fin P.queries → ℕ) :
    (P.verifyWithTensorHiding (M' := M') (C := C) W M coord pf salts msg r β index).QueryBound
      P.verifierQueries := by
  have hin : (allM (P.inputChecksHiding (M' := M') (C := C) pf (msg 0) index)).QueryBound
      (P.batches * (P.queries * (3 * P.n + 1))) := by
    have h := queryBound_allM (n := P.queries * (3 * P.n + 1))
      (P.inputChecksHiding (M' := M') (C := C) pf (msg 0) index) fun c hc => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
        refine (queryBound_verifyOpeningsM _ _ _ _ _).mono ?_
        rw [Array.size_ofFn]
        exact Nat.mul_le_mul_left _ (by
          have := P.height_le b
          rw [P3.Hiding.maxLogHeight_augmentDims]; omega)
    rwa [inputChecksHiding, List.length_map, List.length_finRange] at h
  have hcommit :
      (allM (P.commitChecksHiding (M' := M') (C := C) W M coord pf salts msg r β index)).QueryBound
        (P.rounds * (P.queries * (3 * P.n + 1))) := by
    have h := queryBound_allM (n := P.queries * (3 * P.n + 1))
      (P.commitChecksHiding (M' := M') (C := C) W M coord pf salts msg r β index) fun c hc => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
        refine (queryBound_verifyOpeningsM _ _ _ _ _).mono ?_
        rw [Array.size_ofFn]
        refine Nat.mul_le_mul_left _ ?_
        have : Merkle.maxLogHeight (augmentDims (P.commitDims i)).toList ≤ P.n := by
          rw [P3.Hiding.maxLogHeight_augmentDims]
          simp only [commitDims, List.toList_toArray, Merkle.maxLogHeight]
          omega
        omega
    rwa [commitChecksHiding, List.length_map, List.length_range] at h
  refine QueryBound.mono (hin.bind fun ok => ?_) (by rw [verifierQueries, Nat.add_mul])
  split
  · exact hcommit
  · exact queryBound_pure _ _

theorem run_verifyWithTensorHiding {M' : Type} {C : ℕ → Type} (W M : ℕ)
    (coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W)
    (f : ∀ x : FSQuery M' C (HashQuery F D), MerkleAnswer M' C F D x)
    (pf : MultiProof F D P.batches P.queries) (salts : ℕ → Fin P.queries → Array (Array F))
    (msg : ℕ → Msg F D P.batches) (r : TensorChal F W M) (β : ℕ → F)
    (index : Fin P.queries → ℕ) :
    (P.verifyWithTensorHiding W M coord pf salts msg r β index).run f =
      (((List.finRange P.batches).all fun b =>
          Merkle.verifyOpenings (hasherOf f) ((msg 0).inputRoots b) (augmentDims (P.dims b))
            (Array.ofFn fun t =>
              index t >>> (P.n - Merkle.maxLogHeight (augmentDims (P.dims b)).toList))
            (Array.ofFn (pf.inputRows b)) (Array.ofFn (pf.inputPaths b))) &&
        decide (P.FinalCheckTensor W M coord pf msg r β index) &&
        (List.range P.rounds).all fun i =>
          Merkle.verifyOpenings (hasherOf f) (msg (i + 1)).commitRoot
            (augmentDims (P.commitDims i))
            (Array.ofFn fun t => index t >>> P.cum (i + 1))
            (Array.ofFn fun t =>
              #[P.commitRowTensor W M coord pf (msg 0) r β (index t) t i] ++ salts i t)
            (Array.ofFn (pf.commitPaths i))) := by
  rw [verifyWithTensorHiding, run_bind, run_allM, inputChecksHiding, List.all_map]
  simp only [Function.comp_def, run_verifyOpeningsM]
  split
  · next h =>
    rw [run_allM, commitChecksHiding, List.all_map]
    simp only [Function.comp_def, run_verifyOpeningsM]
    rw [h, Bool.true_and]
  · next h =>
    rw [run_pure, (Bool.not_eq_true _).mp h, Bool.false_and]

end VerifierHiding

/-! ## Accepting runs over hiding commitments -/

section AcceptsHiding

variable [DecidableEq F] [DecidableEq D]

variable {M' : Type} {C : ℕ → Type} [DecidableEq (FSQuery M' C (HashQuery F D))]
  {W M : ℕ} {coord : ∀ j, Fin (P.numClaims j) → Fin M × Fin W}
  {pf : MultiProof F D P.batches P.queries} {salts : ℕ → Fin P.queries → Array (Array F)}
  {msg : ℕ → Msg F D P.batches}
  {r : TensorChal F W M} {β : ℕ → F} {index : Fin P.queries → ℕ}
  {l l' : Log (MerkleAnswer M' C F D)}

theorem outcome_verifyWithTensorHiding
    (h : Outcome (P.verifyWithTensorHiding W M coord pf salts msg r β index) l true l') :
    (∀ b t, Opens l' ((msg 0).inputRoots b) (augmentDims (P.dims b))
        (index t >>> (P.n - Merkle.maxLogHeight (augmentDims (P.dims b)).toList))
        (pf.inputRows b t)) ∧
      P.FinalCheckTensor W M coord pf msg r β index ∧
      ∀ i < P.rounds, ∀ t, Opens l' (msg (i + 1)).commitRoot (augmentDims (P.commitDims i))
        (index t >>> P.cum (i + 1))
        (#[P.commitRowTensor W M coord pf (msg 0) r β (index t) t i] ++ salts i t) := by
  obtain ⟨ok, l₁, hin, hrest⟩ := outcome_bind.mp h
  split at hrest
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨rfl, hfinal⟩ := hcond
    refine ⟨fun b t => ?_, hfinal, fun i hi t => ?_⟩
    · obtain ⟨la, lb, hrun, hpre⟩ := outcome_allM hin _
        (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)
      exact ((opens_of_outcome_ofFn hrun t).of_prefix hpre).of_prefix hrest.prefix
    · obtain ⟨la, lb, hrun, hpre⟩ := outcome_allM hrest _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      exact (opens_of_outcome_ofFn hrun t).of_prefix hpre
  · exact absurd hrest.1 (by simp)

omit [Field F] [DecidableEq F] [DecidableEq D] in
/-- An opening of a folding round in its augmented tree shows its row. -/
theorem committedRow_of_opens_hiding (hl : ¬ LogCollision hashObs l') {d : Dimensions}
    {index : ℕ} {row : Array F} {saltRows : Array (Array F)} {root : D}
    (h : Opens l' root (augmentDims #[d]) index (#[row] ++ saltRows)) :
    committedRow l' root (augmentDims #[d]) 0 index = some row := by
  have hrow := committedRow_of_opens hl h (m := 0) (d := d)
    (P3.Hiding.augmentDims_getElem? rfl)
  rw [P3.Hiding.maxLogHeight_augmentDims] at hrow
  simpa [Merkle.maxLogHeight] using hrow

omit [DecidableEq D] in
/-- **A folding round from an opening of its augmented tree** (the hiding
counterpart of `round_of_opens`). -/
theorem round_of_opensHiding (hl : ¬ LogCollision hashObs l') {i : ℕ} (hi : i < P.rounds)
    {root : D} {idx : ℕ} (hidx : idx < 2 ^ P.n) {row : Array F} {saltRows : Array (Array F)}
    (hopen : Opens l' root (augmentDims (P.commitDims i)) (idx >>> P.cum (i + 1))
      (#[row] ++ saltRows)) (β : F) :
    let w := P.commitWord i (committedRow l' root (augmentDims (P.commitDims i)) 0)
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
  have hrow : committedRow l' root (augmentDims (P.commitDims i)) 0 (idx >>> P.cum (i + 1)) =
      some row :=
    committedRow_of_opens_hiding hl hopen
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
    rw [P.commitWord_apply i _ hchild_lt, hq, hm, hrow]
    rfl
  refine ⟨?_, ?_⟩
  · have hlt_c : idx >>> c < 2 ^ (P.n - c) := shiftRight_lt_two_pow hidx (by omega)
    dsimp only [w]
    rw [P.commitWord_apply i _ hlt_c, hdiv_eq, hrow]
    rfl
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

theorem queryAcceptsMulti_of_outcome_hiding
    (hrun : Outcome (P.verifyWithTensorHiding W M coord pf salts msg r β index) l true l')
    (hl : ¬ LogCollision hashObs l') (t : Fin P.queries) (hindex : index t < 2 ^ P.n)
    (words : ℕ → F → F)
    (hwords : ∀ i ≤ P.rounds,
      words i = (P.read (i + 1) (msg (i + 1)) (augCom (committedRow l'))).word) :
    QueryAcceptsMulti P.ldt
      (pcsInputTensor P.shift coord (P.claims (msg 0) (augCom (committedRow l'))) r)
      words β (pointOfIndex P.ω P.n P.n (index t)) := by
  obtain ⟨hin, hfinal, hcommit⟩ := P.outcome_verifyWithTensorHiding hrun
  have hpow : ∀ j ≤ P.rounds,
      pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog j =
        pointOfIndex P.ω P.n (P.n - P.cum j) (index t >>> P.cum j) := fun j hj => by
    rw [P.ldt_cumLog hj]
    exact pointOfIndex_pow_two_pow P.prim le_rfl (P.cum_le_n j) (index t)
  have hro : ∀ j ≤ P.rounds,
      pcsInputTensor P.shift coord (P.claims (msg 0) (augCom (committedRow l'))) r j
          (pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog j) =
        P.reducedTensor W M coord (msg 0) (P.opened pf t) r (index t) j := fun j hj => by
    rw [hpow j hj, ← P.augment_claims]
    exact P.augment.pcsInputTensor_eq_reducedTensor (coord := coord) (pf := pf) hl
      (fun b => hin b t) hindex hj
  have hround : ∀ i < P.rounds,
      words i (pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog i) =
          P.foldedTensor W M coord pf (msg 0) r β (index t) t i ∧
        foldAtPow (P.ldt.zeta i) (2 ^ P.ldt.logArity i) (words i) (β i)
            (pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog i) =
          foldRowMultiM P.ω P.n (P.logArity i) (P.cum i)
            (index t >>> (P.cum i + P.logArity i)) (β i)
            (P.commitRowTensor W M coord pf (msg 0) r β (index t) t i) := fun i hi => by
    obtain ⟨hval, hfold⟩ := P.round_of_opensHiding hl hi hindex (hcommit i hi t) (β i)
    rw [hpow i hi.le, hwords i hi.le, P.read_word_of_lt hi]
    refine ⟨hval.trans ?_, hfold⟩
    exact placeRowMultiM_self (Nat.mod_lt _ (Nat.two_pow_pos _)) _ _
  have hlast : words P.rounds (pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog P.rounds) =
      P.foldedTensor W M coord pf (msg 0) r β (index t) t P.rounds := by
    rw [hpow _ le_rfl, show P.cum P.rounds = P.arities.sum from Fri.cumLogArity_length _,
      hwords _ le_rfl, P.read_word_last, hfinal t, hornerEval_eq_eval]
    rfl
  have hword : ∀ i ≤ P.rounds,
      words i (pointOfIndex P.ω P.n P.n (index t) ^ 2 ^ P.ldt.cumLog i) =
        P.foldedTensor W M coord pf (msg 0) r β (index t) t i := fun i hi => by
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

omit [DecidableEq F] [DecidableEq D] in
private theorem queryAcceptsMulti_of_input_eqH {S : MultiLdtInstance F}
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

omit [DecidableEq D] in
private theorem pcsInputTensor_congr_of_rowsH (msg : Msg F D P.batches)
    (r : TensorChal F W M) {c c' : Committed F D} {idx : ℕ} (hidx : idx < 2 ^ P.n)
    (hc : ∀ (b : Fin P.batches) (mi : ℕ) (d : Dimensions), (P.dims b)[mi]? = some d →
      c (msg.inputRoots b) (P.dims b) mi (idx >>> (P.n - d.logHeight)) =
        c' (msg.inputRoots b) (P.dims b) mi (idx >>> (P.n - d.logHeight)))
    {j : ℕ} (hj : j ≤ P.rounds) :
    pcsInputTensor P.shift coord (P.claims msg c) r j
        (pointOfIndex P.ω P.n (P.n - P.cum j) (idx >>> P.cum j)) =
      pcsInputTensor P.shift coord (P.claims msg c') r j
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

/-- **Oracle acceptance from an accepting run over hiding commitments**, with
the claims of round `0` read from committed rows `c` that agree with the
augmented trees at the queried rows. -/
theorem acceptsTensorMulti_of_outcome_verifyWithTensorHiding_view_com {M'' : Type}
    (view : M'' → Msg F D P.batches)
    (t : Transcript M'' (ChalTensorMulti P.ldt W M P.queries) (P.rounds + 2))
    (hrun : Outcome (P.verifyWithTensorHiding (M' := M') (C := C) W M coord pf salts
      (fun j => view (msgAt t j)) (tensorOfMulti t) (betasOfTensorMulti t)
      fun k => P.indexOf (queriesOfTensorMulti t k)) l true l')
    (hl : ¬ LogCollision hashObs l') (c : Committed F D)
    (hc : ∀ (b : Fin P.batches) (k : Fin P.queries) (mi : ℕ) (d : Dimensions),
      (P.dims b)[mi]? = some d →
      c ((view (msgAt t 0)).inputRoots b) (P.dims b) mi
          (P.indexOf (queriesOfTensorMulti t k) >>> (P.n - d.logHeight)) =
        augCom (committedRow l') ((view (msgAt t 0)).inputRoots b) (P.dims b) mi
          (P.indexOf (queriesOfTensorMulti t k) >>> (P.n - d.logHeight))) :
    AcceptsTensorMulti P.ldt P.shift coord
      (t.mapIdx fun j m =>
        if j = 0 then P.read 0 (view m) c else P.read j (view m) (augCom (committedRow l'))) := by
  have hwords : ∀ i ≤ P.rounds,
      wordsOf (t.mapIdx fun j m =>
          if j = 0 then P.read 0 (view m) c else P.read j (view m) (augCom (committedRow l'))) i =
        (P.read (i + 1) (view (msgAt t (i + 1))) (augCom (committedRow l'))).word :=
    fun i hi => by
      rw [PcsRbr.wordsOf_mapIdx _ t (getElem?_msgs t (by omega)),
        ite_eq_right (Nat.succ_ne_zero i)]
  have hclaims : claimsOf (t.mapIdx fun j m =>
        if j = 0 then P.read 0 (view m) c else P.read j (view m) (augCom (committedRow l'))) =
      P.claims (view (msgAt t 0)) c := by
    rw [PcsRbr.claimsOf_mapIdx _ t (getElem?_msgs t (Nat.zero_le _)), ite_eq_left rfl,
      P.read_claims_zero]
  refine ⟨?_, fun k => ?_⟩
  · have h := P.isCodeword_finalWord (view (msgAt t (P.rounds + 1))).finalCoeffs
    rw [← P.read_word_last _ (augCom (committedRow l')), ← hwords _ le_rfl] at h
    exact h
  · have hx : queriesOfTensorMulti t k ∈ twoAdicDomain P.ω P.n 0 :=
      queriesOfTensorMulti_mem (S := P.ldt) t k
    rw [hclaims, PcsRbr.tensorOfMulti_mapIdx, PcsRbr.betasOfTensorMulti_mapIdx,
      PcsRbr.queriesOfTensorMulti_mapIdx, ← P.pointOfIndex_indexOf hx]
    refine queryAcceptsMulti_of_input_eqH (fun j hj => ?_)
      (P.queryAcceptsMulti_of_outcome_hiding hrun hl k (P.indexOf_lt _) _ hwords)
    rw [P.ldt_cumLog hj, pointOfIndex_pow_two_pow P.prim le_rfl (P.cum_le_n j)]
    exact P.pcsInputTensor_congr_of_rowsH _ _ (P.indexOf_lt _)
      (fun b mi d hd => hc b k mi d hd) hj

end AcceptsHiding

end MultiParams

end CertiFri.Compiled
