import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedComplete
import CryptixProofs.CertiFRI.P3.VerifyBytesComplete

/-!
# The honest batch proofs fit the wire format

`Batch.wireOk` and `PinnedBatch.wireOk` bound every length of a batch proof by `2 ^ 64` and every
log trace height and log arity by `2 ^ 8`. For the honest proofs (`honestBytesBatch`,
`honestBytesBatchU`) these lengths are fixed by the shape of the statement, except the numbers of
sibling digests of the pruned Merkle multi-proofs, which depend on the query indices and so on the
oracle; those are at most the depth of the tree times the number of queries. This file bounds
every length by quantities of the system, the witness and the FRI parameters alone:

* `siblingHashes_size_le`: a pruned multi-proof has at most `depth * |indices|` siblings;
* `friProofWireOk_tensorPcsProve`: the honest opening proof fits the wire format, for any
  challenger, witness search and Merkle hashers, given bounds on the claims, on the rows of the
  committed matrices and on the FRI parameters;
* `wireOk_honestBytesBatch`, `wireOk_honestBytesBatchU`: the honest batch proofs fit the wire
  format under any oracle `G`, given the runnable check `honestWireOk` on the system, the witness
  and the FRI parameters.
-/

namespace Cryptix.CertiFRI.P3.HonestWire

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3.Wire
  Cryptix.CertiFRI.Exec.HonestTensor GoldilocksExt3

/-- `2 ^ 64`: a length fits a `u64` when it is below this. -/
abbrev wireCap : ℕ := 18446744073709551616

theorem vecOk_of {α : Type} {ok : α → Bool} {xs : Array α} (hs : xs.size < wireCap)
    (h : ∀ x ∈ xs, ok x = true) : vecOk ok xs = true := by
  simp only [vecOk, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem]
  exact ⟨hs, h⟩

theorem vecOk_empty {α : Type} (ok : α → Bool) : vecOk ok #[] = true := by
  simp [vecOk]

theorem size_ofFn_lt {α : Type} {n : ℕ} (f : Fin n → α) (h : n < wireCap) :
    (Array.ofFn f).size < wireCap := by
  rw [Array.size_ofFn]
  exact h

theorem foldr_max_le {l : List ℕ} {N : ℕ} (h : ∀ x ∈ l, x ≤ N) : l.foldr max 0 ≤ N := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-! ## Pruned multi-proofs -/

section Pruned

variable {T D : Type}

theorem length_missingSiblings (sib : ℕ → D) :
    ∀ l : List ℕ, (Pruned.missingSiblings sib l).length ≤ l.length
  | [] => by simp [Pruned.missingSiblings]
  | [_] => by simp [Pruned.missingSiblings]
  | j :: k :: rest => by
    unfold Pruned.missingSiblings
    split
    · have := length_missingSiblings sib rest
      simp only [List.length_cons]
      omega
    · have := length_missingSiblings sib (k :: rest)
      simp only [List.length_cons] at this ⊢
      omega

theorem length_parentIndices : ∀ l : List ℕ, (Pruned.parentIndices l).length ≤ l.length
  | [] => by simp [Pruned.parentIndices]
  | [_] => by simp [Pruned.parentIndices]
  | j :: k :: rest => by
    unfold Pruned.parentIndices
    split
    · have := length_parentIndices rest
      simp only [List.length_cons]
      omega
    · have := length_parentIndices (k :: rest)
      simp only [List.length_cons] at this ⊢
      omega

theorem length_treeSiblings (H : MerkleHasher T D) (ms : List (Merkle.Matrix T)) :
    ∀ (h : ℕ) (fr : List ℕ), (Pruned.treeSiblings H ms h fr).length ≤ h * fr.length
  | 0, _ => by simp [Pruned.treeSiblings]
  | h + 1, fr => by
    simp only [Pruned.treeSiblings, List.length_append]
    have h1 := length_missingSiblings (Merkle.node H ms (h + 1)) fr
    have h2 := length_treeSiblings H ms h (Pruned.parentIndices fr)
    have h3 : h * (Pruned.parentIndices fr).length ≤ h * fr.length :=
      Nat.mul_le_mul_left _ (length_parentIndices fr)
    rw [Nat.succ_mul]
    omega

/-- **A pruned multi-proof has at most `depth * |indices|` sibling digests.** -/
theorem siblingHashes_size_le (H : MerkleHasher T D) (ms : List (Merkle.Matrix T))
    (indices : Array ℕ) :
    (prunedProofOf H ms indices).siblingHashes.size ≤
      Merkle.maxLogHeight (Merkle.dimsOf ms).toList * indices.size := by
  simp only [prunedProofOf, List.size_toArray]
  refine (length_treeSiblings H ms _ _).trans (Nat.mul_le_mul_left _ ?_)
  rw [Finset.length_sort]
  exact (List.toFinset_card_le _).trans (by simp)

theorem prunedPathsWireOk_prunedProofOf (H : MerkleHasher T Digest) (ms : List (Merkle.Matrix T))
    (indices : Array ℕ) {N : ℕ} (hh : ∀ M ∈ ms, M.logHeight ≤ N)
    (hq : N * indices.size < wireCap) :
    prunedPathsWireOk (prunedProofOf H ms indices) = true := by
  refine vecOk_of ?_ fun _ _ => rfl
  refine lt_of_le_of_lt ((siblingHashes_size_le H ms indices).trans
    (Nat.mul_le_mul_right _ ?_)) hq
  rw [Merkle.maxLogHeight_dimsOf]
  exact foldr_max_le fun x hx => by
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hx
    exact hh M hM

end Pruned

/-! ## The folding schedule -/

theorem le_cap_of_mem_foldScheduleFrom {lf cap : ℕ} :
    ∀ (fuel h : ℕ) (pending : List ℕ) (a : ℕ), a ∈ foldScheduleFrom lf cap fuel h pending →
      a ≤ cap
  | 0, _, _, _, ha => by simp [foldScheduleFrom] at ha
  | fuel + 1, h, pending, a, ha => by
    unfold foldScheduleFrom at ha
    split at ha
    · simp at ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact logArityForRound_le_cap _ _ _ _
      · exact le_cap_of_mem_foldScheduleFrom fuel _ _ a ha

theorem length_foldScheduleFrom_le {lf cap : ℕ} :
    ∀ (fuel h : ℕ) (pending : List ℕ), (foldScheduleFrom lf cap fuel h pending).length ≤ fuel
  | 0, _, _ => by simp [foldScheduleFrom]
  | fuel + 1, h, pending => by
    unfold foldScheduleFrom
    split
    · simp
    · have := length_foldScheduleFrom_le (lf := lf) (cap := cap) fuel
        (h - logArityForRound h pending.head? lf cap)
        (if pending.head? = some (h - logArityForRound h pending.head? lf cap) then pending.tail
          else pending)
      simp only [List.length_cons]
      omega

/-- Every log arity of the canonical schedule is at most `maxLogArity`. -/
theorem le_maxLogArity_of_mem_scheduleOfShape {params : FriParams} {shape : ClaimShape} {a : ℕ}
    (ha : a ∈ scheduleOfShape params shape) : a ≤ params.maxLogArity := by
  unfold scheduleOfShape foldSchedule at ha
  split at ha
  · simp at ha
  · exact le_cap_of_mem_foldScheduleFrom _ _ _ a ha

/-- The canonical schedule has at most `logMaxHeight` rounds. -/
theorem length_scheduleOfShape_le (params : FriParams) (shape : ClaimShape) :
    (scheduleOfShape params shape).length ≤ logMaxHeight params.logBlowup shape := by
  unfold scheduleOfShape foldSchedule
  split
  · simp
  · next tallest rest hdh =>
    refine (length_foldScheduleFrom_le _ _ _).trans ?_
    rw [distinctLogHeights_head_eq hdh]
    exact Nat.sub_le _ _

/-! ## The honest opening proof -/

section Fri

variable {σ : Type}

theorem twoAdicity_lt_wireCap : TwoAdicOps.twoAdicity (F := Goldilocks) < wireCap := by decide

theorem length_getD_claimShape {claims : Array (CommitmentOpening GoldilocksExt3 Digest)}
    (hmats : ∀ c ∈ claims, c.matrices.size < wireCap) (b : ℕ) :
    ((claimShape claims).getD b []).length < wireCap := by
  rw [List.getD_eq_getElem?_getD]
  rcases hb : (claimShape claims)[b]? with _ | mats
  · simp
  · simp only [Option.getD_some]
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hb)
    rw [List.length_map, Array.length_toList]
    exact hmats c (Array.mem_toList_iff.mp hc)

theorem batchOpeningWireOk_inputOpeningH (H : MerkleHasher Goldilocks Digest)
    (params : FriParams) (claims : Array (CommitmentOpening GoldilocksExt3 Digest))
    (w : Committed Goldilocks Fp3Model) (indices : Array ℕ) (b : ℕ)
    (hlog : logMaxHeight params.logBlowup (claimShape claims) ≤
      TwoAdicOps.twoAdicity (F := Goldilocks))
    (hq : (TwoAdicOps.twoAdicity (F := Goldilocks) + 1) * params.numQueries < wireCap)
    (hmats : ∀ c ∈ claims, c.matrices.size < wireCap)
    (hrow : ∀ b mi r, (w.row b mi r).size < wireCap) :
    batchOpeningWireOk (inputOpeningH (HonestMmcs.pruned H) params (claimShape claims) w indices b)
      = true := by
  have hnq : params.numQueries < wireCap := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hq
  simp only [batchOpeningWireOk, batchOpeningWireOkWith, inputOpeningH, Bool.and_eq_true]
  refine ⟨vecOk_of ?_ fun r hr => ?_, ?_⟩
  · simp only [Array.size_map, inputIndices, Array.size_ofFn]
    exact hnq
  · obtain ⟨i, -, rfl⟩ := Array.mem_map.mp hr
    refine vecOk_of ?_ fun row hrw => ?_
    · rw [Merkle.size_rowsAt, HonestProver.length_inputMatrices]
      exact length_getD_claimShape hmats b
    · simp only [Merkle.rowsAt, List.mem_toArray, List.mem_map] at hrw
      obtain ⟨M, hM, rfl⟩ := hrw
      simp only [HonestProver.inputMatrices, List.mem_map] at hM
      obtain ⟨x, -, rfl⟩ := hM
      exact vecOk_of (hrow _ _ _) fun _ _ => rfl
  · refine prunedPathsWireOk_prunedProofOf H _ _ (N := TwoAdicOps.twoAdicity (F := Goldilocks))
      (fun M hM => ?_) ?_
    · refine (Merkle.logHeight_le_maxLogHeight hM).trans ?_
      rw [HonestProver.dimsOf_inputMatrices]
      exact (maxLogHeight_batchDims_le b).trans hlog
    · simp only [inputIndices, Array.size_ofFn]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hq

/-- **The honest opening proof fits the wire format**, for any Merkle hashers, challenger, state
and witness search: its lengths are bounded by the number of queries (times the depth of the
trees, for the sibling digests), the length of the final polynomial, the arities, the number of
claims and of their matrices and the lengths of the committed rows. -/
theorem friProofWireOk_tensorPcsProve (multiArity : Bool)
    (H1 : MerkleHasher Goldilocks Digest) (H2 : MerkleHasher GoldilocksExt3 Digest)
    (chal : Challenger σ Goldilocks GoldilocksExt3 Digest) (grind : σ → ℕ → Goldilocks) (s : σ)
    (params : FriParams) (w : Committed Goldilocks Fp3Model)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest))
    (hq : (TwoAdicOps.twoAdicity (F := Goldilocks) + 1) * params.numQueries < wireCap)
    (hfin : params.finalPolyLen < wireCap) (harity : params.maxLogArity < 64)
    (hclaims : claims.size < wireCap) (hmats : ∀ c ∈ claims, c.matrices.size < wireCap)
    (hrow : ∀ b mi r, (w.row b mi r).size < wireCap) :
    friProofWireOk (tensorPcsProve starkModel multiArity (HonestMmcs.pruned H1)
      (HonestMmcs.pruned H2) chal grind s params w claims) = true := by
  have hnq : params.numQueries < wireCap := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hq
  have hq' : TwoAdicOps.twoAdicity (F := Goldilocks) * params.numQueries < wireCap :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hq
  have hshape : (claimShape claims).length < wireCap := by
    simpa [claimShape] using hclaims
  have hidx : ∀ f : Fin params.numQueries → ℕ,
      TwoAdicOps.twoAdicity (F := Goldilocks) * (Array.ofFn f).size < wireCap := by
    intro f
    rw [Array.size_ofFn]
    exact hq'
  unfold tensorPcsProve
  split_ifs with hlog hm
  · simp only [honestProofTensorMulti, honestProofTensorWithSchedule, friProofWireOk,
      friProofWireOkWith, Bool.and_eq_true]
    refine ⟨⟨⟨⟨vecOk_of ?_ fun _ _ => rfl, vecOk_of ?_ fun _ _ => rfl⟩,
      vecOk_of ?_ fun x hx => ?_⟩, vecOk_of ?_ fun x hx => ?_⟩, vecOk_of ?_ fun _ _ => rfl⟩
    · rw [commitRunM, size_commits]
      exact lt_of_le_of_lt ((length_scheduleOfShape_le _ _).trans hlog) twoAdicity_lt_wireCap
    · rw [commitRunM, size_witnesses]
      exact lt_of_le_of_lt ((length_scheduleOfShape_le _ _).trans hlog) twoAdicity_lt_wireCap
    · refine size_ofFn_lt _ ?_
      exact hshape
    · obtain ⟨b, rfl⟩ := Array.mem_ofFn.mp hx
      exact batchOpeningWireOk_inputOpeningH H1 params claims w _ b hlog hq hmats hrow
    · refine size_ofFn_lt _ ?_
      exact lt_of_le_of_lt ((length_scheduleOfShape_le _ _).trans hlog) twoAdicity_lt_wireCap
    · obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hx
      have ha : (scheduleOfShape params (claimShape claims)).getD i.val 1 ≤ params.maxLogArity := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
        exact le_maxLogArity_of_mem_scheduleOfShape (List.getElem_mem _)
      simp only [commitPhaseStepWireOkWith, roundOpeningM, Bool.and_eq_true]
      refine ⟨⟨?_, vecOk_of ?_ fun x hx => ?_⟩, ?_⟩
      · simp only [byteOk, decide_eq_true_eq]
        omega
      · refine size_ofFn_lt _ ?_
        exact hnq
      · obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hx
        refine vecOk_of ?_ fun _ _ => rfl
        rw [siblingsM, Array.size_ofFn]
        have h2 : 2 ^ (scheduleOfShape params (claimShape claims)).getD i.val 1 ≤ 2 ^ 63 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : (2 : ℕ) ^ 63 < wireCap := by norm_num
        omega
      · refine prunedPathsWireOk_prunedProofOf H2 _ _ (N := TwoAdicOps.twoAdicity (F := Goldilocks))
          (fun M hM => ?_) (hidx _)
        rw [List.mem_singleton] at hM
        subst hM
        exact (Nat.sub_le _ _).trans hlog
    · rw [finalPolyM, Array.size_ofFn]
      exact hfin
  · simp only [honestProofTensor, friProofWireOk, friProofWireOkWith, Bool.and_eq_true]
    refine ⟨⟨⟨⟨vecOk_of ?_ fun _ _ => rfl, vecOk_of ?_ fun _ _ => rfl⟩,
      vecOk_of ?_ fun x hx => ?_⟩, vecOk_of ?_ fun x hx => ?_⟩, vecOk_of ?_ fun _ _ => rfl⟩
    · rw [commitRunT, size_commits]
      exact lt_of_le_of_lt ((Nat.sub_le _ _).trans hlog) twoAdicity_lt_wireCap
    · rw [commitRunT, size_witnesses]
      exact lt_of_le_of_lt ((Nat.sub_le _ _).trans hlog) twoAdicity_lt_wireCap
    · refine size_ofFn_lt _ ?_
      exact hshape
    · obtain ⟨b, rfl⟩ := Array.mem_ofFn.mp hx
      exact batchOpeningWireOk_inputOpeningH H1 params claims w _ b hlog hq hmats hrow
    · refine size_ofFn_lt _ ?_
      exact lt_of_le_of_lt ((Nat.sub_le _ _).trans hlog) twoAdicity_lt_wireCap
    · obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hx
      simp only [commitPhaseStepWireOkWith, roundOpeningT, Bool.and_eq_true]
      refine ⟨⟨rfl, vecOk_of ?_ fun x hx => ?_⟩, ?_⟩
      · refine size_ofFn_lt _ ?_
        exact hnq
      · obtain ⟨t, rfl⟩ := Array.mem_ofFn.mp hx
        exact vecOk_of (by simp) fun _ _ => rfl
      · refine prunedPathsWireOk_prunedProofOf H2 _ _ (N := TwoAdicOps.twoAdicity (F := Goldilocks))
          (fun M hM => ?_) (hidx _)
        rw [List.mem_singleton] at hM
        subst hM
        exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hlog)
    · rw [finalPolyT, Array.size_ofFn]
      exact hfin
  · simp only [friProofWireOk, friProofWireOkWith, Bool.and_eq_true]
    exact ⟨⟨⟨⟨vecOk_empty _, vecOk_empty _⟩, vecOk_empty _⟩, vecOk_empty _⟩, vecOk_empty _⟩

end Fri

end Cryptix.CertiFRI.P3.HonestWire
