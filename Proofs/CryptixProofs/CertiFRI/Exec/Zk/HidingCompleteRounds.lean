import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteChain

/-!
# The round commitment checks on the honest single proof

The verifier checks the opening of folding round `i` against its commitment at the rows it
reconstructs from the fold chain and the sibling values. On the honest proof the sibling values
are the entries of the committed row of the round matrix other than the one at the query
position, so the reconstructed row is the committed row as soon as the chain meets the entry at
the query position (`FriFaithful`). The commitment of the round is the salted root of the round
matrix and its opening is the honest hiding proof, so the check passes by completeness of the
salted scheme.

* `placeRowMulti_siblingsAt`: a row is placed back from its entry at `pos` and the others;
* `commitChecksMulti_hiding`: the commitment checks pass on salted round trees opened honestly
  at the committed rows;
* `RoundDims`: the round matrices have the width and height of the schedule and rows of their
  width;
* `commitChecks_honest`: **the round commitment checks pass on the honest proof**, from
  faithfulness of the folding rounds and `RoundDims`.
-/

namespace Cryptix.CertiFRI.Zk.HidingComplete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Merkle (Matrix dimsOf rowsAt)

/-! ## Rows and their siblings -/

theorem getD_siblingsAt {row : Array Ext} {a pos j : ℕ} (hj : j < 2 ^ a - 1) :
    (siblingsAt row a pos).getD j 0 = row.getD (if j < pos then j else j + 1) 0 := by
  simp only [siblingsAt, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hj, dite_true,
    Option.getD_some]

/-- **A row is its entry at `pos` placed among the other entries.** -/
theorem placeRowMulti_siblingsAt {row : Array Ext} {a pos : ℕ} (hs : row.size = 2 ^ a)
    (hpos : pos < 2 ^ a) :
    placeRowMulti (2 ^ a) (row.getD pos 0) (siblingsAt row a pos) pos = row := by
  unfold placeRowMulti
  refine Array.ext (by rw [Array.size_ofFn, hs]) fun j h1 h2 => ?_
  rw [Array.size_ofFn] at h1
  simp only [Array.getElem_ofFn]
  have hrow : ∀ k (hk : k < row.size), row.getD k 0 = row[k] := fun k hk => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
  split_ifs with h0 h1'
  · subst h0
    exact hrow _ h2
  · rw [getD_siblingsAt (by omega)]
    simp only [h1', ↓reduceIte]
    exact hrow _ h2
  · rw [getD_siblingsAt (by omega)]
    simp only [show ¬ (j - 1 < pos) by omega, ↓reduceIte]
    rw [Nat.sub_add_cancel (by omega)]
    exact hrow _ h2

/-! ## The commitment checks on salted round trees -/

/-- An index of the domain of log-size `n`, shifted by `c`, indexes the domain of log-size
`n - c`. -/
theorem shiftRight_lt_pow_sub {idx n c : ℕ} (h : idx < 2 ^ n) : idx >>> c < 2 ^ (n - c) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- `ofFn` mapped and read at an index in range. -/
theorem getD_map_ofFn {α β : Type} {q : ℕ} (f : Fin q → α) (g : α → β) (d : β) {t : ℕ}
    (ht : t < q) : ((Array.ofFn f).map g).getD t d = g (f ⟨t, ht⟩) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn, ht,
    dite_true, Option.map_some, Option.getD_some]

/-- The rows of one matrix at an index are its row at that index. -/
theorem rowsAt_singleton {T : Type} (M : Matrix T) (x : ℕ) : rowsAt [M] x = #[M.row x] := by
  simp only [rowsAt, Merkle.toList_dimsOf, List.map_cons, List.map_nil, Merkle.maxLogHeight,
    Nat.max_zero, Nat.sub_self, Nat.shiftRight_zero]

/-- **The commitment checks pass on salted round trees opened honestly**: if round `i` commits
to the salted tree of a matrix `M i` of width `2 ^ a_i` and log-height `n - cum (i + 1)` whose
rows have its width, its opening proof is the honest hiding proof at the shifted query indices
of the first domain, and the reconstructed rows are the committed rows, every check passes. -/
theorem commitChecksMulti_hiding (hP : PrunedComplete) (H : MerkleHasher (Ext ⊕ Wire.Salt) Digest)
    {numQueries n : ℕ} {arities : List ℕ} {commits : Array Digest}
    {openings : Array (CommitPhaseStep Ext (hidingMmcs (prunedMmcs H)).MultiProof)}
    {indices : Array ℕ} {rows : Array (List (Array Ext))} (M : ℕ → Matrix Ext)
    (salt : ℕ → SaltTape)
    (hc : ∀ i < arities.length, commits[i]? = some (Merkle.root H (saltedMats [M i] (salt i))))
    (ho : ∀ i < arities.length, ∃ o, openings[i]? = some o ∧
      o.openingProof = hidingProofOf H [M i] (salt i)
        (Array.ofFn (n := numQueries) fun t =>
          indices.getD t.val 0 >>> cumLogArity arities (i + 1)))
    (hw : ∀ i < arities.length, (M i).width = 2 ^ arities.getD i 1)
    (hh : ∀ i < arities.length, (M i).logHeight = n - cumLogArity arities (i + 1))
    (hs : ∀ i < arities.length, ∀ j < 2 ^ (M i).logHeight, ((M i).row j).size = (M i).width)
    (hidx : ∀ t < numQueries, indices.getD t 0 < 2 ^ n)
    (hr : ∀ t < numQueries, ∀ i < arities.length,
      (rows.getD t []).getD i #[] = (M i).row (indices.getD t 0 >>> cumLogArity arities (i + 1))) :
    commitChecksMulti (hidingMmcs (prunedMmcs H)) numQueries n arities commits openings indices
      rows = true := by
  unfold commitChecksMulti
  rw [List.all_eq_true]
  intro i hi
  have hi' := List.mem_range.mp hi
  obtain ⟨o, ho1, ho2⟩ := ho i hi'
  rw [hc i hi', ho1]
  dsimp only
  rw [ho2]
  have hdims : (#[⟨2 ^ arities.getD i 1, n - cumLogArity arities (i + 1)⟩] : Array Dimensions) =
      dimsOf [M i] := by
    rw [← hw i hi', ← hh i hi']
    rfl
  have hrows : (Array.ofFn (n := numQueries) fun t => #[(rows.getD t.val []).getD i #[]]) =
      (Array.ofFn (n := numQueries) fun t =>
        indices.getD t.val 0 >>> cumLogArity arities (i + 1)).map (rowsAt [M i]) := by
    refine Array.ext (by simp only [Array.size_ofFn, Array.size_map]) fun t h1 _ => ?_
    rw [Array.size_ofFn] at h1
    simp only [Array.getElem_ofFn, Array.getElem_map, rowsAt_singleton, hr t h1 i hi']
  rw [hdims, hrows]
  refine hidingMmcs_verifyMultiBatch_salted hP H (List.cons_ne_nil _ _) ?_ (salt i) _ ?_
  · intro N hN
    rw [List.mem_singleton.mp hN]
    exact hs i hi'
  · intro x hx
    obtain ⟨⟨t, ht⟩, rfl⟩ := Array.mem_ofFn.mp hx
    have hmax : Merkle.maxLogHeight (dimsOf [M i]).toList = (M i).logHeight := by
      simp only [Merkle.toList_dimsOf, List.map_cons, List.map_nil, Merkle.maxLogHeight,
        Nat.max_zero]
    rw [hmax, hh i hi']
    exact shiftRight_lt_pow_sub (hidx t ht)

/-! ## The rows a query reconstructs -/

/-- The row of round `i` a query reconstructs is placed from the chain after `i` rounds and the
sibling values of round `i`. -/
theorem rows_checkQueryTensorMulti {InputProof CommitProof : Type} (params : FriParams)
    (shape : ClaimShape) (arities : List ℕ) (levels : ℕ → List OpeningRef)
    (points values : Array Ext)
    (proof : FriProof Goldilocks Ext Digest InputProof CommitProof) (ch : TensorChallenges Ext)
    (t index : ℕ) {i : ℕ} (hi : i < arities.length) :
    (checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof ch t
        index).rows.getD i #[] =
      placeRowMulti (2 ^ arities.getD i 1)
        (foldChainMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape) arities
          (reducedOpeningsTensorMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape)
            arities levels ch.schedule points values (queryRows proof t) index)
          (fun i => siblingsMulti proof i t) ch.betas index i).1
        (siblingsMulti proof i t) ((index >>> cumLogArity arities i) % 2 ^ arities.getD i 1) := by
  unfold checkQueryTensorMulti
  dsimp only
  rw [List.getD_eq_getElem?_getD,
    Exec.HonestTensor.getElem?_foldChainMulti_snd (F := Goldilocks) _ _ _ _ _ hi,
    Option.getD_some]

/-! ## The round matrices -/

/-- **The round matrices have the dimensions of the schedule**: round `i` has width `2 ^ a_i`,
log-height `n - cum (i + 1)` for `n` the log-size of the first domain, and rows of its width. -/
def RoundDims (pk : ProvingKey) (a : HidingAlg) (c : RunChal) : Prop :=
  ∀ i < (pubSchedule pk.pub).length,
    (frozenRound a c i).width = 2 ^ (pubSchedule pk.pub).getD i 1 ∧
    (frozenRound a c i).logHeight =
      pubLogMaxHeight pk.pub - cumLogArity (pubSchedule pk.pub) (i + 1) ∧
    ∀ j < 2 ^ (frozenRound a c i).logHeight,
      ((frozenRound a c i).row j).size = (frozenRound a c i).width

/-- On the layout, the heights of the rounds are those of the schedule by definition: the round
matrices have the dimensions of the schedule when the widths of the rounds are `2 ^ a_i` and the
rows of the round values have these widths. -/
theorem roundDims_algOf {pk : ProvingKey} {W : AlgWidths} {V : AlgValues} {c : RunChal}
    (hW : ∀ i < (pubSchedule pk.pub).length, W.round i = 2 ^ (pubSchedule pk.pub).getD i 1)
    (hV : ∀ i < (pubSchedule pk.pub).length, ∀ j < 2 ^ roundLogHeight pk.pub i,
      (V.friRound c.stark c.sched (betasBefore c.betas i) i j).size = W.round i) :
    RoundDims pk (algOf pk.pub W V) c :=
  fun i hi => ⟨hW i hi, rfl, hV i hi⟩

/-! ## The honest proof -/

section Honest

variable (G : DomainSep.KeyedInput → Digest) (pk : ProvingKey) (a : HidingAlg)
  (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

/-- The commitment of folding round `i` of the honest proof is the salted root of the round
matrix at the run challenges. -/
theorem commits_honest {i : ℕ} (hi : i < (honestArities G pk a salts claims).length) :
    (hidingSingleProofOf G pk a salts claims fuel).openingProof.commitPhaseCommits[i]? =
      some (Merkle.root (friH G)
        (saltedMats [frozenRound a (runChalOf G pk a salts claims fuel) i] (salts.fri i))) := by
  rw [commitPhaseCommits_honest]
  have h := getElem?_friRun_commits G a salts (starkRun G pk a salts claims).ch
    (honestFri G pk a salts claims fuel).sched pk.pub.sys.fri.commitPowBits fuel
    (honestSchedState G pk a salts claims) hi
  rw [friRun_betas_eq_betasBefore G a salts _ _ _ _ _ hi.le] at h
  exact h

/-- The opening of folding round `i` of the honest proof is that of the round matrix at the run
challenges. -/
theorem openings_honest {i : ℕ} (hi : i < (honestArities G pk a salts claims).length) :
    (hidingSingleProofOf G pk a salts claims fuel).openingProof.commitPhaseOpenings[i]? =
      some (roundOpening G pk.pub.sys.fri.numQueries (honestArities G pk a salts claims) salts
        (runChalOf G pk a salts claims fuel).indices
        (frozenRound a (runChalOf G pk a salts claims fuel) i) i) := by
  show ((List.range (honestArities G pk a salts claims).length).map fun i =>
      roundOpening G pk.pub.sys.fri.numQueries (honestArities G pk a salts claims) salts
        (honestFri G pk a salts claims fuel).indices
        (roundMatrix G a (starkRun G pk a salts claims).ch (honestFri G pk a salts claims fuel)
          pk.pub.sys.fri.commitPowBits fuel salts (honestSchedState G pk a salts claims) i)
        i).toArray[i]? = _
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hi, Option.map_some]
  unfold roundMatrix frozenRound
  rw [friRun_betas_eq_betasBefore G a salts _ _ _ _ _ hi.le]
  rfl

/-- The sibling values of round `i` of query `t` on the honest proof are the entries of the
committed row other than the one at the query position. -/
theorem siblingsMulti_honest {i t : ℕ} (hi : i < (honestArities G pk a salts claims).length)
    (ht : t < pk.pub.sys.fri.numQueries) :
    siblingsMulti (hidingSingleProofOf G pk a salts claims fuel).openingProof i t =
      siblingsAt ((frozenRound a (runChalOf G pk a salts claims fuel) i).row
          ((runChalOf G pk a salts claims fuel).indices.getD t 0 >>>
            cumLogArity (honestArities G pk a salts claims) (i + 1)))
        ((honestArities G pk a salts claims).getD i 1)
        (((runChalOf G pk a salts claims fuel).indices.getD t 0 >>>
            cumLogArity (honestArities G pk a salts claims) i) %
          2 ^ (honestArities G pk a salts claims).getD i 1) := by
  unfold siblingsMulti
  rw [openings_honest G pk a salts claims fuel hi]
  dsimp only [roundOpening]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [ht, dite_true, Option.getD_some]

/-- **The round commitment checks pass on the honest proof**: if the folding rounds are faithful
to the verifier at the run challenges and the round matrices have the dimensions of the
schedule, every round opening is accepted at the rows the fold chains reconstruct. -/
theorem commitChecks_honest (hf : FriFaithful pk a (runChalOf G pk a salts claims fuel))
    (hd : RoundDims pk a (runChalOf G pk a salts claims fuel)) :
    let p := hidingSingleProofOf G pk a salts claims fuel
    let cl := honestClaims G pk a salts claims
    let params := pk.pub.sys.fri
    let shape := claimShape cl
    let arities := honestArities G pk a salts claims
    let fr := honestFri G pk a salts claims fuel
    let ch : TensorChallenges Ext :=
      { schedule := fr.sched, betas := fr.rounds.betas,
        powOk := fr.rounds.powOk && fr.queryPowOk, indices := fr.indices }
    let n := logMaxHeight params.logBlowup shape
    let levelArr := Array.ofFn (n := arities.length + 1) fun r =>
      levelOpenings params.logBlowup shape n (cumLogArity arities r.val)
    let results := Array.ofFn (n := params.numQueries) fun t =>
      checkQueryTensorMulti (F := Goldilocks) params shape arities (fun r => levelArr.getD r [])
        (claimPoints cl) (claimValues cl) p.openingProof ch t.val (ch.indices.getD t.val 0)
    commitChecksMulti (zkFriMmcsOf .v6ZkSingle G) params.numQueries n arities
      p.openingProof.commitPhaseCommits p.openingProof.commitPhaseOpenings ch.indices
      (results.map (·.rows)) = true := by
  intro p cl params shape arities fr ch n levelArr results
  have har : arities = pubSchedule pk.pub := scheduleOfShape_claimsOfRun _ _ _
  have hn : n = pubLogMaxHeight pk.pub := logMaxHeight_claimsOfRun _ _ _
  have hidx : ∀ t, ch.indices.getD t 0 < 2 ^ n :=
    fun t => indices_lt_honest G pk a salts claims fuel
  have hL : ∀ r ≤ arities.length, levelArr.getD r [] =
      levelOpenings params.logBlowup shape n (cumLogArity arities r) := by
    intro r hr
    simp only [levelArr, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      Nat.lt_succ_of_le hr, dite_true, Option.getD_some]
  refine commitChecksMulti_hiding prunedComplete (friH G)
    (frozenRound a (runChalOf G pk a salts claims fuel)) salts.fri
    (fun i hi => commits_honest G pk a salts claims fuel hi)
    (fun i hi => ⟨_, openings_honest G pk a salts claims fuel hi, rfl⟩)
    (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun t _ => hidx t)
    (fun t ht i hi => ?_)
  · rw [har]
    exact (hd i (har ▸ hi)).1
  · rw [har, hn]
    exact (hd i (har ▸ hi)).2.1
  · exact (hd i (har ▸ hi)).2.2
  · have hi' : i < (pubSchedule pk.pub).length := har ▸ hi
    obtain ⟨hw, hh, hs⟩ := hd i hi'
    have hval := (hf t ht).1 i hi'
    rw [← har] at hval hw hh
    have hch := congrArg Prod.fst
      (congrFun (chain_honest G pk a salts claims fuel (L := fun r => levelArr.getD r []) hL t) i)
    have hv : (foldChainMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape) arities
        (reducedOpeningsTensorMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape)
          arities (fun r => levelArr.getD r []) ch.schedule (claimPoints cl) (claimValues cl)
          (queryRows p.openingProof t) (ch.indices.getD t 0))
        (fun i => siblingsMulti p.openingProof i t) ch.betas (ch.indices.getD t 0) i).1 =
        ((frozenRound a (runChalOf G pk a salts claims fuel) i).row
          (ch.indices.getD t 0 >>> cumLogArity arities (i + 1))).getD
          ((ch.indices.getD t 0 >>> cumLogArity arities i) % 2 ^ arities.getD i 1) 0 :=
      hch.trans hval
    have hsib : siblingsMulti p.openingProof i t =
        siblingsAt ((frozenRound a (runChalOf G pk a salts claims fuel) i).row
          (ch.indices.getD t 0 >>> cumLogArity arities (i + 1))) (arities.getD i 1)
          ((ch.indices.getD t 0 >>> cumLogArity arities i) % 2 ^ arities.getD i 1) :=
      siblingsMulti_honest G pk a salts claims fuel hi ht
    have hres : (results.map (·.rows)).getD t [] =
        (checkQueryTensorMulti (F := Goldilocks) params shape arities
          (fun r => levelArr.getD r []) (claimPoints cl) (claimValues cl) p.openingProof ch t
          (ch.indices.getD t 0)).rows :=
      getD_map_ofFn _ _ _ ht
    have hsz : ((frozenRound a (runChalOf G pk a salts claims fuel) i).row
        (ch.indices.getD t 0 >>> cumLogArity arities (i + 1))).size = 2 ^ arities.getD i 1 := by
      rw [hs _ (by rw [hh, ← hn]; exact shiftRight_lt_pow_sub (hidx t)), hw]
    rw [hres, rows_checkQueryTensorMulti _ _ _ _ _ _ _ _ _ _ hi, hv, hsib]
    exact placeRowMulti_siblingsAt hsz (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- **`FriRest` from its first three checks**: the round commitment checks follow from
faithfulness of the folding rounds and `RoundDims`. -/
theorem friRest_of_commitChecks (hf : FriFaithful pk a (runChalOf G pk a salts claims fuel))
    (hd : RoundDims pk a (runChalOf G pk a salts claims fuel))
    (h : let p := hidingSingleProofOf G pk a salts claims fuel
      let cl := honestClaims G pk a salts claims
      let params := pk.pub.sys.fri
      let shape := claimShape cl
      let arities := honestArities G pk a salts claims
      let fr := honestFri G pk a salts claims fuel
      let ch : TensorChallenges Ext :=
        { schedule := fr.sched, betas := fr.rounds.betas,
          powOk := fr.rounds.powOk && fr.queryPowOk, indices := fr.indices }
      let n := logMaxHeight params.logBlowup shape
      let levelArr := Array.ofFn (n := arities.length + 1) fun r =>
        levelOpenings params.logBlowup shape n (cumLogArity arities r.val)
      let results := Array.ofFn (n := params.numQueries) fun t =>
        checkQueryTensorMulti (F := Goldilocks) params shape arities
          (fun r => levelArr.getD r []) (claimPoints cl) (claimValues cl) p.openingProof ch t.val
          (ch.indices.getD t.val 0)
      widthsUniform cl = true ∧
        shapeOkMultiArity (F := Goldilocks) arities params shape (cl.map (·.commitment))
          (claimPoints cl) (claimValues cl) p.openingProof = true ∧
        results.all (·.ok) = true) :
    FriRest G pk a salts claims fuel := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold FriRest
  exact ⟨h1, h2, h3, commitChecks_honest G pk a salts claims fuel hf hd⟩

end Honest

end Cryptix.CertiFRI.Zk.HidingComplete
