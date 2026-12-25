import CryptixProofs.CertiFRI.Exec.Stark.JohnsonPinning
import CryptixProofs.CertiFRI.Exec.Stark.JohnsonLookupsSoundness

/-!
# Lookup balance in the Johnson regime, for any number of circuits and shards

The one-circuit, one-shard theorems of `Exec/Stark/JohnsonLookupsSoundness.lean`
read the lookup rounds over the stage-1 ball of a single circuit. Here the
lookup rounds range over *selections*, one stage-1 tuple per pair (shard,
active circuit) of the batch (`Exec/Stark/JohnsonPinning.lean`): the messages
of the whole batch are a function of the selection, and the selections in the
stage-1 balls give at most `L ^ P` lists of messages for `P` pairs. Each lookup
challenge therefore costs `L ^ (B.shards * circuits)` times its
unique-decoding error.

That factor is not an artefact of the proof:
`docs/multi-circuit-johnson-balance.md` describes an adversary that exploits
the choice across shards. The theorems are useful when the number of pairs is
small, for example one shard with a few circuits.

## Contents

* `SelLookupDoomedJ`, `selLookupErrJ`, `fractionLE_selLookupDoomedJ`: the
  lookup rounds over selections, with errors
  `L ^ (B.shards * circuits) * 2 * itemBound / |K|` and
  `L ^ (B.shards * circuits) * 2 * itemBound * lenBound / |K|`.
* `sdoomedTensorJBS`, `sdoomedTensorMultiJBS`: the Johnson state functions with
  these rounds; `prob_not_goodLogTensorSpongeJBS_le`,
  `prob_not_goodLogTensorMultiSpongeJBS_le`: their bad-log bounds.
* `not_selFailJ_of_shardTranscript`: the lookup rounds read off the logical
  transcript of any shard.
* `exists_balanced_of_batchChecksS`: the deterministic glue. From the
  constraint half of the Johnson state of every shard, the two lookup events
  over selections and the verifier's sum checks, one tuple per pair satisfies
  every constraint of its circuit and the messages of the whole batch, read
  off these tuples, are balanced.
* `BatchViolatesBalancedSelJ`, `soundness_verifyBatchTensorPrunedSpongeJBS`,
  `soundness_verifyBatchTensorMultiArityPrunedSpongeJBS`: the probability
  bounds for the pruned tensor batch verifiers, with no restriction on the
  number of circuits or shards.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K]

/-! ## Reading pairs and proofs -/

section Read

omit [FieldOps F] in
/-- The pairs of a preamble are the active circuits of its headers. -/
theorem mem_shardPairs_iff {pre : BatchPreamble F D} {q : ℕ × ShardHeader F D × (ℕ × ℕ)} :
    q ∈ shardPairs pre ↔
      pre.headers[q.1]? = some q.2.1 ∧ q.2.2 ∈ (activeIndices q.2.1.active).zipIdx := by
  constructor
  · intro hq
    obtain ⟨e, he, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have := List.mem_zipIdx_iff_getElem?.mp he
    rw [Array.getElem?_toList] at this
    exact ⟨this, hp⟩
  · rintro ⟨hh, hp⟩
    have he : (q.2.1, q.1) ∈ pre.headers.toList.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList]; exact hh
    exact mem_shardPairs he hp

variable [Inhabited D]

/-- The commitment to the lookup traces of the proof at position `h`. -/
def stage2Of {IP CP : Type} (proofs : Array (Proof F EF D IP CP)) (h : ℕ) : D :=
  (proofs[h]?.map (·.stage2Commit)).getD default

/-- The commitment to the quotients of the proof at position `h`. -/
def quotOf {IP CP : Type} (proofs : Array (Proof F EF D IP CP)) (h : ℕ) : D :=
  (proofs[h]?.map (·.quotientCommit)).getD default

/-- The lookup sums leaving the active circuits of the proof at position `h`, in
the model. -/
noncomputable def accsOf {IP CP : Type} (M : StarkModel F EF K)
    (proofs : Array (Proof F EF D IP CP)) (h : ℕ) : Array K :=
  ((proofs[h]?.map (·.intermediateAccumulators)).getD #[]).map M.ext.toModel

end Read

/-! ## The lookup rounds over selections -/

section SelState

variable [Inhabited D] [DecidableEq D] {fslots slots width : ℕ}
  (M : StarkModel F EF K) (sys : System F D) (V : Variant F EF D) (θ : ℝ) (B : Bounds)

/-- **The lookup rounds over selections.** For the preamble the first message
decodes to, within the size bounds, if the cosets of all its pairs exist in
the field: from round `1` the lookup event over selections at `β` did not
happen, and from round `2` the one at `γ` did not happen, under the committed
rows of the first message. -/
def SelLookupDoomedJ (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) →
      (1 ≤ msgs.length →
        ¬ SelBetaFail M sys (M.baseRows (comAt msgs 0)) θ pre (tFieldAt chals 0)) ∧
      (2 ≤ msgs.length →
        ¬ SelGammaFail M sys (M.baseRows (comAt msgs 0)) θ pre (tFieldAt chals 0)
          (tFieldAt chals 1))

/-- The errors of the lookup rounds over selections:
`L ^ (B.shards * circuits) * 2 * itemBound / |K|` for `β`,
`L ^ (B.shards * circuits) * 2 * itemBound * lenBound / |K|` for `γ`, none for
the other rounds. -/
noncomputable def selLookupErrJ [Fintype K] (L i : ℕ) : ℝ :=
  if i = 0 then
    (L ^ (B.shards * sys.circuits.size) : ℕ) * ((2 * itemBound sys B : ℕ) / Fintype.card K)
  else if i = 1 then
    (L ^ (B.shards * sys.circuits.size) : ℕ) *
      ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)
  else 0

variable {M sys V θ B}

omit [Inhabited D] [DecidableEq D] in
/-- The empty transcript is doomed for the lookup rounds over selections. -/
theorem selLookupDoomedJ_nil :
    SelLookupDoomedJ M sys V θ B [] ([] : List (UTensorAns K fslots slots width)) :=
  fun _ _ _ _ => ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩

omit [Inhabited D] [DecidableEq D] in
private theorem fractionLE_selLookupDoomedJ_zero [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (m : IMsg F EF D K) :
    FractionLE (fun c : UTensorAns K fslots slots width => ¬ SelLookupDoomedJ M sys V θ B [m] [c])
      ((L ^ (B.shards * sys.circuits.size) : ℕ) *
        ((2 * itemBound sys B : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      ((L ^ (B.shards * sys.circuits.size) : ℕ) *
        ((2 * itemBound sys B : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  have hraw : rawAt [m] 0 = m.1 := rfl
  rcases hdec : V.dec0 m.1 with _ | pre
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    exact absurd hpre' hpre
  by_cases htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)
  swap
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ htwo' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    exact absurd htwo' htwo
  refine (fractionLE_tensorField hfpos (fractionLE_selBetaFail_bounds (M := M)
    (M.baseRows m.2) hpre hθ0 hθ1 hgap hL htwo)).mono_left fun c hc => ?_
  by_contra hno
  refine hc fun pre' hdec' _ _ => ?_
  rw [hraw, hdec] at hdec'
  cases hdec'
  exact ⟨fun _ => hno, fun h => absurd h (by simp)⟩

omit [Inhabited D] [DecidableEq D] in
private theorem fractionLE_selLookupDoomedJ_one [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hd : SelLookupDoomedJ M sys V θ B msgs chals) (hm : msgs.length = 1) (hc : chals.length = 1)
    (m : IMsg F EF D K) :
    FractionLE (fun c : UTensorAns K fslots slots width =>
        ¬ SelLookupDoomedJ M sys V θ B (msgs ++ [m]) (chals ++ [c]))
      ((L ^ (B.shards * sys.circuits.size) : ℕ) *
        ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      ((L ^ (B.shards * sys.circuits.size) : ℕ) *
        ((2 * itemBound sys B * lenBound sys B : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
  have hcom : comAt (msgs ++ [m]) 0 = comAt msgs 0 := comAt_append_of_ltT m (by omega)
  have h0 : ∀ c : UTensorAns K fslots slots width, tFieldAt (chals ++ [c]) 0 = tFieldAt chals 0 :=
    fun c => tFieldAt_append_of_lt chals c (by omega)
  have h1 : ∀ c : UTensorAns K fslots slots width, tFieldAt (chals ++ [c]) 1 = c.field :=
    fun c => by
      have h := tFieldAt_append_length chals c
      rwa [hc] at h
  rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    exact absurd hpre' hpre
  by_cases htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)
  swap
  · refine hnone.mono_left fun c hc' => hc' fun pre' hdec' _ htwo' => ?_
    rw [hraw, hdec] at hdec'
    cases hdec'
    exact absurd htwo' htwo
  have hβ := (hd pre hdec hpre htwo).1 (by omega)
  refine (fractionLE_tensorField hfpos (fractionLE_selGammaFail_bounds (M := M)
    (M.baseRows (comAt msgs 0)) hpre hθ0 hθ1 hgap hL htwo (tFieldAt chals 0))).mono_left
    fun c hc' => ?_
  by_contra hno
  refine hc' fun pre' hdec' _ _ => ?_
  rw [hraw, hdec] at hdec'
  cases hdec'
  rw [hcom, h0 c, h1 c]
  exact ⟨fun _ => hβ, fun _ => hno⟩

omit [Inhabited D] [DecidableEq D] in
private theorem selLookupDoomedJ_append {msgs : List (IMsg F EF D K)}
    {chals : List (UTensorAns K fslots slots width)}
    (hd : SelLookupDoomedJ M sys V θ B msgs chals)
    (hm : 2 ≤ msgs.length) (hc : 2 ≤ chals.length) (m : IMsg F EF D K)
    (c : UTensorAns K fslots slots width) :
    SelLookupDoomedJ M sys V θ B (msgs ++ [m]) (chals ++ [c]) := by
  intro pre hdec hpre htwo
  rw [rawAt_append_of_ltT m (show 0 < msgs.length by omega)] at hdec
  rw [comAt_append_of_ltT m (show 0 < msgs.length by omega),
    tFieldAt_append_of_lt chals c (show 0 < chals.length by omega),
    tFieldAt_append_of_lt chals c (show 1 < chals.length by omega)]
  obtain ⟨h1, h2⟩ := hd pre hdec hpre htwo
  exact ⟨fun _ => h1 (by omega), fun _ => h2 hm⟩

omit [Inhabited D] [DecidableEq D] in
/-- **One round of the lookup rounds over selections.** The error is
`selLookupErrJ`. -/
theorem fractionLE_selLookupDoomedJ [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : SelLookupDoomedJ M sys V θ B msgs chals) :
    FractionLE (fun c : UTensorAns K fslots slots width =>
        ¬ SelLookupDoomedJ M sys V θ B (msgs ++ [m]) (chals ++ [c]))
      (selLookupErrJ (K := K) sys B L msgs.length) := by
  unfold selLookupErrJ
  split_ifs with h0 h1
  · obtain rfl : msgs = [] := List.eq_nil_of_length_eq_zero h0
    obtain rfl : chals = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
    exact fractionLE_selLookupDoomedJ_zero hfpos hθ0 hθ1 hgap hL m
  · exact fractionLE_selLookupDoomedJ_one hfpos hθ0 hθ1 hgap hL hd h1 (hlen.trans h1) m
  · exact (FractionLE.false.mono_right le_rfl).mono_left fun c hc =>
      hc (selLookupDoomedJ_append hd (by omega) (by omega) m c)

variable (M sys V θ B) in
/-- **The Johnson state function with the lookup rounds over selections**
(binary arity). -/
def sdoomedTensorJBS (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  SelLookupDoomedJ M sys V θ B msgs chals ∧ sdoomedTensorJL M sys V θ B msgs chals

variable (M sys V θ B) in
/-- **The Johnson state function with the lookup rounds over selections**
(multi-arity). -/
def sdoomedTensorMultiJBS (hcap : 0 < sys.fri.maxLogArity) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  SelLookupDoomedJ M sys V θ B msgs chals ∧ sdoomedTensorMultiJL M sys hcap V θ B msgs chals

variable (M sys B) in
/-- The round errors of the Johnson state functions with the lookup rounds
over selections: `roundErrJ` raised by `selLookupErrJ`. -/
noncomputable def roundErrJBS [Fintype K] (L : ℕ) (εpcs : ℝ) (i : ℕ) : ℝ :=
  selLookupErrJ (K := K) sys B L i + roundErrJ M sys L εpcs i

theorem sdoomedTensorJBS_nil :
    sdoomedTensorJBS (fslots := fslots) (slots := slots) (width := width) M sys V θ B [] [] :=
  ⟨selLookupDoomedJ_nil, sdoomedTensorJL_nil⟩

theorem sdoomedTensorMultiJBS_nil (hcap : 0 < sys.fri.maxLogArity) :
    sdoomedTensorMultiJBS (fslots := fslots) (slots := slots) (width := width) M sys V θ B hcap
      [] [] :=
  ⟨selLookupDoomedJ_nil, sdoomedTensorMultiJL_nil⟩

/-- **One round of the Johnson state function with the lookup rounds over
selections (binary arity).** The error is `roundErrJBS`. -/
theorem fractionLE_sdoomedTensorJBS [Fintype K] {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorJBS M sys V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorJBS M sys V θ B (msgs ++ [m]) (chals ++ [c]))
      (roundErrJBS M sys B L εpcs msgs.length) := by
  obtain ⟨hdL, hdJ⟩ := hd
  have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots
  exact ((fractionLE_selLookupDoomedJ hfpos hθ0 hθ1 hgap hL hlen m hdL).or
    (fractionLE_sdoomedTensorJL hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs
      hlen m hdJ)).mono_left fun _ hc => not_and_or.mp hc

/-- **One round of the Johnson state function with the lookup rounds over
selections (multi-arity).** The error is `roundErrJBS`. -/
theorem fractionLE_sdoomedTensorMultiJBS [Fintype K] (hcap : 0 < sys.fri.maxLogArity) {L : ℕ}
    {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedTensorMultiJBS M sys V θ B hcap msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedTensorMultiJBS M sys V θ B hcap (msgs ++ [m]) (chals ++ [c]))
      (roundErrJBS M sys B L εpcs msgs.length) := by
  obtain ⟨hdL, hdJ⟩ := hd
  have hfpos : 0 < fslots := lt_of_lt_of_le (pos_fslotsBound sys M.extData.d) hfslots
  exact ((fractionLE_selLookupDoomedJ hfpos hθ0 hθ1 hgap hL hlen m hdL).or
    (fractionLE_sdoomedTensorMultiJL hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery
      hwidth hpcs hlen m hdJ)).mono_left fun _ hc => not_and_or.mp hc

variable [DecidableEq F] [DecidableEq EF]

/-- **Bad sponge logs for the Johnson state function with the lookup rounds
over selections (binary arity).** -/
theorem prob_not_goodLogTensorSpongeJBS_le [Fintype K] [Fintype D] [Nonempty D] (s₀ : D)
    (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJBS M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorJBS M sys V θ B) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorJBS hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs
        hlen m hd).mono_right (hε msgs.length))
    hc

/-- **Bad sponge logs for the Johnson state function with the lookup rounds
over selections (multi-arity).** -/
theorem prob_not_goodLogTensorMultiSpongeJBS_le [Fintype K] [Fintype D] [Nonempty D] (s₀ : D)
    (hcap : 0 < sys.fri.maxLogArity) (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJBS M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJBS M sys V θ B hcap) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorMultiJBS hcap hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery
        hwidth hpcs hlen m hd).mono_right (hε msgs.length))
    hc

end SelState

/-! ## From the transcript and the checks of a batch to one witness -/

section Glue

variable [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}

omit [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The lookup events over selections only read the committed rows under the
commitments to the main traces of the headers and to the fixed traces. -/
theorem selFail_congr {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    {com com' : Compiled.Committed K D} {pre : BatchPreamble F D}
    (h1 : ∀ hdr ∈ pre.headers, com hdr.stage1Commit = com' hdr.stage1Commit)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) (b c : K) :
    (SelBetaFail M sys com θ pre b ↔ SelBetaFail M sys com' θ pre b) ∧
      (SelGammaFail M sys com θ pre b c ↔ SelGammaFail M sys com' θ pre b c) := by
  have hsel : ∀ sel, SelInBall1 M sys com θ pre sel ↔ SelInBall1 M sys com' θ pre sel :=
    fun sel => forall₂_congr fun q hq =>
      inBall1_congr (h1 _ (header_mem_of_mem_shardPairs hq).1) h3
  exact ⟨exists_congr fun sel => and_congr_left' (hsel sel),
    exists_congr fun sel => and_congr_left' (hsel sel)⟩

omit [Inhabited D] in
/-- **The lookup rounds over selections at the transcript of a shard.** If the
logical transcript of a shard is in a state `P` that implies the lookup rounds
over selections, the first message decodes to a preamble within the bounds
whose pairs have cosets in the field, and the commitments to the main traces of
all headers and to the fixed traces are digests of the first message, then
neither lookup event over selections happened at the first two challenges,
under the committed rows of the log. -/
theorem not_selFailJ_of_shardTranscript {M : StarkModel F EF K} {sys : System F D}
    {V : Variant F EF D} {θ : ℝ} {B : Bounds}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → SelLookupDoomedJ M sys V θ B msgs chals)
    {m0 : RawMsg F EF D} {l : Log (STAnsSponge F EF D K fslots slots width)} {β γ : K}
    (ht : ShardTranscript P m0 l β γ) {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre)
    (hpre : PreOk sys B pre)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hdig : ∀ hdr ∈ pre.headers, hdr.stage1Commit ∈ digestsIn m0)
    (hfix : ∀ root, sys.preprocessedCommit = some root → root ∈ digestsIn m0) :
    ¬ SelBetaFail M sys (M.baseRows (spongeCommittedRow l)) θ pre β ∧
      ¬ SelGammaFail M sys (M.baseRows (spongeCommittedRow l)) θ pre β γ := by
  obtain ⟨msgs, chals, hPm, hlen, hraw, hcom, hb, hg⟩ := ht
  obtain ⟨h1, h2⟩ := hP msgs chals hPm pre (by rw [hraw]; exact hdec) hpre htwo
  have e1 : ∀ hdr ∈ pre.headers, M.baseRows (comAt msgs 0) hdr.stage1Commit =
      M.baseRows (spongeCommittedRow l) hdr.stage1Commit := fun hdr hh =>
    baseRows_congr M (by rw [hcom]; exact ite_eq_left (hdig hdr hh))
  have e3 : ∀ root, sys.preprocessedCommit = some root →
      M.baseRows (comAt msgs 0) root = M.baseRows (spongeCommittedRow l) root :=
    fun root hroot => baseRows_congr M (by rw [hcom]; exact ite_eq_left (hfix root hroot))
  have hc := selFail_congr (M := M) (θ := θ) e1 e3 β γ
  rw [hb] at h1
  rw [hb, hg] at h2
  exact ⟨fun h => h1 (by omega) (hc.1.mpr h), fun h => h2 (by omega) (hc.2.mpr h)⟩

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The sums of a fold of residuals, in the model. -/
theorem toModel_foldl_residual {M : StarkModel F EF K} {IP CP : Type}
    (proofs : List (Proof F EF D IP CP)) (m : EF) :
    M.ext.toModel (proofs.foldl (fun total proof => total + Stark.residual proof) m) =
      M.ext.toModel m + (proofs.map fun proof => M.ext.toModel (Stark.residual proof)).sum := by
  induction proofs generalizing m with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, M.ext.map_add, List.map_cons, List.sum_cons, add_assoc]

omit [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The residual of a proof with a lookup sum, in the model, is the last
modelled lookup sum, whatever the default. -/
theorem toModel_residual {M : StarkModel F EF K} {IP CP : Type}
    {proof : Proof F EF D IP CP} (h : 0 < proof.intermediateAccumulators.size) (x : K) :
    M.ext.toModel (Stark.residual proof) =
      (proof.intermediateAccumulators.map M.ext.toModel).back?.getD x := by
  rw [Stark.residual, Array.back?_map, Array.back?_eq_getElem?,
    Array.getElem?_eq_getElem (by omega)]
  rfl

omit [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **One witness for constraints and balance across circuits and shards,
from the checks of a batch.** Take a system whose circuits have plain lookups,
characteristic not two, and a batch whose every proof passes the shape check,
agrees with its header, has trace domains in the field and passes the check of
its public claims, and whose every proof has no constraint failing for every
tuple of its Johnson ball (`¬ ConstraintFailJ`). If neither lookup event over
selections happened at `β` and `γ` and the verifier's checks on the batch
messages and the residuals pass, then there is one tuple per pair (shard,
active circuit), in its Johnson ball and satisfying every constraint of its
circuit, such that the messages of the whole batch read off these tuples are
balanced. -/
theorem exists_balanced_of_batchChecksS {M : StarkModel F EF K} {sys : System F D} {θ : ℝ}
    (h2 : (2 : K) ≠ 0) (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    {com : Compiled.Committed K D} {IP CP : Type} {pre : BatchPreamble F D}
    {proofs : Array (Proof F EF D IP CP)} (hsz : pre.headers.size = proofs.size) {β γ : EF}
    (hshard : ∀ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D IP CP),
      pre.headers[i]? = some hdr → proofs[i]? = some proof →
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees ∧
        (claimsAccumulator β γ hdr.claims).1 = true ∧
        logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
          ≤ TwoAdicOps.twoAdicity (F := F) ∧
        ¬ ConstraintFailJ M sys θ com proof.active proof.logDegrees proof.stage1Commit
          proof.stage2Commit proof.quotientCommit (M.ext.toModel β) (M.ext.toModel γ)
          (M.ext.toModel (claimsAccumulator β γ hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel))
    (hβ : ¬ SelBetaFail M sys com θ pre (M.ext.toModel β))
    (hγ : ¬ SelGammaFail M sys com θ pre (M.ext.toModel β) (M.ext.toModel γ))
    (hmsgs : (messagesAccumulator β γ
      (pre.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hzero : (proofs.foldl (fun total proof => total + Stark.residual proof)
      (messagesAccumulator β γ
        (pre.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true) :
    ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
      (∀ q ∈ shardPairs pre,
        InBall M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit (stage2Of proofs q.1)
            (quotOf proofs q.1) θ q.2.2 (w q.1 q.2.2) ∧
          ¬ CircCFail M sys q.2.1.logDegrees (M.ext.toModel β) (M.ext.toModel γ)
            (lookupSum (M.ext.toModel β) (M.ext.toModel γ) (claimItems M q.2.1.claims))
            (accsOf M proofs q.1) q.2.2
            (colsOfTuple (sys.circuits.getD q.2.2.1 default)
              (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
        Balanced (batchItemsJ M sys pre fun h p => projTuple1 _ (w h p)) := by
  set β' := M.ext.toModel β
  set γ' := M.ext.toModel γ
  -- The proof at the position of a header.
  have hproofOf : ∀ i hdr, pre.headers[i]? = some hdr → ∃ proof, proofs[i]? = some proof :=
    fun i hdr hh => ⟨proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  -- The lookup sum entering a shard is that of its public claims.
  have hacc0 : ∀ hdr : ShardHeader F D, (claimsAccumulator β γ hdr.claims).1 = true →
      M.ext.toModel (claimsAccumulator β γ hdr.claims).2 =
        lookupSum β' γ' (claimItems M hdr.claims) := by
    intro hdr hcl
    have hcm := (messagesAccumulator_model M β γ (hdr.claims.toList.map fun claim => (claim, 1))
      hcl).2
    rw [List.map_map] at hcm
    refine hcm.trans (congrArg _ (List.map_congr_left fun c _ => ?_))
    simp [M.base.map_one]
  -- Every pair has a tuple of its Johnson ball satisfying its constraints.
  have hex : ∀ q ∈ shardPairs pre, ∃ v : Fin (w12 (sys.circuits.getD q.2.2.1 default)) → K[X],
      InBall M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit (stage2Of proofs q.1)
          (quotOf proofs q.1) θ q.2.2 v ∧
        ¬ CircCFail M sys q.2.1.logDegrees β' γ' (lookupSum β' γ' (claimItems M q.2.1.claims))
          (accsOf M proofs q.1) q.2.2
          (colsOfTuple (sys.circuits.getD q.2.2.1 default)
            (qwOf M (sys.circuits.getD q.2.2.1 default)) v) := by
    intro q hq
    obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, hstage1, hlogs, hcl, -, hfail⟩ := hshard _ _ _ hh hproof
    have hs2 : stage2Of proofs q.1 = proof.stage2Commit := by simp [stage2Of, hproof]
    have hqu : quotOf proofs q.1 = proof.quotientCommit := by simp [quotOf, hproof]
    have hac : accsOf M proofs q.1 = proof.intermediateAccumulators.map M.ext.toModel := by
      simp [accsOf, hproof]
    rw [hs2, hqu, hac, hactive, hstage1, hlogs, ← hacc0 _ hcl]
    rw [hactive] at hp
    by_contra hno
    refine hfail ⟨q.2.2, hp, fun v hv => ?_⟩
    by_contra hv'
    exact hno ⟨v, hv, hv'⟩
  classical
  let w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X] := fun h p =>
    (pre.headers[h]?).elim 0 fun hdr =>
      if hq : (h, hdr, p) ∈ shardPairs pre then Classical.choose (hex _ hq) else 0
  have hw : ∀ q ∈ shardPairs pre,
      InBall M sys com q.2.1.active q.2.1.logDegrees q.2.1.stage1Commit (stage2Of proofs q.1)
          (quotOf proofs q.1) θ q.2.2 (w q.1 q.2.2) ∧
        ¬ CircCFail M sys q.2.1.logDegrees β' γ' (lookupSum β' γ' (claimItems M q.2.1.claims))
          (accsOf M proofs q.1) q.2.2
          (colsOfTuple (sys.circuits.getD q.2.2.1 default)
            (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2)) := by
    rintro ⟨h, hdr, p⟩ hq
    have hh : pre.headers[h]? = some hdr := (mem_shardPairs_iff.mp hq).1
    have hwq : w h p = Classical.choose (hex _ hq) := by
      simp only [w, hh, Option.elim, dite_eq_left hq]
    rw [hwq]
    exact Classical.choose_spec (hex _ hq)
  refine ⟨w, hw, ?_⟩
  -- The verifier's final check, in the model.
  have hm := (messagesAccumulator_model M β γ _ hmsgs).2.trans (congrArg _ List.map_map)
  have hz := ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero
  rw [← Array.foldl_toList, toModel_foldl_residual, hm] at hz
  have hres : (pre.headers.toList.zipIdx.map fun e =>
      (accsOf M proofs e.2).back?.getD (lookupSum β' γ' (claimItems M e.1.claims))) =
      proofs.toList.map fun proof => M.ext.toModel (Stark.residual proof) := by
    refine List.ext_getElem (by simp [hsz]) fun i h1 h2 => ?_
    have hi : i < pre.headers.size := by simpa using h1
    have hip : i < proofs.size := by simpa using h2
    obtain ⟨hshape, -⟩ := hshard i pre.headers[i] proofs[i] (Array.getElem?_eq_getElem hi)
      (Array.getElem?_eq_getElem hip)
    obtain ⟨-, hpos, hsize⟩ := sizes_of_shapeOk hshape
    simp only [List.getElem_map, List.getElem_zipIdx, Array.getElem_toList, Nat.zero_add]
    rw [toModel_residual (M := M) (by omega) (lookupSum β' γ' (claimItems M pre.headers[i].claims))]
    simp [accsOf, Array.getElem?_eq_getElem hip]
  refine balanced_of_sel_johnson h2 w (stage2Of proofs) (quotOf proofs) (accsOf M proofs)
    (fun q hq => (hw q hq).1) (fun q hq => (hw q hq).2) (fun q hq => ?_) (fun q hq => ?_)
    (fun e he => ?_) hβ hγ (by rw [hres]; exact hz)
  · obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨hshape, hactive, -⟩ := hshard _ _ _ hh hproof
    rw [hactive] at hp
    exact hplain _ (getD_mem_circuitsJ (sizes_of_shapeOk hshape).1.le hp)
  · obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, -, hlogs, -, htwo, -⟩ := hshard _ _ _ hh hproof
    rw [hactive] at hp
    rw [hlogs]
    exact le_trans (Nat.le_add_right _ _)
      ((height_le_logMaxHeight_of_mem (d := M.extData.d) hp).trans htwo)
  · have hh : pre.headers[e.2]? = some e.1 := by
      rw [← Array.getElem?_toList]; exact List.mem_zipIdx_iff_getElem?.mp he
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨hshape, hactive, -⟩ := hshard _ _ _ hh hproof
    rw [hactive, ← (sizes_of_shapeOk hshape).2.2]
    simp [accsOf, hproof]

end Glue
/-! ## The batch verifiers -/

section BatchSoundness

variable [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}
  (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- **The joint violation event over selections (pruned batch).** No choice of
one tuple per pair (shard, active circuit), each in its Johnson ball under the
committed rows of the log and satisfying every constraint of its circuit, has
balanced lookup messages over the whole batch: the public claims of every
shard, the messages of every active circuit read off the stage-1 projections
of the chosen tuples, and the messages of the batch (`batchItemsJ`). -/
def BatchViolatesBalancedSelJ (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPruned F EF D) : Prop :=
  ¬ ∃ w : ℕ → (p : ℕ × ℕ) → Fin (w12 (sys.circuits.getD p.1 default)) → K[X],
    (∀ q ∈ shardPairs a.preamble,
      InBall M sys (M.baseRows (spongeCommittedRow l)) q.2.1.active q.2.1.logDegrees
          q.2.1.stage1Commit (stage2Of a.proofs q.1) (quotOf a.proofs q.1) θ q.2.2 (w q.1 q.2.2) ∧
        ¬ CircCFail M sys q.2.1.logDegrees
          (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
          (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
          (lookupSum (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
            (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
            (claimItems M q.2.1.claims))
          (accsOf M a.proofs q.1) q.2.2
          (colsOfTuple (sys.circuits.getD q.2.2.1 default)
            (qwOf M (sys.circuits.getD q.2.2.1 default)) (w q.1 q.2.2))) ∧
      Balanced (batchItemsJ M sys a.preamble fun h p => projTuple1 _ (w h p))

variable {s₀ M sys θ B}

/-- **The joint event fails, from the facts an accepted batch in a good log
provides.** Shared by both arities: every shard passes its shape and header
checks and the check of its claims, has trace domains in the field, has no
constraint failing for every tuple of its Johnson ball, and has its logical
transcript in a state `P` implying the lookup rounds over selections; the
verifier's checks on the batch messages and the residuals pass. -/
theorem not_batchViolatesBalancedSelJ_of_facts
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    {V : Variant F EF D}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → SelLookupDoomedJ M sys V θ B msgs chals)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x} {a : BAttemptPruned F EF D}
    (hpre : PreOk sys B a.preamble)
    (hdec : V.dec0 (batchFirstMessage sys a.preamble) = some a.preamble)
    (hsz : a.preamble.headers.size = a.proofs.size) (hne : a.preamble.headers.size ≠ 0)
    (hshard : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      a.preamble.headers[i]? = some hdr → a.proofs[i]? = some proof →
      Stark.shapeOk sys proof = true ∧ hdr.active = proof.active ∧
        hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees ∧
        (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).1 = true ∧
        logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
          ≤ TwoAdicOps.twoAdicity (F := F) ∧
        ¬ ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active
          proof.logDegrees proof.stage1Commit proof.stage2Commit proof.quotientCommit
          (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
          (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
          (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
            (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
          (proof.intermediateAccumulators.map M.ext.toModel) ∧
        ShardTranscript P (batchFirstMessage sys a.preamble) l
          (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
          (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2))
    (hmsgs : (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
      (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hzero : (a.proofs.foldl (fun total proof => total + Stark.residual proof)
      (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
        (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true) :
    ¬ BatchViolatesBalancedSelJ s₀ M sys θ l f a := by
  have hproofOf : ∀ i hdr, a.preamble.headers[i]? = some hdr →
      ∃ proof, a.proofs[i]? = some proof :=
    fun i hdr hh => ⟨a.proofs[i]'(hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1),
      Array.getElem?_eq_getElem _⟩
  -- The cosets of all pairs exist in the field.
  have htwo : ∀ q ∈ shardPairs a.preamble,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F) := by
    intro q hq
    obtain ⟨hh, hp⟩ := mem_shardPairs_iff.mp hq
    obtain ⟨proof, hproof⟩ := hproofOf _ _ hh
    obtain ⟨-, hactive, -, hlogs, -, htwo, -⟩ := hshard _ _ _ hh hproof
    rw [hactive] at hp
    rw [hlogs]
    exact (height_le_logMaxHeight_of_mem (d := M.extData.d) hp).trans htwo
  -- The lookup rounds, read off the transcript of the first shard.
  have h0 : 0 < a.preamble.headers.size := Nat.pos_of_ne_zero hne
  obtain ⟨proof0, hproof0⟩ := hproofOf 0 _ (Array.getElem?_eq_getElem h0)
  obtain ⟨-, -, -, -, -, -, -, ht⟩ := hshard 0 _ _ (Array.getElem?_eq_getElem h0) hproof0
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  obtain ⟨hβ, hγ⟩ := not_selFailJ_of_shardTranscript hP ht hdec hpre htwo
    (fun hdr hh => by
      rw [hdigs]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hh, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
  exact fun hviol => hviol (exists_balanced_of_batchChecksS h2 hplain hsz
    (fun i hdr proof hh hp => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hshard i hdr proof hh hp
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩)
    hβ hγ hmsgs hzero)

/-- **Constraints and balance with one witness per pair, deterministic (pruned
binary-arity batch).** For a system whose circuits have plain lookups and
characteristic not two, any number of circuits and shards: in a good log for
the Johnson state function with the lookup rounds over selections, an accepted
batch within the bounds has one tuple per pair, in its Johnson ball and
satisfying every constraint of its circuit, whose messages over the whole
batch are balanced. -/
theorem verifyBatchTensorPrunedSpongeJBS_good
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJBS M sys (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorPrunedSponge s₀ M sys B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ¬ BatchViolatesBalancedSelJ s₀ M sys θ l f a := by
  have hacc' := hacc
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorPrunedAccepts M sys hacc
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  simp only [batchTensorPrunedSpongeAccepts, batchTensorPrunedAccepts,
    Stark.verifyBatchTensor, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
  obtain ⟨⟨hne, -⟩, ⟨hmsgs, hall'⟩, hzero⟩ := hacc'
  refine not_batchViolatesBalancedSelJ_of_facts hplain h2 (V := batchVariant sys B N)
    (P := sdoomedTensorJBS M sys (batchVariant sys B N) θ B) (fun _ _ h => h.1) hpre
    (batchVariant_dec0 (EF := EF) M.base hN hcast hpre) hsz hne
    (fun i hdr proof hhdr hproof => ?_) hmsgs hzero
  obtain ⟨hshape, hactive, hstage1, hlogs, -⟩ := hall i hdr proof hhdr hproof
  obtain ⟨hfail, htwo, ht⟩ := verifyBatchTensorPrunedSpongeJ_good s₀ M sys θ B
    hfixed hheightOk hN hcast hlb hθρ hθ1 (fun _ _ h => h.2) sdoomedTensorJBS_nil
    hgood hf a hout hacc hcov hhdr hproof
  have hcl : (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).1 = true := by
    have hmem : ((hdr, proof), i) ∈ (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hhdr, hproof⟩
    have h := hall' _ hmem
    simp only [Stark.shardOkTensor, Bool.and_eq_true] at h
    exact h.2.1
  exact ⟨hshape, hactive, hstage1, hlogs, hcl, htwo, hfail, ht⟩

/-- **Constraints and balance with one witness per pair, deterministic (pruned
multi-arity batch).** -/
theorem verifyBatchTensorMultiArityPrunedSpongeJBS_good (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJBS M sys (batchVariant sys B N) θ B hcap) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorMultiPrunedSponge s₀ M sys hcap B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a) :
    ¬ BatchViolatesBalancedSelJ s₀ M sys θ l f a := by
  have hacc' := hacc
  obtain ⟨hsz, hall⟩ := shardOkTensorMultiArity_of_batchPrunedAccepts M sys hacc
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  simp only [batchTensorMultiArityPrunedSpongeAccepts, batchTensorMultiArityPrunedAccepts,
    Stark.verifyBatchTensorMultiArity, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    ne_eq] at hacc'
  obtain ⟨⟨hne, -⟩, ⟨hmsgs, hall'⟩, hzero⟩ := hacc'
  refine not_batchViolatesBalancedSelJ_of_facts hplain h2 (V := batchVariant sys B N)
    (P := sdoomedTensorMultiJBS M sys (batchVariant sys B N) θ B hcap) (fun _ _ h => h.1) hpre
    (batchVariant_dec0 (EF := EF) M.base hN hcast hpre) hsz hne
    (fun i hdr proof hhdr hproof => ?_) hmsgs hzero
  obtain ⟨hshape, hactive, hstage1, hlogs, -⟩ := hall i hdr proof hhdr hproof
  obtain ⟨hfail, htwo, ht⟩ := verifyBatchTensorMultiArityPrunedSpongeJ_good s₀ M sys hcap θ B
    hfixed hheightOk hN hcast hlb hθρ hθ1 (fun _ _ h => h.2) (sdoomedTensorMultiJBS_nil hcap)
    hgood hf a hout hacc hcov hhdr hproof
  have hcl : (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).1 = true := by
    have hmem : ((hdr, proof), i) ∈ (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hhdr, hproof⟩
    have h := hall' _ hmem
    simp only [Stark.shardOkTensorMultiArity, Bool.and_eq_true] at h
    exact h.2.1
  exact ⟨hshape, hactive, hstage1, hlogs, hcl, htwo, hfail, ht⟩

/-- **Constraints and lookup balance in the Johnson regime, for any number of
circuits and shards: incremental-sponge (`c = 3 / 2`) soundness of pruned
`Stark.verifyBatchTensor`**, under any tensor-PCS `RbrSound` bound `εpcs`. The
probability that the verifier accepts an attempt within the bounds for which
no choice of one tuple per pair (shard, active circuit), each in its Johnson
ball and satisfying every constraint, has balanced lookup messages over the
whole batch is at most `N * εmax + 3 * N ^ 2 / (2 * |D|)`, for `εmax` above
every round error `roundErrJBS`: the lookup rounds carry the factor
`L ^ (B.shards * circuits)`. -/
theorem soundness_verifyBatchTensorPrunedSpongeJBS [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJBS M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesBalancedSelJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSpongeJBS_le (M := M) (sys := sys) (V := batchVariant sys B N)
      (θ := θ) (B := B) s₀ (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs
      hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorStarkPrunedSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchTensorPrunedSpongeJBS_good hplain h2 hfixed hheightOk hN hcast hlb hθρ hθ1
    hgood hf (attempt a) hcomp hacc hcov hviol

/-- **Constraints and lookup balance in the Johnson regime, for any number of
circuits and shards: incremental-sponge (`c = 3 / 2`) soundness of pruned
`Stark.verifyBatchTensorMultiArity`**, under any multi-arity tensor-PCS
`RbrSound` bound `εpcs`. As `soundness_verifyBatchTensorPrunedSpongeJBS`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJBS [Fintype K] [Fintype D]
    [Nonempty D] (hcap : 0 < sys.fri.maxLogArity)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJBS M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesBalancedSelJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJBS_le (M := M) (sys := sys) (V := batchVariant sys B N)
      (θ := θ) (B := B) s₀ hcap (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs
      hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyBatchTensorMultiArityPrunedSpongeJBS_good hcap hplain h2 hfixed hheightOk hN hcast
    hlb hθρ hθ1 hgood hf (attempt a) hcomp hacc hcov hviol

end BatchSoundness

end Cryptix.CertiFRI.Exec.Stark
