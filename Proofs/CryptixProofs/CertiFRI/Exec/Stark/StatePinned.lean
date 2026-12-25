import CryptixProofs.CertiFRI.Exec.Stark.JohnsonPinnedBatch

/-!
# The state function of the pinned batch verifier

The pinned batch verifier (`Cryptix/CertiFRI/Stark/Pinned.lean`, `verifyBatchPinned`) has, before the
rounds of a shard, three shared rounds: the first message of the batch and the point `z₀`; the
claimed values at `z₀` (`pinnedMessage`) and `β`; `β` and `γ`. The rounds of a shard follow,
each shifted by one with respect to the batch verifier without pinning: `α` (round `3`), `ζ`
(round `4`), and the rounds of the opening protocol (from round `5`), whose first message carries
the opening claims of `openingClaimsPinned`.

The state function `sdoomedPinnedL` is the conjunction of

* the pinned lookup state `PinnedDoomed` (`Exec/Stark/JohnsonPinning.lean`) at `z₀`, `β`, `γ`, for
  the preamble the first message decodes to and the claimed values the second message encodes
  (`pinsOf`), under the committed rows of the first message;
* the Johnson state of the shard, restricted to the tuples that take the claimed values at `z₀`
  (`PinOk`), read off the transcript with the second round removed (`shiftP`): with it removed,
  the rounds of a shard sit at the indices of the batch verifier without pinning, so the views
  of `Exec/Stark/StateTensor.lean` (`tViewOf`, `comOf`, `valuesOf`) apply unchanged. The opening
  protocol is that of the pinned shape (`starkShapePinned`, `SupportedP`), with the points `ζ`,
  its successor and `z₀` (`shapePointsP`). Its state is a parameter `Pd : PinPcsState`: the
  binary protocol gives `pinPcsBin`, the variable-arity one `pinPcsMulti`
  (`Exec/Stark/StatePinnedMulti.lean`). The other rounds do not depend on the arity.

The second message determines the claimed values: two arrays of the layout fixed by the headers
(`pinsOk`) with the same message are equal (`pinnedMessage_injective`).

## Main results

* `pinsOf_pinnedMessage`: the claimed values a message decodes to.
* `claimPoints_openingClaimsPinned`: the opening points of the pinned claims.
* `fractionLE_sdoomedPinnedL`: one round of the state function, with the errors `roundErrP`:
  `z₀`: `C(L, 2) * rows / |K|`; `β`, `γ`: `2 * rowItemBound / |K|` and
  `2 * rowItemBound * lenBound / |K|`, through the row budgets of the bounds, which hold for the
  preamble of every transcript the state is about; `α`: `L * (constraintBound - 1) / |K|`;
  `ζ`: `L * zetaBound / |K| + cosetBound / |K|`; the rounds of the opening protocol: `εpcs`,
  for any state `Pd` whose rounds have error `εpcs` (`PinPcsStep`).
* `pinPcsStep_bin`: the rounds of the binary opening protocol have error `εpcs`, from the tensor
  PCS bound `RbrSound` at the pinned shape.
* `prob_not_goodLogPinnedSponge_le`: the bad-log bound `N * εmax + 3 * N ^ 2 / (2 * |D|)`.
* `pcsDoomed_of_sdoomedPinShardL`: in the state, an accepted shard whose constraints fail has its
  opening protocol in the state `Pd`.
* `good_of_sdoomedPinShardL`: an accepted transcript in the state, with the binary opening
  protocol, has, for every active circuit, a tuple of its Johnson ball that takes the claimed
  values at `z₀` and satisfies every constraint.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr
  OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]

/-! ## The claimed values a message determines -/

section PinsLayout

/-- Lists of lists with the same lengths and the same concatenation are equal. -/
theorem eq_of_flatten_eq {α : Type} : ∀ {L L' : List (List α)},
    L.map List.length = L'.map List.length → L.flatten = L'.flatten → L = L'
  | [], [], _, _ => rfl
  | a :: L, b :: L', hl, hf => by
    simp only [List.map_cons, List.cons.injEq] at hl
    simp only [List.flatten_cons] at hf
    obtain ⟨hab, hrest⟩ := List.append_inj hf hl.1
    rw [hab, eq_of_flatten_eq hl.2 hrest]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- Two-level version of `eq_of_flatten_eq`. -/
theorem eq_of_flatten_flatten_eq {α : Type} {L L' : List (List (List α))}
    (hs : L.map (List.map List.length) = L'.map (List.map List.length))
    (hf : (L.map List.flatten).flatten = (L'.map List.flatten).flatten) : L = L' := by
  have hlen : L.length = L'.length := by simpa using congrArg List.length hs
  have hsum : ∀ X : List (List (List α)), (X.map List.flatten).map List.length =
      (X.map (List.map List.length)).map List.sum := fun X => by
    simp [List.map_map, Function.comp_def, List.length_flatten]
  have h1 : L.map List.flatten = L'.map List.flatten :=
    eq_of_flatten_eq (by rw [hsum, hsum, hs]) hf
  refine List.ext_getElem hlen fun i h h' => ?_
  refine eq_of_flatten_eq ?_ ?_
  · have := congrArg (fun l => l[i]?) hs
    simpa [h, h'] using this
  · have := congrArg (fun l => l[i]?) h1
    simpa [h, h'] using this

/-- The sizes of the rows of claimed values, by shard and active position. -/
def pinShape (p : Array (Array (Array EF))) : List (List ℕ) :=
  p.toList.map fun s => s.toList.map (·.size)

/-- The sizes the headers of a preamble fix for the rows of claimed values. -/
def pinLayout (sys : System F D) (pre : BatchPreamble F D) : List (List ℕ) :=
  pre.headers.toList.map fun h => (activeIndices h.active).map (pinnedWidth sys)

omit [FieldOps F] [FieldOps EF] [Inhabited D] [DecidableEq D] in
/-- Claimed values of the layout of the headers have the sizes the headers fix. -/
theorem pinShape_of_pinsOk {sys : System F D} {pre : BatchPreamble F D}
    {p : Array (Array (Array EF))} (h : pinsOk sys pre p = true) :
    pinShape p = pinLayout sys pre := by
  simp only [pinsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hsz, hall⟩ := h
  refine List.ext_getElem (by simp [pinShape, pinLayout, hsz]) fun i h1 h2 => ?_
  have hi : i < p.size := by simpa [pinShape] using h1
  have hih : i < pre.headers.size := by simpa [pinLayout] using h2
  have hmem : (pre.headers[i], p[i]) ∈ pre.headers.toList.zip p.toList := by
    refine List.mem_iff_getElem?.mpr ⟨i, ?_⟩
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
    exact ⟨Array.getElem?_eq_getElem hih, Array.getElem?_eq_getElem hi⟩
  have hs := hall _ hmem
  simp only [shardPinsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hs
  obtain ⟨hsz', hrow⟩ := hs
  simp only [pinShape, pinLayout, List.getElem_map, Array.getElem_toList]
  refine List.ext_getElem (by simp [hsz']) fun j hj1 hj2 => ?_
  have hj : j < (activeIndices pre.headers[i].active).length := by simpa using hj2
  have hjp : j < p[i].size := by simpa using hj1
  have hz : ((activeIndices pre.headers[i].active)[j], j) ∈
      (activeIndices pre.headers[i].active).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
  have hr := hrow _ hz
  simp only [List.getElem_map, Array.getElem_toList]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjp, Option.getD_some] at hr
  exact hr

omit [FieldOps F] [FieldOps EF] [Inhabited D] [DecidableEq D] in
/-- **The message of claimed values is injective on arrays of one layout.** -/
theorem pinnedMessage_injective {p p' : Array (Array (Array EF))} (hs : pinShape p = pinShape p')
    (hm : pinnedMessage (F := F) (D := D) p = pinnedMessage p') : p = p' := by
  let g : Array EF → List (Observation F EF D) := fun r => r.toList.map .ext
  let X : Array (Array (Array EF)) → List (List (List (Observation F EF D))) := fun q =>
    q.toList.map fun s => s.toList.map g
  have hX : ∀ q, pinnedMessage (F := F) (D := D) q = ((X q).map List.flatten).flatten := fun q => by
    simp [pinnedMessage, X, g, List.flatMap_def, List.map_map, Function.comp_def]
  have hL : ∀ q, (X q).map (List.map List.length) = pinShape q := fun q => by
    simp [X, g, pinShape, List.map_map, Function.comp_def]
  have hXeq : X p = X p' := eq_of_flatten_flatten_eq (by rw [hL, hL, hs]) (by rw [← hX, ← hX, hm])
  have hg : Function.Injective g := fun r r' h => by
    have h' : r.toList = r'.toList :=
      List.map_injective_iff.mpr (fun a b hab => Observation.ext.inj hab) h
    exact Array.toList_inj.mp h'
  have hgs : Function.Injective fun s : Array (Array EF) => s.toList.map g := fun s s' h =>
    Array.toList_inj.mp (List.map_injective_iff.mpr hg h)
  exact Array.toList_inj.mp (List.map_injective_iff.mpr hgs hXeq)

/-- **The claimed values a message encodes**, for the layout of a preamble: the array of that
layout with this message, if there is one. -/
noncomputable def pinsOf (sys : System F D) (pre : BatchPreamble F D) (m : RawMsg F EF D) :
    Array (Array (Array EF)) := by
  classical
  exact if h : ∃ p, pinsOk sys pre p = true ∧ pinnedMessage p = m then Classical.choose h else #[]

omit [FieldOps F] [FieldOps EF] [Inhabited D] [DecidableEq D] in
/-- The claimed values are recovered from their message. -/
theorem pinsOf_pinnedMessage {sys : System F D} {pre : BatchPreamble F D}
    {p : Array (Array (Array EF))} (h : pinsOk sys pre p = true) :
    pinsOf sys pre (pinnedMessage p) = p := by
  classical
  have hex : ∃ q, pinsOk sys pre q = true ∧ pinnedMessage q = pinnedMessage (F := F) (D := D) p :=
    ⟨p, h, rfl⟩
  unfold pinsOf
  split
  · next hex' =>
    have hc := Classical.choose_spec hex'
    exact pinnedMessage_injective
      ((pinShape_of_pinsOk hc.1).trans (pinShape_of_pinsOk h).symm) hc.2
  · next hno => exact absurd hex hno

end PinsLayout

/-! ## The opening points of the pinned claims -/

section Points

/-- Point `p` of a matrix of `2 ^ k` rows under pinning: `ζ`, then its successor, then `z₀`. -/
def ptP (k : ℕ) (ζ z0 : EF) (p : ℕ) : EF :=
  if p = 0 then ζ else if p = 1 then nextPoint (F := F) k ζ else z0

/-- The opening points of a pinned shape at `ζ` and `z₀`. -/
def shapePointsP (shape : ClaimShape) (ζ z0 : EF) : Array EF :=
  (shape.flatMap fun mats => mats.flatMap fun m =>
    (List.range m.numPoints).map (ptP (F := F) m.logDegree ζ z0)).toArray

private theorem fst_zip_range_map {α β : Type} (f : ℕ → α) (n : ℕ) (l : List β) :
    List.map Prod.fst (((List.range n).map f).zip l) = (List.range (min n l.length)).map f :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

/-- A matrix opened at the first points of `ptP` has the points of its size. -/
private theorem points_matrixOpeningP (k n : ℕ) (ζ z0 : EF) (rows : Array (Array EF)) :
    (matrixOpening k ((List.range n).map (ptP (F := F) k ζ z0)) rows).points.toList.map (·.point) =
      (List.range (matrixOpening k ((List.range n).map (ptP (F := F) k ζ z0)) rows).points.size).map
        (ptP (F := F) (matrixOpening k ((List.range n).map (ptP (F := F) k ζ z0)) rows).logDegree
          ζ z0) := by
  simp only [matrixOpening, List.map_map, List.size_toArray, List.length_map, List.length_zip,
    List.length_range]
  rw [← fst_zip_range_map]
  rfl

private theorem range_ptP_three (k : ℕ) (ζ z0 : EF) :
    [ζ, nextPoint (F := F) k ζ, z0] = (List.range 3).map (ptP (F := F) k ζ z0) := rfl

private theorem range_ptP_two (k : ℕ) (ζ z0 : EF) :
    [ζ, nextPoint (F := F) k ζ] = (List.range 2).map (ptP (F := F) k ζ z0) := rfl

private theorem range_ptP_one (k : ℕ) (ζ z0 : EF) :
    [ζ] = (List.range 1).map (ptP (F := F) k ζ z0) := rfl

omit [Inhabited D] [DecidableEq D] in
/-- Every matrix of the pinned claims is opened at the first points of `ptP`. -/
theorem points_of_mem_openingClaimsPinned {IP CP : Type} (sys : System F D)
    (proof : Proof F EF D IP CP) (ζ z0 : EF) (pins : Array (Array EF))
    {c : CommitmentOpening EF D} (hc : c ∈ openingClaimsPinned sys proof ζ z0 pins)
    {m : MatrixOpening EF} (hm : m ∈ c.matrices) :
    m.points.toList.map (·.point) =
      (List.range m.points.size).map (ptP (F := F) m.logDegree ζ z0) := by
  simp only [openingClaimsPinned, Array.mem_append, List.mem_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl | rfl) | hc
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨⟨ci, pos⟩, -, rfl⟩ := hm
    rw [range_ptP_three (F := F)]
    exact points_matrixOpeningP _ _ _ _ _
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, -, rfl⟩ := hm
    rw [range_ptP_two (F := F) _ ζ z0]
    exact points_matrixOpeningP _ _ _ _ _
  · simp only [List.mem_toArray, List.mem_map] at hm
    obtain ⟨p, -, rfl⟩ := hm
    rw [range_ptP_one (F := F) _ ζ z0]
    exact points_matrixOpeningP _ _ _ _ _
  · split at hc
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_toArray, List.mem_filterMap, List.mem_range] at hm
      obtain ⟨ci, -, hm⟩ := hm
      by_cases hn : (sys.preprocessedIndices.getD ci none).isNone = true
      · rw [ite_eq_left hn] at hm
        cases hm
      · rw [ite_eq_right hn] at hm
        cases hidx : (activeIndices proof.active).idxOf? ci with
        | some pos =>
          rw [hidx, Option.some.injEq] at hm
          subst hm
          rw [range_ptP_three (F := F)]
          exact points_matrixOpeningP _ _ _ _ _
        | none =>
          rw [hidx, Option.some.injEq] at hm
          subst hm
          rw [range_ptP_one (F := F) _ ζ z0]
          exact points_matrixOpeningP _ _ _ _ _
    · simp at hc

omit [Inhabited D] [DecidableEq D] in
/-- `claimPoints_openingClaimsPinned`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem claimPoints_openingClaimsPinnedWith {qlog : Circuit F → ℕ}
    {IP CP : Type} (sys : System F D)
    (proof : Proof F EF D IP CP) (h : shapeOkWith qlog sys proof = true) (hfixed : sys.FixedOk)
    (ζ z0 : EF) (pins : Array (Array EF)) (hpins : shardPinsOk sys proof.active pins = true) :
    claimPoints (openingClaimsPinned sys proof ζ z0 pins) =
      shapePointsP (F := F)
        (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) proof.active
          proof.logDegrees) ζ z0 := by
  rw [← (claimShape_openingClaimsPinnedWith (qlog := qlog)) sys proof h hfixed ζ z0 pins hpins]
  unfold claimPoints shapePointsP claimShape
  congr 1
  rw [List.flatMap_map]
  refine List.flatMap_congr fun c hc => ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun m hm => ?_
  exact points_of_mem_openingClaimsPinned sys proof ζ z0 pins (Array.mem_toList_iff.mp hc)
    (Array.mem_toList_iff.mp hm)

omit [Inhabited D] [DecidableEq D] in
/-- **The opening points of the pinned claims** of a proof that passes the shape check, with
claimed values of the layout of its bitmap, are those of the pinned shape. -/
theorem claimPoints_openingClaimsPinned {IP CP : Type} (sys : System F D)
    (proof : Proof F EF D IP CP) (h : shapeOk sys proof = true) (hfixed : sys.FixedOk)
    (ζ z0 : EF) (pins : Array (Array EF)) (hpins : shardPinsOk sys proof.active pins = true) :
    claimPoints (openingClaimsPinned sys proof ζ z0 pins) =
      shapePointsP (F := F)
        (starkShapePinned sys (ExtensionOps.degree (F := F) (EF := EF)) proof.active
          proof.logDegrees) ζ z0 :=
  claimPoints_openingClaimsPinnedWith (qlog := Stark.quotientLog) (sys := sys) (proof := proof)
    (h := h) (hfixed := hfixed) (ζ := ζ) (z0 := z0) (pins := pins) (hpins := hpins) ..

omit [Inhabited D] [DecidableEq D] in
/-- The commitments of the pinned claims are those of the claims without pinning. -/
theorem commitments_openingClaimsPinned {IP CP : Type} (sys : System F D) (proof : Proof F EF D IP CP) (ζ z0 : EF)
    (pins : Array (Array EF)) :
    (openingClaimsPinned sys proof ζ z0 pins).map (·.commitment) =
      #[proof.stage1Commit, proof.stage2Commit, proof.quotientCommit] ++
        match sys.preprocessedCommit with
        | some c => #[c]
        | none => #[] := by
  unfold openingClaimsPinned
  cases sys.preprocessedCommit <;> simp

end Points

/-! ## One shard under pinning -/

section ShardPinned

variable {fslots slots width : ℕ}

/-- The pinned shape of a shard: three points on the main traces and on the fixed traces of the
active circuits. -/
def ShardView.pshape (M : StarkModel F EF K) (sys : System F D) (v : ShardView F EF D K) :
    ClaimShape :=
  starkShapePinned sys M.extData.d v.hdr.active v.hdr.logDegrees

/-- **Shape support under pinning**: the first domain of the pinned shape exists in the field, no
committed column is shorter than the final height, the header has one activation bit per circuit,
the first domain is no larger than the largest the system supports, and the runtime tensor cap
of the executable verifier (`tensorCapOk`) holds at the pinned shape. -/
structure SupportedP (M : StarkModel F EF K) (sys : System F D) (v : ShardView F EF D K) :
    Prop where
  /-- The first domain exists in the field. -/
  two : logMaxHeight sys.fri.logBlowup (v.pshape M sys) ≤ TwoAdicOps.twoAdicity (F := F)
  /-- No committed column is shorter than the final height. -/
  final : ∀ m ∈ (v.pshape M sys).flatten, sys.fri.logFinalHeight ≤ m.logDegree + sys.fri.logBlowup
  /-- The header has one activation bit per circuit. -/
  active : v.hdr.active.size = sys.circuits.size
  /-- The first domain is no larger than the largest the system supports. -/
  height : logMaxHeight sys.fri.logBlowup (v.pshape M sys) ≤ sys.maxLogDegree + sys.fri.logBlowup
  /-- The runtime tensor cap. -/
  cap : tensorNumChallenges (maxWidth (v.pshape M sys)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys)) ≤
    defaultTensorChallengeCap

variable {M : StarkModel F EF K} {sys : System F D}

/-- The parameters of the opening protocol of a shard under pinning. -/
noncomputable def SupportedP.params {v : ShardView F EF D K} (hs : SupportedP M sys v) :
    Compiled.Params K :=
  modelParams M.toFieldModel sys.fri (v.pshape M sys) (M.wellFormed sys.fri _ hs.two)

variable (M sys) in
/-- The tensor coordinate map of a shard under pinning, typed over `hs.params.numClaims`. -/
def pinTensorCoord {v : ShardView F EF D K} (hs : SupportedP M sys v) :
    ∀ j, Fin (hs.params.numClaims j) →
      Fin (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys)) ×
        Fin (maxWidth (v.pshape M sys)) :=
  tensorCoord sys.fri (v.pshape M sys)

omit [DecidableEq K] [Inhabited D] [DecidableEq D] in
/-- `SupportedP` only depends on the header of the view. -/
theorem supportedP_congr {v v' : ShardView F EF D K} (h : v.hdr = v'.hdr)
    (hs : SupportedP M sys v) : SupportedP M sys v' := by
  have hsh : v'.pshape M sys = v.pshape M sys := by unfold ShardView.pshape; rw [h]
  obtain ⟨htwo, hfinal, hact, hheight, hcap⟩ := hs
  exact ⟨hsh ▸ htwo, hsh ▸ hfinal, h ▸ hact, hsh ▸ hheight, hsh ▸ hcap⟩

omit [DecidableEq K] [Inhabited D] [DecidableEq D] in
/-- The first domain of a supported shard, at the shape without pinning. -/
theorem SupportedP.two' {v : ShardView F EF D K} (hs : SupportedP M sys v) :
    logMaxHeight sys.fri.logBlowup (v.shape M sys) ≤ TwoAdicOps.twoAdicity (F := F) := by
  have h := hs.two
  rwa [ShardView.pshape, logMaxHeight_starkShapePinned] at h

omit [DecidableEq K] [Inhabited D] [DecidableEq D] in
/-- The height bound of a supported shard, at the shape without pinning. -/
theorem SupportedP.height' {v : ShardView F EF D K} (hs : SupportedP M sys v) :
    logMaxHeight sys.fri.logBlowup (v.shape M sys) ≤ sys.maxLogDegree + sys.fri.logBlowup := by
  have h := hs.height
  rwa [ShardView.pshape, logMaxHeight_starkShapePinned] at h

variable (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))

/-- The message of round `k` of the opening protocol of a shard under pinning, read off a chain
with the rounds of a shard at the indices of the batch verifier without pinning: the claims at
`ζ`, its successor and `z0` for round `0`, the word of the commitment or of the final polynomial
for a later round. -/
noncomputable def pcsMsgP (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v) :
    ℕ → PcsRbr.Msg K hs.params.numClaims
  | 0 => hs.params.read 0
      (view M.toFieldModel sys.fri (v.pshape M sys)
        (firstMessage (v.commitments sys) (shapePointsP (F := F) (v.pshape M sys) (rep M v.ζ) z0)
          (valuesOf msgs)))
      (M.baseRows (comOf sys v msgs))
  | k + 1 => hs.params.read (k + 1)
      (view M.toFieldModel sys.fri (v.pshape M sys) (rawAt msgs (4 + (k + 1))))
      (comAt msgs (4 + (k + 1)))

/-- The first `j` rounds of the opening protocol of a shard under pinning. -/
noncomputable def pcsTP (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v) :
    (j : ℕ) → Transcript (PcsRbr.Msg K hs.params.numClaims)
      (GrindChal (powBits sys.fri (v.pshape M sys))
        (ChalTensor hs.params.ldt (maxWidth (v.pshape M sys))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys)) hs.params.queries)) j
  | 0 => .nil
  | j + 1 => (pcsTP z0 hs j).snoc (pcsMsgP msgs z0 hs j)
      (pcsChalTensor hs.params (maxWidth (v.pshape M sys))
        (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys))
        (powBits sys.fri (v.pshape M sys)) j (tAnsAt chals (4 + j)))

/-- The opening protocol of a shard under pinning is in its doomed state at agreement `θ`. -/
def PcsDoomedP (θ : ℝ) (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v) : Prop :=
  grindDoomed (powBits sys.fri (v.pshape M sys))
    (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
      hs.params.queries)
    (min (msgs.length - 4) (hs.params.rounds + 2))
    (pcsTP msgs chals z0 hs (min (msgs.length - 4) (hs.params.rounds + 2)))

/-- **A state of the opening protocol of a shard under pinning**: for the point `z0`, a supported
view and a chain with the rounds of a shard at the indices of the batch verifier without pinning,
whether the opening protocol of the pinned shape is in its doomed state. The binary opening
protocol gives `pinPcsBin`; the variable-arity one gives `pinPcsMulti`
(`Exec/Stark/StatePinnedMulti.lean`). -/
abbrev PinPcsState (M : StarkModel F EF K) (sys : System F D) (fslots slots width : ℕ) : Type :=
  EF → (v : ShardView F EF D K) → SupportedP M sys v → List (IMsg F EF D K) →
    List (UTensorAns K fslots slots width) → Prop

variable (M sys) in
/-- The state of the binary opening protocol of the pinned shape at agreement `θ`. -/
def pinPcsBin (θ : ℝ) : PinPcsState M sys fslots slots width :=
  fun z0 _ hs msgs chals => PcsDoomedP msgs chals θ z0 hs

/-- **One round of a state of the opening protocol of the pinned shape**, with error `ε`: from a
chain whose opening protocol has started (its first message is the claimed values, at index `4`
of the chain without the second round) and is in the state, the state survives one more round
except for a fraction `ε` of the challenges. -/
def PinPcsStep [Fintype K] (Pd : PinPcsState M sys fslots slots width) (ε : ℝ) : Prop :=
  ∀ (z0 : EF) (v : ShardView F EF D K) (hs : SupportedP M sys v) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) (m : IMsg F EF D K),
    4 ≤ msgs.length → chals.length = msgs.length → (5 ≤ msgs.length → Pd z0 v hs msgs chals) →
      FractionLE
        (fun c : UTensorAns K fslots slots width => ¬ Pd z0 v hs (msgs ++ [m]) (chals ++ [c])) ε

/-- `ShardView.CheckP`, with the shape check `shapeOkWith qlog`. -/
def ShardView.CheckPWith (qlog : Circuit F → ℕ) (M : StarkModel F EF K) (sys : System F D)
    (v : ShardView F EF D K) (z0 : EF) (pins : Array (Array EF)) (values : Array EF) : Prop :=
  ∃ proof : Proof F EF D Unit Unit,
    proof.active = v.hdr.active ∧ proof.stage1Commit = v.hdr.stage1Commit ∧
    proof.stage2Commit = v.stage2 ∧ proof.quotientCommit = v.quot ∧
    proof.intermediateAccumulators = v.accs ∧ proof.logDegrees = v.hdr.logDegrees ∧
    shapeOkWith qlog sys proof = true ∧ shardPinsOk sys proof.active pins = true ∧
    claimValues (openingClaimsPinned sys proof (rep M v.ζ) z0 pins) = values ∧
    constraintsOk sys proof (rep M v.β) (rep M v.γ) v.acc0 (rep M v.α) (rep M v.ζ) = true ∧
    zetaOk proof (rep M v.ζ) = true ∧
    pinningPointOk sys.fri.logBlowup proof z0 = true

variable (M sys) in
/-- **The executable checks of a shard under pinning pass**, for opened values with the
flattening `values`: there is a proof with the header, the commitments and the lookup sums of the
shard, of the right shape, with claimed values `pins` of the layout of its bitmap, whose pinned
opening claims flatten to `values`, on which the constraint checks pass, with `ζ` usable and `z0`
accepted by `pinningPointOk`. -/
def ShardView.CheckP (v : ShardView F EF D K) (z0 : EF) (pins : Array (Array EF))
    (values : Array EF) : Prop :=
  ∃ proof : Proof F EF D Unit Unit,
    proof.active = v.hdr.active ∧ proof.stage1Commit = v.hdr.stage1Commit ∧
    proof.stage2Commit = v.stage2 ∧ proof.quotientCommit = v.quot ∧
    proof.intermediateAccumulators = v.accs ∧ proof.logDegrees = v.hdr.logDegrees ∧
    shapeOk sys proof = true ∧ shardPinsOk sys proof.active pins = true ∧
    claimValues (openingClaimsPinned sys proof (rep M v.ζ) z0 pins) = values ∧
    constraintsOk sys proof (rep M v.β) (rep M v.γ) v.acc0 (rep M v.α) (rep M v.ζ) = true ∧
    zetaOk proof (rep M v.ζ) = true ∧
    pinningPointOk sys.fri.logBlowup proof z0 = true

variable (M sys) in
/-- The condition of the restricted events of a shard: the `pre` and `main` coordinates take
the claimed values `pins` at `z0`. -/
noncomputable def pinOkOf (z0 : EF) (pins : Array (Array EF)) : ℕ × ℕ → (ℕ → K[X]) → Prop :=
  PinOk sys (M.ext.toModel z0) (pinVals M pins)

variable (M sys) in
/-- Some active circuit fails some constraint for every tuple of its Johnson ball that takes the
claimed values at `z0`. -/
def ShardView.CFailP (θ : ℝ) (z0 : EF) (pins : Array (Array EF)) (v : ShardView F EF D K)
    (com : Compiled.Committed K D) : Prop :=
  ConstraintFailJW M sys (pinOkOf M sys z0 pins) θ com v.hdr.active v.hdr.logDegrees
    v.hdr.stage1Commit v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)

variable (M sys) in
/-- Some active circuit has a non-zero folded constraint for every tuple of its Johnson ball that
takes the claimed values at `z0`. -/
def ShardView.AFailP (θ : ℝ) (z0 : EF) (pins : Array (Array EF)) (v : ShardView F EF D K)
    (com : Compiled.Committed K D) : Prop :=
  AlphaFailJW M sys (pinOkOf M sys z0 pins) θ com v.hdr.active v.hdr.logDegrees
    v.hdr.stage1Commit v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
    v.α

variable (M sys) in
/-- Some active circuit fails the check at `ζ` for every tuple of its Johnson ball that takes the
claimed values at `z0`. -/
def ShardView.ZFailP (θ : ℝ) (z0 : EF) (pins : Array (Array EF)) (v : ShardView F EF D K)
    (com : Compiled.Committed K D) : Prop :=
  ZetaFailJW M sys (pinOkOf M sys z0 pins) θ com v.hdr.active v.hdr.logDegrees
    v.hdr.stage1Commit v.stage2 v.quot v.β v.γ (M.ext.toModel v.acc0) (v.accs.map M.ext.toModel)
    v.α v.ζ

/-- `shardDoomedP`, with the shard checks `ShardView.CheckPWith qlog`. -/
def shardDoomedPWith (qlog : Circuit F → ℕ) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) (Pd : PinPcsState M sys fslots slots width)
    (θ : ℝ) (z0 : EF) (pins : Array (Array EF)) {v : ShardView F EF D K} (hs : SupportedP M sys v) :
    Prop :=
  v.CFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) →
    (msgs.length = 3 → v.AFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))) ∧
    (4 ≤ msgs.length → (v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
      (5 ≤ msgs.length → v.CheckPWith qlog M sys z0 pins (valuesOf msgs) →
        Pd z0 v hs msgs chals))

/-- **The part of the pinned state function about one shard**, on a chain with the rounds of a
shard at the indices of the batch verifier without pinning, with the state `Pd` of the opening
protocol. -/
def shardDoomedP (Pd : PinPcsState M sys fslots slots width) (θ : ℝ) (z0 : EF)
    (pins : Array (Array EF)) {v : ShardView F EF D K} (hs : SupportedP M sys v) : Prop :=
  v.CFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) →
    (msgs.length = 3 → v.AFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))) ∧
    (4 ≤ msgs.length → (v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
      (5 ≤ msgs.length → v.CheckP M sys z0 pins (valuesOf msgs) → Pd z0 v hs msgs chals))

/-- `sdoomedPinShardL`, with the shard checks `ShardView.CheckPWith qlog`. -/
def sdoomedPinShardLWith (qlog : Circuit F → ℕ) (M : StarkModel F EF K) (sys : System F D)
    (Pd : PinPcsState M sys fslots slots width) (V : Variant F EF D) (θ : ℝ)
    (B : Bounds) (z0 : EF) (y : RawMsg F EF D)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedP M sys (tViewOf M msgs chals hdr),
        shardDoomedPWith qlog msgs chals Pd θ z0
          ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[]) hs)

variable (M sys) in
/-- **The shard part of the pinned state function**, on a chain with the rounds of a shard at
the indices of the batch verifier without pinning, for the state `Pd` of the opening protocol,
the point `z0` and the message of claimed values `y`: for the preamble of the first message, the
header of the shard the chain is about, and every supported view of it, the shard is in
`shardDoomedP` with the shard's claimed values. -/
def sdoomedPinShardL (Pd : PinPcsState M sys fslots slots width) (V : Variant F EF D) (θ : ℝ)
    (B : Bounds) (z0 : EF) (y : RawMsg F EF D)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
    (3 ≤ msgs.length → ∀ hdr, pre.headers[V.shard (rawAt msgs 2)]? = some hdr →
      ∀ hs : SupportedP M sys (tViewOf M msgs chals hdr),
        shardDoomedP msgs chals Pd θ z0 ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[]) hs)

variable {msgs chals}

/-! ### The opening protocol with one more round -/

theorem pcsMsgP_append (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (m : IMsg F EF D K) {k : ℕ} (hk : 4 + k < msgs.length) :
    pcsMsgP (msgs ++ [m]) z0 hs k = pcsMsgP msgs z0 hs k := by
  rcases k with _ | k
  · simp only [pcsMsgP, valuesOf_appendT (show 5 ≤ msgs.length by omega) m,
      comOf_appendT sys v (show 4 ≤ msgs.length by omega) m]
  · simp only [pcsMsgP, rawAt_append_of_ltT m hk, comAt_append_of_ltT m hk]

theorem pcsTP_append (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) :
    ∀ j, 4 + j ≤ msgs.length → 4 + j ≤ chals.length →
      pcsTP (msgs ++ [m]) (chals ++ [c]) z0 hs j = pcsTP msgs chals z0 hs j
  | 0, _, _ => rfl
  | j + 1, hm, hc => by
    simp only [pcsTP, pcsTP_append z0 hs m c j (by omega) (by omega),
      pcsMsgP_append z0 hs m (show 4 + j < msgs.length by omega),
      tAnsAt_append_of_lt chals c (show 4 + j < chals.length by omega)]

theorem pcsTP_append_succ (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) {j : ℕ} (hm : msgs.length = 4 + j)
    (hc : chals.length = 4 + j) :
    pcsTP (msgs ++ [m]) (chals ++ [c]) z0 hs (j + 1) =
      (pcsTP msgs chals z0 hs j).snoc (pcsMsgP (msgs ++ [m]) z0 hs j)
        (pcsChalTensor hs.params (maxWidth (v.pshape M sys))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys))
          (powBits sys.fri (v.pshape M sys)) j c) := by
  have hans : tAnsAt (chals ++ [c]) (4 + j) = c := by
    have h := tAnsAt_append_length chals c; rwa [hc] at h
  simp only [pcsTP, pcsTP_append (msgs := msgs) (chals := chals) z0 hs m c j
    (by omega) (by omega), hans]

private theorem pcsDoomedP_iff {θ : ℝ} {z0 : EF} {v : ShardView F EF D K} {hs : SupportedP M sys v}
    {n : ℕ} (hn : min (msgs.length - 4) (hs.params.rounds + 2) = n) :
    PcsDoomedP msgs chals θ z0 hs ↔
      grindDoomed (powBits sys.fri (v.pshape M sys))
        (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
          hs.params.queries) n
        (pcsTP msgs chals z0 hs n) := by
  subst hn; rfl

variable {Pd : PinPcsState M sys fslots slots width}

omit [Inhabited D] in
private theorem shardDoomedP_threeWith {qlog : Circuit F → ℕ}
    {θ : ℝ} {z0 : EF} {pins : Array (Array EF)}
    {v : ShardView F EF D K} {hs : SupportedP M sys v} (hm : msgs.length = 3) :
    shardDoomedPWith qlog msgs chals Pd θ z0 pins hs ↔
      (v.CFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) →
        v.AFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))) := by
  unfold shardDoomedPWith
  exact ⟨fun h hcf => (h hcf).1 hm,
    fun h hcf => ⟨fun _ => h hcf, fun h4 => absurd h4 (by omega)⟩⟩

omit [Inhabited D] in
private theorem shardDoomedP_three {θ : ℝ} {z0 : EF} {pins : Array (Array EF)}
    {v : ShardView F EF D K} {hs : SupportedP M sys v} (hm : msgs.length = 3) :
    shardDoomedP msgs chals Pd θ z0 pins hs ↔
      (v.CFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) →
        v.AFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))) :=
  shardDoomedP_threeWith (qlog := Stark.quotientLog) (hm := hm) ..

omit [Inhabited D] in
private theorem shardDoomedP_fourWith {qlog : Circuit F → ℕ}
    {θ : ℝ} {z0 : EF} {pins : Array (Array EF)}
    {v : ShardView F EF D K} {hs : SupportedP M sys v} (hm : msgs.length = 4) :
    shardDoomedPWith qlog msgs chals Pd θ z0 pins hs ↔
      (v.CFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) →
        v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) := by
  unfold shardDoomedPWith
  exact ⟨fun h hcf => ((h hcf).2 (by omega)).1,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega),
      fun _ => ⟨h hcf, fun h5 => absurd h5 (by omega)⟩⟩⟩

omit [Inhabited D] in
private theorem shardDoomedP_four {θ : ℝ} {z0 : EF} {pins : Array (Array EF)}
    {v : ShardView F EF D K} {hs : SupportedP M sys v} (hm : msgs.length = 4) :
    shardDoomedP msgs chals Pd θ z0 pins hs ↔
      (v.CFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) →
        v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) :=
  shardDoomedP_fourWith (qlog := Stark.quotientLog) (hm := hm) ..

omit [Inhabited D] in
private theorem shardDoomedP_of_five_leWith {qlog : Circuit F → ℕ}
    {θ : ℝ} {z0 : EF} {pins : Array (Array EF)}
    {v : ShardView F EF D K} {hs : SupportedP M sys v} (hm : 5 ≤ msgs.length) :
    shardDoomedPWith qlog msgs chals Pd θ z0 pins hs ↔
      (v.CFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) →
        (v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
          (v.CheckPWith qlog M sys z0 pins (valuesOf msgs) → Pd z0 v hs msgs chals)) := by
  unfold shardDoomedPWith
  exact ⟨fun h hcf => ⟨((h hcf).2 (by omega)).1, ((h hcf).2 (by omega)).2 hm⟩,
    fun h hcf => ⟨fun h3 => absurd h3 (by omega), fun _ => ⟨(h hcf).1, fun _ => (h hcf).2⟩⟩⟩

omit [Inhabited D] in
private theorem shardDoomedP_of_five_le {θ : ℝ} {z0 : EF} {pins : Array (Array EF)}
    {v : ShardView F EF D K} {hs : SupportedP M sys v} (hm : 5 ≤ msgs.length) :
    shardDoomedP msgs chals Pd θ z0 pins hs ↔
      (v.CFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) →
        (v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs)) ∧ v.Off M sys) ∧
          (v.CheckP M sys z0 pins (valuesOf msgs) → Pd z0 v hs msgs chals)) :=
  shardDoomedP_of_five_leWith (qlog := Stark.quotientLog) (hm := hm) ..

/-! ### The events read the commitments they name -/

omit [Inhabited D] [DecidableEq D] in
/-- `CFailP` reads the commitments to the main, fixed and lookup traces only. -/
theorem cFailP_congr {θ : ℝ} {z0 : EF} {pins : Array (Array EF)} {v : ShardView F EF D K}
    {com com' : Compiled.Committed K D} (q : D)
    (h1 : com v.hdr.stage1Commit = com' v.hdr.stage1Commit) (h2 : com v.stage2 = com' v.stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    v.CFailP M sys θ z0 pins com ↔
      ({ v with quot := q } : ShardView F EF D K).CFailP M sys θ z0 pins com' := by
  unfold ShardView.CFailP ConstraintFailJW
  exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun w =>
    imp_congr_left (inBall_quot_congr h1 h2 h3)

omit [Inhabited D] [DecidableEq D] in
/-- `AFailP` reads the commitments to the main, fixed and lookup traces only. -/
theorem aFailP_congr {θ : ℝ} {z0 : EF} {pins : Array (Array EF)} {v : ShardView F EF D K}
    {com com' : Compiled.Committed K D} (q : D) (ζ : K)
    (h1 : com v.hdr.stage1Commit = com' v.hdr.stage1Commit) (h2 : com v.stage2 = com' v.stage2)
    (h3 : ∀ root, sys.preprocessedCommit = some root → com root = com' root) :
    v.AFailP M sys θ z0 pins com ↔
      ({ v with quot := q, ζ := ζ } : ShardView F EF D K).AFailP M sys θ z0 pins com' := by
  unfold ShardView.AFailP AlphaFailJW
  exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun w =>
    imp_congr_left (inBall_quot_congr h1 h2 h3)

/-! ### Round-by-round soundness of the shard part -/

variable {V : Variant F EF D} {θ : ℝ} {B : Bounds} {z0 : EF} {y : RawMsg F EF D}

private theorem sdoomedPinShardL_shortWith {qlog : Circuit F → ℕ}
    (hm : msgs.length < 3) :
    sdoomedPinShardLWith qlog M sys Pd V θ B z0 y msgs chals :=
  fun _ _ _ h => absurd h (by omega)

private theorem sdoomedPinShardL_short (hm : msgs.length < 3) :
    sdoomedPinShardL M sys Pd V θ B z0 y msgs chals :=
  sdoomedPinShardL_shortWith (qlog := Stark.quotientLog) (hm := hm)

private theorem fractionLE_of_shardPWith {qlog : Circuit F → ℕ}
    [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 1 ≤ msgs.length)
    (m : IMsg F EF D K)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedP M sys (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedPWith qlog (msgs ++ [m]) (chals ++ [c]) Pd θ z0
                ((pinsOf sys pre y).getD (V.shard (rawAt (msgs ++ [m]) 2)) #[]) hs) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedPinShardLWith qlog M sys Pd V θ B z0 y (msgs ++ [m]) (chals ++ [c])) ε := by
  have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) ε :=
    FractionLE.false.mono_right h0
  rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
  by_cases hpre : PreOk sys B pre
  swap
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' hpre' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact absurd hpre' hpre
  rcases hh : pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? with _ | hdr
  · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ _ hdr' hh' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    rw [hh] at hh'; cases hh'
  · refine (h pre hdec hpre hdr hh).mono_left fun c hc hgood =>
      hc fun pre' hdec' _ _ hdr' hh' => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    rw [hh] at hh'; cases hh'
    exact hgood

private theorem fractionLE_of_shardP [Fintype K] {ε : ℝ} (h0 : 0 ≤ ε) (hm : 1 ≤ msgs.length)
    (m : IMsg F EF D K)
    (h : ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre →
      ∀ hdr, pre.headers[V.shard (rawAt (msgs ++ [m]) 2)]? = some hdr →
        FractionLE
          (fun c : UTensorAns K fslots slots width =>
            ¬ ∀ hs : SupportedP M sys (tViewOf M (msgs ++ [m]) (chals ++ [c]) hdr),
              shardDoomedP (msgs ++ [m]) (chals ++ [c]) Pd θ z0
                ((pinsOf sys pre y).getD (V.shard (rawAt (msgs ++ [m]) 2)) #[]) hs) ε) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedPinShardL M sys Pd V θ B z0 y (msgs ++ [m]) (chals ++ [c])) ε :=
  fractionLE_of_shardPWith (qlog := Stark.quotientLog) (h0 := h0) (hm := hm) (m := m) (h := h) ..

omit [Inhabited D] in
private theorem fractionLE_alpha_roundPWith {qlog : Circuit F → ℕ}
    [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {pins : Array (Array EF)} {v : ShardView F EF D K}
    (hact : v.hdr.active.size ≤ sys.circuits.size) (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedP M sys { v with α := c.field },
          shardDoomedPWith qlog msgs (chals ++ [c]) Pd θ z0 pins hs)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
    FractionLE.false.mono_right (by positivity)
  by_cases htwo : logMaxHeight sys.fri.logBlowup (v.shape M sys) ≤ TwoAdicOps.twoAdicity (F := F)
  swap
  · exact hnone.mono_left fun c hc => hc fun hs => absurd hs.two' htwo
  by_cases hCF : v.CFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))
  · refine (fractionLE_tensorField hfpos
      (fractionLE_alphaFailJW hθ0 hθ1 hgap hL htwo hact hCF)).mono_left
      fun c hc hAF => hc fun hs => ?_
    exact (shardDoomedP_threeWith (qlog := qlog) hm).mpr fun _ => hAF
  · exact hnone.mono_left fun c hc => hc fun hs =>
      (shardDoomedP_threeWith (qlog := qlog) hm).mpr fun hcf => absurd hcf hCF

omit [Inhabited D] in
private theorem fractionLE_alpha_roundP [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {pins : Array (Array EF)} {v : ShardView F EF D K}
    (hact : v.hdr.active.size ≤ sys.circuits.size) (hm : msgs.length = 3) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedP M sys { v with α := c.field },
          shardDoomedP msgs (chals ++ [c]) Pd θ z0 pins hs)
      (L * ((constraintBound sys M.extData.d - 1 : ℕ) / Fintype.card K)) :=
  fractionLE_alpha_roundPWith (qlog := Stark.quotientLog) (hfpos := hfpos) (hθ0 := hθ0) (hθ1 := hθ1)
    (hgap := hgap) (hL := hL) (hact := hact) (hm := hm) ..

omit [Inhabited D] in
private theorem fractionLE_zeta_roundPWith {qlog : Circuit F → ℕ}
    [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {pins : Array (Array EF)} {v : ShardView F EF D K}
    (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedP M sys v, shardDoomedPWith qlog msgs chals Pd θ z0 pins hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedP M sys { v with quot := q, ζ := c.field },
          shardDoomedPWith qlog (msgs ++ [m]) (chals ++ [c]) Pd θ z0 pins hs)
      (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K) := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
      (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K) :=
    FractionLE.false.mono_right (by positivity)
  have hlen : (msgs ++ [m]).length = 4 := by rw [List.length_append, hm, List.length_singleton]
  have h1 := baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inl rfl)
  have h2 := baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inr (.inr rfl))
  have h3 : ∀ root, sys.preprocessedCommit = some root →
      M.baseRows (comOf sys v (msgs ++ [m])) root = M.baseRows (comOf sys v msgs) root :=
    fun root hroot => baseRows_comOf_appendT M sys v (le_of_eq hm.symm) m (.inr (.inl hroot))
  by_cases hsup : SupportedP M sys v
  swap
  · exact hnone.mono_left fun c hc => hc fun hs =>
      absurd (supportedP_congr (v' := v) (v := { v with quot := q, ζ := c.field }) rfl hs) hsup
  by_cases hCF : v.CFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc => hc fun hs => ?_
    refine (shardDoomedP_fourWith (qlog := qlog) hlen).mpr fun hcf => ?_
    exact absurd ((cFailP_congr (v := v) q h1.symm h2.symm
      fun root hroot => (h3 root hroot).symm).mpr hcf) hCF
  have hAF0 := (shardDoomedP_threeWith (qlog := qlog) hm).mp (hd hsup) hCF
  refine ((fractionLE_tensorField hfpos
    ((fractionLE_zetaFailJW (com := M.baseRows (comOf sys v (msgs ++ [m]))) (quot := q)
      (α := v.α) (okReads_pinOk _ _) hθ0 hθ1 hgap hL hsup.two' hact hdeg
      ((aFailP_congr (v := v) q v.ζ h1.symm h2.symm
        fun root hroot => (h3 root hroot).symm).mp hAF0)).or
    (fractionLE_offCosets hsup.active hsup.height' hsup.two'))).mono_left
    fun c hc => ?_).mono_right (le_of_eq rfl)
  by_contra hno
  rw [not_or, not_not, not_not] at hno
  exact hc fun hs => (shardDoomedP_fourWith (qlog := qlog) hlen).mpr fun _ => hno

omit [Inhabited D] in
private theorem fractionLE_zeta_roundP [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {pins : Array (Array EF)} {v : ShardView F EF D K}
    (hact : v.hdr.active.size ≤ sys.circuits.size)
    (hdeg : ∀ pos, v.hdr.logDegrees.getD pos 0 ≤ sys.maxLogDegree) (hm : msgs.length = 3)
    (m : IMsg F EF D K) (q : D)
    (hd : ∀ hs : SupportedP M sys v, shardDoomedP msgs chals Pd θ z0 pins hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ ∀ hs : SupportedP M sys { v with quot := q, ζ := c.field },
          shardDoomedP (msgs ++ [m]) (chals ++ [c]) Pd θ z0 pins hs)
      (L * (zetaBound sys / Fintype.card K) + cosetBound sys / Fintype.card K) :=
  fractionLE_zeta_roundPWith (qlog := Stark.quotientLog) (hfpos := hfpos) (hθ0 := hθ0) (hθ1 := hθ1)
    (hgap := hgap) (hL := hL) (hact := hact) (hdeg := hdeg) (hm := hm) (m := m) (q := q) (hd := hd)
    ..

omit [Inhabited D] in
private theorem fractionLE_pcs_roundPWith {qlog : Circuit F → ℕ}
    [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hstep : PinPcsStep Pd εpcs) {pins : Array (Array EF)}
    {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedPWith qlog msgs chals Pd θ z0 pins hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedPWith qlog (msgs ++ [m]) (chals ++ [c]) Pd θ z0 pins hs) εpcs := by
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hlen : (msgs ++ [m]).length = msgs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  have hcom : comOf sys v (msgs ++ [m]) = comOf sys v msgs := comOf_appendT sys v hm m
  by_cases hCF : v.CFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))
  swap
  · refine hnone.mono_left fun c hc' => hc' fun hcf => ?_
    rw [hcom] at hcf; exact absurd hcf hCF
  obtain ⟨hZF, hP⟩ := (hd hCF).2 hm
  have hZF' : v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v (msgs ++ [m]))) ∧
      v.Off M sys := by
    rw [hcom]; exact hZF
  by_cases hCk : v.CheckPWith qlog M sys z0 pins (valuesOf (msgs ++ [m]))
  swap
  · exact hnone.mono_left fun c hc' => hc' ((shardDoomedP_of_five_leWith (qlog := qlog) (by omega)).mpr
      fun _ => ⟨hZF', fun hck => absurd hck hCk⟩)
  have hprev : 5 ≤ msgs.length → Pd z0 v hs msgs chals := fun h5 => by
    rw [valuesOf_appendT h5 m] at hCk
    exact hP h5 hCk
  refine (hstep z0 v hs msgs chals m hm hc hprev).mono_left fun c hc' hgd => hc' ?_
  exact (shardDoomedP_of_five_leWith (qlog := qlog) (by omega)).mpr fun _ => ⟨hZF', fun _ => hgd⟩

omit [Inhabited D] in
private theorem fractionLE_pcs_roundP [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hstep : PinPcsStep Pd εpcs) {pins : Array (Array EF)}
    {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hm : 4 ≤ msgs.length) (hc : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : shardDoomedP msgs chals Pd θ z0 pins hs) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ shardDoomedP (msgs ++ [m]) (chals ++ [c]) Pd θ z0 pins hs) εpcs :=
  fractionLE_pcs_roundPWith (qlog := Stark.quotientLog) (hεpcs := hεpcs) (hstep := hstep) (hs := hs)
    (hm := hm) (hc := hc) (m := m) (hd := hd) ..

/-- **One round of the state of the binary opening protocol of the pinned shape**, from the
tensor PCS bound `RbrSound` at the pinned shape of every supported shard. -/
theorem pinPcsStep_bin [Fintype K] {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedP M sys v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.pshape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
            hs.params.queries))
        fun _ => εpcs) :
    PinPcsStep (pinPcsBin (fslots := fslots) (slots := slots) (width := width) M sys θ) εpcs := by
  intro z0 v hs msgs chals m hm hc hprev
  show FractionLE (fun c : UTensorAns K fslots slots width =>
    ¬ PcsDoomedP (msgs ++ [m]) (chals ++ [c]) θ z0 hs) εpcs
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hlen : (msgs ++ [m]).length = msgs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  rcases Nat.lt_or_ge (msgs.length - 4) (hs.params.rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBits sys.fri (v.pshape M sys))
        (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
          hs.params.queries) j
        (pcsTP msgs chals z0 hs j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensor_zero _ _ _ _ _ _)
      · exact (pcsDoomedP_iff (by omega)).mp (hprev (by omega))
    have hbits : powBits sys.fri (v.pshape M sys) j ≤ width := by
      unfold powBits; split_ifs <;> omega
    have hfslots_v : tensorNumChallenges (maxWidth (v.pshape M sys)) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys)) ≤ fslots :=
      hs.cap.trans hfslots
    have hfpos : 0 < fslots := lt_of_lt_of_le (by decide) hfslots
    have hbound := fractionLE_pcsChalTensor (fslots := fslots) (slots := slots) (width := width)
      hs.params (maxWidth (v.pshape M sys))
      (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys))
      (powBits sys.fri (v.pshape M sys)) j hfslots_v hfpos hslots hbits (hs.two.trans hwidth)
      (hpcs v hs j (by omega) (pcsTP msgs chals z0 hs j) (pcsMsgP (msgs ++ [m]) z0 hs j) hdoom)
    refine hbound.mono_left fun c hc' hgd => hc' ?_
    refine (pcsDoomedP_iff (n := j + 1) (by omega)).mpr ?_
    rw [pcsTP_append_succ z0 hs m c hj' (hc.trans hj')]
    exact hgd
  · refine hnone.mono_left fun c hc' => hc' ?_
    refine (pcsDoomedP_iff (n := hs.params.rounds + 2) (by omega)).mpr ?_
    rw [pcsTP_append z0 hs m c (hs.params.rounds + 2) (by omega) (by omega)]
    exact (pcsDoomedP_iff (by omega)).mp (hprev (by omega))

/-- `fractionLE_sdoomedPinShardL`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem fractionLE_sdoomedPinShardLWith {qlog : Circuit F → ℕ}
    [Fintype K] {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hstep : PinPcsStep Pd εpcs)
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedPinShardLWith qlog M sys Pd V θ B z0 y msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedPinShardLWith qlog M sys Pd V θ B z0 y (msgs ++ [m]) (chals ++ [c]))
      (roundErrJ M sys L εpcs msgs.length) := by
  have hfpos : 0 < fslots := lt_of_lt_of_le (by decide) hfslots
  unfold roundErrJ
  split_ifs with h01 h2 h3
  · refine (FractionLE.false.mono_right le_rfl).mono_left fun c hc => hc ?_
    exact sdoomedPinShardL_shortWith (qlog := qlog) (by rw [List.length_append, List.length_singleton]; omega)
  · refine fractionLE_of_shardPWith (qlog := qlog) (by positivity) (by omega) m
      fun pre hdec hpre hdr hh => ?_
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    refine (fractionLE_alpha_roundPWith (qlog := qlog) (msgs := msgs ++ [m]) (chals := chals) (Pd := Pd) (z0 := z0)
      (pins := (pinsOf sys pre y).getD (V.shard (rawAt (msgs ++ [m]) 2)) #[]) hfpos
      hθ0 hθ1 hgap hL (v := tViewOf M (msgs ++ [m]) chals hdr) hok.active.le
      (by rw [List.length_append, h2, List.length_singleton])).mono_left
      fun c hc hgood => hc ?_
    rw [tViewOf_append_two hdr (hlen.trans h2) c]
    exact hgood
  · refine fractionLE_of_shardPWith (qlog := qlog) (by positivity) (by omega) m
      fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    have hok := hpre.header hdr (Array.mem_of_getElem? hh)
    rw [rawAt_append_of_ltT m (show 2 < msgs.length by omega)]
    refine (fractionLE_zeta_roundPWith (qlog := qlog) hfpos hθ0 hθ1 hgap hL (v := tViewOf M msgs chals hdr)
      hok.active.le hok.logDegree_le h3 m ((digestsIn m.1).getD 0 default)
      ((hd pre hdec hpre) (by omega) hdr hh)).mono_left fun c hc hgood => hc ?_
    rw [tViewOf_append_three hdr h3 (hlen.trans h3) m c]
    exact hgood
  · have h4 : 4 ≤ msgs.length := by omega
    refine fractionLE_of_shardPWith (qlog := qlog) hεpcs (by omega) m fun pre hdec hpre hdr hh => ?_
    rw [rawAt_append_of_ltT m (by omega)] at hh
    rw [rawAt_append_of_ltT m (show 2 < msgs.length by omega)]
    have hv := fun c : UTensorAns K fslots slots width =>
      tViewOf_append (M := M) (chals := chals) hdr h4 (by omega) m c
    by_cases hsup : SupportedP M sys (tViewOf M msgs chals hdr)
    · refine (fractionLE_pcs_roundPWith (qlog := qlog) hεpcs hstep hsup h4 hlen m
        ((hd pre hdec hpre) (by omega) hdr hh hsup)).mono_left
        fun c hc hgood => hc ?_
      rw [hv c]
      exact fun _ => hgood
    · refine (FractionLE.false.mono_right hεpcs).mono_left fun c hc => hc ?_
      rw [hv c]
      exact fun hs => absurd hs hsup

/-- **One round of the shard part of the pinned state function**, for a state `Pd` of the opening
protocol whose rounds have error `εpcs` (`PinPcsStep`). The errors are those of the Johnson
theorem without pinning (`roundErrJ`), at the shard's indices. -/
theorem fractionLE_sdoomedPinShardL [Fintype K] {L : ℕ} {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hstep : PinPcsStep Pd εpcs)
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedPinShardL M sys Pd V θ B z0 y msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedPinShardL M sys Pd V θ B z0 y (msgs ++ [m]) (chals ++ [c]))
      (roundErrJ M sys L εpcs msgs.length) :=
  fractionLE_sdoomedPinShardLWith (qlog := Stark.quotientLog) (hεpcs := hεpcs) (hθ0 := hθ0)
    (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hfslots := hfslots) (hstep := hstep) (hlen := hlen)
    (m := m) (hd := hd) ..

/-! ### The accepted transcript -/

/-- `claimsFail_firstMessageP`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem claimsFail_firstMessagePWith {qlog : Circuit F → ℕ}
    (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1) {pins : Array (Array EF)}
    {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcheck : v.CheckPWith qlog M sys z0 pins (valuesOf msgs))
    (hZF : v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))) (hoff : v.Off M sys) :
    ClaimsFail hs.params.ldt hs.params.shift θ
      (hs.params.claims (view M.toFieldModel sys.fri (v.pshape M sys)
        (firstMessage (v.commitments sys) (shapePointsP (F := F) (v.pshape M sys) (rep M v.ζ) z0)
          (valuesOf msgs)))
        (M.baseRows (comOf sys v msgs))) := by
  obtain ⟨proof, hact, hst1, hst2, hq, haccs, hlog, hshape, hpins, hvals, hcons, hzeta, hz0⟩ :=
    hcheck
  have hrep : ∀ x : K, M.ext.toModel (rep M x) = x := fun x => Function.surjInv_eq M.surj x
  have heq : starkShapePinned sys M.extData.d proof.active proof.logDegrees = v.pshape M sys := by
    unfold ShardView.pshape; rw [hact, hlog]
  have key : ∀ (shape : ClaimShape)
      (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F)),
      shape = v.pshape M sys →
      ClaimsFail (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).ldt
        (modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).shift θ
        ((modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)).claims
          (view M.toFieldModel sys.fri shape
            (firstMessage (v.commitments sys) (shapePointsP (F := F) shape (rep M v.ζ) z0)
              (valuesOf msgs)))
          (M.baseRows (comOf sys v msgs))) →
      ClaimsFail hs.params.ldt hs.params.shift θ
        (hs.params.claims (view M.toFieldModel sys.fri (v.pshape M sys)
          (firstMessage (v.commitments sys) (shapePointsP (F := F) (v.pshape M sys) (rep M v.ζ) z0)
            (valuesOf msgs)))
          (M.baseRows (comOf sys v msgs))) := by
    intro shape htwo h; subst h; exact id
  have hZF' : ZetaFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ
      (M.baseRows (comOf sys v msgs)) proof.active proof.logDegrees
      proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel (rep M v.β))
      (M.ext.toModel (rep M v.γ)) (M.ext.toModel v.acc0)
      (proof.intermediateAccumulators.map M.ext.toModel) (M.ext.toModel (rep M v.α))
      (M.ext.toModel (rep M v.ζ)) := by
    rw [hact, hlog, hst1, hst2, hq, haccs]; simp only [hrep]; exact hZF
  have hoff' : OffCosets M sys proof.active proof.logDegrees (M.ext.toModel (rep M v.ζ)) := by
    rw [hact, hlog, hrep]; exact hoff
  have htwoP : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) := by rw [heq]; exact hs.two
  have hcf := claimsFail_of_zetaFailJPinnedWith (qlog := qlog) hfixed proof hshape pins hpins (rep M v.β)
    (rep M v.γ)
    v.acc0 (rep M v.α) (rep M v.ζ) z0 hcons hzeta hz0 htwoP (by rw [heq]; exact hs.final) hθρ hθ1
    hoff' hZF'
  have hcom : (openingClaimsPinned sys proof (rep M v.ζ) z0 pins).map (·.commitment) =
      v.commitments sys := by
    rw [commitments_openingClaimsPinned, hst1, hst2, hq]
    unfold ShardView.commitments
    cases sys.preprocessedCommit <;> rfl
  rw [hcom, (claimPoints_openingClaimsPinnedWith (qlog := qlog)) sys proof hshape hfixed _ _ pins hpins, ← M.degree_eq,
    hvals] at hcf
  exact key _ htwoP heq hcf

/-- **The claims of the first message of the binary opening protocol of the pinned shape fail at
agreement `θ`**, for a shard whose checks pass (`CheckP`), which fails the check at `ζ` for every
tuple of its Johnson balls that takes the claimed values at `z0`, with `ζ` off the cosets. -/
theorem claimsFail_firstMessageP (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1) {pins : Array (Array EF)}
    {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcheck : v.CheckP M sys z0 pins (valuesOf msgs))
    (hZF : v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))) (hoff : v.Off M sys) :
    ClaimsFail hs.params.ldt hs.params.shift θ
      (hs.params.claims (view M.toFieldModel sys.fri (v.pshape M sys)
        (firstMessage (v.commitments sys) (shapePointsP (F := F) (v.pshape M sys) (rep M v.ζ) z0)
          (valuesOf msgs)))
        (M.baseRows (comOf sys v msgs))) :=
  claimsFail_firstMessagePWith (qlog := Stark.quotientLog) (hfixed := hfixed) (hθρ := hθρ)
    (hθ1 := hθ1) (hs := hs) (hcheck := hcheck) (hZF := hZF) (hoff := hoff) ..

private theorem claimsFail_pcsMsgPWith {qlog : Circuit F → ℕ}
    (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1) {pins : Array (Array EF)}
    {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcheck : v.CheckPWith qlog M sys z0 pins (valuesOf msgs))
    (hZF : v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))) (hoff : v.Off M sys) :
    ClaimsFail hs.params.ldt hs.params.shift θ (pcsMsgP msgs z0 hs 0).claims :=
  claimsFail_firstMessagePWith (qlog := qlog) hfixed hθρ hθ1 hs hcheck hZF hoff

private theorem claimsFail_pcsMsgP (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1) {pins : Array (Array EF)}
    {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcheck : v.CheckP M sys z0 pins (valuesOf msgs))
    (hZF : v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))) (hoff : v.Off M sys) :
    ClaimsFail hs.params.ldt hs.params.shift θ (pcsMsgP msgs z0 hs 0).claims :=
  claimsFail_pcsMsgPWith (qlog := Stark.quotientLog) (hfixed := hfixed) (hθρ := hθρ) (hθ1 := hθ1)
    (hs := hs) (hcheck := hcheck) (hZF := hZF) (hoff := hoff) ..

theorem claimsOf_ungrind_pcsTP {v : ShardView F EF D K} (hs : SupportedP M sys v) :
    ∀ j, claimsOf (ungrind (pcsTP msgs chals z0 hs (j + 1))) = (pcsMsgP msgs z0 hs 0).claims
  | 0 => rfl
  | j + 1 => claimsOf_ungrind_pcsTP hs j

/-- `pcsDoomed_of_sdoomedPinShardL`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pcsDoomed_of_sdoomedPinShardLWith {qlog : Circuit F → ℕ}
    (hd : sdoomedPinShardLWith qlog M sys Pd V θ B z0 y msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedP M sys (tViewOf M msgs chals hdr)) (hlen : 5 ≤ msgs.length)
    (hcheck : (tViewOf M msgs chals hdr).CheckPWith qlog M sys z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[]) (valuesOf msgs))
    (hCF : (tViewOf M msgs chals hdr).CFailP M sys θ z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[])
      (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs))) :
    ((tViewOf M msgs chals hdr).ZFailP M sys θ z0
        ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[])
        (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) ∧
      (tViewOf M msgs chals hdr).Off M sys) ∧
      Pd z0 (tViewOf M msgs chals hdr) hs msgs chals := by
  obtain ⟨hZF, hP⟩ := ((hd pre hdec hpre) (by omega) hdr hhdr hs hCF).2 (by omega)
  exact ⟨hZF, hP hlen hcheck⟩

/-- **The opening protocol of an accepted shard whose constraints fail is in the state.** In the
shard part of the pinned state, for a chain at least as long as the first message of the opening
protocol whose checks pass, if every tuple of the Johnson balls of some active circuit that takes
the claimed values at `z0` fails some constraint, then the shard fails the check at `ζ`, `ζ` is
off the cosets, and the opening protocol is in the state `Pd`. -/
theorem pcsDoomed_of_sdoomedPinShardL (hd : sdoomedPinShardL M sys Pd V θ B z0 y msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedP M sys (tViewOf M msgs chals hdr)) (hlen : 5 ≤ msgs.length)
    (hcheck : (tViewOf M msgs chals hdr).CheckP M sys z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[]) (valuesOf msgs))
    (hCF : (tViewOf M msgs chals hdr).CFailP M sys θ z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[])
      (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs))) :
    ((tViewOf M msgs chals hdr).ZFailP M sys θ z0
        ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[])
        (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) ∧
      (tViewOf M msgs chals hdr).Off M sys) ∧
      Pd z0 (tViewOf M msgs chals hdr) hs msgs chals :=
  pcsDoomed_of_sdoomedPinShardLWith (qlog := Stark.quotientLog) (hd := hd) (hdec := hdec)
    (hpre := hpre) (hhdr := hhdr) (hs := hs) (hlen := hlen) (hcheck := hcheck) (hCF := hCF) ..

/-- `good_of_sdoomedPinShardL`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem good_of_sdoomedPinShardLWith {qlog : Circuit F → ℕ}
    (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (hd : sdoomedPinShardLWith qlog M sys (pinPcsBin M sys θ) V θ B z0 y msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedP M sys (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + (hs.params.rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).CheckPWith qlog M sys z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[]) (valuesOf msgs))
    (hpow : PowPasses (pcsTP msgs chals z0 hs (hs.params.rounds + 2)))
    (hacc : AcceptsTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs)
      (ungrind (pcsTP msgs chals z0 hs (hs.params.rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).CFailP M sys θ z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[])
      (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) := by
  intro hCF
  obtain ⟨hZF, hP⟩ := pcsDoomed_of_sdoomedPinShardLWith (qlog := qlog) hd hdec hpre hhdr hs (by omega) hcheck hCF
  have hgd := (pcsDoomedP_iff (n := hs.params.rounds + 2) (by omega)).mp hP
  have hfail : ClaimsFail hs.params.ldt hs.params.shift θ
      (claimsOf (ungrind (pcsTP msgs chals z0 hs (hs.params.rounds + 2)))) := by
    rw [claimsOf_ungrind_pcsTP hs (hs.params.rounds + 1)]
    exact claimsFail_pcsMsgPWith (qlog := qlog) hfixed hθρ hθ1 hs hcheck hZF.1 hZF.2
  exact not_grindDoomedTensor_of_accepts _ hpow hfail hacc hgd

/-- **An accepted transcript in the shard part of the pinned state, with the binary opening
protocol, has, for every active circuit, a tuple of its Johnson ball that takes the claimed values
at `z0` and satisfies every constraint.** -/
theorem good_of_sdoomedPinShardL (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (hd : sdoomedPinShardL M sys (pinPcsBin M sys θ) V θ B z0 y msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedP M sys (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + (hs.params.rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).CheckP M sys z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[]) (valuesOf msgs))
    (hpow : PowPasses (pcsTP msgs chals z0 hs (hs.params.rounds + 2)))
    (hacc : AcceptsTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs)
      (ungrind (pcsTP msgs chals z0 hs (hs.params.rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).CFailP M sys θ z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[])
      (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) :=
  good_of_sdoomedPinShardLWith (qlog := Stark.quotientLog) (hfixed := hfixed) (hθρ := hθρ)
    (hθ1 := hθ1) (hd := hd) (hdec := hdec) (hpre := hpre) (hhdr := hhdr) (hs := hs) (hlen := hlen)
    (hcheck := hcheck) (hpow := hpow) (hacc := hacc)

end ShardPinned

/-! ## The state function of the pinned batch verifier -/

section StatePinnedFull

variable {fslots slots width : ℕ}

/-- A chain without its second round: the first message, then the messages from round `2` on.
For a chain of the pinned verifier, the rounds of a shard are then at the indices of the batch
verifier without pinning. -/
def shiftP : List (IMsg F EF D K) → List (IMsg F EF D K)
  | [] => []
  | m :: rest => m :: rest.drop 1

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem getElem?_shiftP_zero (msgs : List (IMsg F EF D K)) : (shiftP msgs)[0]? = msgs[0]? := by
  cases msgs <;> rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem getElem?_shiftP_succ (msgs : List (IMsg F EF D K)) (j : ℕ) :
    (shiftP msgs)[j + 1]? = msgs[j + 2]? := by
  cases msgs with
  | nil => rfl
  | cons m rest => simp [shiftP]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem length_shiftP {msgs : List (IMsg F EF D K)} (h : 2 ≤ msgs.length) :
    (shiftP msgs).length = msgs.length - 1 := by
  cases msgs with
  | nil => rfl
  | cons m rest => simp [shiftP] at h ⊢; omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem length_shiftP_le {msgs : List (IMsg F EF D K)} (h : msgs.length ≤ 2) :
    (shiftP msgs).length ≤ 1 := by
  match msgs, h with
  | [], _ => simp [shiftP]
  | [_], _ => simp [shiftP]
  | [_, _], _ => simp [shiftP]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem shiftP_append {msgs : List (IMsg F EF D K)} (h : 2 ≤ msgs.length) (m : IMsg F EF D K) :
    shiftP (msgs ++ [m]) = shiftP msgs ++ [m] := by
  cases msgs with
  | nil => simp at h
  | cons a rest =>
    simp only [List.cons_append, shiftP, List.cons.injEq, true_and]
    exact List.drop_append_of_le_length (by simp at h; omega)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem rawAt_shiftP_zero (msgs : List (IMsg F EF D K)) : rawAt (shiftP msgs) 0 = rawAt msgs 0 := by
  unfold rawAt; rw [getElem?_shiftP_zero]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem comAt_shiftP_zero (msgs : List (IMsg F EF D K)) : comAt (shiftP msgs) 0 = comAt msgs 0 := by
  unfold comAt; rw [getElem?_shiftP_zero]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem rawAt_shiftP_succ (msgs : List (IMsg F EF D K)) (j : ℕ) :
    rawAt (shiftP msgs) (j + 1) = rawAt msgs (j + 2) := by
  unfold rawAt; rw [getElem?_shiftP_succ]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] in
theorem comAt_shiftP_succ (msgs : List (IMsg F EF D K)) (j : ℕ) :
    comAt (shiftP msgs) (j + 1) = comAt msgs (j + 2) := by
  unfold comAt; rw [getElem?_shiftP_succ]

omit [DecidableEq K] in
theorem tAnsAt_drop_one (chals : List (UTensorAns K fslots slots width)) (j : ℕ) :
    tAnsAt (chals.drop 1) j = tAnsAt chals (j + 1) := by
  unfold tAnsAt; rw [List.getElem?_drop, Nat.add_comm]

omit [DecidableEq K] in
theorem tFieldAt_drop_one (chals : List (UTensorAns K fslots slots width)) (j : ℕ) :
    tFieldAt (chals.drop 1) j = tFieldAt chals (j + 1) := by
  unfold tFieldAt; rw [tAnsAt_drop_one]

variable (M : StarkModel F EF K) (sys : System F D) (V : Variant F EF D) (θ : ℝ) (B : Bounds)

/-- **The pinned lookup rounds**, read off a chain of the pinned verifier: for the preamble its
first message decodes to, within the bounds and the row budgets, whose pairs have cosets in the
field, the pinned lookup state survived the first three challenges `z₀`, `β`, `γ`, with the
claimed values its second message encodes and the committed rows of its first message.

The preamble, and with it the trace heights the row budgets bound, is fixed by the first message,
before `z₀`. A preamble outside the bounds or the row budgets leaves the state vacuously true, so
the round errors (`pinPrefixErr`) are those of the budgets, the same for every transcript. -/
def PinPrefixDoomed (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ pre, V.dec0 (rawAt msgs 0) = some pre → PreOk sys B pre → RowBudgetOk sys B pre →
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)) →
      PinnedDoomed M sys (M.baseRows (comAt msgs 0)) θ pre
        (batchPinVals M (pinsOf sys pre (rawAt msgs 1))) ((chals.take 3).map (·.field))

/-- `sdoomedPinnedL`, with the shard checks `ShardView.CheckPWith qlog`. -/
def sdoomedPinnedLWith (qlog : Circuit F → ℕ) (M : StarkModel F EF K) (sys : System F D)
    (V : Variant F EF D) (θ : ℝ) (B : Bounds) (Pd : PinPcsState M sys fslots slots width)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  PinPrefixDoomed M sys V θ B msgs chals ∧
    sdoomedPinShardLWith qlog M sys Pd V θ B (rep M (tFieldAt chals 0)) (rawAt msgs 1)
      (shiftP msgs) (chals.drop 1)

/-- **The state function of the pinned batch verifier**: the pinned lookup rounds, and the shard
part of the pinned state on the chain without its second round, at the point `z₀` of the first
challenge and with the claimed values of the second message, for the state `Pd` of the opening
protocol. -/
def sdoomedPinnedL (Pd : PinPcsState M sys fslots slots width) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  PinPrefixDoomed M sys V θ B msgs chals ∧
    sdoomedPinShardL M sys Pd V θ B (rep M (tFieldAt chals 0)) (rawAt msgs 1) (shiftP msgs)
      (chals.drop 1)

/-- The errors of the pinned lookup rounds: `z₀`, `β`, `γ`, through the row budgets of the
bounds. -/
noncomputable def pinPrefixErr [Fintype K] (L i : ℕ) : ℝ :=
  if i = 0 then (L.choose 2 * B.rows : ℕ) / Fintype.card K
  else if i = 1 then (2 * rowItemBound B : ℕ) / Fintype.card K
  else if i = 2 then (2 * rowItemBound B * lenBound sys B : ℕ) / Fintype.card K
  else 0

/-- **The round errors of the pinned state function**: the pinned lookup rounds, then the
Johnson errors of a shard (`roundErrJ`) shifted by one round. -/
noncomputable def roundErrP [Fintype K] (L : ℕ) (εpcs : ℝ) (i : ℕ) : ℝ :=
  pinPrefixErr sys B (K := K) L i + roundErrJ M sys L εpcs (i - 1)

variable {M sys V θ B}

theorem sdoomedPinnedL_nilWith {qlog : Circuit F → ℕ}
    {Pd : PinPcsState M sys fslots slots width} :
    sdoomedPinnedLWith qlog M sys V θ B Pd [] [] :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ h => absurd h (by simp [shiftP])⟩

theorem sdoomedPinnedL_nil {Pd : PinPcsState M sys fslots slots width} :
    sdoomedPinnedL M sys V θ B Pd [] [] :=
  sdoomedPinnedL_nilWith (qlog := Stark.quotientLog) ..

omit [Inhabited D] [DecidableEq D] in
private theorem fractionLE_pinPrefixDoomed [Fintype K] (hfpos : 0 < fslots) {L : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : PinPrefixDoomed M sys V θ B msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ PinPrefixDoomed M sys V θ B (msgs ++ [m]) (chals ++ [c]))
      (pinPrefixErr sys B (K := K) L msgs.length) := by
  unfold pinPrefixErr
  split_ifs with h0 h1 h2
  · obtain rfl : msgs = [] := List.eq_nil_of_length_eq_zero h0
    obtain rfl : chals = [] := List.eq_nil_of_length_eq_zero (hlen.trans h0)
    have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
        ((L.choose 2 * B.rows : ℕ) / Fintype.card K) :=
      FractionLE.false.mono_right (by positivity)
    have hraw : rawAt ([] ++ [m]) 0 = m.1 := rfl
    rcases hdec : V.dec0 m.1 with _ | pre
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
    by_cases hpre : PreOk sys B pre
    swap
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' hpre' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
      exact absurd hpre' hpre
    by_cases hrows : RowBudgetOk sys B pre
    swap
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ hrows' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
      exact absurd hrows' hrows
    by_cases htwo : ∀ q ∈ shardPairs pre,
        q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)
    swap
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ _ htwo' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
      exact absurd htwo' htwo
    refine (fractionLE_tensorField hfpos (fractionLE_pinnedDoomed_zero (M := M)
      (M.baseRows m.2) hrows hθ0 hθ1 hgap hL htwo
      (batchPinVals M (pinsOf sys pre (rawAt [m] 1))))).mono_left fun c hc => ?_
    by_contra hno
    refine hc fun pre' hdec' _ _ _ => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    exact hno
  · have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
    have hcom : comAt (msgs ++ [m]) 0 = comAt msgs 0 := comAt_append_of_ltT m (by omega)
    obtain ⟨c0, rfl⟩ : ∃ c0, chals = [c0] := by
      match chals, hlen.trans h1 with
      | [c0], _ => exact ⟨c0, rfl⟩
    have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
        ((2 * rowItemBound B : ℕ) / Fintype.card K) :=
      FractionLE.false.mono_right (by positivity)
    rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
    by_cases hpre : PreOk sys B pre
    swap
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' hpre' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
      exact absurd hpre' hpre
    by_cases hrows : RowBudgetOk sys B pre
    swap
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ hrows' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
      exact absurd hrows' hrows
    by_cases htwo : ∀ q ∈ shardPairs pre,
        q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)
    swap
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ _ htwo' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
      exact absurd htwo' htwo
    have hz : PinnedDoomed M sys (M.baseRows (comAt msgs 0)) θ pre
        (batchPinVals M (pinsOf sys pre (rawAt (msgs ++ [m]) 1))) [c0.field] :=
      hd pre hdec hpre hrows htwo
    refine (fractionLE_tensorField hfpos
      (fractionLE_pinnedDoomed_one_bounds hpre hrows hz)).mono_left fun c hc => ?_
    by_contra hno
    refine hc fun pre' hdec' _ _ _ => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    rw [hcom]
    exact hno
  · have hraw : rawAt (msgs ++ [m]) 0 = rawAt msgs 0 := rawAt_append_of_ltT m (by omega)
    have hcom : comAt (msgs ++ [m]) 0 = comAt msgs 0 := comAt_append_of_ltT m (by omega)
    have hraw1 : rawAt (msgs ++ [m]) 1 = rawAt msgs 1 := rawAt_append_of_ltT m (by omega)
    obtain ⟨c0, c1, rfl⟩ : ∃ c0 c1, chals = [c0, c1] := by
      match chals, hlen.trans h2 with
      | [c0, c1], _ => exact ⟨c0, c1, rfl⟩
    have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False)
        ((2 * rowItemBound B * lenBound sys B : ℕ) / Fintype.card K) :=
      FractionLE.false.mono_right (by positivity)
    rcases hdec : V.dec0 (rawAt msgs 0) with _ | pre
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
    by_cases hpre : PreOk sys B pre
    swap
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' hpre' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
      exact absurd hpre' hpre
    by_cases hrows : RowBudgetOk sys B pre
    swap
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ hrows' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
      exact absurd hrows' hrows
    by_cases htwo : ∀ q ∈ shardPairs pre,
        q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F)
    swap
    · refine hnone.mono_left fun c hc => hc fun pre' hdec' _ _ htwo' => ?_
      rw [hraw, hdec] at hdec'; cases hdec'
      exact absurd htwo' htwo
    have hzb : PinnedDoomed M sys (M.baseRows (comAt msgs 0)) θ pre
        (batchPinVals M (pinsOf sys pre (rawAt msgs 1))) [c0.field, c1.field] :=
      hd pre hdec hpre hrows htwo
    refine (fractionLE_tensorField hfpos
      (fractionLE_pinnedDoomed_two_bounds hpre hrows hzb)).mono_left fun c hc => ?_
    by_contra hno
    refine hc fun pre' hdec' _ _ _ => ?_
    rw [hraw, hdec] at hdec'; cases hdec'
    rw [hcom, hraw1]
    exact hno
  · refine (FractionLE.false.mono_right le_rfl).mono_left fun c hc =>
      hc fun pre hdec hpre hrows htwo => ?_
    have h3 : 3 ≤ msgs.length := by omega
    rw [rawAt_append_of_ltT m (by omega)] at hdec
    rw [comAt_append_of_ltT m (by omega), rawAt_append_of_ltT m (by omega),
      List.take_append_of_le_length (by omega)]
    exact hd pre hdec hpre hrows htwo

/-- `fractionLE_sdoomedPinnedL`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem fractionLE_sdoomedPinnedLWith {qlog : Circuit F → ℕ}
    [Fintype K] {Pd : PinPcsState M sys fslots slots width} {L : ℕ}
    {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hstep : PinPcsStep Pd εpcs)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedPinnedLWith qlog M sys V θ B Pd msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedPinnedLWith qlog M sys V θ B Pd (msgs ++ [m]) (chals ++ [c]))
      (roundErrP M sys B L εpcs msgs.length) := by
  obtain ⟨hdP, hdS⟩ := hd
  have hfpos : 0 < fslots := lt_of_lt_of_le (by decide) hfslots
  have hS : FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedPinShardLWith qlog M sys Pd V θ B (rep M (tFieldAt (chals ++ [c]) 0))
          (rawAt (msgs ++ [m]) 1) (shiftP (msgs ++ [m])) ((chals ++ [c]).drop 1))
      (roundErrJ M sys L εpcs (msgs.length - 1)) := by
    by_cases h2 : 2 ≤ msgs.length
    · have hz : ∀ c : UTensorAns K fslots slots width,
          tFieldAt (chals ++ [c]) 0 = tFieldAt chals 0 := fun c =>
        tFieldAt_append_of_lt chals c (by omega)
      have hy : rawAt (msgs ++ [m]) 1 = rawAt msgs 1 := rawAt_append_of_ltT m (by omega)
      have hdrop : ∀ c : UTensorAns K fslots slots width,
          (chals ++ [c]).drop 1 = chals.drop 1 ++ [c] := fun c =>
        List.drop_append_of_le_length (by omega)
      have hlen' : (chals.drop 1).length = (shiftP msgs).length := by
        rw [List.length_drop, length_shiftP h2, hlen]
      have h := fractionLE_sdoomedPinShardLWith (qlog := qlog) (V := V) (B := B) (z0 := rep M (tFieldAt chals 0))
        (y := rawAt msgs 1) hεpcs hθ0 hθ1 hgap hL hfslots hstep hlen' m hdS
      rw [length_shiftP h2] at h
      refine h.mono_left fun c hc hgood => hc ?_
      rw [hz c, hy, shiftP_append h2, hdrop c]
      exact hgood
    · refine (FractionLE.false.mono_right ?_).mono_left fun c hc => hc ?_
      · unfold roundErrJ; split_ifs <;> positivity
      · refine fun _ _ _ h => absurd h ?_
        have := length_shiftP_le (msgs := msgs ++ [m]) (by simp; omega)
        omega
  exact ((fractionLE_pinPrefixDoomed hfpos hθ0 hθ1 hgap hL hlen m hdP).or hS).mono_left
    fun _ hc => not_and_or.mp hc

/-- **One round of the state function of the pinned batch verifier**, for a state `Pd` of the
opening protocol whose rounds have error `εpcs` (`PinPcsStep`). The error is `roundErrP`. -/
theorem fractionLE_sdoomedPinnedL [Fintype K] {Pd : PinPcsState M sys fslots slots width} {L : ℕ}
    {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hstep : PinPcsStep Pd εpcs)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : chals.length = msgs.length) (m : IMsg F EF D K)
    (hd : sdoomedPinnedL M sys V θ B Pd msgs chals) :
    FractionLE
      (fun c : UTensorAns K fslots slots width =>
        ¬ sdoomedPinnedL M sys V θ B Pd (msgs ++ [m]) (chals ++ [c]))
      (roundErrP M sys B L εpcs msgs.length) :=
  fractionLE_sdoomedPinnedLWith (qlog := Stark.quotientLog) (hεpcs := hεpcs) (hθ0 := hθ0)
    (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hfslots := hfslots) (hstep := hstep) (hlen := hlen)
    (m := m) (hd := hd) ..

variable [DecidableEq F] [DecidableEq EF]

/-- `prob_not_goodLogPinnedSponge_le`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem prob_not_goodLogPinnedSponge_leWith {qlog : Circuit F → ℕ}
    [Fintype K] [Fintype D] [Nonempty D] (s₀ : D)
    {Pd : PinPcsState M sys fslots slots width}
    (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedPinnedLWith qlog M sys V θ B Pd) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedPinnedLWith (qlog := qlog) hεpcs hθ0 hθ1 hgap hL hfslots hstep hlen m hd).mono_right
        (hε msgs.length))
    hc

/-- **Bad sponge logs for the state function of the pinned batch verifier**, for a state `Pd` of
the opening protocol whose rounds have error `εpcs`. -/
theorem prob_not_goodLogPinnedSponge_le [Fintype K] [Fintype D] [Nonempty D] (s₀ : D)
    {Pd : PinPcsState M sys fslots slots width}
    (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : defaultTensorChallengeCap ≤ fslots) (hstep : PinPcsStep Pd εpcs)
    (hε : ∀ i, roundErrP M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedPinnedL M sys V θ B Pd) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogPinnedSponge_leWith (qlog := Stark.quotientLog) (s₀ := s₀) (r := r)
    (hεpcs := hεpcs) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hfslots := hfslots)
    (hstep := hstep) (hε := hε) (h0 := h0) (hc := hc) ..

end StatePinnedFull

end Cryptix.CertiFRI.Exec.Stark
