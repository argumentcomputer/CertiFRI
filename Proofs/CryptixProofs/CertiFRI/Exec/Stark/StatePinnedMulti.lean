import CryptixProofs.CertiFRI.Exec.Stark.ShardGoodPinned

/-!
# The pinned batch verifier with variable-arity folding: the opening protocol

The pinned batch verifier with `multiArity` (`Cryptix/CertiFRI/Stark/Pinned.lean`,
`verifyBatchTensorMultiArityPinned`) checks the opening proof of a shard with the variable-arity
tensor verifier (`verifyClaimsFromTensorMultiArity`), with the schedule `scheduleOfShape` of the
pinned shape. Everything before the opening protocol is that of the binary verifier: the state
function of `Exec/Stark/StatePinned.lean` takes the state of the opening protocol as a parameter
(`PinPcsState`), and this file gives the variable-arity one (`pinPcsMulti`), as the multi-arity
layer without pinning (`Exec/MultiArity/StarkState.lean`, `Exec/MultiArity/StarkSoundness.lean`)
does for the binary layer without pinning.

## Contents

* `SupportedP.paramsMulti`, `pcsMsgPM`, `pcsTPM`, `PcsDoomedPM`, `pinPcsMulti`: the
  variable-arity opening protocol of the pinned shape read off a chain, and its state.
* `pinPcsStep_multi`: one round of it, from the multi-arity tensor PCS bound `RbrSound` at the
  pinned shape of every supported shard.
* `good_of_sdoomedPinShardLM`: an accepted transcript in the shard part of the pinned state has,
  for every active circuit, a tuple of its Johnson ball that takes the claimed values at `z0` and
  satisfies every constraint.
* `verifyClaimsFromTensorMultiArity_ufree`, `run_of_verifyClaimsFromTensorMultiArity`: an accepted
  variable-arity opening proof for any claims under `uChallengerTensor`, and its compiled run.
* `shard_goodPinnedMulti_of_doomedL`: the deterministic shard theorem under pinning, with
  variable-arity folding.
* `pinPcs`, `PinnedPcsRbr`, `pinPcsStep`: the state of the opening protocol, the PCS hypothesis
  and its round bound for either arity, selected by the flag `multiArity` of the verifier.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr
  OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D]

/-! ## The variable-arity opening protocol of the pinned shape -/

section ShardPinnedMulti

variable {fslots slots width : ℕ} {M : StarkModel F EF K} {sys : System F D}

/-- The variable-arity parameters of the opening protocol of a shard under pinning, with the
schedule of the pinned shape. -/
noncomputable def SupportedP.paramsMulti {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcap : 0 < sys.fri.maxLogArity) : Compiled.MultiParams K :=
  modelParamsMulti M.toFieldModel sys.fri (v.pshape M sys) (scheduleOfShape sys.fri (v.pshape M sys))
    (M.wellFormed sys.fri _ hs.two) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)

variable (M sys) in
/-- The tensor coordinate map of a shard under pinning, with variable-arity folding. -/
def pinTensorCoordMulti {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcap : 0 < sys.fri.maxLogArity) :
    ∀ j, Fin ((hs.paramsMulti hcap).numClaims j) →
      Fin (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys)) ×
        Fin (maxWidth (v.pshape M sys)) :=
  tensorCoordMulti sys.fri (v.pshape M sys) (scheduleOfShape sys.fri (v.pshape M sys))

variable (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))

/-- The message of round `k` of the variable-arity opening protocol of a shard under pinning,
read off a chain with the rounds of a shard at the indices of the batch verifier without
pinning. -/
noncomputable def pcsMsgPM (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcap : 0 < sys.fri.maxLogArity) : ℕ → PcsRbr.Msg K (hs.paramsMulti hcap).numClaims
  | 0 => (hs.paramsMulti hcap).read 0
      (viewMulti M.toFieldModel sys.fri (v.pshape M sys) (scheduleOfShape sys.fri (v.pshape M sys))
        (firstMessage (v.commitments sys) (shapePointsP (F := F) (v.pshape M sys) (rep M v.ζ) z0)
          (valuesOf msgs)))
      (M.baseRows (comOf sys v msgs))
  | k + 1 => (hs.paramsMulti hcap).read (k + 1)
      (viewMulti M.toFieldModel sys.fri (v.pshape M sys) (scheduleOfShape sys.fri (v.pshape M sys))
        (rawAt msgs (4 + (k + 1))))
      (comAt msgs (4 + (k + 1)))

/-- The first `j` rounds of the variable-arity opening protocol of a shard under pinning. -/
noncomputable def pcsTPM (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcap : 0 < sys.fri.maxLogArity) :
    (j : ℕ) → Transcript (PcsRbr.Msg K (hs.paramsMulti hcap).numClaims)
      (GrindChal (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
        (ChalTensorMulti (hs.paramsMulti hcap).ldt (maxWidth (v.pshape M sys))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys))
          (hs.paramsMulti hcap).queries)) j
  | 0 => .nil
  | j + 1 => (pcsTPM z0 hs hcap j).snoc (pcsMsgPM msgs z0 hs hcap j)
      (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.pshape M sys))
        (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys))
        (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys))) j (tAnsAt chals (4 + j)))

/-- The variable-arity opening protocol of a shard under pinning is in its doomed state at
agreement `θ`. -/
def PcsDoomedPM (θ : ℝ) (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcap : 0 < sys.fri.maxLogArity) : Prop :=
  grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
    (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries)
    (min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2))
    (pcsTPM msgs chals z0 hs hcap (min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2)))

variable (M sys) in
/-- The state of the variable-arity opening protocol of the pinned shape at agreement `θ`. It is
stated for every proof of `0 < sys.fri.maxLogArity`, so that it needs none as an argument; any two
such proofs are equal. -/
def pinPcsMulti (θ : ℝ) : PinPcsState M sys fslots slots width :=
  fun z0 _ hs msgs chals => ∀ hcap : 0 < sys.fri.maxLogArity, PcsDoomedPM msgs chals θ z0 hs hcap

variable {msgs chals}

theorem pcsMsgPM_append (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcap : 0 < sys.fri.maxLogArity) (m : IMsg F EF D K) {k : ℕ} (hk : 4 + k < msgs.length) :
    pcsMsgPM (msgs ++ [m]) z0 hs hcap k = pcsMsgPM msgs z0 hs hcap k := by
  rcases k with _ | k
  · simp only [pcsMsgPM, valuesOf_appendT (show 5 ≤ msgs.length by omega) m,
      comOf_appendT sys v (show 4 ≤ msgs.length by omega) m]
  · simp only [pcsMsgPM, rawAt_append_of_ltT m hk, comAt_append_of_ltT m hk]

theorem pcsTPM_append (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcap : 0 < sys.fri.maxLogArity) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width) :
    ∀ j, 4 + j ≤ msgs.length → 4 + j ≤ chals.length →
      pcsTPM (msgs ++ [m]) (chals ++ [c]) z0 hs hcap j = pcsTPM msgs chals z0 hs hcap j
  | 0, _, _ => rfl
  | j + 1, hm, hc => by
    simp only [pcsTPM, pcsTPM_append z0 hs hcap m c j (by omega) (by omega),
      pcsMsgPM_append z0 hs hcap m (show 4 + j < msgs.length by omega),
      tAnsAt_append_of_lt chals c (show 4 + j < chals.length by omega)]

theorem pcsTPM_append_succ (z0 : EF) {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcap : 0 < sys.fri.maxLogArity) (m : IMsg F EF D K) (c : UTensorAns K fslots slots width)
    {j : ℕ} (hm : msgs.length = 4 + j) (hc : chals.length = 4 + j) :
    pcsTPM (msgs ++ [m]) (chals ++ [c]) z0 hs hcap (j + 1) =
      (pcsTPM msgs chals z0 hs hcap j).snoc (pcsMsgPM (msgs ++ [m]) z0 hs hcap j)
        (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.pshape M sys))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys))
          (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys))) j c) := by
  have hans : tAnsAt (chals ++ [c]) (4 + j) = c := by
    have h := tAnsAt_append_length chals c; rwa [hc] at h
  simp only [pcsTPM, pcsTPM_append (msgs := msgs) (chals := chals) z0 hs hcap m c j
    (by omega) (by omega), hans]

theorem pcsDoomedPM_iff {θ : ℝ} {z0 : EF} {v : ShardView F EF D K} {hs : SupportedP M sys v}
    {hcap : 0 < sys.fri.maxLogArity} {n : ℕ}
    (hn : min (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2) = n) :
    PcsDoomedPM msgs chals θ z0 hs hcap ↔
      grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries) n
        (pcsTPM msgs chals z0 hs hcap n) := by
  subst hn; rfl

/-- **One round of the state of the variable-arity opening protocol of the pinned shape**, from
the multi-arity tensor PCS bound `RbrSound` at the pinned shape of every supported shard. -/
theorem pinPcsStep_multi [Fintype K] (hcap : 0 < sys.fri.maxLogArity) {θ εpcs : ℝ}
    (hεpcs : 0 ≤ εpcs) (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedP M sys v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs) :
    PinPcsStep (pinPcsMulti (fslots := fslots) (slots := slots) (width := width) M sys θ)
      εpcs := by
  intro z0 v hs msgs chals m hm hc hprev
  have hnone : FractionLE (fun _ : UTensorAns K fslots slots width => False) εpcs :=
    FractionLE.false.mono_right hεpcs
  have hlen : (msgs ++ [m]).length = msgs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  suffices h : FractionLE (fun c : UTensorAns K fslots slots width =>
      ¬ PcsDoomedPM (msgs ++ [m]) (chals ++ [c]) θ z0 hs hcap) εpcs from
    h.mono_left fun c hc' hgd => hc' fun _ => hgd
  rcases Nat.lt_or_ge (msgs.length - 4) ((hs.paramsMulti hcap).rounds + 2) with hj | hj
  · obtain ⟨j, hj'⟩ : ∃ j, msgs.length = 4 + j := ⟨msgs.length - 4, by omega⟩
    have hdoom : grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
        (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
          (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries) j
        (pcsTPM msgs chals z0 hs hcap j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact grindDoomed_nil (doomedTensorMulti_zero _ _ _ _ _ _)
      · exact (pcsDoomedPM_iff (by omega)).mp (hprev (by omega) hcap)
    have hbits : powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)) j ≤ width := by
      unfold powBitsMulti; split_ifs <;> omega
    have hfslots_v : tensorNumChallenges (maxWidth (v.pshape M sys)) +
        tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys)) ≤ fslots :=
      hs.cap.trans hfslots
    have hfpos : 0 < fslots := lt_of_lt_of_le (by decide) hfslots
    have hbound := fractionLE_pcsChalTensorMulti (fslots := fslots) (slots := slots)
      (width := width) (hs.paramsMulti hcap) (maxWidth (v.pshape M sys))
      (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys))
      (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys))) j hfslots_v hfpos hslots
      hbits (hs.two.trans hwidth)
      (hpcs v hs j (by omega) (pcsTPM msgs chals z0 hs hcap j) (pcsMsgPM (msgs ++ [m]) z0 hs hcap j)
        hdoom)
    refine hbound.mono_left fun c hc' hgd => hc' ?_
    refine (pcsDoomedPM_iff (n := j + 1) (by omega)).mpr ?_
    rw [pcsTPM_append_succ z0 hs hcap m c hj' (hc.trans hj')]
    exact hgd
  · refine hnone.mono_left fun c hc' => hc' ?_
    refine (pcsDoomedPM_iff (n := (hs.paramsMulti hcap).rounds + 2) (by omega)).mpr ?_
    rw [pcsTPM_append z0 hs hcap m c ((hs.paramsMulti hcap).rounds + 2) (by omega) (by omega)]
    exact (pcsDoomedPM_iff (by omega)).mp (hprev (by omega) hcap)

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] in
/-- The pinned shape of a proof with an active circuit has a matrix. -/
theorem starkShapePinned_flatten_ne_nil (sys : System F D) (d : ℕ) {active : Array Bool}
    (hne : ¬ (activeIndices active).isEmpty) (logDegrees : Array ℕ) :
    (starkShapePinned sys d active logDegrees).flatten ≠ [] := by
  intro h0
  have h := congrArg List.flatten (forget_starkShapePinned sys d active logDegrees)
  rw [← List.map_flatten, ← List.map_flatten, h0, List.map_nil] at h
  exact starkShape_flatten_ne_nil sys d hne logDegrees (List.map_eq_nil_iff.mp h.symm)

private theorem claimsFailMulti_pcsMsgPMWith {qlog : Circuit F → ℕ}
    (hcap : 0 < sys.fri.maxLogArity) {θ : ℝ} {z0 : EF}
    (hfixed : sys.FixedOk) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {pins : Array (Array EF)} {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcheck : v.CheckPWith qlog M sys z0 pins (valuesOf msgs))
    (hZF : v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))) (hoff : v.Off M sys) :
    ClaimsFailMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift θ
      (pcsMsgPM msgs z0 hs hcap 0).claims := by
  have hbin := claimsFail_firstMessagePWith (qlog := qlog) hfixed hθρ hθ1 hs hcheck hZF hoff
  obtain ⟨proof, hact, -, -, -, -, hlog, hshape, -⟩ := hcheck
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hfl_ne : (v.pshape M sys).flatten ≠ [] := by
    have h := starkShapePinned_flatten_ne_nil sys M.extData.d hact_ne proof.logDegrees
    unfold ShardView.pshape
    rwa [hact, hlog] at h
  have hvalid : scheduleValid sys.fri (v.pshape M sys)
      (scheduleOfShape sys.fri (v.pshape M sys)) = true :=
    scheduleValid_scheduleOfShape hcap hfl_ne hs.final
  exact claimsFailMulti_of_claimsFail M.toFieldModel sys.fri (v.pshape M sys)
    (scheduleOfShape sys.fri (v.pshape M sys)) (M.wellFormed sys.fri _ hs.two) hvalid _ _
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap) hbin

private theorem claimsFailMulti_pcsMsgPM (hcap : 0 < sys.fri.maxLogArity) {θ : ℝ} {z0 : EF}
    (hfixed : sys.FixedOk) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {pins : Array (Array EF)} {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcheck : v.CheckP M sys z0 pins (valuesOf msgs))
    (hZF : v.ZFailP M sys θ z0 pins (M.baseRows (comOf sys v msgs))) (hoff : v.Off M sys) :
    ClaimsFailMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift θ
      (pcsMsgPM msgs z0 hs hcap 0).claims :=
  claimsFailMulti_pcsMsgPMWith (qlog := Stark.quotientLog) (hcap := hcap) (hfixed := hfixed)
    (hθρ := hθρ) (hθ1 := hθ1) (hs := hs) (hcheck := hcheck) (hZF := hZF) (hoff := hoff) ..

theorem claimsOf_ungrind_pcsTPM {z0 : EF} {v : ShardView F EF D K} (hs : SupportedP M sys v)
    (hcap : 0 < sys.fri.maxLogArity) :
    ∀ j, claimsOf (ungrind (pcsTPM msgs chals z0 hs hcap (j + 1))) =
      (pcsMsgPM msgs z0 hs hcap 0).claims
  | 0 => rfl
  | j + 1 => claimsOf_ungrind_pcsTPM hs hcap j

/-- `good_of_sdoomedPinShardLM`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem good_of_sdoomedPinShardLMWith {qlog : Circuit F → ℕ}
    (hcap : 0 < sys.fri.maxLogArity) {V : Variant F EF D}
    {θ : ℝ} {B : Bounds} {z0 : EF} {y : RawMsg F EF D} (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (hd : sdoomedPinShardLWith qlog M sys (pinPcsMulti M sys θ) V θ B z0 y msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedP M sys (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + ((hs.paramsMulti hcap).rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).CheckPWith qlog M sys z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[]) (valuesOf msgs))
    (hpow : PowPasses (pcsTPM msgs chals z0 hs hcap ((hs.paramsMulti hcap).rounds + 2)))
    (hacc : AcceptsTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (pinTensorCoordMulti M sys hs hcap)
      (ungrind (pcsTPM msgs chals z0 hs hcap ((hs.paramsMulti hcap).rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).CFailP M sys θ z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[])
      (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) := by
  intro hCF
  obtain ⟨hZF, hP⟩ := pcsDoomed_of_sdoomedPinShardLWith (qlog := qlog) hd hdec hpre hhdr hs (by omega) hcheck hCF
  have hgd := (pcsDoomedPM_iff (n := (hs.paramsMulti hcap).rounds + 2) (by omega)).mp (hP hcap)
  have hfail : ClaimsFailMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift θ
      (claimsOf (ungrind (pcsTPM msgs chals z0 hs hcap ((hs.paramsMulti hcap).rounds + 2)))) := by
    rw [claimsOf_ungrind_pcsTPM hs hcap ((hs.paramsMulti hcap).rounds + 1)]
    exact claimsFailMulti_pcsMsgPMWith (qlog := qlog) hcap hfixed hθρ hθ1 hs hcheck hZF.1 hZF.2
  exact not_grindDoomedTensorMulti_of_accepts _ hpow hfail hacc hgd

/-- **An accepted transcript in the shard part of the pinned state, with the variable-arity
opening protocol, has, for every active circuit, a tuple of its Johnson ball that takes the
claimed values at `z0` and satisfies every constraint.** -/
theorem good_of_sdoomedPinShardLM (hcap : 0 < sys.fri.maxLogArity) {V : Variant F EF D}
    {θ : ℝ} {B : Bounds} {z0 : EF} {y : RawMsg F EF D} (hfixed : sys.FixedOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (hd : sdoomedPinShardL M sys (pinPcsMulti M sys θ) V θ B z0 y msgs chals)
    {pre : BatchPreamble F D} (hdec : V.dec0 (rawAt msgs 0) = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D} (hhdr : pre.headers[V.shard (rawAt msgs 2)]? = some hdr)
    (hs : SupportedP M sys (tViewOf M msgs chals hdr))
    (hlen : msgs.length = 4 + ((hs.paramsMulti hcap).rounds + 2))
    (hcheck : (tViewOf M msgs chals hdr).CheckP M sys z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[]) (valuesOf msgs))
    (hpow : PowPasses (pcsTPM msgs chals z0 hs hcap ((hs.paramsMulti hcap).rounds + 2)))
    (hacc : AcceptsTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (pinTensorCoordMulti M sys hs hcap)
      (ungrind (pcsTPM msgs chals z0 hs hcap ((hs.paramsMulti hcap).rounds + 2)))) :
    ¬ (tViewOf M msgs chals hdr).CFailP M sys θ z0
      ((pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[])
      (M.baseRows (comOf sys (tViewOf M msgs chals hdr) msgs)) :=
  good_of_sdoomedPinShardLMWith (qlog := Stark.quotientLog) (hcap := hcap) (hfixed := hfixed)
    (hθρ := hθρ) (hθ1 := hθ1) (hd := hd) (hdec := hdec) (hpre := hpre) (hhdr := hhdr) (hs := hs)
    (hlen := hlen) (hcheck := hcheck) (hpow := hpow) (hacc := hacc)

end ShardPinnedMulti

/-! ## An accepted variable-arity opening proof under the idealised challenger -/

section PcsMulti

variable [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ} (M : StarkModel F EF K)
  (f : ∀ x : FSQuery (RawMsg F EF D) (UTensorChal K fslots slots width) (HashQuery K D),
    MerkleAnswer (RawMsg F EF D) (UTensorChal K fslots slots width) K D x)

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **An accepted variable-arity opening proof for any claims, under `uChallengerTensor`.** The
challenger is squeezed in round `j`; the claimed values are the message of round `j + 1`, the
commitments of the folding rounds of the schedule of the claims and the final polynomial those of
the rounds after it. Then the claims pass the shape checks and the tensor checks for the
challenges of the chain. -/
theorem verifyClaimsFromTensorMultiArity_ufree (inputMmcs : Mmcs F D) (friMmcs : Mmcs EF D)
    (params : FriParams) (claims : Array (CommitmentOpening EF D))
    (proof : FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof)
    {ms : ℕ → RawMsg F EF D} {s : UStateTensor F EF D} {j nf nb : ℕ}
    (hs : UAtTensor ms s j (ms j) true nf nb)
    (hne : (claimValues claims).toList.map (Observation.ext (F := F) (D := D)) ≠ [])
    (hpos : 0 < tensorNumChallenges (maxWidth (claimShape claims)) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (hV : ms (j + 1) = (claimValues claims).toList.map .ext)
    (hC : ∀ i < (scheduleOfShape params (claimShape claims)).length,
      ms (j + 1 + 1 + i) = .digest (proof.commitPhaseCommits.getD i default) ::
        (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD i 0)]))
    (hF : ms (j + 1 + 1 + (scheduleOfShape params (claimShape claims)).length) =
      finalMessageMulti (scheduleOfShape params (claimShape claims)) proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (h : verifyClaimsFromTensorMultiArity inputMmcs friMmcs (uChallengerTensor f M.toFieldModel) s
      params claims proof = true) :
    let sh := claimShape claims
    let arities := scheduleOfShape params sh
    widthsUniform claims = true ∧
      Fri.shapeOkMultiArity arities params sh (claims.map (·.commitment)) (claimPoints claims)
        (claimValues claims) proof = true ∧
      ∃ ch : TensorChallenges EF,
        ch = transcriptFromTensorMulti (uChallengerTensor f M.toFieldModel) s params sh arities
          (claimValues claims) proof ∧
        verifyWithTensorMulti inputMmcs friMmcs params sh arities (claims.map (·.commitment))
          (claimPoints claims) (claimValues claims) proof ch = true ∧
        ch.schedule.colChallenges =
          ((List.range (tensorNumChallenges (maxWidth sh))).map fun k =>
            Function.surjInv M.surj ((answer f ms (j + 1)).fieldAt k)).toArray ∧
        ch.schedule.openChallenges =
          ((List.range (tensorNumChallenges (maxOpeningsPerHeight params.logBlowup sh))).map
            fun k => Function.surjInv M.surj ((answer f ms (j + 1)).fieldAt
              (tensorNumChallenges (maxWidth sh) + k))).toArray ∧
        ch.schedule.colWeights = tensorWeights ch.schedule.colChallenges (maxWidth sh) ∧
        ch.schedule.openWeights = tensorWeights ch.schedule.openChallenges
          (maxOpeningsPerHeight params.logBlowup sh) ∧
        ch.betas = ((List.range arities.length).map fun i =>
          Function.surjInv M.surj (answer f ms (j + 1 + 1 + i)).field).toArray ∧
        (ch.powOk = true →
          (params.commitPowBits ≠ 0 → ∀ i < arities.length,
            (answer f ms (j + 1 + 1 + i)).bits 0 params.commitPowBits = 0) ∧
          (params.queryPowBits ≠ 0 →
            (answer f ms (j + 1 + 1 + arities.length)).bits 0 params.queryPowBits = 0)) ∧
        ch.indices = ((List.range params.numQueries).map fun t =>
          (answer f ms (j + 1 + 1 + arities.length)).bits
            (t + if params.queryPowBits = 0 then 0 else 1)
            (logMaxHeight params.logBlowup sh)).toArray := by
  rw [verifyClaimsFromTensorMultiArity, Bool.and_eq_true] at h
  obtain ⟨hu, hvf⟩ := h
  rw [verifyFromTensorMultiArity, verifyFromTensorWithSchedule, Bool.and_eq_true] at hvf
  obtain ⟨hsh, hw⟩ := hvf
  have a4 := hs.observeAll_next f M.toFieldModel hne
  have a4' : UAtTensor ms _ (j + 1) (ms (j + 1)) false 0 0 :=
    ⟨a4.round, a4.hist, a4.cur.trans hV.symm, a4.squeezed, a4.nfields, a4.nbits⟩
  have hfinal : proof.finalPoly.size ≠ 0 := by
    have hsh' := hsh
    simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, beq_iff_eq] at hsh'
    rw [hsh'.1.1.2]
    exact (Nat.two_pow_pos _).ne'
  obtain ⟨tcol, topen, tcolW, topenW, tβ, tpow, tidx⟩ :=
    transcriptTailTensorMulti_ufreeTensor f M.toFieldModel params (claimShape claims)
      (scheduleOfShape params (claimShape claims)) proof (j + 1) a4' hpos hC hF hfinal
  exact ⟨hu, hsh, _, rfl, hw, tcol, topen, tcolW, topenW, tβ, tpow, tidx⟩

omit [DecidableEq F] [DecidableEq EF] in
/-- **The compiled run of an accepted variable-arity opening proof** with Merkle paths, for any
claims, under `uChallengerTensor`: the first domain exists in the field, no column is shorter than
the final height, the compiled variable-arity tensor verifier accepts with the challenges of the
chain, and the proof-of-work bits of the chain are zero. -/
theorem run_of_verifyClaimsFromTensorMultiArity (params : FriParams)
    (hcap : 0 < params.maxLogArity) (claims : Array (CommitmentOpening EF D))
    (proof : FriProof F EF D (Array (List D)) (Array (List D))) {shape : ClaimShape}
    (hsh : claimShape claims = shape)
    {ms : ℕ → RawMsg F EF D} {s : UStateTensor F EF D} {j nf nb : ℕ}
    (hs : UAtTensor ms s j (ms j) true nf nb)
    (hne : (claimValues claims).toList.map (Observation.ext (F := F) (D := D)) ≠ [])
    (hpos : 0 < tensorNumChallenges (maxWidth (claimShape claims)) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (hV : ms (j + 1) = (claimValues claims).toList.map .ext)
    (hC : ∀ i < (scheduleOfShape params (claimShape claims)).length,
      ms (j + 1 + 1 + i) = .digest (proof.commitPhaseCommits.getD i default) ::
        (if params.commitPowBits = 0 then [] else [.base (proof.commitPowWitnesses.getD i 0)]))
    (hF : ms (j + 1 + 1 + (scheduleOfShape params (claimShape claims)).length) =
      finalMessageMulti (scheduleOfShape params (claimShape claims)) proof.finalPoly ++
        (if params.queryPowBits = 0 then [] else [.base proof.queryPowWitness]))
    (h : verifyClaimsFromTensorMultiArity (merkleMmcs (inputHasher M.toFieldModel (hasherOf f)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf f))) (uChallengerTensor f M.toFieldModel) s
      params claims proof = true) :
    let arities := scheduleOfShape params shape
    ∃ htwo : logMaxHeight params.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F),
      (∀ m ∈ shape.flatten, params.logFinalHeight ≤ m.logDegree + params.logBlowup) ∧
      ((modelParamsMulti M.toFieldModel params shape arities (M.wellFormed params shape htwo)
          (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)).verifyWithTensor
        (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
        (tensorCoordMulti params shape arities)
        (modelProofMulti M.toFieldModel params shape proof)
        (fun i => viewMulti M.toFieldModel params shape arities (messagesMulti params arities
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof i))
        (tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight params.logBlowup shape)
          (answer f ms (j + 1)))
        (fun i => if i < arities.length then (answer f ms (j + 1 + 1 + i)).field else 0)
        (fun k => (answer f ms (j + 1 + 1 + arities.length)).bits
          (k.val + if params.queryPowBits = 0 then 0 else 1)
          (logMaxHeight params.logBlowup shape))).run f = true ∧
      (params.commitPowBits ≠ 0 → ∀ i < arities.length,
        (answer f ms (j + 1 + 1 + i)).bits 0 params.commitPowBits = 0) ∧
      (params.queryPowBits ≠ 0 →
        (answer f ms (j + 1 + 1 + arities.length)).bits 0 params.queryPowBits = 0) := by
  obtain ⟨-, hfs, ch, -, hw, hcol, hopen, hcolW, hopenW, hβ, hpow, hidx⟩ :=
    verifyClaimsFromTensorMultiArity_ufree M f (merkleMmcs (inputHasher M.toFieldModel (hasherOf f)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf f))) params claims proof hs hne hpos hV hC hF h
  subst hsh
  obtain ⟨htwo, hfinal⟩ : logMaxHeight params.logBlowup (claimShape claims) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      ∀ m ∈ (claimShape claims).flatten, params.logFinalHeight ≤ m.logDegree + params.logBlowup := by
    have h := hfs
    simp only [Fri.shapeOkMultiArity, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.2, fun m hm => (h.1.1.1.1.1.1.1.1.1.1.1.1.2 m hm).2⟩
  have hcolSz : ch.schedule.colChallenges.size = tensorNumChallenges (maxWidth (claimShape claims)) := by
    rw [hcol, List.size_toArray, List.length_map, List.length_range]
  have hopenSz : ch.schedule.openChallenges.size =
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)) := by
    rw [hopen, List.size_toArray, List.length_map, List.length_range]
  obtain ⟨hpowOk, hmc⟩ := modelChecksTensorMulti_of_verifyWithTensorMulti_exec M.toFieldModel
    params (claimShape claims) (scheduleOfShape params (claimShape claims))
    (M.wellFormed params (claimShape claims) htwo) (scheduleOfShape_pos hcap)
    (scheduleOfShape_sum_le hcap) f hfs hcolSz hopenSz hcolW hopenW hw
  refine ⟨htwo, hfinal, ?_, (hpow hpowOk).1, (hpow hpowOk).2⟩
  refine Eq.trans (congrArg (OracleComp.run f) ?_)
    (((modelParamsMulti M.toFieldModel params (claimShape claims)
      (scheduleOfShape params (claimShape claims)) _ _ _).run_verifyWithTensor _ _ _ f _ _ _ _
        _).trans hmc)
  congr 1
  · refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · dsimp only [tensorChalOfAns]
      rw [hcol, Transcript.getD_map_range, ite_eq_left b.isLt, Function.surjInv_eq M.surj]
    · dsimp only [tensorChalOfAns]
      rw [hopen, Transcript.getD_map_range, ite_eq_left b.isLt, Function.surjInv_eq M.surj]
  · funext i
    rw [hβ, Transcript.getD_map_range, apply_ite M.ext.toModel, M.ext.map_zero,
      Function.surjInv_eq M.surj]
  · funext k
    rw [hidx, Transcript.getD_map_range,
      ite_eq_left (show k.val < params.numQueries from k.isLt)]

end PcsMulti

/-! ## The variable-arity opening protocol of a pinned chain -/

section OpeningPinnedMulti

variable [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}
  {M : StarkModel F EF K} {sys : System F D} {msgs : List (IMsg F EF D K)}
  {chals : List (UTensorAns K fslots slots width)} {v : ShardView F EF D K} {z0 : EF}

omit [DecidableEq F] [DecidableEq EF] in
theorem ungrind_pcsTPM (hs : SupportedP M sys v) (hcap : 0 < sys.fri.maxLogArity) (j : ℕ) :
    ungrind (pcsTPM msgs chals z0 hs hcap j) =
      mkTTM (pcsMsgPM msgs z0 hs hcap) (fun i =>
        (pcsChalTensorMulti (hs.paramsMulti hcap) (maxWidth (v.pshape M sys))
          (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys))
          (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys))) i
          (tAnsAt chals (4 + i))).2) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pcsTPM, PcsRbr.ungrind_snoc, ih, mkTTM]

omit [DecidableEq F] [DecidableEq EF] in
theorem powPasses_pcsTPM (hs : SupportedP M sys v) (hcap : 0 < sys.fri.maxLogArity) (j : ℕ) :
    PowPasses (pcsTPM msgs chals z0 hs hcap j) ↔
      ∀ i < j, (tAnsAt chals (4 + i)).bits 0
        (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)) i) = 0 := by
  induction j with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => trivial⟩
  | succ j ih =>
    rw [pcsTPM, PcsRbr.powPasses_snoc, ih]
    constructor
    · rintro ⟨h, hj⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h i hi
      · exact hj
    · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)⟩

omit [DecidableEq F] [DecidableEq EF] in
/-- The variable-arity opening protocol of a pinned chain accepts when the compiled tensor
verifier, run on the messages and challenges of the chain, accepts in a log without collision
whose committed rows are those the chain reads. -/
theorem accepts_pcsTPM (hs : SupportedP M sys v) (hcap : 0 < sys.fri.maxLogArity)
    {Mq : Type} {Cq : ℕ → Type} [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {pf : Compiled.MultiProof K D (hs.paramsMulti hcap).batches (hs.paramsMulti hcap).queries}
    {l' l₁ : Log (MerkleAnswer Mq Cq K D)} (pm : ℕ → RawMsg F EF D)
    (ans : ℕ → UTensorAns K fslots slots width)
    (hans : ∀ j < 4 + ((hs.paramsMulti hcap).rounds + 2), tAnsAt chals j = ans j)
    (hmin : ∀ j, pm (min j ((hs.paramsMulti hcap).rounds + 1)) = pm j)
    (h0 : pm 0 = firstMessage (v.commitments sys)
      (shapePointsP (F := F) (v.pshape M sys) (rep M v.ζ) z0) (valuesOf msgs))
    (hraw : ∀ k ≤ (hs.paramsMulti hcap).rounds, rawAt msgs (4 + (k + 1)) = pm (k + 1))
    (hrun : Outcome ((hs.paramsMulti hcap).verifyWithTensor (M' := Mq) (C := Cq)
      (maxWidth (v.pshape M sys)) (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys))
      (pinTensorCoordMulti M sys hs hcap) pf
      (fun j => viewMulti M.toFieldModel sys.fri (v.pshape M sys)
        (scheduleOfShape sys.fri (v.pshape M sys)) (pm j))
      (tensorChalOfAns (maxWidth (v.pshape M sys))
        (maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys)) (ans 4))
      (fun i => if i < (hs.paramsMulti hcap).rounds then (ans (5 + i)).field else 0)
      (fun k => (ans (5 + (hs.paramsMulti hcap).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (hs.paramsMulti hcap).n)) l' true l₁)
    (hl : ¬ LogCollision hashObs l₁)
    (hc : ∀ (b : Fin (hs.paramsMulti hcap).batches) (k : Fin (hs.paramsMulti hcap).queries)
        (mi : ℕ) (d : Dimensions), ((hs.paramsMulti hcap).dims b)[mi]? = some d →
      M.baseRows (comOf sys v msgs)
          ((viewMulti M.toFieldModel sys.fri (v.pshape M sys)
            (scheduleOfShape sys.fri (v.pshape M sys)) (pm 0)).inputRoots b)
          ((hs.paramsMulti hcap).dims b) mi
          ((ans (5 + (hs.paramsMulti hcap).rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (hs.paramsMulti hcap).n >>>
              ((hs.paramsMulti hcap).n - d.logHeight)) =
        committedRow l₁ ((viewMulti M.toFieldModel sys.fri (v.pshape M sys)
            (scheduleOfShape sys.fri (v.pshape M sys)) (pm 0)).inputRoots b)
          ((hs.paramsMulti hcap).dims b) mi
          ((ans (5 + (hs.paramsMulti hcap).rounds)).bits
            (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (hs.paramsMulti hcap).n >>>
              ((hs.paramsMulti hcap).n - d.logHeight)))
    (hw : ∀ k < (hs.paramsMulti hcap).rounds,
      comAt msgs (4 + (k + 1))
          (viewMulti M.toFieldModel sys.fri (v.pshape M sys)
            (scheduleOfShape sys.fri (v.pshape M sys)) (pm (k + 1))).commitRoot =
        committedRow l₁ (viewMulti M.toFieldModel sys.fri (v.pshape M sys)
          (scheduleOfShape sys.fri (v.pshape M sys)) (pm (k + 1))).commitRoot) :
    AcceptsTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
      (pinTensorCoordMulti M sys hs hcap)
      (ungrind (pcsTPM msgs chals z0 hs hcap ((hs.paramsMulti hcap).rounds + 2))) := by
  let P := hs.paramsMulti hcap
  have hP_rounds : P.rounds = (hs.paramsMulti hcap).rounds := rfl
  let arities := scheduleOfShape sys.fri (v.pshape M sys)
  let W := maxWidth (v.pshape M sys)
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup (v.pshape M sys)
  have hr : tensorOfMulti (mkTTM pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2)) = tensorChalOfAns W Mopen (ans 4) := by
    rw [tensorOfMulti_mkTTM, tensor_pcsChalTensorMulti _ _ _ _ _ _ rfl, hans (4 + 0) (by omega)]
    rfl
  have hβ : betasOfTensorMulti (mkTTM pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2)) =
      fun i => if i < P.rounds then (ans (5 + i)).field else 0 := by
    funext i
    rw [betasOfTensorMulti_mkTTM]
    rcases Nat.lt_trichotomy i P.rounds with hi | rfl | hi
    · rw [ite_eq_left (by omega), ite_eq_left hi,
        field_pcsChalTensorMulti _ _ _ _ _ _ (Nat.succ_ne_zero _) (Nat.succ_le_of_lt hi),
        hans (4 + (i + 1)) (by omega), show 4 + (i + 1) = 5 + i by omega]
    · rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _),
        field_pcsChalTensorMulti_of_not_le _ _ _ _ _ _ (Nat.not_succ_le_self _)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hq : (fun k => P.indexOf (queriesOfTensorMulti (mkTTM pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2)) k)) =
      fun k => (ans (5 + P.rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n := by
    funext k
    rw [queriesOfTensorMulti_mkTTM, indexOf_points_pcsChalTensorMulti _ _ _ _ _ _
        (Nat.not_succ_le_self _),
      show powBitsMulti sys.fri arities (P.rounds + 1) = sys.fri.queryPowBits from
        powBitsMulti_last sys.fri arities,
      hans (4 + (P.rounds + 1)) (by omega),
      show 4 + (P.rounds + 1) = 5 + P.rounds by omega]
  have hmsg : (fun j => viewMulti M.toFieldModel sys.fri (v.pshape M sys) arities
      (Compiled.msgAt (mkTTM pm (fun i =>
        (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
          (tAnsAt chals (4 + i))).2)
        (P.rounds + 2)) j)) =
      fun j => viewMulti M.toFieldModel sys.fri (v.pshape M sys) arities (pm j) := by
    funext j
    rw [msgAt_mkTTM, hmin]
  have hacc := P.acceptsTensorMulti_of_outcome_verifyWithTensor_view_com
    (W := W) (M := Mopen) (coord := pinTensorCoordMulti M sys hs hcap) (pf := pf)
    (l := l') (l' := l₁)
    (viewMulti M.toFieldModel sys.fri (v.pshape M sys) arities)
    (mkTTM pm (fun i =>
      (pcsChalTensorMulti P W Mopen (powBitsMulti sys.fri arities) i
        (tAnsAt chals (4 + i))).2)
      (P.rounds + 2))
    (by rw [hmsg, hr, hβ, hq]; exact hrun) hl (M.baseRows (comOf sys v msgs))
    (fun b k mi d hd => by
      rw [congrFun hq k, msgAt_mkTTM, Nat.zero_min]
      exact hc b k mi d hd)
  rw [mapIdx_mkTTM] at hacc
  rw [ungrind_pcsTPM]
  refine acceptsTensorMulti_mkTTM_congr ?_ (fun k hk => ?_) hacc
  · show (P.read 0 (viewMulti M.toFieldModel sys.fri (v.pshape M sys) arities (firstMessage
      (v.commitments sys) (shapePointsP (F := F) (v.pshape M sys) (rep M v.ζ) z0)
        (valuesOf msgs)))
      (M.baseRows (comOf sys v msgs))).claims = _
    rw [← h0]; rfl
  · show (P.read (k + 1) (viewMulti M.toFieldModel sys.fri (v.pshape M sys) arities
      (rawAt msgs (4 + (k + 1)))) (comAt msgs (4 + (k + 1)))).word =
      (P.read (k + 1) (viewMulti M.toFieldModel sys.fri (v.pshape M sys) arities (pm (k + 1)))
        (committedRow l₁)).word
    rw [hraw k (Nat.le_of_lt_succ hk)]
    rcases Nat.lt_or_ge k P.rounds with hlt | hge
    · exact ((P.read_word_of_lt hlt _ _).trans
        (congrArg (fun c => P.commitWord k (c (P.commitDims k) 0))
          (hw k hlt))).trans (P.read_word_of_lt hlt _ _).symm
    · obtain rfl : k = P.rounds := by omega
      exact (P.read_word_last _ _).trans (P.read_word_last _ _).symm

end OpeningPinnedMulti

/-! ## The deterministic shard theorem under pinning, variable arity -/

section ShardPinnedMultiGood

variable [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem inputRoots_mem_commitmentsPM (M : StarkModel F EF K) {sys : System F D}
    (v : ShardView F EF D K) (arities : List ℕ) (points values : Array EF)
    (b : Fin (v.pshape M sys).length) :
    (viewMulti M.toFieldModel sys.fri (v.pshape M sys) arities
      (firstMessage (F := F) (v.commitments sys) points values)).inputRoots b ∈
        (v.commitments sys).toList := by
  have hsize : (v.commitments sys).toList.length = (v.pshape M sys).length := by
    unfold ShardView.commitments ShardView.pshape starkShapePinned
    cases sys.preprocessedCommit <;> rfl
  show (digestsIn (firstMessage (F := F) (v.commitments sys) points values)).getD b.val default ∈ _
  rw [Checks.digestsIn_firstMessage, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hsize]; exact b.isLt), Option.getD_some]
  exact List.getElem_mem _

omit [DecidableEq F] [DecidableEq EF] in
/-- `shard_goodPinnedMulti_of_doomedL`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem shard_goodPinnedMulti_of_doomedLWith {qlog : Circuit F → ℕ}
    (M : StarkModel F EF K) (sys : System F D)
    (hcap : 0 < sys.fri.maxLogArity)
    (V : Variant F EF D) (θ : ℝ) (B : Bounds) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {Mq : Type} {Cq : ℕ → Type} [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {l_h l_h' l_h₁ : Log (MerkleAnswer Mq Cq K D)}
    (hl₁ : l_h₁ <+: l_h) (hcol : ¬ LogCollision hashObs l_h)
    {fFS : ∀ x, STAns F EF D K fslots slots width x}
    {f_h : ∀ x : FSQuery Mq Cq (HashQuery K D), MerkleAnswer Mq Cq K D x}
    (hf_h : ∀ x y, l_h₁.dlookup x = some y → f_h x = y)
    (hhash_eq : hasherOf f_h = hasherOf fFS)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {ms : ℕ → RawMsg F EF D} {claims : Array (Array F)}
    (hhdr : pre.headers[V.shard (ms 3)]? =
      some ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    {y : RawMsg F EF D} {pins : Array (Array EF)}
    (hy : (pinsOf sys pre y).getD (V.shard (ms 3)) #[] = pins)
    (hpins : shardPinsOk sys proof.active pins = true)
    {shape : ClaimShape}
    (hsh : shape = starkShapePinned sys M.extData.d proof.active proof.logDegrees)
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    {R : ℕ} (hR : R = (scheduleOfShape sys.fri shape).length)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : msgs.length = 4 + (R + 2))
    (hraw0 : rawAt msgs 0 = ms 0)
    (hraw : ∀ j, j + 1 < msgs.length → rawAt msgs (j + 1) = ms (j + 2))
    (hans : ∀ j < msgs.length, tAnsAt chals j = answer fFS ms (j + 1))
    {z0 : EF} (hdl : sdoomedPinShardLWith qlog M sys (pinPcsMulti M sys θ) V θ B z0 y msgs chals)
    (hc0 : ∀ root, root = proof.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = committedRow l_h root)
    (hc2 : comAt msgs 2 proof.stage2Commit = committedRow l_h proof.stage2Commit)
    (hc3 : comAt msgs 3 proof.quotientCommit = committedRow l_h proof.quotientCommit)
    (hcK : ∀ k < R,
      comAt msgs (4 + (k + 1)) (proof.openingProof.commitPhaseCommits.getD k default) =
        committedRow l_h₁ (proof.openingProof.commitPhaseCommits.getD k default))
    (hshape : Stark.shapeOkWith qlog sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    {ζ : EF}
    (hβ : β = Function.surjInv M.surj (answer fFS ms 1).field)
    (hγ : γ = Function.surjInv M.surj (answer fFS ms 2).field)
    (hζ : ζ = Function.surjInv M.surj (answer fFS ms 4).field) (h0 : ms 0 = m0)
    (h3 : ms 3 = .ext γ :: (mid ++ secondMessage proof))
    (h4 : ms 4 = [.digest proof.quotientCommit])
    (h5 : ms 5 = (claimValues (openingClaimsPinned sys proof ζ z0 pins)).toList.map .ext)
    (h6 : ∀ j, ms (6 + j) =
      messagesMulti sys.fri (scheduleOfShape sys.fri shape) #[] #[] #[] proof.openingProof (j + 1))
    (hs : UAtTensor ms s 3 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ claims).2)
    (hcheck : checkAfterChallengesPinned true
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) (uChallengerTensor fFS M.toFieldModel)
      sys proof s β γ acc z0 pins = true)
    {b : Bool}
    {rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)}
    {bF : ℕ → K} {idx : Fin sys.fri.numQueries → ℕ}
    (hrT : rT = tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (answer fFS ms 5))
    (hbF : ∀ i, bF i = if i < R then (answer fFS ms (6 + i)).field else 0)
    (hidx : ∀ k, idx k = (answer fFS ms (6 + R)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape))
    (hrun : Outcome ((modelParamsMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
        (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).verifyWithTensor (M' := Mq) (C := Cq)
      (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (tensorCoordMulti sys.fri shape (scheduleOfShape sys.fri shape))
      (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof)
      (fun j => viewMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
        (messagesMulti sys.fri (scheduleOfShape sys.fri shape)
          ((openingClaimsPinned sys proof ζ z0 pins).map (·.commitment))
          (claimPoints (openingClaimsPinned sys proof ζ z0 pins))
          (claimValues (openingClaimsPinned sys proof ζ z0 pins)) proof.openingProof j))
      rT bF idx) l_h' b l_h₁) :
    ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ
        (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) := by
  have hfield : ∀ j < msgs.length, tFieldAt chals j = (answer fFS ms (j + 1)).field :=
    fun j hj => congrArg UTensorAns.field (hans j hj)
  have hβ' : β = rep M (tFieldAt chals 0) := by rw [hβ, hfield 0 (by omega)]; rfl
  have hγ' : γ = rep M (tFieldAt chals 1) := by rw [hγ, hfield 1 (by omega)]; rfl
  have hζ' : ζ = rep M (tFieldAt chals 3) := by rw [hζ, hfield 3 (by omega)]; rfl
  have hα : rep M (tFieldAt chals 2) = Function.surjInv M.surj (answer fFS ms 3).field := by
    rw [hfield 2 (by omega)]; rfl
  -- The checks of the shard.
  have hcheck' := hcheck
  simp only [checkAfterChallengesPinned, Bool.and_eq_true, ↓reduceIte] at hcheck'
  obtain ⟨⟨⟨⟨hz, hpp⟩, htcap⟩, hv⟩, hc⟩ := hcheck'
  obtain ⟨hαs, hζs, a4⟩ := mainChallenges_ufree
    (IP := (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS))).MultiProof)
    (CP := (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))).MultiProof) M fFS proof hs
    (by rw [h3]; rfl) h4
  rw [hζs, ← hζ] at hz htcap hv
  rw [hαs, hζs, ← hζ] at hc
  have hshP : claimShape (openingClaimsPinned sys proof ζ z0 pins) = shape := by
    rw [(claimShape_openingClaimsPinnedWith (qlog := qlog)) sys proof hshape hfixed ζ z0 pins hpins, ← M.degree_eq, hsh]
  have hshP' : claimShape (openingClaimsPinned
      (InputProof := (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      (CommitProof := (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      sys proof ζ z0 pins) = shape := hshP
  have hact_ne : ¬ (activeIndices proof.active).isEmpty := by
    have h := hshape
    simp only [Stark.shapeOkWith, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact Bool.eq_false_iff.mp h.1.1.1.1.1.1.1.1.1.2
  have hne := claimValues_openingClaimsPinned_ne_nilWith (qlog := qlog) sys proof hshape
    (M.degree_eq ▸ M.extData.d_pos) ζ z0 pins
  have hpos : 0 < tensorNumChallenges (maxWidth (claimShape (openingClaimsPinned sys proof ζ z0
      pins))) + tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup
        (claimShape (openingClaimsPinned sys proof ζ z0 pins))) := by
    rw [hshP, hsh]
    exact pos_tensorChallenges_starkShapePinned sys M.extData.d hact_ne proof.logDegrees
  obtain ⟨_, hfinal, hrunf, hpowC, hpowQ⟩ := run_of_verifyClaimsFromTensorMultiArity M fFS sys.fri
    hcap _ proof.openingProof hshP' a4 (fun h => hne (List.map_eq_nil_iff.mp h)) hpos h5
    (fun i hi => by
      rw [hshP'] at hi
      rw [show 3 + 1 + 1 + 1 + i = 6 + i by omega, h6 i, messagesMulti_succ_of_lt _ _ _ _ _ _ hi])
    (by
      rw [hshP', show 3 + 1 + 1 + 1 + (scheduleOfShape sys.fri shape).length =
        6 + (scheduleOfShape sys.fri shape).length by omega,
        h6, messagesMulti_of_gt _ _ _ _ _ _ (Nat.lt_succ_self _)])
    hv
  rw [show (3 : ℕ) + 1 + 1 + 1 = 6 from rfl] at hrunf hpowC hpowQ
  subst hsh hR hrT hacc
  obtain rfl : bF = _ := funext hbF
  obtain rfl : idx = _ := funext hidx
  have hrunf_h := ((modelParamsMulti M.toFieldModel sys.fri _ _
      (M.wellFormed sys.fri _ htwo) _ _).run_verifyWithTensor _ _ _ f_h _ _ _ _ _).symm.trans
    (hrun.run_eq hf_h)
  rw [hhash_eq] at hrunf_h
  have hrunf' := ((modelParamsMulti M.toFieldModel sys.fri _ _
      (M.wellFormed sys.fri _ htwo) _ _).run_verifyWithTensor _ _ _ fFS _ _ _ _ _).symm.trans
    hrunf
  obtain rfl : b = true := hrunf_h.symm.trans hrunf'
  -- The view of the shard and its support.
  have hheight : logMaxHeight sys.fri.logBlowup
      (starkShapePinned sys M.extData.d proof.active proof.logDegrees) ≤
        sys.maxLogDegree + sys.fri.logBlowup := by
    rw [logMaxHeight_starkShapePinned]
    exact logMaxHeight_starkShape_leWith (qlog := qlog) hheightOk hshape M.extData.d
  have hactive : proof.active.size = sys.circuits.size := by
    have h := hshape
    simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.2
  have htcap' : tensorNumChallenges
        (maxWidth (starkShapePinned sys M.extData.d proof.active proof.logDegrees)) +
      tensorNumChallenges (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShapePinned sys M.extData.d proof.active proof.logDegrees)) ≤
      defaultTensorChallengeCap := by
    rw [hshP'] at htcap
    simp only [tensorCapOk, Bool.and_eq_true, decide_eq_true_eq] at htcap
    exact htcap.2
  set v := tViewOf M msgs chals ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩
    with hv_def
  have hsp : SupportedP M sys v := ⟨htwo, hfinal, hactive, hheight, htcap'⟩
  have hlen' : msgs.length = 4 + ((hsp.paramsMulti hcap).rounds + 2) := hlen
  have hRr : (hsp.paramsMulti hcap).rounds = (scheduleOfShape sys.fri
      (starkShapePinned sys M.extData.d proof.active proof.logDegrees)).length := rfl
  have hr2 : rawAt msgs 2 = ms 3 := hraw 1 (by omega)
  have hv2 : proof.stage2Commit = (digestsIn (rawAt msgs 2)).getD 0 default := by
    rw [hr2, h3, digestsIn_secondT _ hmid proof]; rfl
  have hv3 : proof.quotientCommit = (digestsIn (rawAt msgs 3)).getD 0 default := by
    rw [hraw 2 (by omega), h4]; rfl
  have hva : proof.intermediateAccumulators = ((extsOf (rawAt msgs 2)).drop 1).toArray := by
    rw [hr2, h3, extsOf_secondT _ hmid proof]; rfl
  have hvals : valuesOf msgs =
      claimValues (openingClaimsPinned sys proof (rep M (tFieldAt chals 3)) z0 pins) := by
    rw [valuesOf, hraw 3 (by omega), h5, extsOf_map_extT, ← hζ']
  have hc2' : comAt msgs 2 ((digestsIn (rawAt msgs 2)).getD 0 default) =
      committedRow l_h ((digestsIn (rawAt msgs 2)).getD 0 default) := by
    rw [← hv2]; exact hc2
  have hc3' : comAt msgs 3 ((digestsIn (rawAt msgs 3)).getD 0 default) =
      committedRow l_h ((digestsIn (rawAt msgs 3)).getD 0 default) := by
    rw [← hv3]; exact hc3
  have hcomOf : ∀ root, (root = proof.stage1Commit ∨ root = v.stage2 ∨ root = v.quot ∨
      sys.preprocessedCommit = some root) → comOf sys v msgs root = committedRow l_h root :=
    fun root h => comOf_eqT hc0 hc2' hc3' h
  obtain ⟨pm, hpm⟩ : ∃ pm : ℕ → RawMsg F EF D, pm = messagesMulti sys.fri
      (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d proof.active proof.logDegrees))
      ((openingClaimsPinned sys proof (rep M (tFieldAt chals 3)) z0 pins).map (·.commitment))
      (claimPoints (openingClaimsPinned sys proof (rep M (tFieldAt chals 3)) z0 pins))
      (claimValues (openingClaimsPinned sys proof (rep M (tFieldAt chals 3)) z0 pins))
      proof.openingProof :=
    ⟨_, rfl⟩
  rw [hζ'] at hrun
  rw [← hpm] at hrun
  have hpm0 : pm 0 = firstMessage (v.commitments sys)
      (shapePointsP (F := F) (v.pshape M sys) (rep M v.ζ) z0) (valuesOf msgs) := by
    rw [hpm]
    refine (ite_eq_left rfl).trans ?_
    rw [commitments_openingClaimsPinned,
      claimPoints_openingClaimsPinnedWith (qlog := qlog) sys proof hshape hfixed _ _ pins hpins, ← M.degree_eq,
      ← hvals, hv2, hv3]
    rfl
  have hpmraw : ∀ k ≤ (hsp.paramsMulti hcap).rounds, rawAt msgs (4 + (k + 1)) = pm (k + 1) :=
    fun k hk => by
      rw [show 4 + (k + 1) = (4 + k) + 1 by omega, hraw _ (by omega),
        show 4 + k + 2 = 6 + k by omega, h6 k, hpm]
      exact messagesMulti_succ_congr _ _ _ _ _ _ _ _ _ _
  have hpmmin : ∀ j, pm (min j ((hsp.paramsMulti hcap).rounds + 1)) = pm j := fun j => by
    rw [hpm]; exact messagesMulti_min _ _ _ _ _ _ j
  have hacc := accepts_pcsTPM hsp hcap pm (fun j => answer fFS ms (j + 1))
    (fun j hj => hans j (by omega)) hpmmin hpm0 hpmraw
    (by
      have hR6 : ∀ i, answer fFS ms (5 + i + 1) = answer fFS ms (6 + i) := fun i => by
        rw [show 5 + i + 1 = 6 + i by omega]
      simp only [hR6]
      exact hrun)
    (fun h => hcol (h.of_prefix hl₁))
    (fun b k mi d hd => by
      have hopen := ((hsp.paramsMulti hcap).outcome_verifyWithTensor hrun).1 b k
      rw [hpm0] at hopen ⊢
      have h := baseRows_of_opensT M hl₁ hcol
        (hcomOf _ (mem_commitmentsT (inputRoots_mem_commitmentsPM M _ _ _ _ b))) hopen hd
      have hle := Merkle.le_maxLogHeight
        (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hd))
      have hH := (hsp.paramsMulti hcap).height_le b
      rw [← Nat.shiftRight_add, show (hsp.paramsMulti hcap).n -
          Merkle.maxLogHeight ((hsp.paramsMulti hcap).dims b).toList +
        (Merkle.maxLogHeight ((hsp.paramsMulti hcap).dims b).toList - d.logHeight) =
          (hsp.paramsMulti hcap).n - d.logHeight by omega] at h
      rw [show 6 + (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d proof.active
        proof.logDegrees)).length = 5 + (hsp.paramsMulti hcap).rounds + 1 by omega]
        at h
      exact h)
    (fun k hk => by
      have hk' : k < (scheduleOfShape sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees)).length := hk
      have hroot : (viewMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d proof.active
            proof.logDegrees)) (pm (k + 1))).commitRoot =
          proof.openingProof.commitPhaseCommits.getD k default := by
        rw [hpm, messagesMulti_succ_of_lt _ _ _ _ _ _ hk']
        rfl
      show comAt msgs (4 + (k + 1)) (viewMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d proof.active
            proof.logDegrees)) (pm (k + 1))).commitRoot =
        committedRow l_h₁ (viewMulti M.toFieldModel sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShapePinned sys M.extData.d proof.active
            proof.logDegrees)) (pm (k + 1))).commitRoot
      rw [hroot]
      exact hcK k hk')
  have hpow : PowPasses (pcsTPM msgs chals z0 hsp hcap ((hsp.paramsMulti hcap).rounds + 2)) := by
    refine (powPasses_pcsTPM hsp hcap _).mpr fun i hi => ?_
    rw [hans (4 + i) (by omega)]
    rcases i with _ | i
    · exact tBits_eq_zero _ _ (powBitsMulti_zero sys.fri _)
    · rcases Nat.lt_or_ge i (scheduleOfShape sys.fri
          (starkShapePinned sys M.extData.d proof.active proof.logDegrees)).length with hlt | hge
      · refine (congrArg (UTensorAns.bits _ 0) (powBitsMulti_succ_of_lt sys.fri _ hlt)).trans ?_
        by_cases hb : sys.fri.commitPowBits = 0
        · exact tBits_eq_zero _ _ hb
        · have h := hpowC hb i hlt
          rwa [show 6 + i = 4 + (i + 1) + 1 by omega] at h
      · have hi' : i = (scheduleOfShape sys.fri
            (starkShapePinned sys M.extData.d proof.active proof.logDegrees)).length := by omega
        subst hi'
        refine (congrArg (UTensorAns.bits _ 0) (powBitsMulti_last sys.fri _)).trans ?_
        by_cases hb : sys.fri.queryPowBits = 0
        · exact tBits_eq_zero _ _ hb
        · have h := hpowQ hb
          rwa [show 6 + (scheduleOfShape sys.fri
            (starkShapePinned sys M.extData.d proof.active proof.logDegrees)).length =
            4 + ((scheduleOfShape sys.fri
            (starkShapePinned sys M.extData.d proof.active proof.logDegrees)).length + 1) + 1
            by omega] at h
  have hdec' : V.dec0 (rawAt msgs 0) = some pre := by rw [hraw0, h0]; exact hdec
  have hhdr' : pre.headers[V.shard (rawAt msgs 2)]? = some v.hdr := by rw [hr2]; exact hhdr
  have hpinsv : (pinsOf sys pre y).getD (V.shard (rawAt msgs 2)) #[] = pins := by rw [hr2]; exact hy
  have hc' : constraintsOk sys proof (rep M v.β) (rep M v.γ) v.acc0 (rep M v.α) (rep M v.ζ) =
      true := by
    show constraintsOk sys proof (rep M (tFieldAt chals 0)) (rep M (tFieldAt chals 1))
      (claimsAccumulator (rep M (tFieldAt chals 0)) (rep M (tFieldAt chals 1)) claims).2
      (rep M (tFieldAt chals 2)) (rep M (tFieldAt chals 3)) = true
    rw [← hζ', hα, ← hβ', ← hγ']; exact hc
  have hz' : zetaOk proof (rep M v.ζ) = true := by
    show zetaOk proof (rep M (tFieldAt chals 3)) = true
    rw [← hζ']; exact hz
  have hgl := good_of_sdoomedPinShardLMWith (qlog := qlog) hcap hfixed hθρ hθ1 hdl hdec' hpre hhdr' hsp hlen'
    (by
      rw [hpinsv, hvals]
      exact ⟨forgetProofsP proof, rfl, rfl, hv2, hv3, hva, rfl, hshape, hpins, rfl, hc', hz', hpp⟩)
    hpow hacc
  rw [hpinsv] at hgl
  have e0 : M.ext.toModel (rep M (tFieldAt chals 0)) = tFieldAt chals 0 :=
    Function.surjInv_eq M.surj _
  have e1 : M.ext.toModel (rep M (tFieldAt chals 1)) = tFieldAt chals 1 :=
    Function.surjInv_eq M.surj _
  intro hfail
  refine hgl ?_
  rw [hβ', hγ', e0, e1, hv2, hv3, hva] at hfail
  exact (constraintFailJW_congr
    (baseRows_congr M (hcomOf _ (.inl rfl)).symm)
    (baseRows_congr M (hcomOf _ (.inr (.inl rfl))).symm)
    fun root hroot => baseRows_congr M (hcomOf _ (.inr (.inr (.inr hroot)))).symm).mp hfail

omit [DecidableEq F] [DecidableEq EF] in
/-- **Johnson-regime deterministic shard soundness under pinning, with variable-arity folding,
from a logical chain in the pinned state.** As `shard_goodPinned_of_doomedL`: let a shard of the
pinned verifier with `multiArity` (the chain `ms` of `nextMsgPinned true`, at the challenges of the
oracle `fFS`) pass its checks after the shared challenges, with Merkle paths, and let the logical
chain without its second round be in the shard part of the pinned state with the variable-arity
opening protocol, at `z₀` and with the claimed values `pins` of the shard. If the compiled
variable-arity verifier of the opening proof ran on the hash log, then every active circuit of the
shard has a tuple of its Johnson ball under the committed rows of the log that takes the claimed
values at `z₀` and satisfies every constraint. -/
theorem shard_goodPinnedMulti_of_doomedL (M : StarkModel F EF K) (sys : System F D)
    (hcap : 0 < sys.fri.maxLogArity)
    (V : Variant F EF D) (θ : ℝ) (B : Bounds) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {Mq : Type} {Cq : ℕ → Type} [DecidableEq (FSQuery Mq Cq (HashQuery K D))]
    {l_h l_h' l_h₁ : Log (MerkleAnswer Mq Cq K D)}
    (hl₁ : l_h₁ <+: l_h) (hcol : ¬ LogCollision hashObs l_h)
    {fFS : ∀ x, STAns F EF D K fslots slots width x}
    {f_h : ∀ x : FSQuery Mq Cq (HashQuery K D), MerkleAnswer Mq Cq K D x}
    (hf_h : ∀ x y, l_h₁.dlookup x = some y → f_h x = y)
    (hhash_eq : hasherOf f_h = hasherOf fFS)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {ms : ℕ → RawMsg F EF D} {claims : Array (Array F)}
    (hhdr : pre.headers[V.shard (ms 3)]? =
      some ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩)
    {y : RawMsg F EF D} {pins : Array (Array EF)}
    (hy : (pinsOf sys pre y).getD (V.shard (ms 3)) #[] = pins)
    (hpins : shardPinsOk sys proof.active pins = true)
    {shape : ClaimShape}
    (hsh : shape = starkShapePinned sys M.extData.d proof.active proof.logDegrees)
    (htwo : logMaxHeight sys.fri.logBlowup shape ≤ TwoAdicOps.twoAdicity (F := F))
    {R : ℕ} (hR : R = (scheduleOfShape sys.fri shape).length)
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hlen : msgs.length = 4 + (R + 2))
    (hraw0 : rawAt msgs 0 = ms 0)
    (hraw : ∀ j, j + 1 < msgs.length → rawAt msgs (j + 1) = ms (j + 2))
    (hans : ∀ j < msgs.length, tAnsAt chals j = answer fFS ms (j + 1))
    {z0 : EF} (hdl : sdoomedPinShardL M sys (pinPcsMulti M sys θ) V θ B z0 y msgs chals)
    (hc0 : ∀ root, root = proof.stage1Commit ∨ sys.preprocessedCommit = some root →
      comAt msgs 0 root = committedRow l_h root)
    (hc2 : comAt msgs 2 proof.stage2Commit = committedRow l_h proof.stage2Commit)
    (hc3 : comAt msgs 3 proof.quotientCommit = committedRow l_h proof.quotientCommit)
    (hcK : ∀ k < R,
      comAt msgs (4 + (k + 1)) (proof.openingProof.commitPhaseCommits.getD k default) =
        committedRow l_h₁ (proof.openingProof.commitPhaseCommits.getD k default))
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D) {ζ : EF}
    (hβ : β = Function.surjInv M.surj (answer fFS ms 1).field)
    (hγ : γ = Function.surjInv M.surj (answer fFS ms 2).field)
    (hζ : ζ = Function.surjInv M.surj (answer fFS ms 4).field) (h0 : ms 0 = m0)
    (h3 : ms 3 = .ext γ :: (mid ++ secondMessage proof))
    (h4 : ms 4 = [.digest proof.quotientCommit])
    (h5 : ms 5 = (claimValues (openingClaimsPinned sys proof ζ z0 pins)).toList.map .ext)
    (h6 : ∀ j, ms (6 + j) =
      messagesMulti sys.fri (scheduleOfShape sys.fri shape) #[] #[] #[] proof.openingProof (j + 1))
    (hs : UAtTensor ms s 3 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ claims).2)
    (hcheck : checkAfterChallengesPinned true
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) (uChallengerTensor fFS M.toFieldModel)
      sys proof s β γ acc z0 pins = true)
    {b : Bool}
    {rT : TensorChal K (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)}
    {bF : ℕ → K} {idx : Fin sys.fri.numQueries → ℕ}
    (hrT : rT = tensorChalOfAns (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (answer fFS ms 5))
    (hbF : ∀ i, bF i = if i < R then (answer fFS ms (6 + i)).field else 0)
    (hidx : ∀ k, idx k = (answer fFS ms (6 + R)).bits
      (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) (logMaxHeight sys.fri.logBlowup shape))
    (hrun : Outcome ((modelParamsMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
        (M.wellFormed sys.fri shape htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).verifyWithTensor (M' := Mq) (C := Cq)
      (maxWidth shape) (maxOpeningsPerHeight sys.fri.logBlowup shape)
      (tensorCoordMulti sys.fri shape (scheduleOfShape sys.fri shape))
      (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof)
      (fun j => viewMulti M.toFieldModel sys.fri shape (scheduleOfShape sys.fri shape)
        (messagesMulti sys.fri (scheduleOfShape sys.fri shape)
          ((openingClaimsPinned sys proof ζ z0 pins).map (·.commitment))
          (claimPoints (openingClaimsPinned sys proof ζ z0 pins))
          (claimValues (openingClaimsPinned sys proof ζ z0 pins)) proof.openingProof j))
      rT bF idx) l_h' b l_h₁) :
    ¬ ConstraintFailJW M sys (PinOk sys (M.ext.toModel z0) (pinVals M pins)) θ
        (M.baseRows (committedRow l_h)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) :=
  shard_goodPinnedMulti_of_doomedLWith (qlog := Stark.quotientLog) (M := M) (sys := sys)
    (hcap := hcap) (V := V) (θ := θ) (B := B) (hfixed := hfixed) (hheightOk := hheightOk)
    (hθρ := hθρ) (hθ1 := hθ1) (hl₁ := hl₁) (hcol := hcol) (hf_h := hf_h) (hhash_eq := hhash_eq)
    (proof := proof) (m0 := m0) (mid := mid) (hmid := hmid) (hdec := hdec) (hpre := hpre)
    (hhdr := hhdr) (hy := hy) (hpins := hpins) (hsh := hsh) (htwo := htwo) (hR := hR) (hlen := hlen)
    (hraw0 := hraw0) (hraw := hraw) (hans := hans) (hdl := hdl) (hc0 := hc0) (hc2 := hc2)
    (hc3 := hc3) (hcK := hcK) (hshape := hshape) (β := β) (γ := γ) (acc := acc) (s := s) (hβ := hβ)
    (hγ := hγ) (hζ := hζ) (h0 := h0) (h3 := h3) (h4 := h4) (h5 := h5) (h6 := h6) (hs := hs)
    (hacc := hacc) (hcheck := hcheck) (hrT := hrT) (hbF := hbF) (hidx := hidx) (hrun := hrun)

end ShardPinnedMultiGood

/-! ## Either arity -/

section Arity

variable {fslots slots width : ℕ}

/-- The state of the opening protocol of the pinned shape for the pinned verifier with the flag
`multiArity`: binary (`pinPcsBin`) or variable-arity (`pinPcsMulti`). -/
def pinPcs (multiArity : Bool) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) :
    PinPcsState M sys fslots slots width :=
  bif multiArity then pinPcsMulti M sys θ else pinPcsBin M sys θ

/-- **The PCS hypothesis of the pinned verifier with the flag `multiArity`**, with round error
`εpcs` at agreement `θ`: for the binary verifier, the tensor PCS bound `RbrSound` at the pinned
shape of every supported shard; for the variable-arity verifier, `0 < sys.fri.maxLogArity` and the
multi-arity tensor PCS bound at the pinned shape, with its schedule, of every supported shard. -/
def PinnedPcsRbr [Fintype K] (multiArity : Bool) (M : StarkModel F EF K) (sys : System F D)
    (θ εpcs : ℝ) : Prop :=
  bif multiArity then
    ∃ hcap : 0 < sys.fri.maxLogArity, ∀ (v : ShardView F EF D K) (hs : SupportedP M sys v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.pshape M sys)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (pinTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs
  else
    ∀ (v : ShardView F EF D K) (hs : SupportedP M sys v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.pshape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (pinTensorCoord M sys hs) θ
            hs.params.queries))
        fun _ => εpcs

/-- **One round of the state of the opening protocol of the pinned shape, either arity**, from
the PCS hypothesis `PinnedPcsRbr`. -/
theorem pinPcsStep [Fintype K] {M : StarkModel F EF K} {sys : System F D} {multiArity : Bool}
    {θ εpcs : ℝ} (hεpcs : 0 ≤ εpcs) (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hpcs : PinnedPcsRbr multiArity M sys θ εpcs) :
    PinPcsStep (pinPcs (fslots := fslots) (slots := slots) (width := width) multiArity M sys θ)
      εpcs := by
  cases multiArity
  · exact pinPcsStep_bin hεpcs hfslots hslots hwidth hcommit hquery hpcs
  · obtain ⟨hcap, h⟩ := hpcs
    exact pinPcsStep_multi hcap hεpcs hfslots hslots hwidth hcommit hquery h

end Arity

end Cryptix.CertiFRI.Exec.Stark
