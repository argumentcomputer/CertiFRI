import CryptixProofs.CertiFRI.Exec.Stark.FixedFamilyZk
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessSingleZkSq

/-!
# The hiding single-proof verifier for a key generated from fixed traces

The single-proof counterpart of `Exec/Stark/FixedFamilyZk.lean`. For a hiding key generated from
fixed traces `T` the system is `sys.withFixedCommit d`, `d` the root of the salted tree of the
low-degree extensions of `T` (`fixedTreeZk`, `Exec/Stark/FixedKeyZk.lean`) under the oracle. This
file bounds the bad-log probability of the single-proof state functions of all these systems at
once, charging the round error to the squeeze queries, defines the experiment of the single-proof
verifier with the computation of the root, and proves the one-shard statement of the preamble the
proof and its claims describe, with the fixed columns tied to `T`.

The single-proof verifier absorbs the commitment `d` in its first message after the sizes of the
system and the activation bits of the proof, one per circuit (`firstMessage`), so the family is
keyed by the observation at that position (`fixedKeyOfS`); the decoder of the single first message
(`singleVariant`) admits only headers with one activation bit per circuit.

## Main definitions

* `fixedKeyOfS`: the digest a first message of the single-proof verifier carries after the sizes
  of the system and one activation bit per circuit.
* `sdoomedZkFamS`: the one-shard hiding state functions of the systems `sys.withFixedCommit d` at
  the single-proof variant, on unsalted readings, with the events of the hiding check.
* `singleFixedAcceptsZk`, `experimentFixedZkSingle`: the verifier for an attempt `(d, a)` (the
  root check of `d` against the salted tree, and the hiding single-proof verifier for
  `sys.withFixedCommit d`), and its experiment.

## Main results

* `keyedFamily_sdoomedZkFamS`: the family is keyed by `fixedKeyOfS`.
* `prob_not_goodLogZkFamS_le_sq`: a log bad for the conjunction of the family has probability at
  most `Ns * εmax + 3 * N ^ 2 / (2 |D|)` for a computation of `N` queries, `Ns` of them squeeze
  queries.
* `soundness_fixedZkSingle_sq`: **the probability that the hiding single-proof verifier accepts an
  attempt `(d, a)` within the bounds whose preamble does not satisfy
  `OneShardStatementHoldsFieldFixedZk` is at most
  `(Qs + shardQ) · εmax + 3 (Q + shardQ + fixedRootQueriesZk) ^ 2 / (2 |D|)`.**

## Proof

As for a batch (`soundness_fixedZk_sq`): one bad-log bound covers every digest, a log good for the
conjunction is good for the member `d`, the deterministic theorem of the single-proof verifier
(`verifyTensorMultiArityPrunedSpongeJ1Zk_good`) gives a tuple of the hiding ball satisfying the
constraints of the hiding check with balanced lookup messages, and the salted tree of `T`, known to
the log with root `d` in a log without collision, ties the fixed coordinates of the tuple to the
interpolants of `T` (`inShardBallZk_fixed_eq_fixedInterp`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

/-! ## The key of a single first message -/

section Key

variable {F EF D : Type} [FieldOps F]

/-- The key of a first message of the single-proof verifier: the observation after the sizes of
the system and one activation bit per circuit, if it is a digest. -/
def fixedKeyOfS (sys : System F D) (m : RawMsg F EF D) : Option D :=
  match m[(shapeMessage (EF := EF) sys).length + sys.circuits.size]? with
  | some (.digest d) => some d
  | _ => none

/-- The first message of a single proof with one activation bit per circuit carries the
fixed-trace commitment of its system after the sizes of the system and the activation bits. -/
theorem fixedKeyOfS_singleHeaderMessage (sys : System F D) (d : D) {h : ShardHeader F D}
    (hact : h.active.size = sys.circuits.size) :
    fixedKeyOfS sys (singleHeaderMessage (EF := EF) (sys.withFixedCommit d) h) = some d := by
  have hlen : (activeMessage (F := F) (EF := EF) (D := D) h.active).length =
      sys.circuits.size := by
    simp only [activeMessage, List.length_map, Array.length_toList, hact]
  unfold fixedKeyOfS singleHeaderMessage
  rw [shapeMessage_withFixedCommit]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp [fixedMessage, System.withFixedCommit]

/-- The empty message carries no key. -/
theorem fixedKeyOfS_nil (sys : System F D) : fixedKeyOfS (EF := EF) sys [] = none := by
  simp [fixedKeyOfS]

/-- A first message decoded by the single-proof variant of `sys.withFixedCommit d` carries the
key `d`. -/
theorem fixedKeyOfS_of_dec0 (sys : System F D) (B : Bounds) {d : D} {m : RawMsg F EF D}
    {pre : BatchPreamble F D}
    (h : (singleVariant (EF := EF) (sys.withFixedCommit d) B).dec0 m = some pre) :
    fixedKeyOfS sys m = some d := by
  simp only [singleVariant] at h
  obtain ⟨hdr, hdec, -⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hok, he⟩ := decodeBy_eq_some hdec
  rw [← he]
  exact fixedKeyOfS_singleHeaderMessage sys d hok.active

end Key

variable {F EF D K S : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## The keyed family of the single-proof state functions -/

section Family

variable (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams)
  (hcap : 0 < sys.fri.maxLogArity) (sw : ℕ) (θ : ℝ) (B : Bounds)

/-- **The one-shard hiding state functions of the systems `sys.withFixedCommit d` at the
single-proof variant**, on unsalted readings, with the events of the hiding check of each
system. -/
def sdoomedZkFamS (d : D) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorMultiJ1LZkU M (sys.withFixedCommit d) prm hcap sw
    (singleVariant (sys.withFixedCommit d) B) θ B
    (JEventsZk.hidingZk M (sys.withFixedCommit d) prm θ) msgs chals

omit [DecidableEq F] [DecidableEq EF] in
/-- **The single-proof state functions of a family of fixed-trace commitments are keyed by
`fixedKeyOfS`.** Each member constrains only transcripts whose first message decodes under its
system, and the unsalted reading keeps the first message. -/
theorem keyedFamily_sdoomedZkFamS :
    KeyedFamily (sdoomedZkFamS (fslots := fslots) (slots := slots) (width := width)
      M sys prm hcap sw θ B) (fixedKeyOfS (EF := EF) sys) where
  nil := fixedKeyOfS_nil sys
  vacuous _ msgs _ hk := fun _ hdec _ =>
    absurd (fixedKeyOfS_of_dec0 sys B (by rw [rawAt_unsaltMsgs] at hdec; exact hdec)) hk

/-- **Bad logs of the single-proof family, charging the squeeze queries.** With the hypotheses of
`prob_not_goodLogTensorMultiSpongeJ1ZkU_le_sq` for every system `sys.withFixedCommit d` and the
events of the hiding check, a computation with at most `Nq` queries, at most `Ns` of them squeeze
queries, fails `GoodLogSponge` for the conjunction of the family with probability at most
`Ns * εmax + 3 * Nq ^ 2 / (2 |D|)`. -/
theorem prob_not_goodLogZkFamS_le_sq [Fintype K] [Fintype D] [Nonempty D] (s₀ : D) (r : ℕ)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedZk M (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk M (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {Nq Ns : ℕ}
    (hc : c.QueryBound Nq) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l => ¬ GoodLogSponge (doomedAll (sdoomedZkFamS M sys prm hcap sw θ B)) s₀ r l) c []
      ≤ Ns * εmax + 3 * (Nq : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  exact prob_not_goodLogSponge_le_sq h0
    (hstep_doomedAll (keyedFamily_sdoomedZkFamS M sys prm hcap sw θ B) h0
      fun d msgs _ hlen hd m => by
        have h := (fractionLE_sdoomedTensorMultiJ1LZk (M := M) (sys := sys.withFixedCommit d)
          (prm := prm) (hcap := hcap) (V := singleVariant (sys.withFixedCommit d) B) (θ := θ)
          (B := B) hheightOk htwo
          (JEventsZk.goodOn_hidingZk (M := M) (sys := sys.withFixedCommit d) (prm := prm) hfixed
            hθ0 hθ1 hgap hL hθρ)
          hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d)
          (msgs := unsaltMsgs sw msgs) (by rw [length_unsaltMsgs]; exact hlen) (m.1, unsaltCom sw m.2)
          hd).mono_right (hε (unsaltMsgs sw msgs).length)
        unfold sdoomedZkFamS sdoomedTensorMultiJ1LZkU
        simpa only [unsaltMsgs_append] using h)
    hc hcs

end Family

/-! ## The verifier and the experiment -/

section Defs

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (T : FixedTrace F) (σ : ℕ → ℕ → Vector K sw)

/-- **The hiding single-proof verifier for a key generated from the fixed traces `T`**, against an
incremental sponge oracle `f`, with the salts `σ` of the fixed-trace tree: an attempt `(d, a)` is
accepted when `d` is the root of the salted tree of `T` under the hasher of the oracle, and the
hiding single-proof verifier for `sys.withFixedCommit d` accepts the proof and the claims `a`. -/
noncomputable def singleFixedAcceptsZk (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (a : D × SAttemptPrunedZk F EF D S) : Bool :=
  (Merkle.root (funHasher spongeIface f) (fixedTreeZk M sys T σ) == a.1) &&
    verifyTensorMultiArityPrunedSpongeAcceptsZk s₀ M (sys.withFixedCommit a.1) prm ι f a.2

/-- **The experiment of the hiding single-proof verifier for a key generated from `T`**: the
adversary, whose attempt names a digest `d`, claims and a proof; the computation of the root of
the salted tree of the fixed traces by oracle queries; the verification of the proof within the
bounds, for `sys.withFixedCommit d`. -/
noncomputable def experimentFixedZkSingle (B : Bounds) {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → D × SAttemptPrunedZk F EF D S) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (merkleRootComp spongeIface (fixedTreeZk M sys T σ)).bind fun _ =>
      (shardCompTensorMultiPrunedSpongeZk s₀ M (sys.withFixedCommit (attempt a).1) prm ι hcap B
        (attempt a).2.proof
        (firstMessage (sys.withFixedCommit (attempt a).1) (attempt a).2.proof
          (attempt a).2.claims) []).bind fun b => .pure (a, b)

end Defs

/-! ## Query bounds of the experiment -/

section Queries

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (T : FixedTrace F) (σ : ℕ → ℕ → Vector K sw) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardFixedZkSingle {A : Type}
    (attempt : A → D × SAttemptPrunedZk F EF D S) (a : A) :
    (shardCompTensorMultiPrunedSpongeZk (fslots := fslots) (slots := slots) (width := width)
      s₀ M (sys.withFixedCommit (attempt a).1) prm ι hcap B (attempt a).2.proof
      (firstMessage (sys.withFixedCommit (attempt a).1) (attempt a).2.proof
        (attempt a).2.claims) []).QueryBound
        (shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  queryBound_shardCompTensorMultiPrunedSpongeZk s₀ M (sys.withFixedCommit (attempt a).1) prm ι
    hcap B _ _ _

omit [DecidableEq F] [DecidableEq EF] in
/-- **The queries of the experiment**: those of the adversary, those of the root computation and
at most `shardQueriesPrunedSponge` for the verifier. -/
theorem queryBound_experimentFixedZkSingle {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → D × SAttemptPrunedZk F EF D S) :
    (experimentFixedZkSingle s₀ M sys prm ι hcap T σ B adv attempt).QueryBound
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
        fixedRootQueriesZk M sys T) := by
  refine (hadv.bind fun a => (queryBound_merkleRootComp_fixedZk M sys T spongeIface
    (fixedTreeZk M sys T σ) (maxLogHeight_fixedTreeZk M sys T σ)).bind
    fun _ => (queryBound_shardFixedZkSingle s₀ M sys prm ι hcap B attempt a).bind fun _ =>
      queryBound_pure _ 0).mono ?_
  omega

omit [DecidableEq F] [DecidableEq EF] in
/-- **The squeeze queries of the experiment**: those of the adversary, and at most
`shardQueriesPrunedSponge` for the verifier; the root computation makes none. -/
theorem queryBoundOn_experimentFixedZkSingle {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Qs : ℕ}
    (hadv : adv.QueryBoundOn IsSqueezeQ Qs) (attempt : A → D × SAttemptPrunedZk F EF D S) :
    (experimentFixedZkSingle s₀ M sys prm ι hcap T σ B adv attempt).QueryBoundOn IsSqueezeQ
      (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  have hroot : (merkleRootComp (spongeIface (Msg := SpongeStarkMsg F EF D)
      (Chal := UTensorChal K fslots slots width)) (fixedTreeZk M sys T σ)).QueryBoundOn
        IsSqueezeQ 0 :=
    queryBoundOn_nodeFromComp _ (fun _ h => h) (fun _ _ h => h) _ _ 0 0
  exact (hadv.bind fun a => hroot.bind fun _ =>
    (queryBound_shardFixedZkSingle s₀ M sys prm ι hcap B attempt a).queryBoundOn.bind fun _ =>
      queryBoundOn_pure _ 0).mono (by omega)

end Queries

/-! ## Soundness -/

section Sound

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (prm : HidingParams) {sw : ℕ} (ι : S → Vector K sw)
  (hcap : 0 < sys.fri.maxLogArity) (T : FixedTrace F) (σ : ℕ → ℕ → Vector K sw) (θ : ℝ) (B : Bounds)

/-- **Soundness of the hiding single-proof verifier for a key generated from fixed traces,
charging the squeeze queries.** Let the key be generated from the fixed traces `T`, which pass the
shape check `fixedTraceOkZk`, with the salts `σ`, under the hypotheses of
`soundness_verifyTensorMultiArityPrunedSpongeJ1Zk_closed_sq` for every system
`sys.withFixedCommit d`. For an adversary with at most `Q` queries, at most `Qs` of them squeeze
queries, the probability that the verifier accepts an attempt `(d, a)` (`singleFixedAcceptsZk`),
`a` within the bounds `B`, whose preamble (the header the proof and its claims describe, no
messages) does not satisfy `OneShardStatementHoldsFieldFixedZk` for `T`, is at most
`(Qs + shardQ) * εmax + 3 * (Q + shardQ + fixedRootQueriesZk) ^ 2 / (2 |D|)`,
`shardQ = shardQueriesPrunedSponge`. -/
theorem soundness_fixedZkSingle_sq [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + 1 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : defaultTensorChallengeCap ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedZk M (sys.withFixedCommit d) prm v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri
            (scheduleOfShape sys.fri (v.shapeZk M (sys.withFixedCommit d) prm)))
          (PcsRbr.doomedTensorMultiJoint (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMultiZk M (sys.withFixedCommit d) prm hs hcap) θ
            (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1Zk M sys B L (zetaBoundZkMasked sys) εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOkZk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPrunedZk F EF D S) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          singleFixedAcceptsZk s₀ M sys prm ι T σ f (attempt out.1) = true ∧
          SingleCoveredZk B (attempt out.1).2 ∧
          ¬ OneShardStatementHoldsFieldFixedZk M sys T (attempt out.1).2.preamble)
      (experimentFixedZkSingle s₀ M sys prm ι hcap T σ B adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          fixedRootQueriesZk M sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedZkFamS (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys prm hcap sw θ B
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogZkFamS_le_sq M sys prm hcap sw θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hfixed hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentFixedZkSingle s₀ M sys prm ι hcap T σ B hadv attempt)
      (queryBoundOn_experimentFixedZkSingle s₀ M sys prm ι hcap T σ B hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set sa := (attempt a).2 with hsa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [singleFixedAcceptsZk, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  -- The salted tree of the fixed traces is known to the log, with root `d`.
  have hknown₁ : TreeKnown l₁ r (fixedTreeZk M sys T σ) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedTreeZk M sys T σ) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := hrf.symm.trans hrootEq
  have hknown : TreeKnown l d (fixedTreeZk M sys' T σ) := hrd ▸ hknown₁.mono hcomp.prefix
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  -- The deterministic theorem of the member `d`.
  have hgood' : GoodLogSponge (sdoomedZkFamS M sys prm hcap sw θ B d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  have hE := JEventsZk.goodOn_hidingZk (M := M) (sys := sys') (prm := prm) hfixed hθ0 hθ1 hgap hL
    hθρ
  have hR := residualOn_hidingZk (M := M) (sys := sys') (prm := prm) hplain h2
    (by show sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F); omega) θ
  have hN' : BoundsLE sys' B N :=
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩
  have hnv := verifyTensorMultiArityPrunedSpongeJ1Zk_good s₀ M sys' prm ι hcap θ B hheightOk hN'
    hcast hE hR hgood' hf (unpruneZk s₀ M sys' prm ι hcap f) sa hcomp hacc hcov
  have hss : SingleShardSoundJZk M sys' prm θ (tupleOkZk M sys' prm θ)
      (M.baseRows (unsaltCom sw (spongeCommittedRow l))) sa.preamble (singleHeaderZk sa) sa.proof
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).1
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).2 := by
    by_contra hns
    exact hnv ⟨trivial, hns⟩
  obtain ⟨V, hball, hok, hbal⟩ := hss
  -- The fixed coordinates of the tuple are the interpolants of `T`.
  obtain ⟨hshape, -, -, -⟩ :=
    single_checks_of_acceptsZk M sys' prm ι (f := spongeToFS s₀ f) hacc
  have hok' : HeaderOk sys' B (singleHeaderZk sa) :=
    headerOk_of_shapeOkZk sys' prm B hshape (hdr := singleHeaderZk sa) rfl rfl hcov.claims
      hcov.claim_len
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (hidingShape sys' M.extData.d prm (singleHeaderZk sa).active
        (singleHeaderZk sa).logDegrees) ≤ TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_hidingShape_le_of_headerOk (sys := sys') hheightOk hok' M.extData.d prm).trans
      htwo
  have hheights := heights_of_shapeOkZk hshape (hdr := singleHeaderZk sa) rfl rfl
  refine hnot ⟨singleHeaderZk sa, rfl, V,
    (viewOfProofZk M (singleHeaderZk sa) sa.proof (singleLookupZk M sys' (spongeToFS s₀ f) sa).1
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).2).β,
    (viewOfProofZk M (singleHeaderZk sa) sa.proof (singleLookupZk M sys' (spongeToFS s₀ f) sa).1
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).2).γ,
    M.ext.toModel (viewOfProofZk M (singleHeaderZk sa) sa.proof
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).1
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).2).acc0,
    (viewOfProofZk M (singleHeaderZk sa) sa.proof (singleLookupZk M sys' (spongeToFS s₀ f) sa).1
      (singleLookupZk M sys' (spongeToFS s₀ f) sa).2).accs.map M.ext.toModel,
    hball.1, fun i hfix j hj => inShardBallZk_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      hheights htwoH hθ hball i hfix j hj,
    fun i r hr z hz => zeros_of_tupleOkZk hok i hr hz, hbal⟩

end Sound

end Cryptix.CertiFRI.Exec.Stark
