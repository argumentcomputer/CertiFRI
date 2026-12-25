import CryptixProofs.CertiFRI.Exec.Stark.OneShardFieldMulti
import Cryptix.CertiFRI.Stark.VerifierWeak

/-!
# Ideal-model soundness of the variable-arity single-proof verifier, charging the squeeze queries

Single-proof counterparts of `Exec/Stark/OneShardFixedMulti.lean` and
`Exec/Stark/OneShardFieldMulti.lean`: the verifier of one proof whose opening proof folds with
variable arity, `Stark.verifyTensorMultiArity` (multi-stark's `verify_multiple_claims`), with pruned
openings against an incremental sponge.

## The single proof as a shard

A single proof is checked by the shard machinery of a batch of one shard; only the start and the
end of its transcript differ:

* the first message is `firstMessage sys proof claims` (circuit sizes, one activation bit per
  circuit, fixed-trace commitment, stage-1 commitment, heights, claims) instead of
  `batchFirstMessage`; it is decoded by `singleVariant sys B`, which reads it as the preamble of one
  header and no messages (`SAttemptPruned.preamble`);
* nothing is absorbed between `γ` and the second message, where a batch absorbs the position of
  the shard;
* the final lookup check is `residual proof = 0`, the batch check of a batch of one shard with no
  messages (messages accumulator `0`).

The deterministic theorem of one proof in a good log is `verifyTensorMultiArityPrunedSpongeJ1_good`
(`Exec/Stark/SoundnessTensorJohnsonLogup.lean`).

## Keys generated from fixed traces

For a key generated from fixed traces `T` the system is `sys.withFixedCommit d`, `d` the root of
the tree of the low-degree extensions of `T` under the oracle. The single first message carries
`d` after the sizes of the system and one activation bit per circuit, so the state functions of
all these systems form a family keyed by the observation at that position (`fixedKeyOfSingle`):
the decoder `singleVariant` admits only headers with one activation bit per circuit. The experiment
computes the root of `T` by oracle queries after the adversary and before the verifier.

## Main results

* `soundness_verifyTensorMultiArityPrunedSpongeJ1_sq`: a fixed system; the event that an accepted
  proof within the bounds has no tuple of its Johnson ball satisfying the constraints and balance
  in the field (`ViolatesOrUnbalancedTensorPrunedSpongeJ1`). Bound
  `(Qs + shardQ) * εmax + 3 * (Q + shardQ) ^ 2 / (2 |D|)`.
* `soundness_singleTensorFixedMultiField_sq`: a key generated from `T`; the event that an accepted
  attempt `(d, a)` within the bounds fails `OneShardStatementHoldsField`.
* `soundness_singleTensorFixedMulti_sq`: a key generated from `T`, with the key check of integer
  balance; the event that an accepted attempt whose claims pass `statementOk` fails
  `OneShardStatementHolds`.

The last two are bounded by `(Qs + shardQ) * εmax + 3 * (Q + shardQ + fixedRootQueries) ^ 2 /
(2 |D|)`, `shardQ = shardQueriesPrunedSponge`: the bounds of the batch theorems at
`B.shards = 1`.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

/-! ## The key of a single first message -/

section Key

variable {F EF D : Type} [FieldOps F]

/-- The key of a first message of the single-proof verifier: the observation after the sizes of
the system and one activation bit per circuit, if it is a digest. -/
def fixedKeyOfSingle (sys : System F D) (m : RawMsg F EF D) : Option D :=
  match m[(shapeMessage (EF := EF) sys).length + sys.circuits.size]? with
  | some (.digest d) => some d
  | _ => none

/-- The first message of a single proof with one activation bit per circuit carries the
fixed-trace commitment of its system after the sizes of the system and the activation bits. -/
theorem fixedKeyOfSingle_singleHeaderMessage (sys : System F D) (d : D) {h : ShardHeader F D}
    (hact : h.active.size = sys.circuits.size) :
    fixedKeyOfSingle sys (singleHeaderMessage (EF := EF) (sys.withFixedCommit d) h) = some d := by
  have hlen : (activeMessage (F := F) (EF := EF) (D := D) h.active).length =
      sys.circuits.size := by
    simp only [activeMessage, List.length_map, Array.length_toList, hact]
  unfold fixedKeyOfSingle singleHeaderMessage
  rw [shapeMessage_withFixedCommit]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp [fixedMessage, System.withFixedCommit]

/-- The empty message carries no key. -/
theorem fixedKeyOfSingle_nil (sys : System F D) : fixedKeyOfSingle (EF := EF) sys [] = none := by
  simp [fixedKeyOfSingle]

/-- A first message decoded by the single-proof variant of `sys.withFixedCommit d` carries the
key `d`. -/
theorem fixedKeyOfSingle_of_dec0 (sys : System F D) (B : Bounds) {d : D} {m : RawMsg F EF D}
    {pre : BatchPreamble F D}
    (h : (singleVariant (EF := EF) (sys.withFixedCommit d) B).dec0 m = some pre) :
    fixedKeyOfSingle sys m = some d := by
  simp only [singleVariant] at h
  obtain ⟨hdr, hdec, -⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hok, he⟩ := decodeBy_eq_some hdec
  rw [← he]
  exact fixedKeyOfSingle_singleHeaderMessage sys d hok.active

end Key

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## A fixed system -/

section FixedSystem

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (θ : ℝ) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
/-- **The queries of a kind in the experiment of the variable-arity single-proof verifier**:
those of the adversary, and at most `shardQueriesPrunedSponge` for the verifier. -/
theorem queryBoundOn_experimentTensorMultiStarkPrunedSponge
    (P : SpongeQuery (SpongeStarkMsg F EF D) D (HashQuery K D) → Prop)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Qs : ℕ}
    (hadv : adv.QueryBoundOn P Qs) (attempt : A → SAttemptPruned F EF D) :
    (experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt).QueryBoundOn P
      (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    (queryBound_shardCompTensorMultiPrunedSponge s₀ M sys hcap B _ _ _).queryBoundOn.bind
      fun _ => queryBoundOn_pure _ 0

/-- `soundness_verifyTensorMultiArityPrunedSpongeJ1_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_sqWith {qlog : Stark.Circuit F → ℕ} [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f (attempt out.1) = true ∧
          CoveredPruned B (attempt out.1) ∧
          ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogSponge_le_sq (s₀ := s₀)
      (doomedL := sdoomedTensorMultiJ1LWith (qlog := qlog) M sys hcap (singleVariant sys B) θ B)
      (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) h0
      (fun msgs _ hlen hd m =>
        ((fractionLE_sdoomedTensorMultiJ1LWith (qlog := qlog)) hheightOk htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots
          hcommit hquery hwidth hpcs hlen m hd).mono_right (hε msgs.length))
      (queryBound_experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt)
      (queryBoundOn_experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B IsSqueezeQ hadvS
        attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyTensorMultiArityPrunedSpongeJ1_goodWith (qlog := qlog)) s₀ M sys hcap θ B hplain h2 hfixed hheightOk
    ((Nat.le_add_right _ _).trans htwo) hshards hN hcast hlb hθρ hgood hf (attempt a) hcomp hacc
    hcov hviol

/-- **`soundness_verifyTensorMultiArityPrunedSpongeJ1`, charging the squeeze queries.** For an
adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability that
the variable-arity single-proof verifier accepts a proof within the bounds for which no tuple of
the Johnson ball satisfies both the constraints and balance in the field is at most
`(Qs + shardQ) * εmax + 3 * (Q + shardQ) ^ 2 / (2 |D|)`, `shardQ = shardQueriesPrunedSponge`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ1_sq [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift (starkTensorCoordMulti M sys hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          CoveredPruned B (attempt out.1) ∧
          ViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ M sys θ l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyTensorMultiArityPrunedSpongeJ1_sqWith (qlog := Stark.quotientLog) (hplain := hplain) (h2 := h2) (hfixed := hfixed) (hheightOk := hheightOk) (htwo := htwo) (hshards := hshards) (hN := hN) (hcast := hcast) (hlb := hlb) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hεpcs := hεpcs) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hadv := hadv) (hadvS := hadvS) (attempt := attempt) (s₀ := s₀) (M := M) (sys := sys) (hcap := hcap) (θ := θ) (B := B)

end FixedSystem

/-! ## The keyed family of the single-proof state functions -/

section Family

variable (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity) (θ : ℝ)
  (B : Bounds)

/-- **The variable-arity Johnson state functions of the systems `sys.withFixedCommit d` at the
single-proof variant.** -/
def sdoomedTensorMultiJ1FamS (d : D) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorMultiJ1L M (sys.withFixedCommit d) hcap (singleVariant (sys.withFixedCommit d) B)
    θ B msgs chals

/-- `sdoomedTensorMultiJ1FamS` with the shape check `shapeOkWith qlog`. -/
def sdoomedTensorMultiJ1FamSWith (qlog : Stark.Circuit F → ℕ) (d : D) (msgs : List (IMsg F EF D K))
    (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedTensorMultiJ1LWith (qlog := qlog) M (sys.withFixedCommit d) hcap (singleVariant (sys.withFixedCommit d) B)
    θ B msgs chals

omit [DecidableEq F] [DecidableEq EF] in
/-- `keyedFamily_sdoomedTensorMultiJ1FamS`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem keyedFamily_sdoomedTensorMultiJ1FamSWith {qlog : Stark.Circuit F → ℕ} :
    KeyedFamily (sdoomedTensorMultiJ1FamSWith (qlog := qlog) (fslots := fslots) (slots := slots) (width := width)
      M sys hcap θ B) (fixedKeyOfSingle (EF := EF) sys) where
  nil := fixedKeyOfSingle_nil sys
  vacuous _ _ _ hk := fun _ hdec _ => absurd (fixedKeyOfSingle_of_dec0 sys B hdec) hk

omit [DecidableEq F] [DecidableEq EF] in
/-- **The single-proof state functions of a family of fixed-trace commitments are keyed by
`fixedKeyOfSingle`.** Each member constrains only transcripts whose first message decodes under
its system. -/
theorem keyedFamily_sdoomedTensorMultiJ1FamS :
    KeyedFamily (sdoomedTensorMultiJ1FamS (fslots := fslots) (slots := slots) (width := width)
      M sys hcap θ B) (fixedKeyOfSingle (EF := EF) sys) :=
  keyedFamily_sdoomedTensorMultiJ1FamSWith (qlog := Stark.quotientLog) (M := M) (sys := sys) (hcap := hcap) (θ := θ) (B := B)

/-- `prob_not_goodLogTensorMultiJ1FamS_le_sq`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem prob_not_goodLogTensorMultiJ1FamS_le_sqWith {qlog : Stark.Circuit F → ℕ} [Fintype K] [Fintype D] [Nonempty D] (s₀ : D)
    (r : ℕ) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri
            (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {Nq Ns : ℕ}
    (hc : c.QueryBound Nq) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l => ¬ GoodLogSponge (doomedAll (sdoomedTensorMultiJ1FamSWith (qlog := qlog) M sys hcap θ B)) s₀ r l)
      c [] ≤
      Ns * εmax + 3 * (Nq : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le_sq h0
    (hstep_doomedAll ((keyedFamily_sdoomedTensorMultiJ1FamSWith (qlog := qlog)) M sys hcap θ B) h0
      fun d msgs _ hlen hd m =>
        (fractionLE_sdoomedTensorMultiJ1LWith (qlog := qlog) (sys := sys.withFixedCommit d) (hcap := hcap) hheightOk
          htwo hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth (hpcs d) hlen m
          hd).mono_right (hε msgs.length))
    hc hcs

/-- **Bad logs of the single-proof family, charging the squeeze queries.** With the hypotheses of
`fractionLE_sdoomedTensorMultiJ1L` for every system `sys.withFixedCommit d`, a computation with at
most `Nq` queries, at most `Ns` of them squeeze queries, fails `GoodLogSponge` for the conjunction
of the family with probability at most `Ns * εmax + 3 * Nq ^ 2 / (2 |D|)`. -/
theorem prob_not_goodLogTensorMultiJ1FamS_le_sq [Fintype K] [Fintype D] [Nonempty D] (s₀ : D)
    (r : ℕ) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri
            (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {Nq Ns : ℕ}
    (hc : c.QueryBound Nq) (hcs : c.QueryBoundOn IsSqueezeQ Ns) :
    prob (fun _ l => ¬ GoodLogSponge (doomedAll (sdoomedTensorMultiJ1FamS M sys hcap θ B)) s₀ r l)
      c [] ≤
      Ns * εmax + 3 * (Nq : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogTensorMultiJ1FamS_le_sqWith (qlog := Stark.quotientLog) (s₀ := s₀) (r := r) (hheightOk := hheightOk) (htwo := htwo) (hεpcs := hεpcs) (hθ0 := hθ0) (hθ1 := hθ1) (hgap := hgap) (hL := hL) (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hpcs := hpcs) (hε := hε) (h0 := h0) (hc := hc) (hcs := hcs) (M := M) (sys := sys) (hcap := hcap) (θ := θ) (B := B)

end Family

/-! ## The verifier and the experiment for a generated key -/

section Defs

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (hcap : 0 < sys.fri.maxLogArity)

/-- **The variable-arity single-proof verifier for a key generated from the fixed traces `T`**,
against an incremental sponge oracle `f`: an attempt `(d, a)` is accepted when `d` is the root of
the tree of the low-degree extensions of `T` under the hasher of the verifier, and the
variable-arity single-proof verifier for `sys.withFixedCommit d` accepts the proof and the claims
`a`. -/
noncomputable def singleTensorFixedMultiAccepts
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : D × SAttemptPruned F EF D) : Bool :=
  (Merkle.root (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))) (fixedMatsF M sys T)
      == a.1) &&
    verifyTensorMultiArityPrunedSpongeAccepts s₀ M (sys.withFixedCommit a.1) f a.2

/-- `singleTensorFixedMultiAccepts` with the shape check `shapeOkWith qlog`. -/
noncomputable def singleTensorFixedMultiAcceptsWith (qlog : Stark.Circuit F → ℕ)
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : D × SAttemptPruned F EF D) : Bool :=
  (Merkle.root (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))) (fixedMatsF M sys T)
      == a.1) &&
    verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M (sys.withFixedCommit a.1) f a.2

/-- **The experiment of the variable-arity single-proof verifier for a key generated from `T`**:
the adversary, whose attempt names a digest `d`, claims and a proof; the computation of the root
of the tree of the fixed traces by oracle queries; the verification of the proof within the
bounds, for `sys.withFixedCommit d`. -/
noncomputable def experimentTensorMultiFixedSingle (B : Bounds) {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → D × SAttemptPruned F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (merkleRootComp spongeIface (fixedMats M sys T)).bind fun _ =>
      (shardCompTensorMultiPrunedSponge s₀ M (sys.withFixedCommit (attempt a).1) hcap B
        (attempt a).2.proof
        (firstMessage (sys.withFixedCommit (attempt a).1) (attempt a).2.proof
          (attempt a).2.claims) []).bind fun b => .pure (a, b)

end Defs

/-! ## Query bounds of the experiment -/

section Queries

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F)
  (hcap : 0 < sys.fri.maxLogArity) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardTensorMultiFixedSingle {A : Type}
    (attempt : A → D × SAttemptPruned F EF D) (a : A) :
    (shardCompTensorMultiPrunedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M (sys.withFixedCommit (attempt a).1) hcap B (attempt a).2.proof
      (firstMessage (sys.withFixedCommit (attempt a).1) (attempt a).2.proof
        (attempt a).2.claims) []).QueryBound
        (shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  queryBound_shardCompTensorMultiPrunedSponge s₀ M (sys.withFixedCommit (attempt a).1) hcap B
    _ _ _

omit [DecidableEq F] [DecidableEq EF] in
/-- **The queries of the experiment**: those of the adversary, those of the root computation and
at most `shardQueriesPrunedSponge` for the verifier. -/
theorem queryBound_experimentTensorMultiFixedSingle {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → D × SAttemptPruned F EF D) :
    (experimentTensorMultiFixedSingle s₀ M sys T hcap B adv attempt).QueryBound
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
        fixedRootQueries M sys T) := by
  refine (hadv.bind fun a => (queryBound_merkleRootComp spongeIface (fixedMats M sys T)).bind
    fun _ => (queryBound_shardTensorMultiFixedSingle s₀ M sys hcap B attempt a).bind fun _ =>
      queryBound_pure _ 0).mono ?_
  unfold fixedRootQueries
  omega

omit [DecidableEq F] [DecidableEq EF] in
/-- **The squeeze queries of the experiment**: those of the adversary, and at most
`shardQueriesPrunedSponge` for the verifier; the root computation makes none. -/
theorem queryBoundOn_experimentTensorMultiFixedSingle {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Qs : ℕ}
    (hadv : adv.QueryBoundOn IsSqueezeQ Qs) (attempt : A → D × SAttemptPruned F EF D) :
    (experimentTensorMultiFixedSingle s₀ M sys T hcap B adv attempt).QueryBoundOn IsSqueezeQ
      (Qs + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  have hroot : (merkleRootComp (spongeIface (Msg := SpongeStarkMsg F EF D)
      (Chal := UTensorChal K fslots slots width)) (fixedMats M sys T)).QueryBoundOn
        IsSqueezeQ 0 :=
    queryBoundOn_nodeFromComp _ (fun _ h => h) (fun _ _ h => h) _ _ 0 0
  exact (hadv.bind fun a => hroot.bind fun _ =>
    (queryBound_shardTensorMultiFixedSingle s₀ M sys hcap B attempt a).queryBoundOn.bind
      fun _ => queryBoundOn_pure _ 0).mono (by omega)

end Queries

/-! ## The witness of a good log -/

section Witness

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (θ : ℝ) (B : Bounds)

omit [DecidableEq F] [DecidableEq EF] [DecidableEq K] in
/-- `preOk_of_verifyTensorMultiArityPrunedSpongeAccepts`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem preOk_of_verifyTensorMultiArityPrunedSpongeAcceptsWith {qlog : Stark.Circuit F → ℕ}
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x} {a : SAttemptPruned F EF D}
    (hacc : verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M sys f a = true)
    (hcov : CoveredPruned B a) (hshards : 1 ≤ B.shards) : PreOk sys B a.preamble := by
  have hshape : Stark.shapeOkWith qlog sys a.proof = true := by
    simp only [verifyTensorMultiArityPrunedSpongeAcceptsWith, verifyTensorMultiArityPrunedAcceptsWith,
      Stark.verifyTensorMultiArityWith, Bool.and_eq_true] at hacc
    exact hacc.1.1
  have hhdr := (headerOk_of_shapeOkSWith (qlog := qlog)) sys B hshape hcov.claims hcov.claim_len
  exact ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
    Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩

omit [DecidableEq F] [DecidableEq EF] [DecidableEq K] in
/-- **The preamble of an accepted single proof is within the bounds**: its one header passes the
header check, by the shape check of the verifier, when one shard is allowed. -/
theorem preOk_of_verifyTensorMultiArityPrunedSpongeAccepts
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x} {a : SAttemptPruned F EF D}
    (hacc : verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : CoveredPruned B a) (hshards : 1 ≤ B.shards) : PreOk sys B a.preamble :=
  preOk_of_verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := Stark.quotientLog) (hacc := hacc) (hcov := hcov) (hshards := hshards) (s₀ := s₀) (M := M) (sys := sys) (B := B)

/-- `exists_witness_of_acceptsMultiSingle`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem exists_witness_of_acceptsMultiSingleWith {qlog : Stark.Circuit F → ℕ} (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) {d : D}
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1FamSWith (qlog := qlog) M sys hcap θ B d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSponge s₀ M (sys.withFixedCommit d) hcap B a.proof
      (firstMessage (sys.withFixedCommit d) a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog := qlog) s₀ M (sys.withFixedCommit d) f a = true)
    (hcov : CoveredPruned B a) :
    PreOk (sys.withFixedCommit d) B a.preamble ∧
      Stark.shapeOkWith qlog (sys.withFixedCommit d) a.proof = true ∧
      ∃ β γ acc0 : K, ∃ accs : Array K,
        SingleShardSoundJ M (sys.withFixedCommit d) θ (M.baseRows (spongeCommittedRow l))
          a.preamble ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩
          a.proof.stage2Commit a.proof.quotientCommit β γ acc0 accs := by
  have hj := (verifyTensorMultiArityPrunedSpongeJ1_goodWith (qlog := qlog)) s₀ M (sys.withFixedCommit d) hcap θ B
    hplain h2 hfixed hheightOk htwo hshards
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hlb hθρ hgood hf
    a hout hacc hcov
  have hshape : Stark.shapeOkWith qlog (sys.withFixedCommit d) a.proof = true := by
    have h := hacc
    simp only [verifyTensorMultiArityPrunedSpongeAcceptsWith, verifyTensorMultiArityPrunedAcceptsWith,
      Stark.verifyTensorMultiArityWith, Bool.and_eq_true] at h
    exact h.1.1
  have hhdr := (headerOk_of_shapeOkSWith (qlog := qlog)) (sys.withFixedCommit d) B hshape hcov.claims hcov.claim_len
  set lu := lookupOfTensorPruned M (sys.withFixedCommit d) (spongeToFS s₀ f) a
  refine ⟨⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩, hshape,
    M.ext.toModel lu.1, M.ext.toModel lu.2, M.ext.toModel (claimsAccumulator lu.1 lu.2 a.claims).2,
    a.proof.intermediateAccumulators.map M.ext.toModel, ?_⟩
  by_contra hn
  exact hj hn

/-- **The witness of an accepted single proof in a good log, variable arity.** Let the log be
good for the member of the family at the digest `d`, and let the variable-arity single-proof
verifier of `sys.withFixedCommit d` accept a proof within the bounds. Then the preamble of the
proof (one header, no messages) is within the bounds, the proof passes the shape check, and there
are lookup challenges and accumulators at which one tuple of the pullback Johnson ball of the
proof satisfies every constraint of every active circuit and has lookup messages balanced in the
field (`SingleShardSoundJ`). -/
theorem exists_witness_of_acceptsMultiSingle (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain)
    (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) {d : D}
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJ1FamS M sys hcap θ B d) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSponge s₀ M (sys.withFixedCommit d) hcap B a.proof
      (firstMessage (sys.withFixedCommit d) a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorMultiArityPrunedSpongeAccepts s₀ M (sys.withFixedCommit d) f a = true)
    (hcov : CoveredPruned B a) :
    PreOk (sys.withFixedCommit d) B a.preamble ∧
      Stark.shapeOk (sys.withFixedCommit d) a.proof = true ∧
      ∃ β γ acc0 : K, ∃ accs : Array K,
        SingleShardSoundJ M (sys.withFixedCommit d) θ (M.baseRows (spongeCommittedRow l))
          a.preamble ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩
          a.proof.stage2Commit a.proof.quotientCommit β γ acc0 accs :=
  exists_witness_of_acceptsMultiSingleWith (qlog := Stark.quotientLog) (hplain := hplain) (h2 := h2) (hfixed := hfixed) (hheightOk := hheightOk) (htwo := htwo) (hshards := hshards) (hN := hN) (hcast := hcast) (hlb := hlb) (hθρ := hθρ) (hgood := hgood) (hf := hf) (a := a) (hout := hout) (hacc := hacc) (hcov := hcov) (s₀ := s₀) (M := M) (sys := sys) (hcap := hcap) (θ := θ) (B := B)

end Witness

/-! ## Soundness for a generated key -/

section Sound

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (hcap : 0 < sys.fri.maxLogArity) (B : BatchBounds)

/-- **Soundness of the variable-arity single-proof verifier for a key generated from fixed
traces, with lookup balance in the field, charging the squeeze queries.** Let the key be generated
from the fixed traces `T`, which pass the shape check `fixedTraceOk`, with the hypotheses of
`soundness_verifyTensorMultiArityPrunedSpongeJ1_sq` for every system `sys.withFixedCommit d`. For
an adversary with at most `Q` queries, at most `Qs` of them squeeze queries, the probability that
the verifier accepts an attempt `(d, a)` (`singleTensorFixedMultiAccepts`), `a` within the bounds,
whose preamble (the header the proof and its claims describe, no messages) does not satisfy
`OneShardStatementHoldsField`, is at most
`(Qs + shardQ) * εmax + 3 * (Q + shardQ + fixedRootQueries) ^ 2 / (2 |D|)`,
`shardQ = shardQueriesPrunedSponge`. -/
theorem soundness_singleTensorFixedMultiField_sq [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri
            (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          singleTensorFixedMultiAccepts s₀ M sys T f (attempt out.1) = true ∧
          CoveredPruned B.toBounds (attempt out.1).2 ∧
          ¬ OneShardStatementHoldsField M sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ M sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) +
          fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedTensorMultiJ1FamS (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys hcap θ B.toBounds
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiJ1FamS_le_sq M sys hcap θ B.toBounds s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentTensorMultiFixedSingle s₀ M sys T hcap B.toBounds hadv attempt)
      (queryBoundOn_experimentTensorMultiFixedSingle s₀ M sys T hcap B.toBounds hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set sa := (attempt a).2 with hsa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [singleTensorFixedMultiAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  -- The tree of the fixed traces is known to the log, with root `d`.
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  -- The witness of the member `d`.
  have hgood' : GoodLogSponge (sdoomedTensorMultiJ1FamS M sys hcap θ B.toBounds d) s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  obtain ⟨hpre', hshape, β, γ, acc0, accs, V, hVball, hVok, hVbal⟩ :=
    exists_witness_of_acceptsMultiSingle s₀ M sys hcap θ B.toBounds hplain h2 hfixed hheightOk
      ((Nat.le_add_right _ _).trans htwo) hshards hN hcast hlb hθρ hgood' hf sa hcomp hacc hcov
  have hhdr1 : sa.preamble.headers =
      #[⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩] := rfl
  have hok' : HeaderOk sys' B.toBounds
      ⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩ :=
    hpre'.header _ (by rw [hhdr1]; simp)
  have hpre : PreOk sys B.toBounds sa.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (starkShape sys' M.extData.d sa.proof.active sa.proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys') hheightOk hok').trans htwo
  exact hnot ⟨_, fieldWitness_oneShardTuple hpre hhdr1
    (fun i j => hVball.1 i j)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_shapeOk hshape rfl rfl) htwoH hθ hVball i hfix j hj)
    hVok hVbal⟩

/-- **Soundness of the variable-arity single-proof verifier for a key generated from fixed
traces, charging the squeeze queries.** The hypotheses of
`soundness_singleTensorFixedMultiField_sq` and the key check `oneShardBalanceKeyOk` of integer
balance in characteristic `char`. For an adversary with at most `Q` queries, at most `Qs` of them
squeeze queries, the probability that the verifier accepts an attempt `(d, a)`
(`singleTensorFixedMultiAccepts`), `a` within the bounds, with claims that pass `statementOk`,
whose preamble does not satisfy `OneShardStatementHolds`, is at most
`(Qs + shardQ) * εmax + 3 * (Q + shardQ + fixedRootQueries) ^ 2 / (2 |D|)`,
`shardQ = shardQueriesPrunedSponge`. -/
theorem soundness_singleTensorFixedMulti_sq [Fintype K] [Fintype D] [Nonempty D] {char : ℕ}
    [CharP K char]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (d : D) (v : ShardView F EF D K) (hs : SupportedJ M (sys.withFixedCommit d) v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri
            (v.shape M (sys.withFixedCommit d))))
          (PcsRbr.doomedTensorMultiJoint (hs.sup.paramsMulti hcap).ldt
            (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M (sys.withFixedCommit d) hs.sup hcap) θ
            (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hkey : oneShardBalanceKeyOk char B sys = true) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          singleTensorFixedMultiAccepts s₀ M sys T f (attempt out.1) = true ∧
          CoveredPruned B.toBounds (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.preamble)
            (attempt out.1).2.preamble.messages = true ∧
          ¬ OneShardStatementHolds M sys T B (attempt out.1).2.preamble)
      (experimentTensorMultiFixedSingle s₀ M sys T hcap B.toBounds adv attempt) [] ≤
      (Qs + shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) +
          fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedTensorMultiJ1FamS (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys hcap θ B.toBounds
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiJ1FamS_le_sq M sys hcap θ B.toBounds s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentTensorMultiFixedSingle s₀ M sys T hcap B.toBounds hadv attempt)
      (queryBoundOn_experimentTensorMultiFixedSingle s₀ M sys T hcap B.toBounds hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hstmt, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set sa := (attempt a).2 with hsa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [singleTensorFixedMultiAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hknown₁ : TreeKnown l₁ r (fixedMats M sys T) := outcome_spongeMerkleRoot hroot
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats M sys T) = r :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : r = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ M sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats M sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hgood' : GoodLogSponge (sdoomedTensorMultiJ1FamS M sys hcap θ B.toBounds d) s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  obtain ⟨hpre', hshape, β, γ, acc0, accs, V, hVball, hVok, hVbal⟩ :=
    exists_witness_of_acceptsMultiSingle s₀ M sys hcap θ B.toBounds hplain h2 hfixed hheightOk
      ((Nat.le_add_right _ _).trans htwo) hshards hN hcast hlb hθρ hgood' hf sa hcomp hacc hcov
  have hhdr1 : sa.preamble.headers =
      #[⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩] := rfl
  have hok' : HeaderOk sys' B.toBounds
      ⟨sa.proof.active, sa.proof.stage1Commit, sa.proof.logDegrees, sa.claims⟩ :=
    hpre'.header _ (by rw [hhdr1]; simp)
  have hpre : PreOk sys B.toBounds sa.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (starkShape sys' M.extData.d sa.proof.active sa.proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys') hheightOk hok').trans htwo
  exact hnot (oneShardStatementHolds_of_witness (char := char) hpre hhdr1
    (fun i j => hVball.1 i j)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_shapeOk hshape rfl rfl) htwoH hθ hVball i hfix j hj)
    hVok hVbal hkey hstmt)

end Sound

end Cryptix.CertiFRI.Exec.Stark
