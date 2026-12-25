import CryptixProofs.CertiFRI.Exec.Stark.OneShardFamily
import CryptixProofs.CertiFRI.Exec.Stark.OneShardFixedBall
import CryptixProofs.CertiFRI.Exec.Stark.OneShardStatement

/-!
# Soundness of the one-shard tensor verifier for a key generated from fixed traces

The unpinned tensor batch verifier (`Stark.verifyBatchTensor`) with one shard has a Johnson-regime
soundness theorem with lookup balance in the field for one system
(`soundness_verifyBatchTensorPrunedSpongeJ1`, `Exec/Stark/SoundnessTensorJohnsonLogup.lean`). This
file states it for a key generated from explicit fixed traces `T` in the random-oracle model, as
`soundness_pinnedFixed_sq` (`Exec/Stark/SoundnessPinnedFixed.lean`) does for the pinned verifier:

* the commitment `d` of the key is the root of the tree of the low-degree extensions of `T`,
  computed by oracle queries in the experiment (`batchExperimentTensorFixed`), and the verifier
  runs with `sys.withFixedCommit d`;
* the round error is charged to the squeeze queries only;
* the conclusion is the statement `OneShardStatementHolds`: one tuple per active circuit of the
  shard, of degree at most the trace height, whose fixed coordinates are the interpolants of `T`,
  on which every constraint vanishes on every row, and whose lookup messages, with the claims and
  the messages of the batch, are balanced over the integers message by message.

## Proof

The state functions of the systems `sys.withFixedCommit d` form a family keyed by the first
message (`keyedFamily_sdoomedTensorJ1L`): one bad-log bound covers every digest. In a good log
the deterministic theorem of one system gives a tuple of the pullback Johnson ball of the shard
(`exists_witness_of_accepts`). The root computation leaves the tree of `T` known to the log with
root `d`, and the log has no collision: the fixed coordinates of the tuple are the interpolants of
`T` (`inShardBall_fixed_eq_fixedInterp`). With one shard the lookup messages of the traces are at
most `Σ_c 2 ^ maxLogDegree · lookups_c`, a quantity of the key, which the check
`oneShardBalanceKeyOk` keeps below the characteristic together with the claims and the messages:
balance in the field is balance over the integers (`oneShardStatementHolds_of_witness`).

## Main result

* `soundness_tensorFixed_sq`: **the probability bound**
  `(Qs + S · shardQ) · εmax + 3 · (Q + S · shardQ + fixedRootQueries) ^ 2 / (2 |D|)`, `S = 1`,
  `shardQ = shardQueriesPrunedSponge`, for an adversary with at most `Q` queries, at most `Qs` of
  them squeeze queries.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle
  Cryptix.CertiFRI.Merkle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (T : FixedTrace F) (θ : ℝ)
  (B : BatchBounds)

/-- **Soundness of the one-shard tensor batch verifier for a key generated from fixed traces,
charging the squeeze queries.** Let the key be generated from the fixed traces `T`, which pass
the shape check `fixedTraceOk`, with the hypotheses of `soundness_verifyBatchTensorPrunedSpongeJ1`
for every system `sys.withFixedCommit d` (one shard: `B.shards = 1`), and the key check
`oneShardBalanceKeyOk` of integer balance in characteristic `char`. For an adversary with at most
`Q` queries, at most `Qs` of them squeeze queries, the probability that the verifier accepts an
attempt `(d, a)` (`tensorFixedAccepts`), `a` within the bounds `B`, with claims and messages that
pass `statementOk`, whose statement does not hold (`OneShardStatementHolds`), is at most
`(Qs + B.shards * shardQ) * εmax + 3 * (Q + B.shards * shardQ + fixedRootQueries) ^ 2 / (2 |D|)`,
`shardQ = shardQueriesPrunedSponge`. -/
theorem soundness_tensorFixed_sq [Fintype K] [Fintype D] [Nonempty D] {char : ℕ} [CharP K char]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (htwo : sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity (F := F))
    (hshards1 : B.shards = 1) {N : ℕ} (hN : BoundsLE sys B.toBounds N)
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
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M (sys.withFixedCommit d)))
          (PcsRbr.doomedTensorJoint hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M (sys.withFixedCommit d) hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ1 M sys B.toBounds L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    (hkey : oneShardBalanceKeyOk char B sys = true) (hT : fixedTraceOk sys T = true)
    {A : Type} {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q Qs : ℕ}
    (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → D × BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          tensorFixedAccepts s₀ M sys T f (attempt out.1) = true ∧
          BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
          statementOk sys (preambleClaims (attempt out.1).2.preamble)
            (attempt out.1).2.preamble.messages = true ∧
          ¬ OneShardStatementHolds M sys T B (attempt out.1).2.preamble)
      (batchExperimentTensorFixed s₀ M sys T B.toBounds adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPrunedSponge sys B.toBounds (TwoAdicOps.twoAdicity (F := F)) :
          ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B.toBounds
          (TwoAdicOps.twoAdicity (F := F)) + fixedRootQueries M sys T : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  have hθ : 1 < θ * 2 ^ sys.fri.logBlowup := by
    have h1 : (1 / 2 : ℝ) ^ sys.fri.logBlowup * 2 ^ sys.fri.logBlowup = 1 := by
      rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ sys.fri.logBlowup := by positivity
    nlinarith
  have hkeyed := keyedFamily_sdoomedTensorJ1L (fslots := fslots) (slots := slots)
    (width := width) (EF := EF) M sys θ B.toBounds N
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorJ1Fam_le_sq M sys θ B.toBounds N s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) hheightOk htwo hεpcs hθ0
      hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorFixed s₀ M sys T B.toBounds hadv attempt)
      (queryBoundOn_batchExperimentTensorFixed s₀ M sys T B.toBounds hadvS attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hstmt, hnot⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨r, l₁, hroot, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₂, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  set d := (attempt a).1 with hd
  set pa := (attempt a).2 with hpa
  set sys' := sys.withFixedCommit d with hsys'
  simp only [tensorFixedAccepts, Bool.and_eq_true, beq_iff_eq] at hacc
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
  -- The witness of the deterministic theorem.
  have hgood' : GoodLogSponge (sdoomedTensorJ1Fam M sys θ B.toBounds N d) s₀
      (starkSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := F))) l :=
    goodLogSponge_of_doomedAll hkeyed hgood d
  obtain ⟨hdr, proof, hhdr1, hpre', hshape, hactive, hlogs, β, γ, acc0, accs, V, hVball, hVok,
      hVbal⟩ :=
    exists_witness_of_accepts s₀ M sys θ B.toBounds hplain h2 hfixed hheightOk
      ((Nat.le_add_right _ _).trans htwo) hshards1 hN hcast hlb hθρ hgood' hf pa hcomp hacc hcov
  have hmem : hdr ∈ pa.preamble.headers := by
    rw [hhdr1]
    simp
  have hok' : HeaderOk sys' B.toBounds hdr := hpre'.header hdr hmem
  have hpre : PreOk sys B.toBounds pa.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  have htwoH : logMaxHeight sys'.fri.logBlowup
      (starkShape sys' M.extData.d hdr.active hdr.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F) :=
    (logMaxHeight_le_of_headerOk (M := M) (sys := sys') hheightOk hok').trans htwo
  exact hnot (oneShardStatementHolds_of_witness (char := char) hpre hhdr1
    (fun i j => hVball.1 i j)
    (fun i hfix j hj => inShardBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_shapeOk hshape hactive hlogs) htwoH hθ hVball i hfix j hj)
    hVok hVbal hkey hstmt)

end Cryptix.CertiFRI.Exec.Stark
