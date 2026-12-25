import CryptixProofs.CertiFRI.P3.ByteLinkPinned
import CryptixProofs.CertiFRI.P3.PinnedSim
import CryptixProofs.CertiFRI.P3.TranscriptSimSq

/-!
# The pinned byte-level verifier, charging the round error to squeeze queries

The transcript hybrid (`P3/ByteLinkHybrid.lean`) turns a byte-level adversary with at most `Q`
queries into a field-level adversary with at most `c · (Q + N)` queries, `c` the number of
coordinate queries per byte-level query of the simulator. For the pinned verifier
`c = S + 11` grows with the bound `S` on the number of shards: a transcript hash absorbs up to
`S + 1` digests, one sponge step each. Those sponge steps absorb; only the squeeze queries can flip
the state function of the verifier (`Exec/Stark/SoundnessPinnedSq.lean`), and the simulator makes
at most five coordinate queries of squeeze queries per byte-level query
(`P3/TranscriptSimSq.lean`). So the round error is charged `5 · (Q + N)` times, plus the
verifier's own queries; the count `c · (Q + N)` enters the collision terms only, over `2 ^ 256`.

## Main results

* `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked_sq`: the field-level bound at `v6`
  over `GoldilocksExt3` with the checks of an admissible key:
  `(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ) ^ 2 / (2 |D|)` for an adversary
  with at most `Q` queries, at most `Qs` of them squeeze queries.
* `TranscriptSimulator.queryBoundOn_adversary`: the simulated adversary makes at most
  `c_sq · (Q + N)` queries of a kind when the step of the simulator makes at most `c_sq`
  coordinate queries of queries of that kind.
* `PinnedTranscriptSimulationSq`: `PinnedTranscriptSimulation` with a bound `c_sq` on the
  coordinate queries of squeeze queries per byte-level query;
  `PinnedSim.pinnedTranscriptSimulationSq_of`: it holds with `c_sq = 5` for the simulator of
  `P3/TranscriptSim.lean`, from the coupling and the walk.
* `prob_byteExperiment_pinned_le_sq`: the byte-level experiment accepts a batch bad for every ideal
  log and oracle with probability at most
  `(c_sq (Q + N) + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (c (Q + N) + S · shardQ) ^ 2 / 2 ^ 257
  + hybridLoss c N Q`.
-/

namespace Cryptix.CertiFRI.P3.GoldilocksExt3

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr OracleComp Cryptix.CertiFRI.P3.Exec

variable {D : Type} [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
  {fslots slots width : ℕ} (B : BatchBounds)

/-- `soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked_sq`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked_sqWith
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (s₀ : D)
    (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys false f
            (attempt out.1) = true ∧
            BatchCoveredPinned sys B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  obtain ⟨hC, hZ, hpin, hβ, hγ, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  exact soundness_verifyBatchPinnedPrunedSpongeJ_sqWith (qlog := qlog) s₀ starkModel sys (569 / 1024) B.toBounds
    false (fun c hc => hplain c (Array.mem_toList_iff.mp hc)) Fp3Model.two_ne_zero
    (Admissible.mainWidthOk_sound hmainOk) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (L := 5) (by rw [hbl]; norm_num)
    (by positivity) hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorP_v6_569 sys hbl hqn hqpow v hs)
    (roundErrP_le_128 sys B.toBounds 5 hC hZ hβ hγ hpin) (by positivity) hadv hadvS attempt

/-- **The pinned batch verifier at `v6` over `GoldilocksExt3`, charging the squeeze queries**,
with the checks of an admissible key: for an adversary with at most `Q` queries, at most `Qs` of
them squeeze queries, the bound
`(Qs + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (Q + S · shardQ) ^ 2 / (2 |D|)`. -/
theorem soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked_sq (s₀ : D)
    (sys : System Goldilocks D)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 B sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width) A}
    {Q Qs : ℕ} (hadv : adv.QueryBound Q) (hadvS : adv.QueryBoundOn IsSqueezeQ Qs)
    (attempt : A → PAttemptPruned Goldilocks GoldilocksExt3 D) :
    prob (fun out l =>
        ∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 D Fp3Model fslots slots width x,
          (∀ x y, l.dlookup x = some y → f x = y) ∧
            batchPinnedPrunedSpongeAccepts s₀ starkModel sys false f (attempt out.1) = true ∧
            BatchCoveredPinned sys B.toBounds (attempt out.1) ∧
            BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (batchExperimentPinnedSponge s₀ starkModel sys B.toBounds false adv attempt) [] ≤
      (Qs + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((Q + B.shards * shardQueriesPinnedSponge sys B.toBounds 32 : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked_sqWith (qlog := Stark.quotientLog)
    (s₀ := s₀) (sys := sys) (hbl := hbl) (hqn := hqn) (hqpow := hqpow) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots)
    (hcommit := hcommit) (hquery := hquery) (hwidth := hwidth) (hadv := hadv) (hadvS := hadvS)
    (attempt := attempt) ..

end Cryptix.CertiFRI.P3.GoldilocksExt3

namespace Cryptix.CertiFRI.P3.ByteLinkHybrid

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle ByteLink

variable {X' : Type} [DecidableEq X'] {Y' : X' → Type} {n : X' → ℕ}
  {B : (x : X') → Fin (n x) → Type} [∀ x i, Fintype (B x i)] {e : ∀ x, Y' x ≃ ∀ i, B x i} {Att : Type}
  {accepts : (∀ x, Y' x) → Att → Bool} {Accepts : Log ByteAns → Att → Prop}
  {ByteBad : Log ByteAns → Prop} {IdealBad : Log Y' → Prop} {c : ℕ}

/-- **The queries of a kind of the simulated adversary**: at most `c_sq` per query of the
byte-level experiment, when the step of the simulator makes at most `c_sq` coordinate queries of
queries of that kind. -/
theorem TranscriptSimulator.queryBoundOn_adversary
    (S : TranscriptSimulator e accepts Accepts ByteBad IdealBad c) {P : X' → Prop} {csq : ℕ}
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => P p.1) csq)
    {A : Type} {verifyM : Att → OracleComp ByteAns Bool} {N : ℕ}
    (hv : ∀ a, (verifyM a).QueryBound N) {adv : OracleComp ByteAns A} {Q : ℕ}
    (hadv : adv.QueryBound Q) (attempt : A → Att) :
    (S.adversary verifyM adv attempt).QueryBoundOn P (csq * (Q + N)) := by
  have h := queryBoundOn_simulate (queryBoundOn_memo hsq) _ _ (S.init, [])
    (queryBound_byteExperiment hv hadv attempt)
  rw [Nat.mul_comm] at h
  exact ((queryBoundOn_merge e _ _ h).bind fun _ => queryBoundOn_pure _ 0).mono
    (by rw [Nat.add_zero])

end Cryptix.CertiFRI.P3.ByteLinkHybrid

namespace Cryptix.CertiFRI.P3.ByteLinkPinned

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire Encoding ByteOracle ByteLink GoldilocksExt3 ByteLinkHybrid

/-- `PinnedTranscriptSimulationSq`, with the shape check `shapeOkWith qlog`. -/
def PinnedTranscriptSimulationSqWith (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ)
    (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots width N c csq : ℕ) : Prop :=
  ∃ (verifyM : PinnedBatch → OracleComp ByteAns Bool) (Accepts : Log ByteAns → PinnedBatch → Prop)
    (z₀ : Digest),
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb) N verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    ∃ S : IdealSimulator fslots slots width s₀ z₀
      (fun f pb => batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys P.multiArity f pb) Accepts c,
      ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq

/-- **The transcript simulator of the pinned byte-level check, with a count of squeeze
queries**: `PinnedTranscriptSimulation`, with a simulator whose step makes at most `csq`
coordinate queries of squeeze queries (`IsSqueezeQ`) besides at most `c` coordinate queries in
all. -/
def PinnedTranscriptSimulationSq (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (s₀ : Digest) (fslots slots width N c csq : ℕ) : Prop :=
  ∃ (verifyM : PinnedBatch → OracleComp ByteAns Bool) (Accepts : Log ByteAns → PinnedBatch → Prop)
    (z₀ : Digest),
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM ∧
    (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
    ∃ S : IdealSimulator fslots slots width s₀ z₀
      (fun f pb => batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb) Accepts c,
      ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq

/-- `prob_byteExperiment_pinned_le_sq`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem prob_byteExperiment_pinned_le_sqWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {s₀ z₀ : Digest} {fslots slots width N c csq : ℕ}
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {verifyM : PinnedBatch → OracleComp ByteAns Bool} {Accepts : Log ByteAns → PinnedBatch → Prop}
    (hv : ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb) N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    (S : IdealSimulator fslots slots width s₀ z₀
      (fun f pb => batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys P.multiArity f pb) Accepts c)
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → PinnedBatch) :
    prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width))
          (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x),
          BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ((csq * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLoss c N Q := by
  have hlink : prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width))
          (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x),
          BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      prob (fun out l =>
          (∃ f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x,
            (∀ x y, l.dlookup x = some y → f x = y) ∧
              batchPinnedPrunedSpongeAcceptsWith qlog s₀ starkModel sys P.multiArity f
                (attempt out.1) = true) ∧
            BatchCoveredPinned sys P.bounds.toBounds (attempt out.1) ∧
            ∀ (l' : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                width))
              (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots
                width x),
              BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l' f (attempt out.1))
        (batchExperimentPinnedSponge s₀ starkModel sys P.bounds.toBounds P.multiArity
          (S.adversary verifyM adv attempt) attempt) [] + hybridLoss c N Q :=
    prob_byteExperiment_le_hybridLoss S hv hfaith adv hadv attempt _
      (fun a => BatchCoveredPinned sys P.bounds.toBounds a ∧ ∀ l f,
        BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f a)
      (fun _ _ hacc hbad => ⟨(batchCoveredPinned_of_pinnedBatchCheckOfWith (qlog := qlog)) hacc, hbad⟩) _
      fun _ _ _ _ h => outcome_bind_pure_fst h
  have hideal := soundness_verifyBatchPinnedPrunedSpongeJ_v6_569_checked_sqWith (qlog := qlog) P.bounds s₀ sys hbl
    hqn hqpow hadm hpinOk hmainOk hfslots hslots hcommit hquery hwidth
    (S.queryBound_adversary hv.queryBound hadv attempt)
    (S.queryBoundOn_adversary hsq hv.queryBound hadv attempt) attempt
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat, ← hma,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hideal
  refine hlink.trans (add_le_add ((prob_mono (fun out l hE => ?_) _ _).trans hideal) le_rfl)
  obtain ⟨⟨f, hfl, hacc⟩, hcov, hbad⟩ := hE
  exact ⟨f, hfl, hacc, hcov, hbad l f⟩

/-- **The pinned byte-level experiment, charging the round error to squeeze queries.** For a
computation `verifyM` of the pinned byte-level check with at most `N` queries, whose accepting
runs satisfy `Accepts`, and a transcript simulator with at most `c` coordinate queries and at
most `csq` coordinate queries of squeeze queries per byte-level query: a byte-level adversary
with at most `Q` queries makes the check accept an attempt that is bad for every ideal log and
oracle with probability at most
`(csq (Q + N) + S · shardQ) · (3 / 4) / 2 ^ 128 + 3 (c (Q + N) + S · shardQ) ^ 2 / 2 ^ 257
+ hybridLoss c N Q`. -/
theorem prob_byteExperiment_pinned_le_sq {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false)
    (hbl : sys.fri.logBlowup = 2) (hqn : 128 ≤ sys.fri.numQueries)
    (hqpow : sys.fri.queryPowBits = 20) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {s₀ z₀ : Digest} {fslots slots width N c csq : ℕ}
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hcommit : sys.fri.commitPowBits ≤ width) (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : 32 ≤ width)
    {verifyM : PinnedBatch → OracleComp ByteAns Bool} {Accepts : Log ByteAns → PinnedBatch → Prop}
    (hv : ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb) N verifyM)
    (hfaith : ∀ a l, Outcome (verifyM a) l true l → Accepts l a)
    (S : IdealSimulator fslots slots width s₀ z₀
      (fun f pb => batchPinnedPrunedSpongeAccepts s₀ starkModel sys P.multiArity f pb) Accepts c)
    (hsq : ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) csq)
    {A : Type} (adv : OracleComp ByteAns A) {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → PinnedBatch) :
    prob (fun out _ => out.2 = true ∧
        ∀ (l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width))
          (f : ∀ x, STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width x),
          BatchViolatesPinnedJ s₀ starkModel sys (569 / 1024) l f (attempt out.1))
      (byteExperiment verifyM adv attempt) [] ≤
      ((csq * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((c * (Q + N) + P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 :
          ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLoss c N Q :=
  prob_byteExperiment_pinned_le_sqWith (qlog := Stark.quotientLog) (hma := hma) (hbl := hbl)
    (hqn := hqn) (hqpow := hqpow) (hadm := hadm) (hpinOk := hpinOk) (hmainOk := hmainOk)
    (hfslots := hfslots) (hslots := hslots) (hcommit := hcommit) (hquery := hquery)
    (hwidth := hwidth) (hv := hv) (hfaith := hfaith) (S := S) (hsq := hsq) (adv := adv)
    (hadv := hadv) (attempt := attempt) ..

end Cryptix.CertiFRI.P3.ByteLinkPinned

namespace Cryptix.CertiFRI.P3.PinnedSim

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteLinkPinned
open Cryptix.CertiFRI.P3.Wire

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- `pinnedTranscriptSimulationSq_of`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedTranscriptSimulationSq_ofWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false) {G : Grammar} {s₀ : Digest}
    (hcoup : Coupling G s₀ fslots slots) (hwalk : WalkWith qlog P key sys G s₀ fslots slots) :
    PinnedTranscriptSimulationSqWith qlog P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (G.maxDigests + 10)
      5 := by
  obtain ⟨verifyM, hv, hfaith⟩ := exists_faithfulWith (qlog := qlog) P key sys
  refine ⟨verifyM, StrictAcceptsWith qlog P key sys, prefixDigest G.initBytes, hv, hfaith,
    simulator DigestWords.digestWords .v6Batch G s₀ (prefixDigest G.initBytes) _ _ ?_,
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch G s₀ s x⟩
  intro l st l' L pb hr hco hb hb' hacc f hf
  have hs := hacc (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs
  unfold batchPinnedPrunedSpongeAcceptsWith
  rw [hma]
  exact hwalk l f (hcoup l st l' L f hr hco hb hb' hf) pb hs.1 _ _ hs.2

/-- **`PinnedTranscriptSimulationSq` from the coupling and the walk**, with at most
`G.maxDigests + 10` coordinate queries and at most `5` coordinate queries of squeeze queries per
byte-level query. -/
theorem pinnedTranscriptSimulationSq_of {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} (hma : P.multiArity = false) {G : Grammar} {s₀ : Digest}
    (hcoup : Coupling G s₀ fslots slots) (hwalk : Walk P key sys G s₀ fslots slots) :
    PinnedTranscriptSimulationSq P key sys s₀ fslots slots 64
      (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (G.maxDigests + 10)
      5 :=
  pinnedTranscriptSimulationSq_ofWith (qlog := Stark.quotientLog) (hma := hma) (hcoup := hcoup)
    (hwalk := hwalk) ..

end Cryptix.CertiFRI.P3.PinnedSim
