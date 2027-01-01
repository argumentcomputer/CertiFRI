import CryptixProofs.CertiAkita.OneFold
import CryptixProofs.CertiAkita.HonestBound
import CryptixProofs.CertiAkita.AuditQrom
import CryptixProofs.CertiAkita.AuditBinding
import CryptixProofs.CertiAkita.AuditTerminal
import CryptixProofs.CertiAkita.AuditRoot
import CryptixProofs.CertiAkita.Fp128Ext
import CryptixProofs.CertiAkita.ShellProfile
import CryptixProofs.CertiAkita.OuterDense
import CryptixProofs.CertiAkita.OuterPinned
import CryptixProofs.CertiAkita.AuditOuter
import CryptixProofs.CertiAkita.AuditGkrV2
import CryptixProofs.CertiAkita.AuditAir
import CryptixProofs.CertiAkita.AirWorkHonest
import CryptixProofs.CertiAkita.BlindedBudget
import CryptixProofs.CertiAkita.BlindedHopAudit
import CryptixProofs.CertiAkita.BlindedHopWeightedAudit
import CryptixProofs.CertiAkita.DisclosureBound
import CryptixProofs.CertiAkita.QuadraticRootAudit
import CryptixProofs.CertiAkita.ReadoutBridgeAudit
import CryptixProofs.CertiAkita.AuditComposition
import CryptixProofs.CertiAkita.QuadraticResponseAudit
import CryptixProofs.CertiAkita.PairedAudit
import CryptixProofs.CertiAkita.WeightedAlgebraAudit
import CryptixProofs.CertiAkita.WeightedRecorderLinkAudit
import CryptixProofs.CertiAkita.WeightedStepsAudit
import CryptixProofs.CertiAkita.WeightedUpdateAudit
import CryptixProofs.CertiAkita.WeightedExecutionAudit
import CryptixProofs.CertiAkita.WeightedPeelAudit
import CryptixProofs.CertiAkita.WeightedInterAudit
import CryptixProofs.CertiAkita.WeightedFoldMarkerAudit
import CryptixProofs.CertiAkita.WeightedQueryAlignAudit
import CryptixProofs.CertiAkita.WeightedQueryGlueAudit
import CryptixProofs.CertiAkita.WeightedTerminalAudit
import CryptixProofs.CertiAkita.WeightedLaterAudit
import CryptixProofs.CertiAkita.WeightedTransitionAudit
import CryptixProofs.CertiAkita.WeightedQueryAudit
import CryptixProofs.CertiAkita.WeightedCompleteAudit
import CryptixProofs.CertiAkita.WeightedAcceptedAirAudit
import CryptixProofs.CertiAkita.WeightedAdaptiveSeedAudit
import CryptixProofs.CertiAkita.WeightedAirEventAudit
import CryptixProofs.CertiAkita.WeightedAdaptiveAudit
import CryptixProofs.CertiAkita.BlindedObserverAudit
import CryptixProofs.CertiAkita.BlindedSaltAudit
import CryptixProofs.CertiAkita.BlindedMerkleAudit
import CryptixProofs.CertiAkita.BlindedLeafAudit
import CryptixProofs.CertiAkita.BlindedKeyedAudit
import CryptixProofs.CertiAkita.BlindedJointAudit
import CryptixProofs.CertiAkita.ParamCertAudit
import CryptixProofs.CertiAkita.AdaptiveWorkAudit
import CryptixProofs.CertiAkita.SeparationAudit
import CryptixProofs.CertiAkita.MatrixWitnessAudit
import CryptixProofs.CertiAkita.PairedPublicReplayAudit
import CryptixProofs.CertiAkita.PairedPublicCertAudit
import CryptixProofs.CertiAkita.MeterAudit
import CryptixProofs.CertiAkita.MeterCompileAudit
import CryptixProofs.CertiAkita.MeterCompileFrontAudit
import CryptixProofs.CertiAkita.MeterGuardAudit
import CryptixProofs.CertiAkita.PairedFamilyAudit
import CryptixProofs.CertiAkita.PairedCheckedAudit
import CryptixProofs.CertiAkita.CoordinateAudit
import CryptixProofs.CertiAkita.CoordinateTapeAudit
import CryptixProofs.CertiAkita.CoordinateAdaptiveAudit
import CryptixProofs.CertiAkita.CoordinatePairAudit
import CryptixProofs.CertiAkita.ReprogramStrategyAudit
import CryptixProofs.CertiAkita.ReprogramWorkAudit
import CryptixProofs.CertiAkita.ReprogramAudit
import CryptixProofs.CertiAkita.ReprogramBlockAudit
import CryptixProofs.CertiAkita.CubeCoherentAudit
import CryptixProofs.CertiAkita.CubeOutcomeAudit
import CryptixProofs.CertiAkita.ReprogramGridAudit
import CryptixProofs.CertiAkita.ShellDeterminantAudit
import CryptixProofs.CertiAkita.ShellLiftAudit
import CryptixProofs.CertiAkita.ShellPowerAudit
import CryptixProofs.CertiAkita.ShellRowAudit
import CryptixProofs.CertiAkita.ShellRecoverAudit
import CryptixProofs.CertiAkita.ShellFoldAudit
import CryptixProofs.CertiAkita.ShellTicketAudit
import CryptixProofs.CertiAkita.ShellExtractionAudit
import CryptixProofs.CertiAkita.ShellBindAudit
import CryptixProofs.CertiAkita.ShellBudgetAudit
import CryptixProofs.CertiAkita.ShellCostAudit
import CryptixProofs.CertiAkita.ShellMatchAudit
import CryptixProofs.CertiAkita.ShellMessageAudit
import CryptixProofs.CertiAkita.ShellLinkAudit
import CryptixProofs.CertiAkita.ShellMessageRowAudit
import CryptixProofs.CertiAkita.ShellMatrixAudit
import CryptixProofs.CertiAkita.ShellFramesAudit
import CryptixProofs.CertiAkita.ShellRepackAudit
import CryptixProofs.CertiAkita.ShellPathAudit
import CryptixProofs.CertiAkita.VectorSingleAudit
import CryptixProofs.CertiAkita.JointSingleAudit
import CryptixProofs.CertiAkita.ProductPadAudit
import CryptixProofs.CertiAkita.ResponseEquivAudit
import CryptixProofs.CertiAkita.V7BudgetAudit
import CryptixProofs.CertiAkita.V7PrefixAudit
import CryptixProofs.CertiAkita.V7SystemAudit
import CryptixProofs.CertiAkita.V7TransportAudit
import CryptixProofs.CertiAkita.V7CoeffAudit
import CryptixProofs.CertiAkita.V7RoundsAudit
import CryptixProofs.CertiAkita.V7SampleAudit
import CryptixProofs.CertiAkita.V7SampleFillAudit
import CryptixProofs.CertiAkita.V7FairAudit
import CryptixProofs.CertiAkita.V7MerkleAudit
import CryptixProofs.CertiAkita.V7DuplexAudit
import CryptixProofs.CertiAkita.V7CleanAudit
import CryptixProofs.CertiAkita.V7SpongeAudit
import CryptixProofs.CertiAkita.V7CombinedAudit
import CryptixProofs.CertiAkita.V7DuplexPackAudit
import CryptixProofs.CertiAkita.V7BusAudit
import CryptixProofs.CertiAkita.V7PortAudit
import CryptixProofs.CertiAkita.OracleRestrictionAudit
import CryptixProofs.CertiAkita.InputEmbedAudit
import CryptixProofs.CertiAkita.V7IndexAudit
import CryptixProofs.CertiAkita.V7SupportAudit
import CryptixProofs.CertiAkita.V7SupportBaseAudit
import CryptixProofs.CertiAkita.V7NarrowAudit
import CryptixProofs.CertiAkita.V7PhysicalAudit
import CryptixProofs.CertiAkita.V7PhysicalWindowAudit
import CryptixProofs.CertiAkita.V7WireKeyAudit
import CryptixProofs.CertiAkita.V7WireGameAudit
import CryptixProofs.CertiAkita.V7WireAbortAudit
import CryptixProofs.CertiAkita.ShellJointAudit
import CryptixProofs.CertiAkita.ShellJointSitesAudit
import CryptixProofs.CertiAkita.LinkedBoundAudit
import CryptixProofs.CertiAkita.LinkedPathAudit
import CryptixProofs.CertiAkita.LinkedReplayAudit
import CryptixProofs.CertiAkita.OracleComplementAudit
import CryptixProofs.CertiAkita.ShellAdvantageAudit
import CryptixProofs.CertiAkita.V7ChainBoundAudit
import CryptixProofs.CertiAkita.V7ChainDomainAudit
import CryptixProofs.CertiAkita.V7ChainMarkAudit
import CryptixProofs.CertiAkita.V7ChainReplayAudit
import CryptixProofs.CertiAkita.V7DrawLabelAudit
import CryptixProofs.CertiAkita.V7DrawPinsAudit
import CryptixProofs.CertiAkita.V7DrawPinsBalanceAudit
import CryptixProofs.CertiAkita.V7LookupDrawAudit
import CryptixProofs.CertiAkita.V7MainChainAudit
import CryptixProofs.CertiAkita.V7MainDrawAudit
import CryptixProofs.CertiAkita.V7MainPortAudit
import CryptixProofs.CertiAkita.V7MainPriceAudit
import CryptixProofs.CertiAkita.V7MainRateAudit
import CryptixProofs.CertiAkita.V7MainReadAudit
import CryptixProofs.CertiAkita.V7MainResidualAudit
import CryptixProofs.CertiAkita.V7MainScoreAudit
import CryptixProofs.CertiAkita.V7OpeningDrawAudit
import CryptixProofs.CertiAkita.V7PinAccessAudit
import CryptixProofs.CertiAkita.V7PinAdaptiveAudit
import CryptixProofs.CertiAkita.V7PinPriceAudit
import CryptixProofs.CertiAkita.V7PinResidualAudit
import CryptixProofs.CertiAkita.V7PinTestsAudit
import CryptixProofs.CertiAkita.V7PcsPartAudit
import CryptixProofs.CertiAkita.V7PcsStepAudit
import CryptixProofs.CertiAkita.V7TailBalancedAudit
import CryptixProofs.CertiAkita.V7TailReplayAudit
import CryptixProofs.CertiAkita.V7TailSetAudit
import CryptixProofs.CertiAkita.V7TailWordsAudit
import CryptixProofs.CertiAkita.MutableProgressAudit
import CryptixProofs.CertiAkita.V7FoldHistoryAudit
import CryptixProofs.CertiAkita.V7FoldLawAudit
import CryptixProofs.CertiAkita.V7PhysicalCurveAudit
import CryptixProofs.CertiAkita.V7PhysicalThresholdAudit
import CryptixProofs.CertiAkita.V7RecordAudit
import CryptixProofs.CertiAkita.V7RecordHeadAudit
import CryptixProofs.CertiAkita.V7RecordPathAudit
import CryptixProofs.CertiAkita.V7RecordQueryAudit
import CryptixProofs.CertiAkita.V7RecordTensorAudit
import CryptixProofs.CertiAkita.V7RecoverLayoutAudit
import CryptixProofs.CertiAkita.V7RecoverLoopAudit
import CryptixProofs.CertiAkita.V7RecoverPortAudit
import CryptixProofs.CertiAkita.V7RecoverPriceAudit
import CryptixProofs.CertiAkita.V7RecoverTensorAudit
import CryptixProofs.CertiAkita.V7RowLocalAudit
import CryptixProofs.CertiAkita.V7RowLogAudit
import CryptixProofs.CertiAkita.V7TensorHistoryAudit
import CryptixProofs.CertiAkita.V7TensorLawAudit
import CryptixProofs.CertiAkita.V7TensorProjectionAudit
import CryptixProofs.CertiAkita.V7RecordLogAudit
import CryptixProofs.CertiAkita.V7RowChangeAudit
import CryptixProofs.CertiAkita.V7RowLinkAudit
import CryptixProofs.CertiAkita.LiveChainAudit
import CryptixProofs.CertiAkita.V7LiveRowsAudit
import CryptixProofs.CertiAkita.V7LivePhysicalAudit
import CryptixProofs.CertiAkita.WideLimbAudit
import CryptixProofs.CertiAkita.WideAirPrefixAudit
import CryptixProofs.CertiAkita.WideBalanceAudit
import CryptixProofs.CertiAkita.WideFrameAudit
import CryptixProofs.CertiAkita.WideMemoryAudit
import CryptixProofs.CertiAkita.WideSlotsAudit
import CryptixProofs.CertiAkita.WideSupplyAudit
import CryptixProofs.CertiAkita.BookDrawAudit
import CryptixProofs.CertiAkita.BookFrameAudit
import CryptixProofs.CertiAkita.BookMatrixAudit
import CryptixProofs.CertiAkita.BookScanAudit
import CryptixProofs.CertiAkita.BookSumAudit
import CryptixProofs.CertiAkita.BookWeightsAudit
import CryptixProofs.CertiAkita.QuadFieldAudit
import CryptixProofs.CertiAkita.QuadProductAudit
import CryptixProofs.CertiAkita.QuadWireAudit
import CryptixProofs.CertiAkita.QuadBatchAudit
import CryptixProofs.CertiAkita.QuadMatrixAudit
import CryptixProofs.CertiAkita.QuadColumnAudit
import CryptixProofs.CertiAkita.QuadPathAudit
import CryptixProofs.CertiAkita.QuadSecurityAudit
import CryptixProofs.CertiAkita.QuadCallAudit
import CryptixProofs.CertiAkita.QuadMatrixCommitAudit
import CryptixProofs.CertiAkita.QuadSetupAudit
import CryptixProofs.CertiAkita.QuadShellAudit
import CryptixProofs.CertiAkita.QuadRootAudit
import CryptixProofs.CertiAkita.QuadPartialAudit
import CryptixProofs.CertiAkita.QuadLaneAudit
import CryptixProofs.CertiAkita.QuadFoldAudit
import CryptixProofs.CertiAkita.QuadSuccessorAudit
import CryptixProofs.CertiAkita.DirectAudit
import CryptixProofs.CertiAkita.DirectExtractAudit
import CryptixProofs.CertiAkita.DirectProductAudit
import CryptixProofs.CertiAkita.DirectFoldAudit
import CryptixProofs.CertiAkita.DirectSignedAudit
import CryptixProofs.CertiAkita.DirectPairAudit
import CryptixProofs.CertiAkita.DirectTailAudit
import CryptixProofs.CertiAkita.DirectTailSignAudit
import CryptixProofs.CertiAkita.DirectForkAudit
import CryptixProofs.CertiAkita.DirectControlAudit

/-!
# CertiAkita extraction and quantum oracle bounds

`Direct.Product.Physical.Pair.pinned_sound` separates computed
short-vector outputs from full BLAKE2b digest disagreements. It
uses the actual measured arrays in four two-run comparisons plus
one single-run program. The bound depends on the weighted set of
contested keys. `Pair.pinned_cutoff` gives the rare-key alternative.
Both require explicit game limits, circuit realizations, and bounds
on missing openings and measurement disturbance.

`Direct.Product.Physical.pinned_fresh` puts both signed challenge
tapes, both range and product arguments and the trace switch on
one physical oracle. `Physical.byte_event` connects the statement
to the BLAKE2b-512 reader. `Physical.pinned_charged` meters the
single-outcome disagreement game. The two fresh commitment runs
and two fresh signed comparisons retain their own costs. The
terminal opening and readout losses remain explicit.

`Direct.Product.Fold.pinned_reduction` conditions on a fixed signed
tape and bounds an unexplained
continuation of the full-width reader. It derives the first successor
evaluation from the carried partial image. The two conditional
disagreement costs, disturbance and measured endpoint failures remain
explicit. `Fold.pinned_metered` gives a separate reduction at the
converted computation's actual bill. Neither supplies a production
extractor or an approved parameter certificate.

`Direct.Product.native_reduction` adds both physical product
arguments to the joint range and trace bound. It recovers ten
digit claims from two registered lengths, the first successor
evaluation and the final packed opening. The fold proofs above
interpret its lower identities coefficient by coefficient.
`Direct.Product.Readout.transported` gives a second formulation
using two actual measured labels and explicit readout errors.

`Direct.Sequential.native_reduction` prices both digit range arguments
and the trace switch together. The measured packet can be adaptive.
Its residual event retains the registered lengths, five openings per
fold and packed evaluation. The product and arithmetic checks require
separate security arguments.

`Direct.TraceLine.checkEnv_exact` connects the full-width native statement
and selected front end through two reductions and a conjugate line
to one pending packed p275² opening. `Direct.TraceLine.transition`
bounds that last switch for a registered vector in the single-oracle
model. Authentication of the packed opening is still needed.
The older bounds below apply to their
respective profiles. Transferring them to the direct verifier is open.

`QuadSuccessor.Radix16.Fusion.Game.reduction` reduces the remaining
linear equations and terminal claims to one product argument and
one pending opening on typed tickets. This step uses mathematical
public weights and is outside the range ELF.

`QuadSuccessor.Radix16.RangeSum.Game.explicit_reduction` additionally
checks a single base-16 commitment header, its range draws and two
sum-checks. The outgoing five evaluation claims still require an
opening. The ledger, earlier anchors, fold equations and computational
terms remain explicit.

`QuadSuccessor.Game.explicit_reduction` uses the private successor
reader on the p275 request. It separates missing pre-lane references,
missing adaptive reads and bounded row disagreements. Their probabilities
remain open. See `QuadSuccessorAudit`.

`QuadFold.explicit_reduction` covers the p275 matrix request through
one conditional fold. The hidden reader, prior interpretations and
matrix disagreements remain explicit. See `QuadFoldAudit`.

`QuadGame.explicit_reduction` bounds the p275 link contribution to
incorrect columns for a fixed source per root. The opening term is
explicit. See `QuadSecurityAudit` and the separate Ix request receipt.

`Quantum.Transcript.wire_extraction` bounds success for a finite
quantum strategy queried on the specified interactive tapes. Readout
disturbance and incompatible histories remain explicit. The companion
`wire_count` uses the full packet alphabet. `opens_one` and
`Reference.nonvacuous` prove probability one for the honest example.

The interactive game uses `Wire.verifyBytes` at supplied coins.
`Qrom.wire_recording` separately bounds acceptance of
`Wire.verifyOpeningBytes` by a recorded database event and an explicit
error. `OracleReplay.Tagged.disputed_bound` covers sum-check comparisons
fixed by the query key in a finite one-fold experiment.

`OracleReplay.Tagged.successor_bound` reconstructs those comparisons
from the linked query history and the committed image vector.
`branch_bound` gives the native ring equations for one root draw.
The bounds explicitly charge terminal opening, ambiguity, and for
the branch result, canonicality and the packing response cap.
`Example.six_queries` is a small numerical check of the joint
event in a particular cap-one setup.

`TerminalBatch.direct_iff` characterizes extraction on accepted original
bytes at a unit determinant. `TerminalBatch.missing_bound_128` certifies
only the missing-terminal event for the separate repeated profile.
`TerminalBatch.repeated_successor_bound` keeps the earlier algebraic
and image ambiguity costs visible in the joint oracle experiment.

`OracleReplay.Tagged.source_bound` exposes the residuals at the original
single root draw. For the separate public AKR1 format, `RootBatch.extraction_128`
bounds failure of an executable weak source extractor on accepted bytes.
`RootBatch.original_table` proves that an honest certificate with coverage
discloses the original grid. No hiding or uniqueness claim follows.

`ColumnBatch.column_qrom_128` is a numerical bound on a separate fp128
column check with exact evaluation replies. `checkThree_reduction`
displays the remaining false-opening probability for a PCS verifier.
`OuterRound.verify_reduction` accounts for one quadratic sum-check stage
and its remaining final-evaluation error. `OuterPinned.false_sum_128`
instantiates the exact byte predicate on a fixed degree-five product.
`OuterGkr.layer_reduction` bounds the one-layer mixed-claim event with
an explicit point or child residual. See `AuditOuter` for statement locks.
The opt-in `OuterGkr.V2.verify_reduction` accounts for all layers
in one oracle game with a single residual for an incorrect leaf.
`fixed_table_64` discharges that residual by direct evaluation.
`Pinned.false_header_128` binds the claimed public value and root
denominator in the 32-group verifier. See `AuditGkrV2`.
`OuterAir.verify_reduction` carries that leaf and the row gates through
the AIR and column challenges, retaining one packed-opening error.
`OuterAir.Disclosure.public_bound` isolates acceptance of a second
grid at the actual fp128 commitment. See `AuditAir` for statement locks.

`BlindedHop.Weighted.Adaptive.opening_bound` covers all five rounds
of the weighted M22 WHIR experiment. The point and targets come from
the initialization preimage. The sparse weights must follow a fixed
rule of those two arrays or incur the separate term in `reduction`.
`envelope_reduction` requires the exact request from the envelope,
and counts the WHIR recorder. The two-experiment sum in
`paired_reduction` retains the AFQ2 matrix-binding event.

`BlindedHop.Joint.first_tree` compares a quantum observer's acceptance
on the keyed M22 first tree with a simulated tree under independent
algebraic challenges and a fixed opening set. It keeps the keyed salt
distinguishing term. The weighted Fiat–Shamir view remains open.

`OuterAir.Paired.dense_separates` covers arbitrary partials by
injectivity on the complete signed challenge support. The adaptive
APQ2 family binds the full public label into the AIR and folding keys.
`OuterAir.Paired.PublicCert.checked_sound_ep1` packages the checked
public example with an explicit bounded matrix event and a conditional
metered estimate. This event compares against a supplied public grid.

`OuterAir.Paired.PublicCert.Bytes.sound_ep1` has the same input semantics
using the byte-specialized client. The separate measured-ticket theorem
`OuterAir.Paired.Public.FS.fs_to_block` gives a cubic bound for two
distinct accepted replies at one coordinate. The nine-probe bound for
the complete grid has a large rejection term, quantified by
`OuterAir.Paired.Public.FS.exact_cutoff`.
The single-history eight-coordinate bound in `FS.fs_to_grid` uses
3,281 accepting projections and raises the success probability to
the power 6,561. Its output event checks the measured commitment.

`Shallow.row_at_64` bounds a packed folding discrepancy anywhere on
the oracle trace for a fixed assignment of input pairs to sites. It
uses the 256 through 2048-dimensional signed challenge profiles. The
APQ2 fixture uses the separate 64-dimensional support.

These results leave Fiat–Shamir knowledge soundness, a 128-bit QROM
theorem for the full PCS, and the Ix application theorem open.
-/

open Cryptix.CertiAkita.Quantum

/--
info: @Transcript.wire_extraction : ∀ {q : ℕ} [inst : NeZero q] (p : Cryptix.CertiAkita.Params q)
  (seed : Cryptix.CertiAkita.FoldExtract.Challenge p) (st : Cryptix.CertiAkita.FoldExtract.Statement q) {S : Type}
  [inst_1 : Fintype S] (U : Strategy S (Cryptix.CertiAkita.Coins q) (Transcript.Packet p)) (x : State S)
  (half third : Fin q),
  ‖x‖ ^ 2 = 1 →
    2 < q →
      half + half = 1 →
        third + third + third = 1 →
          1 - 4 * ∑ i, (1 - ‖U.accept (Transcript.wireTest p st) (Transcript.probes p seed i) x‖ ^ 2) -
                ∑ k ∈ Finset.range (Transcript.N p),
                  U.tapeGap (Transcript.wireTest p st) (Transcript.probes p seed) x k -
              Transcript.incompatible p seed st U x half ≤
            Transcript.opens p seed st U x half
-/
#guard_msgs (whitespace := lax) in
#check @Transcript.wire_extraction

/-- info: 'Cryptix.CertiAkita.Quantum.Transcript.wire_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transcript.wire_extraction

/-- info: 'Cryptix.CertiAkita.Quantum.Transcript.wire_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transcript.wire_count

/-- info: 'Cryptix.CertiAkita.Quantum.Transcript.honest_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transcript.honest_bound

/-- info: 'Cryptix.CertiAkita.Quantum.Transcript.Reference.nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transcript.Reference.nonvacuous

/-- info: 'Cryptix.CertiAkita.Quantum.Terminal.Prefix.unit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Terminal.Prefix.unit_bound

open Cryptix.CertiAkita

/-- info: 'Cryptix.CertiAkita.Fp128.q_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Fp128.q_prime

/-- info: 'Cryptix.CertiAkita.OracleReplay.run_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.run_verify

/-- info: 'Cryptix.CertiAkita.OracleReplay.queryBound_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.queryBound_verify

/-- info: 'Cryptix.CertiAkita.OracleReplay.Tagged.nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.nonvacuous

/-- info: 'Cryptix.CertiAkita.OracleReplay.Tagged.keys_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.keys_nodup

/-- info: 'Cryptix.CertiAkita.Qrom.wire_recording' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.wire_recording

/-- info: 'Cryptix.CertiAkita.OracleReplay.Tagged.recording' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.recording

/-- info: 'Cryptix.CertiAkita.OracleReplay.Tagged.disputed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleReplay.Tagged.disputed_bound

/-- info: 'Cryptix.CertiAkita.ColumnBatch.uniform_qrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnBatch.uniform_qrom

/-- info: 'Cryptix.CertiAkita.ColumnBatch.Prefix.honest_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnBatch.Prefix.honest_card

/-- info: 'Cryptix.CertiAkita.ColumnBatch.column_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnBatch.column_qrom_128

/-- info: 'Cryptix.CertiAkita.ColumnBatch.column_qrom_64_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnBatch.column_qrom_64_queries

/-- info: 'Cryptix.CertiAkita.ColumnBatch.checkThree_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ColumnBatch.checkThree_reduction
