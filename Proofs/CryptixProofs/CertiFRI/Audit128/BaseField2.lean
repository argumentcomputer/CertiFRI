import CryptixProofs.CertiFRI.Exec.Stark.OneShardStatementBase
import CryptixProofs.CertiFRI.Exec.Stark.ExtractPinnedBase
import CryptixProofs.CertiFRI.Exec.Stark.OneShardFieldBase
import CryptixProofs.CertiFRI.P3.GoldilocksExt3PinnedFixedMultiBase
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiBase
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedMultiBaseImported
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractBase
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractMultiBase
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase
import CryptixProofs.CertiFRI.P3.GoldilocksExt3OneShardFieldBase
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedBase
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedMultiBase
import CryptixProofs.CertiFRI.P3.VerifyBytesUnpinnedExtractBase

/-!
# Pins and signature locks for the base-field theorems of every verifier family

Pins (via `#guard_msgs`) the theorems whose statements have base-field traces, beyond the binary
pinned soundness theorems of `Audit128/BaseField.lean`:

1. the statements of one shard with base-field tuples and tables
   (`Exec/Stark/OneShardStatementBase.lean`);
2. variable-arity pinned soundness for generated and imported keys at `compact400KBBalanced` and
   `ultraCompact400KBZk` (`P3/GoldilocksExt3PinnedFixedMultiBase.lean`,
   `P3/VerifyBytesPinnedMultiBase.lean`, `P3/VerifyBytesPinnedMultiBaseImported.lean`);
3. the pinned extractors, binary and variable-arity, for generated keys and keys without fixed
   traces, and the variable-arity pinned soundness for keys without fixed traces
   (`Exec/Stark/ExtractPinnedBase.lean`, `P3/VerifyBytesPinnedExtract{,Multi,NoFixed}Base.lean`);
4. unpinned one-shard soundness at `v6_569`, `ep1Balanced`, `ep1UltraZk` and `ep1Fast`, for
   generated, imported and fixed-trace-free keys (`Exec/Stark/OneShardFieldBase.lean`,
   `P3/GoldilocksExt3OneShardFieldBase.lean`, `P3/VerifyBytesUnpinned{,Multi}Base.lean`);
5. the unpinned one-shard extractors at the same presets
   (`P3/VerifyBytesUnpinnedExtractBase.lean`).

For every theorem of these files, `#check` locks its full statement and `#print axioms` its
axioms; for every definition (the statements and the validity predicates of the extractors),
`#print` locks its body. A change that weakens a statement, a predicate or a hypothesis list
breaks this file. Every theorem depends on at most `propext`, `Classical.choice` and
`Quot.sound`.
-/

namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: def Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsBase : {F EF D K : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [inst_2 : TwoAdicOps F] →
        [inst_3 : ExtensionOps F EF] →
          [inst_4 : Field K] →
            [DecidableEq K] →
              Exec.Stark.StarkModel F EF K →
                Stark.System F D → Exec.Stark.FixedTrace F → Stark.BatchBounds → Stark.BatchPreamble F D → Prop :=
fun {F EF D K} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] M sys T B pre =>
  Exec.Stark.BatchStatementHoldsBase M sys T (Exec.Stark.oneShardBounds sys B) pre
-/
#guard_msgs in
#print Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsBase

/--
info: def Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldBase : {F EF D K : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [inst_2 : TwoAdicOps F] →
        [inst_3 : ExtensionOps F EF] →
          [inst_4 : Field K] →
            Exec.Stark.StarkModel F EF K →
              Stark.System F D → Exec.Stark.FixedTrace F → Stark.BatchBounds → Stark.BatchPreamble F D → Prop :=
fun {F EF D K} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] M sys T B pre =>
  Exec.Stark.BatchStatementHoldsFieldBase M sys T (Exec.Stark.oneShardBounds sys B) pre
-/
#guard_msgs in
#print Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldBase

/--
info: def Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsPlainBase : {F EF D K : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [inst_2 : TwoAdicOps F] →
        [inst_3 : ExtensionOps F EF] →
          [inst_4 : Field K] →
            [DecidableEq K] →
              Exec.Stark.StarkModel F EF K →
                Stark.System F D →
                  Exec.Stark.FixedTrace F →
                    {R : Type} → [CommRing R] → (F → R) → Stark.BatchBounds → Stark.BatchPreamble F D → Prop :=
fun {F EF D K} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] M sys T {R}
    [CommRing R] ι B pre =>
  Exec.Stark.BatchStatementHoldsPlainBase M sys T ι (Exec.Stark.oneShardBounds sys B) pre
-/
#guard_msgs in
#print Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsPlainBase

/--
info: def Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainBase : {F EF D K : Type} →
  [inst : FieldOps F] →
    [inst_1 : FieldOps EF] →
      [inst_2 : TwoAdicOps F] →
        [inst_3 : ExtensionOps F EF] →
          [inst_4 : Field K] →
            Exec.Stark.StarkModel F EF K →
              Stark.System F D →
                Exec.Stark.FixedTrace F →
                  {R : Type} → [CommRing R] → (F → R) → Stark.BatchBounds → Stark.BatchPreamble F D → Prop :=
fun {F EF D K} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] M sys T {R} [CommRing R] ι B
    pre =>
  Exec.Stark.BatchStatementHoldsFieldPlainBase M sys T ι (Exec.Stark.oneShardBounds sys B) pre
-/
#guard_msgs in
#print Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainBase

/--
info: @Exec.Stark.OneShardStatementHoldsBase.holds : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  {M : Exec.Stark.StarkModel F EF K} {sys : Stark.System F D} {T : Exec.Stark.FixedTrace F} {B : Stark.BatchBounds}
  {pre : Stark.BatchPreamble F D},
  Exec.Stark.OneShardStatementHoldsBase M sys T B pre → Exec.Stark.OneShardStatementHolds M sys T B pre
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsBase.holds

/--
info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsBase.holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsBase.holds

/--
info: @Exec.Stark.OneShardStatementHoldsFieldBase.holds : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] {M : Exec.Stark.StarkModel F EF K}
  {sys : Stark.System F D} {T : Exec.Stark.FixedTrace F} {B : Stark.BatchBounds} {pre : Stark.BatchPreamble F D},
  Exec.Stark.OneShardStatementHoldsFieldBase M sys T B pre → Exec.Stark.OneShardStatementHoldsField M sys T B pre
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldBase.holds

/--
info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldBase.holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldBase.holds

/--
info: @Exec.Stark.OneShardStatementHoldsPlainBase.holds : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  {M : Exec.Stark.StarkModel F EF K} {sys : Stark.System F D} {T : Exec.Stark.FixedTrace F} {B : Stark.BatchBounds}
  {pre : Stark.BatchPreamble F D} {R : Type} [inst_6 : CommRing R] {ι : F → R},
  Exec.Stark.OneShardStatementHoldsPlainBase M sys T ι B pre → Exec.Stark.OneShardStatementHoldsPlain M sys T B pre
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsPlainBase.holds

/--
info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsPlainBase.holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsPlainBase.holds

/--
info: @Exec.Stark.OneShardStatementHoldsFieldPlainBase.holds : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] {M : Exec.Stark.StarkModel F EF K}
  {sys : Stark.System F D} {T : Exec.Stark.FixedTrace F} {B : Stark.BatchBounds} {pre : Stark.BatchPreamble F D}
  {R : Type} [inst_5 : CommRing R] {ι : F → R},
  Exec.Stark.OneShardStatementHoldsFieldPlainBase M sys T ι B pre →
    Exec.Stark.OneShardStatementHoldsFieldPlain M sys T B pre
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainBase.holds

/--
info: 'Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainBase.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.OneShardStatementHoldsFieldPlainBase.holds

/--
info: @Exec.Stark.tuplesBase_pinnedSelect : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  [inst_6 : Inhabited D] {M : Exec.Stark.StarkModel F EF K} {sys : Stark.System F D} {com : Compiled.Committed K D}
  {θ : ℝ} {IP CP : Type} {proofs : Array (Stark.Proof F EF D IP CP)} {pinned : Array (Array (Array EF))} {z0 β γ : EF}
  {pre : Stark.BatchPreamble F D},
  1 < θ * 2 ^ sys.fri.logBlowup →
    (∀ q ∈ Exec.Stark.shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity F) →
      Exec.Stark.TuplesBase M pre (Exec.Stark.pinnedSelect M sys (M.baseRows com) θ proofs pinned z0 β γ pre)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.tuplesBase_pinnedSelect

/--
info: 'Cryptix.CertiFRI.Exec.Stark.tuplesBase_pinnedSelect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.tuplesBase_pinnedSelect

/--
info: @Exec.Stark.tuplesBase_extractPinnedFixed : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  [inst_6 : Inhabited D] {M : Exec.Stark.StarkModel F EF K} {sys : Stark.System F D} {θ : ℝ} [inst_7 : DecidableEq D]
  [inst_8 : DecidableEq F] [inst_9 : DecidableEq EF] {fslots slots width : ℕ} {s₀ : D} {T : Exec.Stark.FixedTrace F}
  {multiArity : Bool} {l : Oracle.Log (Exec.Stark.STAnsSponge F EF D K fslots slots width)}
  {a : D × Exec.Stark.PAttemptPruned F EF D},
  1 < θ * 2 ^ sys.fri.logBlowup →
    (∀ q ∈ Exec.Stark.shardPairs a.2.batch.preamble,
        q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity F) →
      Exec.Stark.TuplesBase M a.2.batch.preamble (Exec.Stark.extractPinnedFixed s₀ M sys T θ multiArity l a)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.tuplesBase_extractPinnedFixed

/--
info: 'Cryptix.CertiFRI.Exec.Stark.tuplesBase_extractPinnedFixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.tuplesBase_extractPinnedFixed

/--
info: @Exec.Stark.IntWitness.plainTables : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  {M : Exec.Stark.StarkModel F EF K} {sys : Stark.System F D} {T : Exec.Stark.FixedTrace F} {B : Stark.BatchBounds}
  {pre : Stark.BatchPreamble F D} {R : Type} [inst_6 : CommRing R] {ι : F → R} {φ : R →+* K},
  Function.Injective ⇑φ →
    (∀ (a : F), φ (ι a) = M.base.toModel a) →
      ∀ {w : ℕ → (p : ℕ × ℕ) → Fin (Exec.Stark.w12 (sys.circuits.getD p.1 default)) → Polynomial K},
        Exec.Stark.IntWitness M sys T B pre w →
          Exec.Stark.TuplesBase M pre w →
            Stark.Admissible.constraintsPlainOk sys = true →
              Exec.Stark.fixedTraceOk sys T = true →
                (∀ q ∈ Exec.Stark.shardPairs pre,
                    (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
                      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) →
                  (∀ q ∈ Exec.Stark.shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity F) →
                    ∃ t,
                      (Exec.Stark.PlainWitness M sys T B pre fun h p =>
                          Exec.Stark.projTuple1 (sys.circuits.getD p.1 default) (w h p)) ∧
                        Exec.Stark.StageOneTables M sys T ι pre
                          (fun h p => Exec.Stark.projTuple1 (sys.circuits.getD p.1 default) (w h p)) t
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.IntWitness.plainTables

/--
info: 'Cryptix.CertiFRI.Exec.Stark.IntWitness.plainTables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.IntWitness.plainTables

/--
info: @Exec.Stark.StatementWitness.plainTables : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  {M : Exec.Stark.StarkModel F EF K} {sys : Stark.System F D} {T : Exec.Stark.FixedTrace F} {B : Stark.BatchBounds}
  {pre : Stark.BatchPreamble F D} {R : Type} [inst_6 : CommRing R] {ι : F → R} {φ : R →+* K} [DecidableEq D]
  [DecidableEq F] [DecidableEq EF],
  Function.Injective ⇑φ →
    (∀ (a : F), φ (ι a) = M.base.toModel a) →
      ∀ {w : ℕ → (p : ℕ × ℕ) → Fin (Exec.Stark.w12 (sys.circuits.getD p.1 default)) → Polynomial K},
        Exec.Stark.StatementWitness M sys T B pre w →
          Exec.Stark.TuplesBase M pre w →
            Stark.Admissible.constraintsPlainOk sys = true →
              Exec.Stark.fixedTraceOk sys T = true →
                (∀ q ∈ Exec.Stark.shardPairs pre,
                    (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
                      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) →
                  (∀ q ∈ Exec.Stark.shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity F) →
                    ∃ t,
                      (Exec.Stark.PlainWitness M sys T B pre fun h p =>
                          Exec.Stark.projTuple1 (sys.circuits.getD p.1 default) (w h p)) ∧
                        Exec.Stark.StageOneTables M sys T ι pre
                          (fun h p => Exec.Stark.projTuple1 (sys.circuits.getD p.1 default) (w h p)) t
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.StatementWitness.plainTables

/--
info: 'Cryptix.CertiFRI.Exec.Stark.StatementWitness.plainTables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.StatementWitness.plainTables

/--
info: @Exec.Stark.FieldWitness.plainTables : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [DecidableEq K]
  {M : Exec.Stark.StarkModel F EF K} {sys : Stark.System F D} {T : Exec.Stark.FixedTrace F} {B : Stark.BatchBounds}
  {pre : Stark.BatchPreamble F D} {R : Type} [inst_6 : CommRing R] {ι : F → R} {φ : R →+* K},
  Function.Injective ⇑φ →
    (∀ (a : F), φ (ι a) = M.base.toModel a) →
      ∀ {w : ℕ → (p : ℕ × ℕ) → Fin (Exec.Stark.w12 (sys.circuits.getD p.1 default)) → Polynomial K},
        Exec.Stark.FieldWitness M sys T B pre w →
          Exec.Stark.TuplesBase M pre w →
            Stark.Admissible.constraintsPlainOk sys = true →
              Exec.Stark.fixedTraceOk sys T = true →
                (∀ q ∈ Exec.Stark.shardPairs pre,
                    (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
                      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) →
                  (∀ q ∈ Exec.Stark.shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity F) →
                    ∃ t,
                      (Exec.Stark.FieldWitnessPlain M sys T B pre fun h p =>
                          Exec.Stark.projTuple1 (sys.circuits.getD p.1 default) (w h p)) ∧
                        Exec.Stark.StageOneTables M sys T ι pre
                          (fun h p => Exec.Stark.projTuple1 (sys.circuits.getD p.1 default) (w h p)) t
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.FieldWitness.plainTables

/--
info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitness.plainTables' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitness.plainTables

/--
info: @Exec.Stark.FieldWitness.plainTablesInt : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  {M : Exec.Stark.StarkModel F EF K} {sys : Stark.System F D} {T : Exec.Stark.FixedTrace F} {B : Stark.BatchBounds}
  {pre : Stark.BatchPreamble F D} {R : Type} [inst_6 : CommRing R] {ι : F → R} {φ : R →+* K} {char : ℕ} [CharP K char],
  Function.Injective ⇑φ →
    (∀ (a : F), φ (ι a) = M.base.toModel a) →
      ∀ {w : ℕ → (p : ℕ × ℕ) → Fin (Exec.Stark.w12 (sys.circuits.getD p.1 default)) → Polynomial K},
        Exec.Stark.FieldWitness M sys T B pre w →
          Exec.Stark.TuplesBase M pre w →
            Stark.Model.balanceKeyOk char B sys = true →
              Stark.Model.statementOk sys (Stark.Model.preambleClaims pre) pre.messages = true →
                Stark.Admissible.constraintsPlainOk sys = true →
                  Exec.Stark.fixedTraceOk sys T = true →
                    (∀ q ∈ Exec.Stark.shardPairs pre,
                        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
                          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
                            (sys.circuits.getD q.2.2.1 default).preprocessedHeight) →
                      (∀ q ∈ Exec.Stark.shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity F) →
                        ∃ t,
                          (Exec.Stark.PlainWitness M sys T B pre fun h p =>
                              Exec.Stark.projTuple1 (sys.circuits.getD p.1 default) (w h p)) ∧
                            Exec.Stark.StageOneTables M sys T ι pre
                              (fun h p => Exec.Stark.projTuple1 (sys.circuits.getD p.1 default) (w h p)) t
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.FieldWitness.plainTablesInt

/--
info: 'Cryptix.CertiFRI.Exec.Stark.FieldWitness.plainTablesInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.FieldWitness.plainTablesInt

/--
info: @Exec.Stark.oneShardStatementHoldsFieldBase_of_witness : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [DecidableEq K] [inst_6 : Inhabited D]
  {M : Exec.Stark.StarkModel F EF K} {sys : Stark.System F D} {T : Exec.Stark.FixedTrace F} {B : Stark.BatchBounds}
  {pre : Stark.BatchPreamble F D} {hdr : Stark.ShardHeader F D},
  Exec.Stark.PreOk sys B.toBounds pre →
    pre.headers = #[hdr] →
      ∀ {V : Exec.Stark.ShardTuple sys hdr.active Exec.Stark.w12 K},
        (∀ (i : Fin (Stark.activeIndices hdr.active).length)
            (j : Fin (Exec.Stark.w12 (sys.circuits.getD (Stark.activeIndices hdr.active)[i] default))),
            (V i j).degree < ↑(2 ^ hdr.logDegrees.getD (↑i) 0 + 1)) →
          (∀ (i : Fin (Stark.activeIndices hdr.active).length),
              (sys.preprocessedIndices.getD (Stark.activeIndices hdr.active)[i] none).isSome = true →
                ∀ (j : Fin (Exec.Stark.w12 (sys.circuits.getD (Stark.activeIndices hdr.active)[i] default))),
                  ↑j < (sys.circuits.getD (Stark.activeIndices hdr.active)[i] default).preprocessedWidth →
                    V i j = Exec.Stark.fixedInterp M T (Stark.activeIndices hdr.active)[i] ↑j) →
            ∀ {β γ acc0 : K} {accs : Array K},
              (∀ (i : Fin (Stark.activeIndices hdr.active).length),
                  ¬Exec.Stark.CircCFail M sys hdr.logDegrees β γ acc0 accs ((Stark.activeIndices hdr.active)[i], ↑i)
                      (Exec.Stark.colsOfTuple (sys.circuits.getD (Stark.activeIndices hdr.active)[i] default)
                        (Exec.Stark.qwOf M (sys.circuits.getD (Stark.activeIndices hdr.active)[i] default)) (V i))) →
                Stark.Model.Balanced (Exec.Stark.allTupleItems M sys pre hdr (Exec.Stark.projShard01 sys V)) →
                  (∀ (i : Fin (Stark.activeIndices hdr.active).length)
                      (j : Fin (Exec.Stark.w12 (sys.circuits.getD (Stark.activeIndices hdr.active)[i] default)))
                      (n : ℕ), (V i j).coeff n ∈ Set.range M.base.toModel) →
                    Exec.Stark.OneShardStatementHoldsFieldBase M sys T B pre
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.oneShardStatementHoldsFieldBase_of_witness

/--
info: 'Cryptix.CertiFRI.Exec.Stark.oneShardStatementHoldsFieldBase_of_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.oneShardStatementHoldsFieldBase_of_witness

/--
info: @Exec.Stark.oneShardStatementHoldsFieldBase_of_shardSound : ∀ {F EF D K : Type} [inst : FieldOps F]
  [inst_1 : FieldOps EF] [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K]
  [inst_5 : DecidableEq K] [inst_6 : Inhabited D] [DecidableEq D] {M : Exec.Stark.StarkModel F EF K}
  {sys : Stark.System F D} {T : Exec.Stark.FixedTrace F} {θ : ℝ} {B : Stark.BatchBounds} {pre : Stark.BatchPreamble F D}
  {hdr : Stark.ShardHeader F D},
  sys.HeightOk →
    sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity F →
      1 < θ * 2 ^ sys.fri.logBlowup →
        Exec.Stark.PreOk sys B.toBounds pre →
          pre.headers = #[hdr] →
            ∀ {com : Compiled.Committed K D} {stage2 quot : D} {β γ acc0 : K} {accs : Array K},
              Exec.Stark.SingleShardSoundJ M sys θ (M.baseRows com) pre hdr stage2 quot β γ acc0 accs →
                (∀ (V : Exec.Stark.ShardTuple sys hdr.active Exec.Stark.w12 K),
                    Exec.Stark.InShardBall M sys (M.baseRows com) hdr.active hdr.logDegrees hdr.stage1Commit stage2 quot
                        θ Exec.Stark.w12 V →
                      ∀ (i : Fin (Stark.activeIndices hdr.active).length),
                        (sys.preprocessedIndices.getD (Stark.activeIndices hdr.active)[i] none).isSome = true →
                          ∀ (j : Fin (Exec.Stark.w12 (sys.circuits.getD (Stark.activeIndices hdr.active)[i] default))),
                            ↑j < (sys.circuits.getD (Stark.activeIndices hdr.active)[i] default).preprocessedWidth →
                              V i j = Exec.Stark.fixedInterp M T (Stark.activeIndices hdr.active)[i] ↑j) →
                  Exec.Stark.OneShardStatementHoldsFieldBase M sys T B pre
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.oneShardStatementHoldsFieldBase_of_shardSound

/--
info: 'Cryptix.CertiFRI.Exec.Stark.oneShardStatementHoldsFieldBase_of_shardSound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.oneShardStatementHoldsFieldBase_of_shardSound

/--
info: @Exec.Stark.soundness_tensorFixedFieldBase_sq : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  [inst_6 : Inhabited D] [inst_7 : DecidableEq D] [inst_8 : DecidableEq F] [inst_9 : DecidableEq EF]
  {fslots slots width : ℕ} (s₀ : D) (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D)
  (T : Exec.Stark.FixedTrace F) (θ : ℝ) (B : Stark.BatchBounds) [inst_10 : Fintype K] [inst_11 : Fintype D]
  [Nonempty D],
  (∀ c ∈ sys.circuits, c.LookupsPlain) →
    2 ≠ 0 →
      sys.FixedOk →
        sys.HeightOk →
          sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity F →
            B.shards = 1 →
              ∀ {N : ℕ},
                Exec.Stark.BoundsLE sys B.toBounds N →
                  (∀ (a b : ℕ), a ≤ N → b ≤ N → ↑a = ↑b → a = b) →
                    1 ≤ sys.fri.logBlowup →
                      0 < θ →
                        θ ≤ 1 →
                          (1 / 2) ^ sys.fri.logBlowup < θ ^ 2 →
                            ∀ {L : ℕ},
                              (θ - (1 / 2) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2) ^ sys.fri.logBlowup) < ↑L + 1 →
                                ∀ {εpcs εmax : ℝ},
                                  0 ≤ εpcs →
                                    Exec.Stark.fslotsBound sys M.extData.d ≤ fslots →
                                      sys.fri.numQueries + 1 ≤ slots →
                                        sys.fri.commitPowBits ≤ width →
                                          sys.fri.queryPowBits ≤ width →
                                            TwoAdicOps.twoAdicity F ≤ width →
                                              (∀ (d : D) (v : Exec.Stark.ShardView F EF D K)
                                                  (hs : Exec.Stark.SupportedJ M (sys.withFixedCommit d) v),
                                                  Oracle.RbrSound (⋯.params.rounds + 2)
                                                    (PcsRbr.grindDoomed
                                                      (Exec.powBits sys.fri
                                                        (Exec.Stark.ShardView.shape M (sys.withFixedCommit d) v))
                                                      (PcsRbr.doomedTensorJoint ⋯.params.ldt ⋯.params.shift
                                                        (Exec.Stark.starkTensorCoord M (sys.withFixedCommit d) ⋯) θ
                                                        ⋯.params.queries))
                                                    fun x => εpcs) →
                                                (∀ (i : ℕ), Exec.Stark.roundErrJ1 M sys B.toBounds L εpcs i ≤ εmax) →
                                                  0 ≤ εmax →
                                                    Exec.Stark.fixedTraceOk sys T = true →
                                                      ∀ {A : Type}
                                                        {adv :
                                                          Oracle.OracleComp
                                                            (Exec.Stark.STAnsSponge F EF D K fslots slots width) A}
                                                        {Q Qs : ℕ},
                                                        adv.QueryBound Q →
                                                          Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                                                            ∀ (attempt : A → D × Exec.Stark.BAttemptPruned F EF D),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    ∃ f,
                                                                      (∀
                                                                          (x :
                                                                            Oracle.SpongeQuery
                                                                              (Exec.Stark.SpongeStarkMsg F EF D) D
                                                                              (Oracle.HashQuery K D))
                                                                          (y :
                                                                            Exec.Stark.STAnsSponge F EF D K fslots slots
                                                                              width x),
                                                                          List.dlookup x l = some y → f x = y) ∧
                                                                        Exec.Stark.tensorFixedAccepts s₀ M sys T f
                                                                              (attempt out.1) =
                                                                            true ∧
                                                                          Exec.Stark.BatchCoveredPruned B.toBounds
                                                                              (attempt out.1).2 ∧
                                                                            ¬Exec.Stark.OneShardStatementHoldsFieldBase
                                                                                M sys T B (attempt out.1).2.preamble)
                                                                  (Exec.Stark.batchExperimentTensorFixed s₀ M sys T
                                                                    B.toBounds adv attempt)
                                                                  [] ≤
                                                                ↑(Qs +
                                                                        B.shards *
                                                                          Exec.Stark.shardQueriesPrunedSponge sys
                                                                            B.toBounds (TwoAdicOps.twoAdicity F)) *
                                                                    εmax +
                                                                  3 *
                                                                      ↑(Q +
                                                                              B.shards *
                                                                                Exec.Stark.shardQueriesPrunedSponge sys
                                                                                  B.toBounds (TwoAdicOps.twoAdicity F) +
                                                                            Exec.Stark.fixedRootQueries M sys T) ^
                                                                        2 /
                                                                    (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedFieldBase_sq

/--
info: 'Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedFieldBase_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedFieldBase_sq

/--
info: @Exec.Stark.soundness_tensorFixedMultiFieldBase_sq : ∀ {F EF D K : Type} [inst : FieldOps F] [inst_1 : FieldOps EF]
  [inst_2 : TwoAdicOps F] [inst_3 : ExtensionOps F EF] [inst_4 : Field K] [inst_5 : DecidableEq K]
  [inst_6 : Inhabited D] [inst_7 : DecidableEq D] [inst_8 : DecidableEq F] [inst_9 : DecidableEq EF]
  {fslots slots width : ℕ} (s₀ : D) (M : Exec.Stark.StarkModel F EF K) (sys : Stark.System F D)
  (T : Exec.Stark.FixedTrace F) (θ : ℝ) (hcap : 0 < sys.fri.maxLogArity) (B : Stark.BatchBounds) [inst_10 : Fintype K]
  [inst_11 : Fintype D] [Nonempty D],
  (∀ c ∈ sys.circuits, c.LookupsPlain) →
    2 ≠ 0 →
      sys.FixedOk →
        sys.HeightOk →
          sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity F →
            B.shards = 1 →
              ∀ {N : ℕ},
                Exec.Stark.BoundsLE sys B.toBounds N →
                  (∀ (a b : ℕ), a ≤ N → b ≤ N → ↑a = ↑b → a = b) →
                    1 ≤ sys.fri.logBlowup →
                      0 < θ →
                        θ ≤ 1 →
                          (1 / 2) ^ sys.fri.logBlowup < θ ^ 2 →
                            ∀ {L : ℕ},
                              (θ - (1 / 2) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2) ^ sys.fri.logBlowup) < ↑L + 1 →
                                ∀ {εpcs εmax : ℝ},
                                  0 ≤ εpcs →
                                    Exec.Stark.fslotsBound sys M.extData.d ≤ fslots →
                                      sys.fri.numQueries + 1 ≤ slots →
                                        sys.fri.commitPowBits ≤ width →
                                          sys.fri.queryPowBits ≤ width →
                                            TwoAdicOps.twoAdicity F ≤ width →
                                              (∀ (d : D) (v : Exec.Stark.ShardView F EF D K)
                                                  (hs : Exec.Stark.SupportedJ M (sys.withFixedCommit d) v),
                                                  Oracle.RbrSound ((⋯.paramsMulti hcap).rounds + 2)
                                                    (PcsRbr.grindDoomed
                                                      (Exec.powBitsMulti sys.fri
                                                        (Fri.scheduleOfShape sys.fri
                                                          (Exec.Stark.ShardView.shape M (sys.withFixedCommit d) v)))
                                                      (PcsRbr.doomedTensorMultiJoint (⋯.paramsMulti hcap).ldt
                                                        (⋯.paramsMulti hcap).shift
                                                        (Exec.Stark.starkTensorCoordMulti M (sys.withFixedCommit d) ⋯
                                                          hcap)
                                                        θ (⋯.paramsMulti hcap).queries))
                                                    fun x => εpcs) →
                                                (∀ (i : ℕ), Exec.Stark.roundErrJ1 M sys B.toBounds L εpcs i ≤ εmax) →
                                                  0 ≤ εmax →
                                                    Exec.Stark.fixedTraceOk sys T = true →
                                                      ∀ {A : Type}
                                                        {adv :
                                                          Oracle.OracleComp
                                                            (Exec.Stark.STAnsSponge F EF D K fslots slots width) A}
                                                        {Q Qs : ℕ},
                                                        adv.QueryBound Q →
                                                          Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                                                            ∀ (attempt : A → D × Exec.Stark.BAttemptPruned F EF D),
                                                              Oracle.OracleComp.prob
                                                                  (fun out l =>
                                                                    ∃ f,
                                                                      (∀
                                                                          (x :
                                                                            Oracle.SpongeQuery
                                                                              (Exec.Stark.SpongeStarkMsg F EF D) D
                                                                              (Oracle.HashQuery K D))
                                                                          (y :
                                                                            Exec.Stark.STAnsSponge F EF D K fslots slots
                                                                              width x),
                                                                          List.dlookup x l = some y → f x = y) ∧
                                                                        Exec.Stark.tensorFixedMultiAccepts s₀ M sys T f
                                                                              (attempt out.1) =
                                                                            true ∧
                                                                          Exec.Stark.BatchCoveredPruned B.toBounds
                                                                              (attempt out.1).2 ∧
                                                                            ¬Exec.Stark.OneShardStatementHoldsFieldBase
                                                                                M sys T B (attempt out.1).2.preamble)
                                                                  (Exec.Stark.batchExperimentTensorMultiFixed s₀ M sys T
                                                                    hcap B.toBounds adv attempt)
                                                                  [] ≤
                                                                ↑(Qs +
                                                                        B.shards *
                                                                          Exec.Stark.shardQueriesPrunedSponge sys
                                                                            B.toBounds (TwoAdicOps.twoAdicity F)) *
                                                                    εmax +
                                                                  3 *
                                                                      ↑(Q +
                                                                              B.shards *
                                                                                Exec.Stark.shardQueriesPrunedSponge sys
                                                                                  B.toBounds (TwoAdicOps.twoAdicity F) +
                                                                            Exec.Stark.fixedRootQueries M sys T) ^
                                                                        2 /
                                                                    (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedMultiFieldBase_sq

/--
info: 'Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedMultiFieldBase_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Exec.Stark.soundness_tensorFixedMultiFieldBase_sq

/--
info: @P3.GoldilocksExt3.soundness_pinnedFixedFieldBase_compact400KBBalanced_checked_sq : ∀ {D : Type} [inst : Inhabited D]
  [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ} (s₀ : D)
  (sys : Stark.System P3.Goldilocks D) (T : Exec.Stark.FixedTrace P3.Goldilocks) (B : Stark.BatchBounds),
  sys.fri = FriParams.compact400KBBalanced →
    sys.admissible = true →
      Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 B sys = true →
        Stark.Admissible.mainWidthOk sys = true →
          Exec.Stark.fixedTraceOk sys T = true →
            32 ≤ fslots →
              sys.fri.numQueries + 1 ≤ slots →
                32 ≤ width →
                  ∀ {A : Type}
                    {adv :
                      Oracle.OracleComp
                        (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model fslots slots width) A}
                    {Q Qs : ℕ},
                    adv.QueryBound Q →
                      Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                        ∀ (attempt : A → D × Exec.Stark.PAttemptPruned P3.Goldilocks P3.GoldilocksExt3 D),
                          Oracle.OracleComp.prob
                              (fun out l =>
                                ∃ f,
                                  (∀
                                      (x :
                                        Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 D)
                                          D (Oracle.HashQuery P3.Fp3Model D))
                                      (y :
                                        Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model fslots
                                          slots width x),
                                      List.dlookup x l = some y → f x = y) ∧
                                    Exec.Stark.pinnedFixedAccepts s₀ P3.GoldilocksExt3.starkModel sys T true f
                                          (attempt out.1) =
                                        true ∧
                                      Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
                                          (attempt out.1).2 ∧
                                        ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T B
                                            (attempt out.1).2.batch.preamble)
                              (Exec.Stark.batchExperimentPinnedFixed s₀ P3.GoldilocksExt3.starkModel sys T B.toBounds
                                true adv attempt)
                              [] ≤
                            ↑(Qs + B.shards * Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32) *
                                (3 / 4 / 2 ^ 128) +
                              3 *
                                  ↑(Q + B.shards * Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 +
                                        Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T) ^
                                    2 /
                                (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixedFieldBase_compact400KBBalanced_checked_sq

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixedFieldBase_compact400KBBalanced_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixedFieldBase_compact400KBBalanced_checked_sq

/--
info: @P3.GoldilocksExt3.soundness_pinnedFixedFieldBase_ultraCompact400KBZk_checked_sq : ∀ {D : Type} [inst : Inhabited D]
  [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ} (s₀ : D)
  (sys : Stark.System P3.Goldilocks D) (T : Exec.Stark.FixedTrace P3.Goldilocks) (B : Stark.BatchBounds),
  sys.fri = FriParams.ultraCompact400KBZk →
    sys.admissible = true →
      Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 B sys = true →
        Stark.Admissible.mainWidthOk sys = true →
          Exec.Stark.fixedTraceOk sys T = true →
            32 ≤ fslots →
              sys.fri.numQueries + 1 ≤ slots →
                32 ≤ width →
                  ∀ {A : Type}
                    {adv :
                      Oracle.OracleComp
                        (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model fslots slots width) A}
                    {Q Qs : ℕ},
                    adv.QueryBound Q →
                      Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                        ∀ (attempt : A → D × Exec.Stark.PAttemptPruned P3.Goldilocks P3.GoldilocksExt3 D),
                          Oracle.OracleComp.prob
                              (fun out l =>
                                ∃ f,
                                  (∀
                                      (x :
                                        Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 D)
                                          D (Oracle.HashQuery P3.Fp3Model D))
                                      (y :
                                        Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model fslots
                                          slots width x),
                                      List.dlookup x l = some y → f x = y) ∧
                                    Exec.Stark.pinnedFixedAccepts s₀ P3.GoldilocksExt3.starkModel sys T true f
                                          (attempt out.1) =
                                        true ∧
                                      Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1) B.toBounds
                                          (attempt out.1).2 ∧
                                        ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T B
                                            (attempt out.1).2.batch.preamble)
                              (Exec.Stark.batchExperimentPinnedFixed s₀ P3.GoldilocksExt3.starkModel sys T B.toBounds
                                true adv attempt)
                              [] ≤
                            ↑(Qs + B.shards * Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32) *
                                (3 / 4 / 2 ^ 128) +
                              3 *
                                  ↑(Q + B.shards * Exec.Stark.shardQueriesPinnedSponge sys B.toBounds 32 +
                                        Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T) ^
                                    2 /
                                (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixedFieldBase_ultraCompact400KBZk_checked_sq

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixedFieldBase_ultraCompact400KBZk_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_pinnedFixedFieldBase_ultraCompact400KBZk_checked_sq

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_stmt : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {L : ℕ}
  (Good : Stark.BatchPreamble P3.Goldilocks P3.Digest → Prop),
  k₀.WireOk →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        P.multiArity = true →
          sys.admissible = true →
            Stark.Admissible.pinningOk P3.Goldilocks.order 3 L P.bounds sys = true →
              Stark.Admissible.mainWidthOk sys = true →
                ∀ (s₀ : P3.Digest),
                  (sys.fri = P.fri →
                      ∀ {A : Type}
                        {adv :
                          Oracle.OracleComp
                            (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model 32
                              (sys.fri.numQueries + 1) 64)
                            A}
                        {Q Qs : ℕ},
                        adv.QueryBound Q →
                          Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                            ∀
                              (attempt :
                                A → P3.Digest × Exec.Stark.PAttemptPruned P3.Goldilocks P3.GoldilocksExt3 P3.Digest),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    ∃ f,
                                      (∀
                                          (x :
                                            Oracle.SpongeQuery
                                              (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                              P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest))
                                          (y :
                                            Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model
                                              32 (sys.fri.numQueries + 1) 64 x),
                                          List.dlookup x l = some y → f x = y) ∧
                                        Exec.Stark.pinnedFixedAccepts s₀ P3.GoldilocksExt3.starkModel sys T true f
                                              (attempt out.1) =
                                            true ∧
                                          Exec.Stark.BatchCoveredPinned (sys.withFixedCommit (attempt out.1).1)
                                              P.bounds.toBounds (attempt out.1).2 ∧
                                            ¬Good (attempt out.1).2.batch.preamble)
                                  (Exec.Stark.batchExperimentPinnedFixed s₀ P3.GoldilocksExt3.starkModel sys T
                                    P.bounds.toBounds true adv attempt)
                                  [] ≤
                                ↑(Qs + P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) *
                                    (3 / 4 / 2 ^ 128) +
                                  3 *
                                      ↑(Q +
                                              P.bounds.shards *
                                                Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
                                            Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T) ^
                                        2 /
                                    (2 * ↑(Fintype.card P3.Digest))) →
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Good (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_stmt

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_stmt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinnedMulti_keyed_of_ideal_stmt

/--
info: @P3.VerifyBytesPinnedMultiKeyed.prob_keyed_event_mono : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {Good₁ Good₂ : Stark.BatchPreamble P3.Goldilocks P3.Digest → Prop},
  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest) (d : P3.Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes messagesBytes
            proofBytes =
          true →
        Good₁ (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble →
          Good₂ (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble) →
    ∀ {A : Type} (output : A → ByteArray × ByteArray × ByteArray)
      (X : Oracle.OracleComp P3.ByteOracle.ByteAns ((P3.Digest × A) × Bool)),
      Oracle.OracleComp.prob
          (fun out l =>
            (∃ G,
                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                    true) ∧
              ¬Good₂ (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
          X [] ≤
        Oracle.OracleComp.prob
          (fun out l =>
            (∃ G,
                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest), List.dlookup x l = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                    true) ∧
              ¬Good₁ (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
          X []
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.prob_keyed_event_mono

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.prob_keyed_event_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.prob_keyed_event_mono

/--
info: @P3.VerifyBytesPinnedMultiKeyed.fieldPlainBase_of_verifyBytesPinnedOf : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      sys.FixedOk →
        Stark.Admissible.constraintsPlainOk sys = true →
          Exec.Stark.fixedTraceOk sys T = true →
            ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
              {claimsBytes messagesBytes proofBytes : ByteArray},
              P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes
                    messagesBytes proofBytes =
                  true →
                Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T P.bounds
                    (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble →
                  Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                    P.bounds (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.fieldPlainBase_of_verifyBytesPinnedOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.fieldPlainBase_of_verifyBytesPinnedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.fieldPlainBase_of_verifyBytesPinnedOf

/--
info: @P3.VerifyBytesPinnedMultiKeyed.base_of_verifyBytesPinnedOf : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
        P.statementChecks = true →
          ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
            {claimsBytes messagesBytes proofBytes : ByteArray},
            P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes messagesBytes
                  proofBytes =
                true →
              Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T P.bounds
                  (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble →
                Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys T P.bounds
                  (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.base_of_verifyBytesPinnedOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.base_of_verifyBytesPinnedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.base_of_verifyBytesPinnedOf

/--
info: @P3.VerifyBytesPinnedMultiKeyed.plainBase_of_verifyBytesPinnedOf : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      sys.FixedOk →
        Stark.Admissible.constraintsPlainOk sys = true →
          Exec.Stark.fixedTraceOk sys T = true →
            ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
              {claimsBytes messagesBytes proofBytes : ByteArray},
              P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes
                    messagesBytes proofBytes =
                  true →
                Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys T P.bounds
                    (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble →
                  Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                    P.bounds (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.plainBase_of_verifyBytesPinnedOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.plainBase_of_verifyBytesPinnedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.plainBase_of_verifyBytesPinnedOf

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_field_base

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                                            P3.Goldilocks.toZMod P.bounds
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_field_base

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys T
                                              P.bounds
                                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_checked_base

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                                verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T
                                                P3.Goldilocks.toZMod P.bounds
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1Balanced_keyed_plain_base

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesPinnedOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.BatchStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds
                                          (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_field_base

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                                            P3.Goldilocks.toZMod P.bounds
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_field_base

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      ∀ (s₀ : P3.Digest),
                        have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                        have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                        have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                        have c := P.bounds.shards + 11;
                        ∃ verifyM,
                          P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                              verifyM ∧
                            ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                              (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                  Oracle.OracleComp.prob
                                      (fun out l =>
                                        (∃ G,
                                            (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                List.dlookup x l = some y → G x = y) ∧
                                              P.verifyBytesPinnedOf G
                                                  (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                true) ∧
                                          ¬Exec.Stark.BatchStatementHoldsBase P3.GoldilocksExt3.starkModel sys T
                                              P.bounds
                                              (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                      (P3.ByteLink.byteExperiment verifyM
                                        (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                        (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                      [] ≤
                                    ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                          3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                        (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                          2 ^ 256 +
                                      1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_checked_base

/--
info: @P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                                verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T
                                                P3.Goldilocks.toZMod P.bounds
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2).batch.preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedMultiKeyed.verifyBytesPinned_soundness_ep1UltraZk_keyed_plain_base

/--
info: @P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1Balanced_imported_plain_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.fri = FriParams.compact400KBBalanced →
                sys.admissible = true →
                  Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                    Stark.Admissible.mainWidthOk sys = true →
                      Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                        P.statementChecks = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                Oracle.OracleComp.run P3.Encoding.keyedDigest
                                      (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                    P3.Wire.encodeKey k ∧
                                  (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                      (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                          [] out l →
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                          P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                        (claimsBytes messagesBytes proofBytes : ByteArray),
                                        P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                            proofBytes) ∧
                                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      have SQ :=
                                        P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                      have c := P.bounds.shards + 11;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T)
                                            (NT + N) verifyM ∧
                                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                            (Q : ℕ),
                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesPinnedOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2.1
                                                                (output out.1.2).2.2 =
                                                              true) ∧
                                                        ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                            P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                            P.bounds
                                                            (P3.ByteLinkPinned.pinnedBatchOf
                                                                  (output out.1.2).2.2).batch.preamble)
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                    [] ≤
                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                          ↑(NT + Q + (NT + N))) /
                                                        2 ^ 256 +
                                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                        (↑(c * (NT + Q + (NT + N))) + 1) /
                                                      2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1Balanced_imported_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1Balanced_imported_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1Balanced_imported_plain_base

/--
info: @P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toPinnedSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.fri = FriParams.ultraCompact400KBZk →
                sys.admissible = true →
                  Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                    Stark.Admissible.mainWidthOk sys = true →
                      Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                        P.statementChecks = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                Oracle.OracleComp.run P3.Encoding.keyedDigest
                                      (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                    P3.Wire.encodeKey k ∧
                                  (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                      (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                          [] out l →
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                          P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                        (claimsBytes messagesBytes proofBytes : ByteArray),
                                        P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
                                          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                            proofBytes) ∧
                                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      have SQ :=
                                        P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                      have c := P.bounds.shards + 11;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k sys T)
                                            (NT + N) verifyM ∧
                                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                            (Q : ℕ),
                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesPinnedOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2.1
                                                                (output out.1.2).2.2 =
                                                              true) ∧
                                                        ¬Exec.Stark.BatchStatementHoldsPlainBase
                                                            P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                            P.bounds
                                                            (P3.ByteLinkPinned.pinnedBatchOf
                                                                  (output out.1.2).2.2).batch.preamble)
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                    [] ≤
                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                          ↑(NT + Q + (NT + N))) /
                                                        2 ^ 256 +
                                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                        (↑(c * (NT + Q + (NT + N))) + 1) /
                                                      2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinned_soundness_ep1UltraZk_imported_plain_base

/--
info: P3.VerifyBytesPinnedExtractBase.extractBytes_eq_selBytes : ∀ (k₀ : P3.Wire.Key)
  (sys : Stark.System P3.Goldilocks P3.Digest) (θ : ℝ) (l : Oracle.Log P3.ByteOracle.ByteAns) (d : P3.Digest)
  (proofBytes : ByteArray),
  P3.VerifyBytesPinnedExtract.extractBytes k₀ sys θ l d proofBytes =
    P3.VerifyBytesPinnedExtractBase.selBytes k₀ sys θ l d (P3.ByteLinkPinned.pinnedBatchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractBytes_eq_selBytes

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractBytes_eq_selBytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractBytes_eq_selBytes

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes : P3.Wire.Key →
  Stark.System P3.Goldilocks P3.Digest →
    Exec.Stark.FixedTrace P3.Goldilocks →
      Stark.BatchBounds → ℝ → Oracle.Log P3.ByteOracle.ByteAns → P3.Digest → P3.Wire.PinnedBatch → Prop :=
fun k₀ sys T B θ l d pb =>
  ∃ t,
    (Exec.Stark.PlainWitness P3.GoldilocksExt3.starkModel sys T B pb.batch.preamble fun h p =>
        Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
          (P3.VerifyBytesPinnedExtractBase.selBytes k₀ sys θ l d pb h p)) ∧
      Exec.Stark.StageOneTables P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod pb.batch.preamble
        (fun h p =>
          Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
            (P3.VerifyBytesPinnedExtractBase.selBytes k₀ sys θ l d pb h p))
        t
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes : P3.Wire.Key →
  Stark.System P3.Goldilocks P3.Digest →
    Exec.Stark.FixedTrace P3.Goldilocks →
      Stark.BatchBounds → ℝ → Oracle.Log P3.ByteOracle.ByteAns → P3.Digest → P3.Wire.PinnedBatch → Prop :=
fun k₀ sys T B θ l d pb =>
  ∃ t,
    (Exec.Stark.FieldWitnessPlain P3.GoldilocksExt3.starkModel sys T B pb.batch.preamble fun h p =>
        Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
          (P3.VerifyBytesPinnedExtractBase.selBytes k₀ sys θ l d pb h p)) ∧
      Exec.Stark.StageOneTables P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod pb.batch.preamble
        (fun h p =>
          Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
            (P3.VerifyBytesPinnedExtractBase.selBytes k₀ sys θ l d pb h p))
        t
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes : P3.Wire.Key →
  Stark.System P3.Goldilocks P3.Digest →
    Exec.Stark.FixedTrace P3.Goldilocks →
      Stark.BatchBounds → ℝ → Oracle.Log P3.ByteOracle.ByteAns → P3.Digest → P3.Wire.PinnedBatch → Prop :=
fun k₀ sys T B θ l d pb =>
  P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes k₀ sys T B θ l d pb ∧
    Exec.Stark.StageOneUnique P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) θ
      (P3.VerifyBytesPinnedExtractBase.rowsBytes sys l) pb.batch.preamble
      (P3.GoldilocksExt3.starkModel.ext.toModel (P3.VerifyBytesPinnedExtract.byteChals k₀ sys l d pb).1)
      (Exec.Stark.batchPinVals P3.GoldilocksExt3.starkModel pb.pinned)
      (P3.VerifyBytesPinnedExtractBase.selBytes k₀ sys θ l d pb)
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes : P3.Wire.Key →
  Stark.System P3.Goldilocks P3.Digest →
    Exec.Stark.FixedTrace P3.Goldilocks →
      Stark.BatchBounds → ℝ → Oracle.Log P3.ByteOracle.ByteAns → P3.Digest → P3.Wire.PinnedBatch → Prop :=
fun k₀ sys T B θ l d pb =>
  P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes k₀ sys T B θ l d pb ∧
    Exec.Stark.StageOneUnique P3.GoldilocksExt3.starkModel (sys.withFixedCommit d) θ
      (P3.VerifyBytesPinnedExtractBase.rowsBytes sys l) pb.batch.preamble
      (P3.GoldilocksExt3.starkModel.ext.toModel (P3.VerifyBytesPinnedExtract.byteChals k₀ sys l d pb).1)
      (Exec.Stark.batchPinVals P3.GoldilocksExt3.starkModel pb.pinned)
      (P3.VerifyBytesPinnedExtractBase.selBytes k₀ sys θ l d pb)
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes

/--
info: @P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes.holds : ∀ {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {d : P3.Digest} {pb : P3.Wire.PinnedBatch},
  P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes k₀ sys T B θ l d pb →
    Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod B pb.batch.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes.holds

/--
info: @P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes.holds : ∀ {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {d : P3.Digest} {pb : P3.Wire.PinnedBatch},
  P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes k₀ sys T B θ l d pb →
    Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod B
      pb.batch.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes.holds

/--
info: @P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes.holds : ∀ {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {d : P3.Digest} {pb : P3.Wire.PinnedBatch},
  P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes k₀ sys T B θ l d pb →
    Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod B pb.batch.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes.holds

/--
info: @P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds : ∀ {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {d : P3.Digest} {pb : P3.Wire.PinnedBatch},
  P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀ sys T B θ l d pb →
    Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod B
      pb.batch.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds

/--
info: @P3.VerifyBytesPinnedExtractBase.fri_of_verifyBytesPinnedOf : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
  {claimsBytes messagesBytes proofBytes : ByteArray},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes messagesBytes
            proofBytes =
          true →
        sys.fri = P.fri
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.fri_of_verifyBytesPinnedOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.fri_of_verifyBytesPinnedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.fri_of_verifyBytesPinnedOf

/--
info: @P3.VerifyBytesPinnedExtractBase.twoAdicBlowup_of_verifyBytesPinnedOf : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
  {claimsBytes messagesBytes proofBytes : ByteArray},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      sys.FixedOk →
        P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes messagesBytes
              proofBytes =
            true →
          ∀ q ∈ Exec.Stark.shardPairs (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble,
            q.2.1.logDegrees.getD q.2.2.2 0 + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity P3.Goldilocks
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.twoAdicBlowup_of_verifyBytesPinnedOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.twoAdicBlowup_of_verifyBytesPinnedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.twoAdicBlowup_of_verifyBytesPinnedOf

/--
info: @P3.VerifyBytesPinnedExtractBase.tuplesBase_selBytes : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {θ : ℝ} {l : Oracle.Log P3.ByteOracle.ByteAns}
  {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      sys.FixedOk →
        1 < θ * 2 ^ P.fri.logBlowup →
          P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes messagesBytes
                proofBytes =
              true →
            Exec.Stark.TuplesBase P3.GoldilocksExt3.starkModel
              (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble
              (P3.VerifyBytesPinnedExtractBase.selBytes k₀ sys θ l d (P3.ByteLinkPinned.pinnedBatchOf proofBytes))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.tuplesBase_selBytes

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.tuplesBase_selBytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.tuplesBase_selBytes

/--
info: @P3.VerifyBytesPinnedExtractBase.extractedPlainBaseBytes_of_statementWitness : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
  {claimsBytes messagesBytes proofBytes : ByteArray},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      sys.FixedOk →
        Stark.Admissible.constraintsPlainOk sys = true →
          Exec.Stark.fixedTraceOk sys T = true →
            1 < θ * 2 ^ P.fri.logBlowup →
              P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes
                    messagesBytes proofBytes =
                  true →
                Exec.Stark.StatementWitness P3.GoldilocksExt3.starkModel sys T B
                    (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble
                    (P3.VerifyBytesPinnedExtractBase.selBytes k₀ sys θ l d
                      (P3.ByteLinkPinned.pinnedBatchOf proofBytes)) →
                  P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes k₀ sys T B θ l d
                    (P3.ByteLinkPinned.pinnedBatchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedPlainBaseBytes_of_statementWitness

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedPlainBaseBytes_of_statementWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedPlainBaseBytes_of_statementWitness

/--
info: @P3.VerifyBytesPinnedExtractBase.extractedFieldPlainBaseBytes_of_fieldWitness : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
  {claimsBytes messagesBytes proofBytes : ByteArray},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      sys.FixedOk →
        Stark.Admissible.constraintsPlainOk sys = true →
          Exec.Stark.fixedTraceOk sys T = true →
            1 < θ * 2 ^ P.fri.logBlowup →
              P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes
                    messagesBytes proofBytes =
                  true →
                Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys T B
                    (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble
                    (P3.VerifyBytesPinnedExtractBase.selBytes k₀ sys θ l d
                      (P3.ByteLinkPinned.pinnedBatchOf proofBytes)) →
                  P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes k₀ sys T B θ l d
                    (P3.ByteLinkPinned.pinnedBatchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedFieldPlainBaseBytes_of_fieldWitness

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedFieldPlainBaseBytes_of_fieldWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedFieldPlainBaseBytes_of_fieldWitness

/--
info: @P3.VerifyBytesPinnedExtractBase.extractedPlainBaseValidBytes_of_valid : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
  {claimsBytes messagesBytes proofBytes : ByteArray},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      sys.FixedOk →
        Stark.Admissible.constraintsPlainOk sys = true →
          Exec.Stark.fixedTraceOk sys T = true →
            1 < θ * 2 ^ P.fri.logBlowup →
              P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes
                    messagesBytes proofBytes =
                  true →
                P3.VerifyBytesPinnedExtract.ExtractedValidBytes k₀ sys T B θ l d
                    (P3.ByteLinkPinned.pinnedBatchOf proofBytes) →
                  P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes k₀ sys T B θ l d
                    (P3.ByteLinkPinned.pinnedBatchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedPlainBaseValidBytes_of_valid

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedPlainBaseValidBytes_of_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedPlainBaseValidBytes_of_valid

/--
info: @P3.VerifyBytesPinnedExtractBase.extractedFieldPlainBaseValidBytes_of_valid : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
  {claimsBytes messagesBytes proofBytes : ByteArray},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d)) →
      sys.FixedOk →
        Stark.Admissible.constraintsPlainOk sys = true →
          Exec.Stark.fixedTraceOk sys T = true →
            1 < θ * 2 ^ P.fri.logBlowup →
              P.verifyBytesPinnedOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes
                    messagesBytes proofBytes =
                  true →
                P3.VerifyBytesPinnedExtractMulti.ExtractedValidBytesField k₀ sys T B θ l d
                    (P3.ByteLinkPinned.pinnedBatchOf proofBytes) →
                  P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀ sys T B θ l d
                    (P3.ByteLinkPinned.pinnedBatchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedFieldPlainBaseValidBytes_of_valid

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedFieldPlainBaseValidBytes_of_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.extractedFieldPlainBaseValidBytes_of_valid

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                        (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes k₀ sys
                                                        T P.bounds (569 / 1024) l out.1.1
                                                        (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                      ↑(NT + Q + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                    (↑(c * (NT + Q + (NT + N))) + 1) /
                                                  2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_v6_569_keyed_checked_unique_plain_base

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_v6_569_keyed_checked_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                        (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes k₀ sys T
                                                        P.bounds (569 / 1024) l out.1.1
                                                        (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                      ↑(NT + Q + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                    (↑(c * (NT + Q + (NT + N))) + 1) /
                                                  2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_v6_569_keyed_checked_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_v6_569_keyed_checked_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_v6_569_keyed_checked_plain_base

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀
                                                    sys T P.bounds (569 / 1024) l out.1.1
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                              (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                  ↑(NT + Q + (NT + N))) /
                                                2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                (↑(c * (NT + Q + (NT + N))) + 1) /
                                              2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_plain_field_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G
                                                        (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes k₀ sys T
                                                    P.bounds (569 / 1024) l out.1.1
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                            [] ≤
                                          ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                              (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                  ↑(NT + Q + (NT + N))) /
                                                2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                (↑(c * (NT + Q + (NT + N))) + 1) /
                                              2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_plain_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                                verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes k₀ sys T
                                                P.bounds (77 / 256) l out.1.1
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_unique_plain_base

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_plain_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                                verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes k₀ sys T P.bounds
                                                (77 / 256) l out.1.1
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1Balanced_keyed_checked_plain_base

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀ sys T
                                            P.bounds (77 / 256) l out.1.1
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_unique_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_plain_field_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes k₀ sys T P.bounds
                                            (77 / 256) l out.1.1 (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1Balanced_keyed_checked_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_plain_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                                verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseValidBytes k₀ sys T
                                                P.bounds (37 / 128) l out.1.1
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_unique_plain_base

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                                verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesPinnedExtractBase.ExtractedPlainBaseBytes k₀ sys T P.bounds
                                                (37 / 128) l out.1.1
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledge_ep1UltraZk_keyed_checked_plain_base

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes k₀ sys T
                                            P.bounds (37 / 128) l out.1.1
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_unique_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_plain_field_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toPinnedSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkPinnedFixed.fixedCheckOf P k₀ sys T) (NT + N)
                            verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseBytes k₀ sys T P.bounds
                                            (37 / 128) l out.1.1 (P3.ByteLinkPinned.pinnedBatchOf (output out.1.2).2.2))
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkPinned.pinnedBatchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_ep1UltraZk_keyed_checked_plain_field_base

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey : P3.Wire.Key →
  Stark.System P3.Goldilocks P3.Digest →
    Stark.BatchBounds → ℝ → Oracle.Log P3.ByteOracle.ByteAns → P3.Wire.PinnedBatch → Prop :=
fun k sys B θ l pb =>
  ∃ t,
    (Exec.Stark.FieldWitnessPlain P3.GoldilocksExt3.starkModel sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) B
        pb.batch.preamble fun h p =>
        Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
          (P3.VerifyBytesPinnedExtractNoFixed.selKey k sys θ l pb h p)) ∧
      Exec.Stark.StageOneTables P3.GoldilocksExt3.starkModel sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
        P3.Goldilocks.toZMod pb.batch.preamble
        (fun h p =>
          Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
            (P3.VerifyBytesPinnedExtractNoFixed.selKey k sys θ l pb h p))
        t
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey : P3.Wire.Key →
  Stark.System P3.Goldilocks P3.Digest →
    Stark.BatchBounds → ℝ → Oracle.Log P3.ByteOracle.ByteAns → P3.Wire.PinnedBatch → Prop :=
fun k sys B θ l pb =>
  ∃ t,
    (Exec.Stark.PlainWitness P3.GoldilocksExt3.starkModel sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) B
        pb.batch.preamble fun h p =>
        Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
          (P3.VerifyBytesPinnedExtractNoFixed.selKey k sys θ l pb h p)) ∧
      Exec.Stark.StageOneTables P3.GoldilocksExt3.starkModel sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
        P3.Goldilocks.toZMod pb.batch.preamble
        (fun h p =>
          Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
            (P3.VerifyBytesPinnedExtractNoFixed.selKey k sys θ l pb h p))
        t
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey : P3.Wire.Key →
  Stark.System P3.Goldilocks P3.Digest →
    Stark.BatchBounds → ℝ → Oracle.Log P3.ByteOracle.ByteAns → P3.Wire.PinnedBatch → Prop :=
fun k sys B θ l pb =>
  P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey k sys B θ l pb ∧
    Exec.Stark.StageOneUnique P3.GoldilocksExt3.starkModel sys θ (P3.VerifyBytesPinnedExtractNoFixed.rowsKey sys l)
      pb.batch.preamble
      (P3.GoldilocksExt3.starkModel.ext.toModel (P3.VerifyBytesPinnedExtractNoFixed.byteChalsKey k sys l pb).1)
      (Exec.Stark.batchPinVals P3.GoldilocksExt3.starkModel pb.pinned)
      (P3.VerifyBytesPinnedExtractNoFixed.selKey k sys θ l pb)
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseValidBytesKey : P3.Wire.Key →
  Stark.System P3.Goldilocks P3.Digest →
    Stark.BatchBounds → ℝ → Oracle.Log P3.ByteOracle.ByteAns → P3.Wire.PinnedBatch → Prop :=
fun k sys B θ l pb =>
  P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey k sys B θ l pb ∧
    Exec.Stark.StageOneUnique P3.GoldilocksExt3.starkModel sys θ (P3.VerifyBytesPinnedExtractNoFixed.rowsKey sys l)
      pb.batch.preamble
      (P3.GoldilocksExt3.starkModel.ext.toModel (P3.VerifyBytesPinnedExtractNoFixed.byteChalsKey k sys l pb).1)
      (Exec.Stark.batchPinVals P3.GoldilocksExt3.starkModel pb.pinned)
      (P3.VerifyBytesPinnedExtractNoFixed.selKey k sys θ l pb)
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseValidBytesKey

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey.holds : ∀ {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {B : Stark.BatchBounds} {θ : ℝ} {l : Oracle.Log P3.ByteOracle.ByteAns}
  {pb : P3.Wire.PinnedBatch},
  P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey k sys B θ l pb →
    Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
      (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod B pb.batch.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey.holds

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey.holds : ∀ {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {B : Stark.BatchBounds} {θ : ℝ} {l : Oracle.Log P3.ByteOracle.ByteAns}
  {pb : P3.Wire.PinnedBatch},
  P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey k sys B θ l pb →
    Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
      (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod B pb.batch.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey.holds

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey.holds : ∀ {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {B : Stark.BatchBounds} {θ : ℝ} {l : Oracle.Log P3.ByteOracle.ByteAns}
  {pb : P3.Wire.PinnedBatch},
  P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey k sys B θ l pb →
    Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
      (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod B pb.batch.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey.holds

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseValidBytesKey.holds : ∀ {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {B : Stark.BatchBounds} {θ : ℝ} {l : Oracle.Log P3.ByteOracle.ByteAns}
  {pb : P3.Wire.PinnedBatch},
  P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseValidBytesKey k sys B θ l pb →
    Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
      (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod B pb.batch.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseValidBytesKey.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseValidBytesKey.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseValidBytesKey.holds

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.fri_of_verifyBytesPinnedOf_key : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {G : P3.DomainSep.KeyedInput → P3.Digest} {cl ms proofBytes : ByteArray},
  P3.Wire.decodeKey (P3.Wire.encodeKey k) = some k →
    k.toPinnedSystem = some sys →
      P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) cl ms proofBytes = true → sys.fri = P.fri
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.fri_of_verifyBytesPinnedOf_key

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.fri_of_verifyBytesPinnedOf_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.fri_of_verifyBytesPinnedOf_key

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.heights_of_verifyBytesPinnedOf_key : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {G : P3.DomainSep.KeyedInput → P3.Digest} {cl ms proofBytes : ByteArray},
  P3.Wire.decodeKey (P3.Wire.encodeKey k) = some k →
    k.toPinnedSystem = some sys →
      P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) cl ms proofBytes = true →
        ∀ q ∈ Exec.Stark.shardPairs (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble,
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
            2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.heights_of_verifyBytesPinnedOf_key

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.heights_of_verifyBytesPinnedOf_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.heights_of_verifyBytesPinnedOf_key

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.tuplesBase_selKey : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {θ : ℝ} {l : Oracle.Log P3.ByteOracle.ByteAns}
  {G : P3.DomainSep.KeyedInput → P3.Digest} {cl ms proofBytes : ByteArray},
  P3.Wire.decodeKey (P3.Wire.encodeKey k) = some k →
    k.toPinnedSystem = some sys →
      sys.FixedOk →
        1 < θ * 2 ^ P.fri.logBlowup →
          P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) cl ms proofBytes = true →
            Exec.Stark.TuplesBase P3.GoldilocksExt3.starkModel
              (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble
              (P3.VerifyBytesPinnedExtractNoFixed.selKey k sys θ l (P3.ByteLinkPinned.pinnedBatchOf proofBytes))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.tuplesBase_selKey

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.tuplesBase_selKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.tuplesBase_selKey

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.extractedFieldPlainBaseBytesKey_of_fieldWitness : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {G : P3.DomainSep.KeyedInput → P3.Digest} {cl ms proofBytes : ByteArray},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          sys.FixedOk →
            Stark.Admissible.constraintsPlainOk sys = true →
              1 < θ * 2 ^ P.fri.logBlowup →
                P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) cl ms proofBytes = true →
                  Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
                      B (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble
                      (P3.VerifyBytesPinnedExtractNoFixed.selKey k sys θ l
                        (P3.ByteLinkPinned.pinnedBatchOf proofBytes)) →
                    P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey k sys B θ l
                      (P3.ByteLinkPinned.pinnedBatchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedFieldPlainBaseBytesKey_of_fieldWitness

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedFieldPlainBaseBytesKey_of_fieldWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedFieldPlainBaseBytesKey_of_fieldWitness

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.extractedPlainBaseBytesKey_of_fieldWitness : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {G : P3.DomainSep.KeyedInput → P3.Digest} {cl ms proofBytes : ByteArray},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          sys.FixedOk →
            Stark.Model.balanceKeyOk P3.Goldilocks.order B sys = true →
              P.statementChecks = true →
                Stark.Admissible.constraintsPlainOk sys = true →
                  1 < θ * 2 ^ P.fri.logBlowup →
                    P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) cl ms proofBytes = true →
                      Exec.Stark.FieldWitness P3.GoldilocksExt3.starkModel sys
                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) B
                          (P3.ByteLinkPinned.pinnedBatchOf proofBytes).batch.preamble
                          (P3.VerifyBytesPinnedExtractNoFixed.selKey k sys θ l
                            (P3.ByteLinkPinned.pinnedBatchOf proofBytes)) →
                        P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey k sys B θ l
                          (P3.ByteLinkPinned.pinnedBatchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedPlainBaseBytesKey_of_fieldWitness

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedPlainBaseBytesKey_of_fieldWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedPlainBaseBytesKey_of_fieldWitness

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.extractedFieldPlainBaseValidBytesKey_of_valid : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {G : P3.DomainSep.KeyedInput → P3.Digest} {cl ms proofBytes : ByteArray},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          sys.FixedOk →
            Stark.Admissible.constraintsPlainOk sys = true →
              1 < θ * 2 ^ P.fri.logBlowup →
                P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) cl ms proofBytes = true →
                  P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys B θ l
                      (P3.ByteLinkPinned.pinnedBatchOf proofBytes) →
                    P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey k sys B θ l
                      (P3.ByteLinkPinned.pinnedBatchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedFieldPlainBaseValidBytesKey_of_valid

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedFieldPlainBaseValidBytesKey_of_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedFieldPlainBaseValidBytesKey_of_valid

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.extractedPlainBaseValidBytesKey_of_valid : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {G : P3.DomainSep.KeyedInput → P3.Digest} {cl ms proofBytes : ByteArray},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          sys.FixedOk →
            Stark.Model.balanceKeyOk P3.Goldilocks.order B sys = true →
              P.statementChecks = true →
                Stark.Admissible.constraintsPlainOk sys = true →
                  1 < θ * 2 ^ P.fri.logBlowup →
                    P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) cl ms proofBytes = true →
                      P3.VerifyBytesPinnedExtractNoFixed.ExtractedValidBytesKeyField k sys B θ l
                          (P3.ByteLinkPinned.pinnedBatchOf proofBytes) →
                        P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseValidBytesKey k sys B θ l
                          (P3.ByteLinkPinned.pinnedBatchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedPlainBaseValidBytesKey_of_valid

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedPlainBaseValidBytesKey_of_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.extractedPlainBaseValidBytesKey_of_valid

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                    verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey
                                                    k sys P.bounds (569 / 1024) l
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_v6_569_noFixed_unique_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                    verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey
                                                    k sys P.bounds (569 / 1024) l
                                                    (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_v6_569_noFixed_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_v6_569_noFixed_unique_plain_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                        verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                            (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseValidBytesKey
                                                        k sys P.bounds (569 / 1024) l
                                                        (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                                (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                  P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_v6_569_noFixed_unique_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_v6_569_noFixed_unique_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_v6_569_noFixed_unique_plain_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_v6_569_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.multiArity = false →
            P.fri.logBlowup = 2 →
              128 ≤ P.fri.numQueries →
                P.fri.queryPowBits = 20 →
                  P.fri.commitPowBits ≤ 64 →
                    sys.admissible = true →
                      Stark.Admissible.pinningOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                        Stark.Admissible.mainWidthOk sys = true →
                          Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N
                                        verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                            (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey k
                                                        sys P.bounds (569 / 1024) l
                                                        (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                                (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                  P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_v6_569_noFixed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_v6_569_noFixed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_v6_569_noFixed_plain_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey k
                                            sys P.bounds (77 / 256) l
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_unique_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey k sys
                                            P.bounds (77 / 256) l (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1Balanced_noFixed_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1Balanced_noFixed_unique_plain_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseValidBytesKey k
                                                sys P.bounds (77 / 256) l
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1Balanced_noFixed_unique_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1Balanced_noFixed_unique_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1Balanced_noFixed_unique_plain_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey k sys
                                                P.bounds (77 / 256) l
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1Balanced_noFixed_plain_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod P.bounds
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.compact400KBBalanced →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1Balanced_noFixed_plain_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseValidBytesKey k
                                            sys P.bounds (37 / 128) l
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_unique_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedFieldPlainBaseBytesKey k sys
                                            P.bounds (37 / 128) l (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledgeField_ep1UltraZk_noFixed_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1UltraZk_noFixed_unique_plain_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseValidBytesKey k
                                                sys P.bounds (37 / 128) l
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1UltraZk_noFixed_unique_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1UltraZk_noFixed_unique_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1UltraZk_noFixed_unique_plain_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesPinnedExtractNoFixedBase.ExtractedPlainBaseBytesKey k sys
                                                P.bounds (37 / 128) l
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2))
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_knowledge_ep1UltraZk_noFixed_plain_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                (output out.1).2.1 (output out.1).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.BatchStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod P.bounds
                                            (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_field_base

/--
info: @P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toPinnedSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.fri = FriParams.ultraCompact400KBZk →
            sys.admissible = true →
              Stark.Admissible.pinningOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                Stark.Admissible.mainWidthOk sys = true →
                  Stark.Model.balanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesPinnedOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.BatchStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds
                                                (P3.ByteLinkPinned.pinnedBatchOf (output out.1).2.2).batch.preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.ByteLinkPinned.pinnedBatchOf (output a).2.2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractNoFixedBase.verifyBytesPinned_soundness_ep1UltraZk_noFixed_plain_base

/--
info: @P3.GoldilocksExt3.soundness_tensorFixedFieldBase_v6_569_checked_sq : ∀ {D : Type} [inst : Inhabited D]
  [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ} (s₀ : D)
  (sys : Stark.System P3.Goldilocks D) (T : Exec.Stark.FixedTrace P3.Goldilocks) (B : Stark.BatchBounds),
  sys.fri.logBlowup = 2 →
    128 ≤ sys.fri.numQueries →
      sys.fri.queryPowBits = 20 →
        sys.admissible = true →
          Stark.Admissible.numericOk P3.Goldilocks.order 3 5 B sys = true →
            Exec.Stark.fixedTraceOk sys T = true →
              B.shards = 1 →
                sys.maxLogDegree + 2 ≤ 31 →
                  Exec.Stark.fslotsBound sys 3 ≤ fslots →
                    sys.fri.numQueries + 1 ≤ slots →
                      sys.fri.commitPowBits ≤ width →
                        sys.fri.queryPowBits ≤ width →
                          32 ≤ width →
                            ∀ {A : Type}
                              {adv :
                                Oracle.OracleComp
                                  (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model fslots slots
                                    width)
                                  A}
                              {Q Qs : ℕ},
                              adv.QueryBound Q →
                                Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                                  ∀ (attempt : A → D × Exec.Stark.BAttemptPruned P3.Goldilocks P3.GoldilocksExt3 D),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          ∃ f,
                                            (∀
                                                (x :
                                                  Oracle.SpongeQuery
                                                    (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 D) D
                                                    (Oracle.HashQuery P3.Fp3Model D))
                                                (y :
                                                  Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model
                                                    fslots slots width x),
                                                List.dlookup x l = some y → f x = y) ∧
                                              Exec.Stark.tensorFixedAccepts s₀ P3.GoldilocksExt3.starkModel sys T f
                                                    (attempt out.1) =
                                                  true ∧
                                                Exec.Stark.BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
                                                  ¬Exec.Stark.OneShardStatementHoldsFieldBase
                                                      P3.GoldilocksExt3.starkModel sys T B (attempt out.1).2.preamble)
                                        (Exec.Stark.batchExperimentTensorFixed s₀ P3.GoldilocksExt3.starkModel sys T
                                          B.toBounds adv attempt)
                                        [] ≤
                                      ↑(Qs + B.shards * Exec.Stark.shardQueriesPrunedSponge sys B.toBounds 32) *
                                          (3 / 4 / 2 ^ 128) +
                                        3 *
                                            ↑(Q + B.shards * Exec.Stark.shardQueriesPrunedSponge sys B.toBounds 32 +
                                                  Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T) ^
                                              2 /
                                          (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedFieldBase_v6_569_checked_sq

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedFieldBase_v6_569_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedFieldBase_v6_569_checked_sq

/--
info: @P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_compact400KBBalanced_checked_sq : ∀ {D : Type}
  [inst : Inhabited D] [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ} (s₀ : D)
  (sys : Stark.System P3.Goldilocks D) (T : Exec.Stark.FixedTrace P3.Goldilocks) (B : Stark.BatchBounds)
  (hfri : sys.fri = FriParams.compact400KBBalanced),
  sys.admissible = true →
    Stark.Admissible.numericOk P3.Goldilocks.order 3 8 B sys = true →
      Exec.Stark.fixedTraceOk sys T = true →
        B.shards = 1 →
          sys.maxLogDegree + 4 ≤ 32 →
            Exec.Stark.fslotsBound sys 3 ≤ fslots →
              sys.fri.numQueries + 1 ≤ slots →
                32 ≤ width →
                  ∀ {A : Type}
                    {adv :
                      Oracle.OracleComp
                        (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model fslots slots width) A}
                    {Q Qs : ℕ},
                    adv.QueryBound Q →
                      Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                        ∀ (attempt : A → D × Exec.Stark.BAttemptPruned P3.Goldilocks P3.GoldilocksExt3 D),
                          have hcap := ⋯;
                          Oracle.OracleComp.prob
                              (fun out l =>
                                ∃ f,
                                  (∀
                                      (x :
                                        Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 D)
                                          D (Oracle.HashQuery P3.Fp3Model D))
                                      (y :
                                        Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model fslots
                                          slots width x),
                                      List.dlookup x l = some y → f x = y) ∧
                                    Exec.Stark.tensorFixedMultiAccepts s₀ P3.GoldilocksExt3.starkModel sys T f
                                          (attempt out.1) =
                                        true ∧
                                      Exec.Stark.BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T B
                                            (attempt out.1).2.preamble)
                              (Exec.Stark.batchExperimentTensorMultiFixed s₀ P3.GoldilocksExt3.starkModel sys T hcap
                                B.toBounds adv attempt)
                              [] ≤
                            ↑(Qs + B.shards * Exec.Stark.shardQueriesPrunedSponge sys B.toBounds 32) *
                                (3 / 4 / 2 ^ 128) +
                              3 *
                                  ↑(Q + B.shards * Exec.Stark.shardQueriesPrunedSponge sys B.toBounds 32 +
                                        Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T) ^
                                    2 /
                                (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_compact400KBBalanced_checked_sq

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_compact400KBBalanced_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_compact400KBBalanced_checked_sq

/--
info: @P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sq : ∀ {D : Type}
  [inst : Inhabited D] [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ} (s₀ : D)
  (sys : Stark.System P3.Goldilocks D) (T : Exec.Stark.FixedTrace P3.Goldilocks) (B : Stark.BatchBounds)
  (hfri : sys.fri = FriParams.ultraCompact400KBZk),
  sys.admissible = true →
    Stark.Admissible.numericOk P3.Goldilocks.order 3 10 B sys = true →
      Exec.Stark.fixedTraceOk sys T = true →
        B.shards = 1 →
          sys.maxLogDegree + 4 ≤ 31 →
            Exec.Stark.fslotsBound sys 3 ≤ fslots →
              sys.fri.numQueries + 1 ≤ slots →
                32 ≤ width →
                  ∀ {A : Type}
                    {adv :
                      Oracle.OracleComp
                        (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model fslots slots width) A}
                    {Q Qs : ℕ},
                    adv.QueryBound Q →
                      Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                        ∀ (attempt : A → D × Exec.Stark.BAttemptPruned P3.Goldilocks P3.GoldilocksExt3 D),
                          have hcap := ⋯;
                          Oracle.OracleComp.prob
                              (fun out l =>
                                ∃ f,
                                  (∀
                                      (x :
                                        Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 D)
                                          D (Oracle.HashQuery P3.Fp3Model D))
                                      (y :
                                        Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model fslots
                                          slots width x),
                                      List.dlookup x l = some y → f x = y) ∧
                                    Exec.Stark.tensorFixedMultiAccepts s₀ P3.GoldilocksExt3.starkModel sys T f
                                          (attempt out.1) =
                                        true ∧
                                      Exec.Stark.BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T B
                                            (attempt out.1).2.preamble)
                              (Exec.Stark.batchExperimentTensorMultiFixed s₀ P3.GoldilocksExt3.starkModel sys T hcap
                                B.toBounds adv attempt)
                              [] ≤
                            ↑(Qs + B.shards * Exec.Stark.shardQueriesPrunedSponge sys B.toBounds 32) *
                                (3 / 4 / 2 ^ 128) +
                              3 *
                                  ↑(Q + B.shards * Exec.Stark.shardQueriesPrunedSponge sys B.toBounds 32 +
                                        Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T) ^
                                    2 /
                                (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sq

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_ultraCompact400KBZk_checked_sq

/--
info: @P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_compact400KBFast_checked_sq : ∀ {D : Type} [inst : Inhabited D]
  [inst_1 : DecidableEq D] [inst_2 : Fintype D] [Nonempty D] {fslots slots width : ℕ} (s₀ : D)
  (sys : Stark.System P3.Goldilocks D) (T : Exec.Stark.FixedTrace P3.Goldilocks) (B : Stark.BatchBounds)
  (hfri : sys.fri = FriParams.compact400KBFast),
  sys.admissible = true →
    Stark.Admissible.numericOk P3.Goldilocks.order 3 8 B sys = true →
      Exec.Stark.fixedTraceOk sys T = true →
        B.shards = 1 →
          sys.maxLogDegree + 4 ≤ 32 →
            Exec.Stark.fslotsBound sys 3 ≤ fslots →
              sys.fri.numQueries + 1 ≤ slots →
                32 ≤ width →
                  ∀ {A : Type}
                    {adv :
                      Oracle.OracleComp
                        (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model fslots slots width) A}
                    {Q Qs : ℕ},
                    adv.QueryBound Q →
                      Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                        ∀ (attempt : A → D × Exec.Stark.BAttemptPruned P3.Goldilocks P3.GoldilocksExt3 D),
                          have hcap := ⋯;
                          Oracle.OracleComp.prob
                              (fun out l =>
                                ∃ f,
                                  (∀
                                      (x :
                                        Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 D)
                                          D (Oracle.HashQuery P3.Fp3Model D))
                                      (y :
                                        Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 D P3.Fp3Model fslots
                                          slots width x),
                                      List.dlookup x l = some y → f x = y) ∧
                                    Exec.Stark.tensorFixedMultiAccepts s₀ P3.GoldilocksExt3.starkModel sys T f
                                          (attempt out.1) =
                                        true ∧
                                      Exec.Stark.BatchCoveredPruned B.toBounds (attempt out.1).2 ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T B
                                            (attempt out.1).2.preamble)
                              (Exec.Stark.batchExperimentTensorMultiFixed s₀ P3.GoldilocksExt3.starkModel sys T hcap
                                B.toBounds adv attempt)
                              [] ≤
                            ↑(Qs + B.shards * Exec.Stark.shardQueriesPrunedSponge sys B.toBounds 32) *
                                (3 / 4 / 2 ^ 128) +
                              3 *
                                  ↑(Q + B.shards * Exec.Stark.shardQueriesPrunedSponge sys B.toBounds 32 +
                                        Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T) ^
                                    2 /
                                (2 * ↑(Fintype.card D))
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_compact400KBFast_checked_sq

/--
info: 'Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_compact400KBFast_checked_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.GoldilocksExt3.soundness_tensorFixedMultiFieldBase_compact400KBFast_checked_sq

/--
info: @P3.VerifyBytesUnpinnedBase.twoAdic_of_toSystem_preOk : ∀ {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {B : Exec.Stark.Bounds} {pre : Stark.BatchPreamble P3.Goldilocks P3.Digest},
  k.toSystem = some sys →
    Exec.Stark.PreOk sys B pre →
      ∀ q ∈ Exec.Stark.shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity P3.Goldilocks
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.twoAdic_of_toSystem_preOk

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.twoAdic_of_toSystem_preOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.twoAdic_of_toSystem_preOk

/--
info: @P3.VerifyBytesUnpinnedBase.single_of_verifyBytesOf : ∀ {P : Stark.Profile} {vkBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P.bounds.shards = 1 →
    P.multiArity = false →
      P3.Wire.decodeKey vkBytes = some key →
        key.toSystem = some sys →
          ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
            P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes = true →
              sys.fri = P.fri ∧
                ∃ hdr proof,
                  (P3.ByteLinkSoundness.batchOf proofBytes).preamble.headers = #[hdr] ∧
                    (P3.ByteLinkSoundness.batchOf proofBytes).proofs[0]? = some proof ∧
                      Exec.Stark.PreOk sys P.bounds.toBounds (P3.ByteLinkSoundness.batchOf proofBytes).preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.single_of_verifyBytesOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.single_of_verifyBytesOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.single_of_verifyBytesOf

/--
info: @P3.VerifyBytesUnpinnedBase.statementOk_of_verifyBytesOf : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      P.statementChecks = true →
        ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
          P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes = true →
            Stark.Model.statementOk sys (Stark.Model.preambleClaims (P3.ByteLinkSoundness.batchOf proofBytes).preamble)
                (P3.ByteLinkSoundness.batchOf proofBytes).preamble.messages =
              true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.statementOk_of_verifyBytesOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.statementOk_of_verifyBytesOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.statementOk_of_verifyBytesOf

/--
info: @P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.bounds.shards = 1 →
    P.multiArity = false →
      (∀ (d : P3.Digest),
          P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
            some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
        (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toSystem = some (sys.withFixedCommit d)) →
          Exec.Stark.fixedTraceOk sys T = true →
            Stark.Admissible.constraintsPlainOk sys = true →
              ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
                {claimsBytes messagesBytes proofBytes : ByteArray},
                P.verifyBytesOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes messagesBytes
                      proofBytes =
                    true →
                  Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T P.bounds
                      (P3.ByteLinkSoundness.batchOf proofBytes).preamble →
                    Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                      P3.Goldilocks.toZMod P.bounds (P3.ByteLinkSoundness.batchOf proofBytes).preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf

/--
info: @P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsPlainBase_of_verifyBytesOf : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.bounds.shards = 1 →
    P.multiArity = false →
      (∀ (d : P3.Digest),
          P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
            some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
        (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toSystem = some (sys.withFixedCommit d)) →
          Exec.Stark.fixedTraceOk sys T = true →
            Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
              P.statementChecks = true →
                Stark.Admissible.constraintsPlainOk sys = true →
                  ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
                    {claimsBytes messagesBytes proofBytes : ByteArray},
                    P.verifyBytesOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes
                          messagesBytes proofBytes =
                        true →
                      Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T P.bounds
                          (P3.ByteLinkSoundness.batchOf proofBytes).preamble →
                        Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T
                          P3.Goldilocks.toZMod P.bounds (P3.ByteLinkSoundness.batchOf proofBytes).preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsPlainBase_of_verifyBytesOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsPlainBase_of_verifyBytesOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsPlainBase_of_verifyBytesOf

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytesUnpinned_keyed_of_ideal : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {L : ℕ}
  (Good : Stark.BatchPreamble P3.Goldilocks P3.Digest → Prop),
  k₀.WireOk →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        P.multiArity = false →
          Stark.Admissible.numericOk P3.Goldilocks.order 3 L P.bounds sys = true →
            ∀ (s₀ : P3.Digest),
              (sys.fri = P.fri →
                  ∀ {A : Type}
                    {adv :
                      Oracle.OracleComp
                        (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model
                          (max 32 (Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)
                        A}
                    {Q Qs : ℕ},
                    adv.QueryBound Q →
                      Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                        ∀ (attempt : A → P3.Digest × P3.Wire.Batch),
                          Oracle.OracleComp.prob
                              (fun out l =>
                                ∃ f,
                                  (∀
                                      (x :
                                        Oracle.SpongeQuery
                                          (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                          P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest))
                                      (y :
                                        Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model
                                          (max 32 (Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x),
                                      List.dlookup x l = some y → f x = y) ∧
                                    Exec.Stark.tensorFixedAccepts s₀ P3.GoldilocksExt3.starkModel sys T f
                                          (attempt out.1) =
                                        true ∧
                                      Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                                        ¬Good (attempt out.1).2.preamble)
                              (Exec.Stark.batchExperimentTensorFixed s₀ P3.GoldilocksExt3.starkModel sys T
                                P.bounds.toBounds adv attempt)
                              [] ≤
                            ↑(Qs + P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                (3 / 4 / 2 ^ 128) +
                              3 *
                                  ↑(Q + P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
                                        Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T) ^
                                    2 /
                                (2 * ↑(Fintype.card P3.Digest))) →
                have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                have c := P.bounds.shards + 11;
                ∃ verifyM,
                  P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                      verifyM ∧
                    ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                        ∀ (output : A → ByteArray × ByteArray × ByteArray),
                          Oracle.OracleComp.prob
                              (fun out l =>
                                (∃ G,
                                    (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                        List.dlookup x l = some y → G x = y) ∧
                                      P.verifyBytesOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                          (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                        true) ∧
                                  ¬Good (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                              (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
                                fun p => (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                              [] ≤
                            ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                  3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                              1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytesUnpinned_keyed_of_ideal

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytesUnpinned_keyed_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytesUnpinned_keyed_of_ideal

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                  (NT + N) verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesOf G
                                                      (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                      (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel
                                                  sys T P.bounds
                                                  (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                          (P3.ByteLink.byteExperiment verifyM
                                            (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                            (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                          [] ≤
                                        ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                              3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                            (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                              2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) /
                                            2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_field_base

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G
                                                        (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                    P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                    (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                            [] ≤
                                          ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                              (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                  ↑(NT + Q + (NT + N))) /
                                                2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                (↑(c * (NT + Q + (NT + N))) + 1) /
                                              2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.OneShardStatementHoldsPlainBase
                                                        P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                      ↑(NT + Q + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                    (↑(c * (NT + Q + (NT + N))) + 1) /
                                                  2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_keyed_plain_base

/--
info: @P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldBase_of_not_violates : ∀ {B : Stark.BatchBounds}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  sys.preprocessedIndices.all Option.isNone = true →
    sys.HeightOk →
      sys.maxLogDegree + sys.fri.logBlowup ≤ TwoAdicOps.twoAdicity P3.Goldilocks →
        ∀ {θ : ℝ},
          1 < θ * 2 ^ sys.fri.logBlowup →
            ∀ {b : P3.Wire.Batch} {hdr : Stark.ShardHeader P3.Goldilocks P3.Digest}
              {proof :
                Stark.Proof P3.Goldilocks P3.GoldilocksExt3 P3.Digest (P3.PrunedPaths P3.Digest)
                  (P3.PrunedPaths P3.Digest)},
              Exec.Stark.PreOk sys B.toBounds b.preamble →
                b.preamble.headers = #[hdr] →
                  b.proofs[0]? = some proof →
                    ∀ {s₀ : P3.Digest} {fslots slots width : ℕ}
                      {l :
                        Oracle.Log
                          (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model fslots slots
                            width)}
                      {f :
                        (x :
                            Oracle.SpongeQuery (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                              P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                          Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model fslots slots
                            width x},
                      ¬Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ P3.GoldilocksExt3.starkModel sys θ l
                            f b →
                        Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) B b.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldBase_of_not_violates

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldBase_of_not_violates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldBase_of_not_violates

/--
info: @P3.VerifyBytesUnpinnedBase.violates_of_not_oneShardStatementHoldsFieldBase : ∀ {P : Stark.Profile} {k : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey (P3.Wire.encodeKey k) = some k →
    k.toSystem = some sys →
      sys.preprocessedIndices.all Option.isNone = true →
        P.bounds.shards = 1 →
          P.multiArity = false →
            sys.admissible = true →
              ∀ {θ : ℝ},
                1 < θ * 2 ^ P.fri.logBlowup →
                  P.fri.logBlowup ≤ P3.Wire.unpinnedMaxLogLdeHeight →
                    ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
                      P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes = true →
                        ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                              (P3.ByteLinkSoundness.batchOf proofBytes).preamble →
                          ∀ {s₀ : P3.Digest} {fslots slots width : ℕ}
                            (l :
                              Oracle.Log
                                (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model fslots
                                  slots width))
                            (f :
                              (x :
                                  Oracle.SpongeQuery
                                    (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest) P3.Digest
                                    (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model fslots
                                  slots width x),
                            Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ P3.GoldilocksExt3.starkModel sys
                              θ l f (P3.ByteLinkSoundness.batchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.violates_of_not_oneShardStatementHoldsFieldBase

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.violates_of_not_oneShardStatementHoldsFieldBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.violates_of_not_oneShardStatementHoldsFieldBase

/--
info: @P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf_key : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    P3.Wire.decodeKey (P3.Wire.encodeKey k) = some k →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              Stark.Admissible.constraintsPlainOk sys = true →
                ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
                  P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes = true →
                    Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                        (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                        (P3.ByteLinkSoundness.batchOf proofBytes).preamble →
                      Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                        (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod P.bounds
                        (P3.ByteLinkSoundness.batchOf proofBytes).preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf_key

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOf_key

/--
info: @P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsPlainBase_of_verifyBytesOf_key : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    P3.Wire.decodeKey (P3.Wire.encodeKey k) = some k →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                P.statementChecks = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
                      P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes = true →
                        Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                            (P3.ByteLinkSoundness.batchOf proofBytes).preamble →
                          Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod P.bounds
                            (P3.ByteLinkSoundness.batchOf proofBytes).preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsPlainBase_of_verifyBytesOf_key

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsPlainBase_of_verifyBytesOf_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.oneShardStatementHoldsPlainBase_of_verifyBytesOf_key

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          ∀ (s₀ : P3.Digest),
                            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                      (output out.1).2.1 (output out.1).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel
                                                  sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                  (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                          (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                            P3.ByteLinkSoundness.batchOf (output a).2.2)
                                          [] ≤
                                        ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_field_base

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase
                                                    P3.GoldilocksExt3.starkModel sys
                                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                    P.bounds (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkSoundness.batchOf (output a).2.2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                            (output out.1).2.1 (output out.1).2.2 =
                                                          true) ∧
                                                    ¬Exec.Stark.OneShardStatementHoldsPlainBase
                                                        P3.GoldilocksExt3.starkModel sys
                                                        (P3.VerifyBytesPinnedNoFixed.emptyTrace sys)
                                                        P3.Goldilocks.toZMod P.bounds
                                                        (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                                (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                                  P3.ByteLinkSoundness.batchOf (output a).2.2)
                                                [] ≤
                                              ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                                  (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_noFixed_plain_base

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytesOf_congr_key : ∀ {P : Stark.Profile} {G : P3.DomainSep.KeyedInput → P3.Digest}
  {a b : ByteArray},
  P3.Wire.decodeKey a = P3.Wire.decodeKey b →
    ∀ (claimsBytes messagesBytes proofBytes : ByteArray),
      P.verifyBytesOf G a claimsBytes messagesBytes proofBytes =
        P.verifyBytesOf G b claimsBytes messagesBytes proofBytes
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytesOf_congr_key

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytesOf_congr_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytesOf_congr_key

/--
info: @P3.VerifyBytesUnpinnedBase.keyWith_eq_self : ∀ {k : P3.Wire.Key} {d : P3.Digest},
  k.preprocessedCommit = some #[d] → P3.ByteLinkPinnedFixed.keyWith k d = k
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.keyWith_eq_self

/--
info: @P3.VerifyBytesUnpinnedBase.toSystem_keyWith : ∀ {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {d : P3.Digest},
  k.toSystem = some sys →
    k.preprocessedCommit = some #[d] →
      ∀ (d' : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k d').toSystem = some (sys.withFixedCommit d')
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.toSystem_keyWith

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.toSystem_keyWith' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.toSystem_keyWith

/--
info: @P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_imported_plain_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.multiArity = false →
                  P.fri.logBlowup = 2 →
                    128 ≤ P.fri.numQueries →
                      P.fri.queryPowBits = 20 →
                        P.fri.commitPowBits ≤ 64 →
                          sys.admissible = true →
                            Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                              Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                                P.statementChecks = true →
                                  Stark.Admissible.constraintsPlainOk sys = true →
                                    ∀ (s₀ : P3.Digest),
                                      P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                        Oracle.OracleComp.run P3.Encoding.keyedDigest
                                              (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                            P3.Wire.encodeKey k ∧
                                          (∀ {A Att : Type}
                                              (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                              (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                              (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                              (l : Oracle.Log P3.ByteOracle.ByteAns),
                                              (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                                                      attempt).Outcome
                                                  [] out l →
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                                    List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                                  P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                            (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                                (claimsBytes messagesBytes proofBytes : ByteArray),
                                                P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
                                                  P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                                    proofBytes) ∧
                                              have N :=
                                                P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                              have SQ :=
                                                P.bounds.shards *
                                                  Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                              have c := P.bounds.shards + 11;
                                              ∃ verifyM,
                                                P3.ByteLink.ComputesByteVerifier
                                                    (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N)
                                                    verifyM ∧
                                                  ∀ (A : Type)
                                                    (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                        Oracle.OracleComp.prob
                                                            (fun out l =>
                                                              (∃ G,
                                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                                      List.dlookup x l = some y → G x = y) ∧
                                                                    P.verifyBytesOf G
                                                                        (P3.Wire.encodeKey
                                                                          (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                        (output out.1.2).1 (output out.1.2).2.1
                                                                        (output out.1.2).2.2 =
                                                                      true) ∧
                                                                ¬Exec.Stark.OneShardStatementHoldsPlainBase
                                                                    P3.GoldilocksExt3.starkModel sys T
                                                                    P3.Goldilocks.toZMod P.bounds
                                                                    (P3.ByteLinkSoundness.batchOf
                                                                        (output out.1.2).2.2).preamble)
                                                            (P3.ByteLink.byteExperiment verifyM
                                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv)
                                                              fun p =>
                                                              (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                            [] ≤
                                                          ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                              (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                                  ↑(NT + Q + (NT + N))) /
                                                                2 ^ 256 +
                                                            1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                                (↑(c * (NT + Q + (NT + N))) + 1) /
                                                              2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_imported_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_imported_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase.verifyBytes_oneShard_soundness_v6_569_imported_plain_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.single_of_verifyBytesOfM : ∀ {P : Stark.Profile} {vkBytes : ByteArray}
  {key : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P.bounds.shards = 1 →
    P.multiArity = true →
      P3.Wire.decodeKey vkBytes = some key →
        key.toSystem = some sys →
          ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
            P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes = true →
              sys.fri = P.fri ∧
                ∃ hdr proof,
                  (P3.ByteLinkSoundness.batchOf proofBytes).preamble.headers = #[hdr] ∧
                    (P3.ByteLinkSoundness.batchOf proofBytes).proofs[0]? = some proof ∧
                      Exec.Stark.PreOk sys P.bounds.toBounds (P3.ByteLinkSoundness.batchOf proofBytes).preamble ∧
                        ∀ q ∈ Exec.Stark.shardPairs (P3.ByteLinkSoundness.batchOf proofBytes).preamble,
                          (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
                            2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.single_of_verifyBytesOfM

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.single_of_verifyBytesOfM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.single_of_verifyBytesOfM

/--
info: @P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfM : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.bounds.shards = 1 →
    P.multiArity = true →
      (∀ (d : P3.Digest),
          P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
            some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
        (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toSystem = some (sys.withFixedCommit d)) →
          Exec.Stark.fixedTraceOk sys T = true →
            Stark.Admissible.constraintsPlainOk sys = true →
              ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
                {claimsBytes messagesBytes proofBytes : ByteArray},
                P.verifyBytesOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes messagesBytes
                      proofBytes =
                    true →
                  Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T P.bounds
                      (P3.ByteLinkSoundness.batchOf proofBytes).preamble →
                    Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T
                      P3.Goldilocks.toZMod P.bounds (P3.ByteLinkSoundness.batchOf proofBytes).preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfM

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfM

/--
info: @P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsPlainBase_of_verifyBytesOfM : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P.bounds.shards = 1 →
    P.multiArity = true →
      (∀ (d : P3.Digest),
          P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
            some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
        (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toSystem = some (sys.withFixedCommit d)) →
          Exec.Stark.fixedTraceOk sys T = true →
            Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
              P.statementChecks = true →
                Stark.Admissible.constraintsPlainOk sys = true →
                  ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {d : P3.Digest}
                    {claimsBytes messagesBytes proofBytes : ByteArray},
                    P.verifyBytesOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes
                          messagesBytes proofBytes =
                        true →
                      Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T P.bounds
                          (P3.ByteLinkSoundness.batchOf proofBytes).preamble →
                        Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T
                          P3.Goldilocks.toZMod P.bounds (P3.ByteLinkSoundness.batchOf proofBytes).preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsPlainBase_of_verifyBytesOfM

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsPlainBase_of_verifyBytesOfM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsPlainBase_of_verifyBytesOfM

/--
info: @P3.VerifyBytesUnpinnedMultiBase.violates_of_not_oneShardStatementHoldsFieldBaseM : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey (P3.Wire.encodeKey k) = some k →
    k.toSystem = some sys →
      sys.preprocessedIndices.all Option.isNone = true →
        P.bounds.shards = 1 →
          P.multiArity = true →
            sys.admissible = true →
              ∀ {θ : ℝ},
                1 < θ * 2 ^ P.fri.logBlowup →
                  P.fri.logBlowup ≤ P3.Wire.unpinnedMaxLogLdeHeight →
                    ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
                      P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes = true →
                        ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                              (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                              (P3.ByteLinkSoundness.batchOf proofBytes).preamble →
                          ∀ {s₀ : P3.Digest} {fslots slots width : ℕ}
                            (l :
                              Oracle.Log
                                (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model fslots
                                  slots width))
                            (f :
                              (x :
                                  Oracle.SpongeQuery
                                    (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest) P3.Digest
                                    (Oracle.HashQuery P3.Fp3Model P3.Digest)) →
                                Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model fslots
                                  slots width x),
                            Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀ P3.GoldilocksExt3.starkModel sys
                              θ l f (P3.ByteLinkSoundness.batchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.violates_of_not_oneShardStatementHoldsFieldBaseM

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.violates_of_not_oneShardStatementHoldsFieldBaseM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.violates_of_not_oneShardStatementHoldsFieldBaseM

/--
info: @P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfM_key : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    P3.Wire.decodeKey (P3.Wire.encodeKey k) = some k →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = true →
              Stark.Admissible.constraintsPlainOk sys = true →
                ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
                  P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes = true →
                    Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                        (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                        (P3.ByteLinkSoundness.batchOf proofBytes).preamble →
                      Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys
                        (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod P.bounds
                        (P3.ByteLinkSoundness.batchOf proofBytes).preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfM_key

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfM_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsFieldPlainBase_of_verifyBytesOfM_key

/--
info: @P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsPlainBase_of_verifyBytesOfM_key : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    P3.Wire.decodeKey (P3.Wire.encodeKey k) = some k →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = true →
              Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                P.statementChecks = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ {G : P3.DomainSep.KeyedInput → P3.Digest} {claimsBytes messagesBytes proofBytes : ByteArray},
                      P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes proofBytes = true →
                        Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                            (P3.ByteLinkSoundness.batchOf proofBytes).preamble →
                          Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod P.bounds
                            (P3.ByteLinkSoundness.batchOf proofBytes).preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsPlainBase_of_verifyBytesOfM_key

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsPlainBase_of_verifyBytesOfM_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.oneShardStatementHoldsPlainBase_of_verifyBytesOfM_key

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytesUnpinnedMulti_keyed_good_of_ideal : ∀ {P : Stark.Profile} {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {L : ℕ}
  (Good : Stark.BatchPreamble P3.Goldilocks P3.Digest → Prop),
  k₀.WireOk →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        P.multiArity = true →
          ∀ (hcapP : 0 < P.fri.maxLogArity),
            Stark.Admissible.numericOk P3.Goldilocks.order 3 L P.bounds sys = true →
              ∀ (s₀ : P3.Digest),
                (∀ (hf : sys.fri = P.fri) {A : Type}
                    {adv :
                      Oracle.OracleComp
                        (Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model
                          (max 32 (Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1) 64)
                        A}
                    {Q Qs : ℕ},
                    adv.QueryBound Q →
                      Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                        ∀ (attempt : A → P3.Digest × P3.Wire.Batch),
                          Oracle.OracleComp.prob
                              (fun out l =>
                                ∃ f,
                                  (∀
                                      (x :
                                        Oracle.SpongeQuery
                                          (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3 P3.Digest)
                                          P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest))
                                      (y :
                                        Exec.Stark.STAnsSponge P3.Goldilocks P3.GoldilocksExt3 P3.Digest P3.Fp3Model
                                          (max 32 (Exec.Stark.fslotsBound sys 3)) (sys.fri.numQueries + 1) 64 x),
                                      List.dlookup x l = some y → f x = y) ∧
                                    Exec.Stark.tensorFixedMultiAccepts s₀ P3.GoldilocksExt3.starkModel sys T f
                                          (attempt out.1) =
                                        true ∧
                                      Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1).2 ∧
                                        ¬Good (attempt out.1).2.preamble)
                              (Exec.Stark.batchExperimentTensorMultiFixed s₀ P3.GoldilocksExt3.starkModel sys T ⋯
                                P.bounds.toBounds adv attempt)
                              [] ≤
                            ↑(Qs + P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                (3 / 4 / 2 ^ 128) +
                              3 *
                                  ↑(Q + P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32 +
                                        Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T) ^
                                    2 /
                                (2 * ↑(Fintype.card P3.Digest))) →
                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                  have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                  have c := P.bounds.shards + 11;
                  ∃ verifyM,
                    P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                        verifyM ∧
                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                            Oracle.OracleComp.prob
                                (fun out l =>
                                  (∃ G,
                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                          List.dlookup x l = some y → G x = y) ∧
                                        P.verifyBytesOf G
                                            (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                            (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                          true) ∧
                                    ¬Good (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                (P3.ByteLink.byteExperiment verifyM (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv)
                                  fun p => (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                [] ≤
                              ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) / 2 ^ 256 +
                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytesUnpinnedMulti_keyed_good_of_ideal

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytesUnpinnedMulti_keyed_good_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytesUnpinnedMulti_keyed_good_of_ideal

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytesUnpinnedMulti_noFixed_fieldBase_of_ideal : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {θ : ℝ} {L : ℕ},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = true →
              ∀ (hcapP : 0 < P.fri.maxLogArity),
                sys.admissible = true →
                  1 < θ * 2 ^ P.fri.logBlowup →
                    P.fri.logBlowup ≤ P3.Wire.unpinnedMaxLogLdeHeight →
                      Stark.Admissible.numericOk P3.Goldilocks.order 3 L P.bounds sys = true →
                        ∀ (s₀ : P3.Digest),
                          (∀ (hf : sys.fri = P.fri) {A : Type}
                              {adv :
                                Oracle.OracleComp
                                  (P3.ByteLinkSoundness.IAns (max 32 (Exec.Stark.fslotsBound sys 3))
                                    (sys.fri.numQueries + 1) 64)
                                  A}
                              {Q Qs : ℕ},
                              adv.QueryBound Q →
                                Oracle.OracleComp.QueryBoundOn Exec.Stark.IsSqueezeQ adv Qs →
                                  ∀ (attempt : A → P3.Wire.Batch),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          ∃ f,
                                            (∀
                                                (x :
                                                  Oracle.SpongeQuery
                                                    (Exec.Stark.SpongeStarkMsg P3.Goldilocks P3.GoldilocksExt3
                                                      P3.Digest)
                                                    P3.Digest (Oracle.HashQuery P3.Fp3Model P3.Digest))
                                                (y :
                                                  P3.ByteLinkSoundness.IAns (max 32 (Exec.Stark.fslotsBound sys 3))
                                                    (sys.fri.numQueries + 1) 64 x),
                                                List.dlookup x l = some y → f x = y) ∧
                                              Exec.Stark.batchTensorMultiArityPrunedSpongeAccepts s₀
                                                    P3.GoldilocksExt3.starkModel sys f (attempt out.1) =
                                                  true ∧
                                                Exec.Stark.BatchCoveredPruned P.bounds.toBounds (attempt out.1) ∧
                                                  Exec.Stark.BatchViolatesOrUnbalancedTensorPrunedSpongeJ1 s₀
                                                    P3.GoldilocksExt3.starkModel sys θ l f (attempt out.1))
                                        (Exec.Stark.batchExperimentTensorMultiStarkPrunedSponge s₀
                                          P3.GoldilocksExt3.starkModel sys ⋯ P.bounds.toBounds adv attempt)
                                        [] ≤
                                      ↑(Qs +
                                              P.bounds.shards *
                                                Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) *
                                          (3 / 4 / 2 ^ 128) +
                                        3 *
                                            ↑(Q +
                                                  P.bounds.shards *
                                                    Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32) ^
                                              2 /
                                          (2 * ↑(Fintype.card P3.Digest))) →
                            have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                            have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                            have c := P.bounds.shards + 11;
                            ∃ verifyM,
                              P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                                ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                  (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                    ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                      Oracle.OracleComp.prob
                                          (fun out l =>
                                            (∃ G,
                                                (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                    List.dlookup x l = some y → G x = y) ∧
                                                  P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                      (output out.1).2.1 (output out.1).2.2 =
                                                    true) ∧
                                              ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel
                                                  sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                                  (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                          (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                            P3.ByteLinkSoundness.batchOf (output a).2.2)
                                          [] ≤
                                        ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                            (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                          1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytesUnpinnedMulti_noFixed_fieldBase_of_ideal

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytesUnpinnedMulti_noFixed_fieldBase_of_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytesUnpinnedMulti_noFixed_fieldBase_of_ideal

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_keyed_plain_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                              (output out.1).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkSoundness.batchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                                (output out.1).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.ByteLinkSoundness.batchOf (output a).2.2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_noFixed_plain_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.compact400KBBalanced →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                        P.statementChecks = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                Oracle.OracleComp.run P3.Encoding.keyedDigest
                                      (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                    P3.Wire.encodeKey k ∧
                                  (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                      (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                          [] out l →
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                          P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                        (claimsBytes messagesBytes proofBytes : ByteArray),
                                        P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                            proofBytes) ∧
                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      have SQ :=
                                        P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      have c := P.bounds.shards + 11;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier
                                            (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
                                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                            (Q : ℕ),
                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2.1
                                                                (output out.1.2).2.2 =
                                                              true) ∧
                                                        ¬Exec.Stark.OneShardStatementHoldsPlainBase
                                                            P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                            P.bounds
                                                            (P3.ByteLinkSoundness.batchOf
                                                                (output out.1.2).2.2).preamble)
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                    [] ≤
                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                          ↑(NT + Q + (NT + N))) /
                                                        2 ^ 256 +
                                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                        (↑(c * (NT + Q + (NT + N))) + 1) /
                                                      2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Balanced_imported_plain_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_base : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_keyed_plain_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                              (output out.1).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkSoundness.batchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                                (output out.1).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.ByteLinkSoundness.batchOf (output a).2.2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_noFixed_plain_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.ultraCompact400KBZk →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                        P.statementChecks = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                Oracle.OracleComp.run P3.Encoding.keyedDigest
                                      (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                    P3.Wire.encodeKey k ∧
                                  (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                      (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                          [] out l →
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                          P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                        (claimsBytes messagesBytes proofBytes : ByteArray),
                                        P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                            proofBytes) ∧
                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      have SQ :=
                                        P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      have c := P.bounds.shards + 11;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier
                                            (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
                                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                            (Q : ℕ),
                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2.1
                                                                (output out.1.2).2.2 =
                                                              true) ∧
                                                        ¬Exec.Stark.OneShardStatementHoldsPlainBase
                                                            P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                            P.bounds
                                                            (P3.ByteLinkSoundness.batchOf
                                                                (output out.1.2).2.2).preamble)
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                    [] ≤
                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                          ↑(NT + Q + (NT + N))) /
                                                        2 ^ 256 +
                                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                        (↑(c * (NT + Q + (NT + N))) + 1) /
                                                      2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1UltraZk_imported_plain_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N)
                          verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G
                                              (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                              (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys T
                                          P.bounds (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM
                                    (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                    (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                  [] ≤
                                ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                      3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                    (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                      2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys T P3.Goldilocks.toZMod P.bounds
                                            (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                T P3.Goldilocks.toZMod P.bounds
                                                (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_keyed_plain_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  ∀ (s₀ : P3.Digest),
                    have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                    have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                    have c := P.bounds.shards + 11;
                    ∃ verifyM,
                      P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                        ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                          (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                            ∀ (output : A → ByteArray × ByteArray × ByteArray),
                              Oracle.OracleComp.prob
                                  (fun out l =>
                                    (∃ G,
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                            List.dlookup x l = some y → G x = y) ∧
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                              (output out.1).2.2 =
                                            true) ∧
                                      ¬Exec.Stark.OneShardStatementHoldsFieldBase P3.GoldilocksExt3.starkModel sys
                                          (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds
                                          (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                  (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                    P3.ByteLinkSoundness.batchOf (output a).2.2)
                                  [] ≤
                                ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                    (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                  1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                                (output out.1).2.2 =
                                              true) ∧
                                        ¬Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel
                                            sys (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                            P.bounds (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                    (output out.1).2.1 (output out.1).2.2 =
                                                  true) ∧
                                            ¬Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys
                                                (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P3.Goldilocks.toZMod
                                                P.bounds (P3.ByteLinkSoundness.batchOf (output out.1).2.2).preamble)
                                        (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                          P3.ByteLinkSoundness.batchOf (output a).2.2)
                                        [] ≤
                                      ↑(5 * (Q + N) + SQ) / 2 ^ 128 + 3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                          (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_noFixed_plain_base

/--
info: @P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_base : ∀ {P : Stark.Profile}
  {vkBytes : ByteArray} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  P3.Wire.decodeKey vkBytes = some k →
    k.wireOk = true →
      k.check = true →
        k.toSystem = some sys →
          Exec.Stark.fixedTraceOk sys T = true →
            k.preprocessedCommit = some #[P3.FixedKeygen.fixedRoot sys T] →
              P.bounds.shards = 1 →
                P.fri = FriParams.compact400KBFast →
                  sys.admissible = true →
                    Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                      Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                        P.statementChecks = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              P3.ByteLinkPinnedFixed.keyWith k (P3.FixedKeygen.fixedRoot sys T) = k ∧
                                Oracle.OracleComp.run P3.Encoding.keyedDigest
                                      (P3.ByteLinkPinnedFixed.keygenBytes k sys T) =
                                    P3.Wire.encodeKey k ∧
                                  (∀ {A Att : Type} (verifyM : Att → Oracle.OracleComp P3.ByteOracle.ByteAns Bool)
                                      (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                      (attempt : P3.Digest × A → Att) (out : (P3.Digest × A) × Bool)
                                      (l : Oracle.Log P3.ByteOracle.ByteAns),
                                      (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) attempt).Outcome
                                          [] out l →
                                        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
                                            List.dlookup x l = some y → P3.Encoding.keyedDigest x = y) →
                                          P3.ByteLinkPinnedFixed.keyWith k out.1.1 = k) ∧
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest)
                                        (claimsBytes messagesBytes proofBytes : ByteArray),
                                        P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes =
                                          P.verifyBytesOf G (P3.Wire.encodeKey k) claimsBytes messagesBytes
                                            proofBytes) ∧
                                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                      have SQ :=
                                        P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                      have c := P.bounds.shards + 11;
                                      ∃ verifyM,
                                        P3.ByteLink.ComputesByteVerifier
                                            (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k sys T) (NT + N) verifyM ∧
                                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                            (Q : ℕ),
                                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                                Oracle.OracleComp.prob
                                                    (fun out l =>
                                                      (∃ G,
                                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                              List.dlookup x l = some y → G x = y) ∧
                                                            P.verifyBytesOf G
                                                                (P3.Wire.encodeKey
                                                                  (P3.ByteLinkPinnedFixed.keyWith k out.1.1))
                                                                (output out.1.2).1 (output out.1.2).2.1
                                                                (output out.1.2).2.2 =
                                                              true) ∧
                                                        ¬Exec.Stark.OneShardStatementHoldsPlainBase
                                                            P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod
                                                            P.bounds
                                                            (P3.ByteLinkSoundness.batchOf
                                                                (output out.1.2).2.2).preamble)
                                                    (P3.ByteLink.byteExperiment verifyM
                                                      (P3.ByteLinkPinnedFixed.keyedAdversary k sys T adv) fun p =>
                                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                    [] ≤
                                                  ↑(5 * (NT + Q + (NT + N)) + SQ) / 2 ^ 128 +
                                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                          ↑(NT + Q + (NT + N))) /
                                                        2 ^ 256 +
                                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                        (↑(c * (NT + Q + (NT + N))) + 1) /
                                                      2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedMultiBase.verifyBytes_oneShard_soundness_ep1Fast_imported_plain_base

/--
info: @P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyClaimsFromTensorU : ∀ {σ : Type}
  {inputMmcs : Mmcs P3.Goldilocks P3.Digest} {friMmcs : Mmcs P3.GoldilocksExt3 P3.Digest}
  {chal : Challenger σ P3.Goldilocks P3.GoldilocksExt3 P3.Digest} {s : σ} {sys : Stark.System P3.Goldilocks P3.Digest}
  {proof : Stark.Proof P3.Goldilocks P3.GoldilocksExt3 P3.Digest inputMmcs.MultiProof friMmcs.MultiProof}
  {ζ : P3.GoldilocksExt3},
  Stark.shapeOk sys proof = true →
    Fri.verifyClaimsFromTensor inputMmcs friMmcs chal s sys.fri (Stark.openingClaims sys proof ζ) proof.openingProof =
        true →
      Fri.logMaxHeight sys.fri.logBlowup
          (Exec.Stark.starkShape sys P3.GoldilocksExt3.starkModel.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity P3.Goldilocks
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyClaimsFromTensorU

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyClaimsFromTensorU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyClaimsFromTensorU

/--
info: @P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyClaimsFromTensorMultiArityU : ∀ {σ : Type}
  {inputMmcs : Mmcs P3.Goldilocks P3.Digest} {friMmcs : Mmcs P3.GoldilocksExt3 P3.Digest}
  {chal : Challenger σ P3.Goldilocks P3.GoldilocksExt3 P3.Digest} {s : σ} {sys : Stark.System P3.Goldilocks P3.Digest}
  {proof : Stark.Proof P3.Goldilocks P3.GoldilocksExt3 P3.Digest inputMmcs.MultiProof friMmcs.MultiProof}
  {ζ : P3.GoldilocksExt3},
  Stark.shapeOk sys proof = true →
    Fri.verifyClaimsFromTensorMultiArity inputMmcs friMmcs chal s sys.fri (Stark.openingClaims sys proof ζ)
          proof.openingProof =
        true →
      Fri.logMaxHeight sys.fri.logBlowup
          (Exec.Stark.starkShape sys P3.GoldilocksExt3.starkModel.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity P3.Goldilocks
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyClaimsFromTensorMultiArityU

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyClaimsFromTensorMultiArityU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyClaimsFromTensorMultiArityU

/--
info: @P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyBatchTensorU : ∀ {σ : Type}
  {inputMmcs : Mmcs P3.Goldilocks P3.Digest} {friMmcs : Mmcs P3.GoldilocksExt3 P3.Digest}
  {chal : Challenger σ P3.Goldilocks P3.GoldilocksExt3 P3.Digest} {init : σ}
  {sys : Stark.System P3.Goldilocks P3.Digest}
  {b : Stark.BatchProof P3.Goldilocks P3.GoldilocksExt3 P3.Digest inputMmcs.MultiProof friMmcs.MultiProof},
  Stark.verifyBatchTensor inputMmcs friMmcs chal init sys b = true →
    ∀ {i : ℕ} {hdr : Stark.ShardHeader P3.Goldilocks P3.Digest},
      b.preamble.headers[i]? = some hdr →
        Fri.logMaxHeight sys.fri.logBlowup
            (Exec.Stark.starkShape sys P3.GoldilocksExt3.starkModel.extData.d hdr.active hdr.logDegrees) ≤
          TwoAdicOps.twoAdicity P3.Goldilocks
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyBatchTensorU

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyBatchTensorU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyBatchTensorU

/--
info: @P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyBatchTensorMultiArityU : ∀ {σ : Type}
  {inputMmcs : Mmcs P3.Goldilocks P3.Digest} {friMmcs : Mmcs P3.GoldilocksExt3 P3.Digest}
  {chal : Challenger σ P3.Goldilocks P3.GoldilocksExt3 P3.Digest} {init : σ}
  {sys : Stark.System P3.Goldilocks P3.Digest}
  {b : Stark.BatchProof P3.Goldilocks P3.GoldilocksExt3 P3.Digest inputMmcs.MultiProof friMmcs.MultiProof},
  Stark.verifyBatchTensorMultiArity inputMmcs friMmcs chal init sys b = true →
    ∀ {i : ℕ} {hdr : Stark.ShardHeader P3.Goldilocks P3.Digest},
      b.preamble.headers[i]? = some hdr →
        Fri.logMaxHeight sys.fri.logBlowup
            (Exec.Stark.starkShape sys P3.GoldilocksExt3.starkModel.extData.d hdr.active hdr.logDegrees) ≤
          TwoAdicOps.twoAdicity P3.Goldilocks
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyBatchTensorMultiArityU

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyBatchTensorMultiArityU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_verifyBatchTensorMultiArityU

/--
info: @P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_batchCheckOf : ∀ {P : Stark.Profile} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {G : P3.DomainSep.KeyedInput → P3.Digest} {b : P3.Wire.Batch},
  P.batchCheckOf key sys G b = true →
    ∀ {i : ℕ} {hdr : Stark.ShardHeader P3.Goldilocks P3.Digest},
      b.preamble.headers[i]? = some hdr →
        Fri.logMaxHeight sys.fri.logBlowup
            (Exec.Stark.starkShape sys P3.GoldilocksExt3.starkModel.extData.d hdr.active hdr.logDegrees) ≤
          TwoAdicOps.twoAdicity P3.Goldilocks
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_batchCheckOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_batchCheckOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.logMaxHeight_le_of_batchCheckOf

/--
info: @P3.VerifyBytesUnpinnedExtract.heights_of_batchCheckOfAny : ∀ {P : Stark.Profile} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {G : P3.DomainSep.KeyedInput → P3.Digest} {b : P3.Wire.Batch},
  P.batchCheckOf key sys G b = true →
    ∀ q ∈ Exec.Stark.shardPairs b.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.heights_of_batchCheckOfAny

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.heights_of_batchCheckOfAny' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.heights_of_batchCheckOfAny

/--
info: @P3.VerifyBytesUnpinnedExtract.oneShard_of_verifyBytesOf : ∀ {P : Stark.Profile}
  {vkBytes claimsBytes messagesBytes proofBytes : ByteArray} {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest},
  P3.Wire.decodeKey vkBytes = some key →
    key.toSystem = some sys →
      P.bounds.shards = 1 →
        ∀ {G : P3.DomainSep.KeyedInput → P3.Digest},
          P.verifyBytesOf G vkBytes claimsBytes messagesBytes proofBytes = true →
            ∀ {hdr : Stark.ShardHeader P3.Goldilocks P3.Digest},
              (P3.ByteLinkSoundness.batchOf proofBytes).preamble.headers[0]? = some hdr →
                sys.fri = P.fri ∧
                  (P3.ByteLinkSoundness.batchOf proofBytes).preamble.headers = #[hdr] ∧
                    Fri.logMaxHeight sys.fri.logBlowup
                          (Exec.Stark.starkShape sys P3.GoldilocksExt3.starkModel.extData.d hdr.active hdr.logDegrees) ≤
                        TwoAdicOps.twoAdicity P3.Goldilocks ∧
                      ∀ q ∈ Exec.Stark.shardPairs (P3.ByteLinkSoundness.batchOf proofBytes).preamble,
                        (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
                          2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.oneShard_of_verifyBytesOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.oneShard_of_verifyBytesOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.oneShard_of_verifyBytesOf

/--
info: @P3.VerifyBytesUnpinnedExtract.twoAdic_pairs_of_logMaxHeight : ∀ {sys : Stark.System P3.Goldilocks P3.Digest}
  {pre : Stark.BatchPreamble P3.Goldilocks P3.Digest} {hdr : Stark.ShardHeader P3.Goldilocks P3.Digest},
  pre.headers = #[hdr] →
    Fri.logMaxHeight sys.fri.logBlowup
          (Exec.Stark.starkShape sys P3.GoldilocksExt3.starkModel.extData.d hdr.active hdr.logDegrees) ≤
        TwoAdicOps.twoAdicity P3.Goldilocks →
      ∀ q ∈ Exec.Stark.shardPairs pre, q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity P3.Goldilocks
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.twoAdic_pairs_of_logMaxHeight

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.twoAdic_pairs_of_logMaxHeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.twoAdic_pairs_of_logMaxHeight

/--
info: @P3.VerifyBytesUnpinnedExtract.tuplesBase_extractBytesUOf : ∀ {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {θ : ℝ} {l : Oracle.Log P3.ByteOracle.ByteAns} {d : P3.Digest}
  {b : P3.Wire.Batch} {hdr : Stark.ShardHeader P3.Goldilocks P3.Digest}
  {proof : Stark.Proof P3.Goldilocks P3.GoldilocksExt3 P3.Digest (P3.PrunedPaths P3.Digest) (P3.PrunedPaths P3.Digest)},
  b.preamble.headers = #[hdr] →
    b.proofs[0]? = some proof →
      Exec.Stark.InShardBall P3.GoldilocksExt3.starkModel (sys.withFixedCommit d)
          (P3.VerifyBytesUnpinnedExtract.byteRowsU sys l) hdr.active hdr.logDegrees hdr.stage1Commit proof.stage2Commit
          proof.quotientCommit θ (fun c => Exec.Stark.w12 c + Exec.Stark.qwOf P3.GoldilocksExt3.starkModel c)
          (P3.VerifyBytesUnpinnedExtract.extractTupleU k₀ sys θ l d b hdr proof) →
        Fri.logMaxHeight (sys.withFixedCommit d).fri.logBlowup
              (Exec.Stark.starkShape (sys.withFixedCommit d) P3.GoldilocksExt3.starkModel.extData.d hdr.active
                hdr.logDegrees) ≤
            TwoAdicOps.twoAdicity P3.Goldilocks →
          1 < θ * 2 ^ (sys.withFixedCommit d).fri.logBlowup →
            Exec.Stark.TuplesBase P3.GoldilocksExt3.starkModel b.preamble
              (P3.VerifyBytesUnpinnedExtract.extractBytesUOf k₀ sys θ l d b)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.tuplesBase_extractBytesUOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.tuplesBase_extractBytesUOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.tuplesBase_extractBytesUOf

/--
info: @P3.VerifyBytesUnpinnedExtract.tuplesBase_extractBytesKOf : ∀ {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {θ : ℝ} {l : Oracle.Log P3.ByteOracle.ByteAns} {b : P3.Wire.Batch}
  {hdr : Stark.ShardHeader P3.Goldilocks P3.Digest}
  {proof : Stark.Proof P3.Goldilocks P3.GoldilocksExt3 P3.Digest (P3.PrunedPaths P3.Digest) (P3.PrunedPaths P3.Digest)},
  b.preamble.headers = #[hdr] →
    b.proofs[0]? = some proof →
      Exec.Stark.InShardBall P3.GoldilocksExt3.starkModel sys (P3.VerifyBytesUnpinnedExtract.byteRowsU sys l) hdr.active
          hdr.logDegrees hdr.stage1Commit proof.stage2Commit proof.quotientCommit θ
          (fun c => Exec.Stark.w12 c + Exec.Stark.qwOf P3.GoldilocksExt3.starkModel c)
          (P3.VerifyBytesUnpinnedExtract.extractTupleK key sys θ l b hdr proof) →
        Fri.logMaxHeight sys.fri.logBlowup
              (Exec.Stark.starkShape sys P3.GoldilocksExt3.starkModel.extData.d hdr.active hdr.logDegrees) ≤
            TwoAdicOps.twoAdicity P3.Goldilocks →
          1 < θ * 2 ^ sys.fri.logBlowup →
            Exec.Stark.TuplesBase P3.GoldilocksExt3.starkModel b.preamble
              (P3.VerifyBytesUnpinnedExtract.extractBytesKOf key sys θ l b)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.tuplesBase_extractBytesKOf

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.tuplesBase_extractBytesKOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.tuplesBase_extractBytesKOf

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU : P3.Wire.Key →
  Stark.System P3.Goldilocks P3.Digest →
    Exec.Stark.FixedTrace P3.Goldilocks →
      Stark.BatchBounds → ℝ → Oracle.Log P3.ByteOracle.ByteAns → P3.Digest → P3.Wire.Batch → Prop :=
fun k₀ sys T B θ l d b =>
  (∃ t,
      (Exec.Stark.FieldWitnessPlain P3.GoldilocksExt3.starkModel sys T (Exec.Stark.oneShardBounds sys B) b.preamble
          fun h p =>
          Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
            (P3.VerifyBytesUnpinnedExtract.extractBytesUOf k₀ sys θ l d b h p)) ∧
        Exec.Stark.StageOneTables P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod b.preamble
          (fun h p =>
            Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
              (P3.VerifyBytesUnpinnedExtract.extractBytesUOf k₀ sys θ l d b h p))
          t) ∧
    P3.VerifyBytesUnpinnedExtract.ExtractedStageOneUniqueBytesU k₀ sys θ l d b
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU : P3.Wire.Key →
  Stark.System P3.Goldilocks P3.Digest →
    Exec.Stark.FixedTrace P3.Goldilocks →
      Stark.BatchBounds → ℝ → Oracle.Log P3.ByteOracle.ByteAns → P3.Digest → P3.Wire.Batch → Prop :=
fun k₀ sys T B θ l d b =>
  (∃ t,
      (Exec.Stark.PlainWitness P3.GoldilocksExt3.starkModel sys T (Exec.Stark.oneShardBounds sys B) b.preamble
          fun h p =>
          Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
            (P3.VerifyBytesUnpinnedExtract.extractBytesUOf k₀ sys θ l d b h p)) ∧
        Exec.Stark.StageOneTables P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod b.preamble
          (fun h p =>
            Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
              (P3.VerifyBytesUnpinnedExtract.extractBytesUOf k₀ sys θ l d b h p))
          t) ∧
    P3.VerifyBytesUnpinnedExtract.ExtractedStageOneUniqueBytesU k₀ sys θ l d b
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU

/--
info: def Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK : P3.Wire.Key →
  Stark.System P3.Goldilocks P3.Digest →
    Exec.Stark.FixedTrace P3.Goldilocks →
      Stark.BatchBounds → ℝ → Oracle.Log P3.ByteOracle.ByteAns → P3.Wire.Batch → Prop :=
fun key sys T B θ l b =>
  (∃ t,
      (Exec.Stark.FieldWitnessPlain P3.GoldilocksExt3.starkModel sys T (Exec.Stark.oneShardBounds sys B) b.preamble
          fun h p =>
          Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
            (P3.VerifyBytesUnpinnedExtract.extractBytesKOf key sys θ l b h p)) ∧
        Exec.Stark.StageOneTables P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod b.preamble
          (fun h p =>
            Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
              (P3.VerifyBytesUnpinnedExtract.extractBytesKOf key sys θ l b h p))
          t) ∧
    P3.VerifyBytesUnpinnedExtract.ExtractedStageOneUniqueBytesK key sys θ l b
-/
#guard_msgs in
#print Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK

/--
info: @P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU.holds : ∀ {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {d : P3.Digest} {b : P3.Wire.Batch},
  P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T B θ l d b →
    Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod B b.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU.holds

/--
info: @P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU.holds : ∀ {k₀ : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {d : P3.Digest} {b : P3.Wire.Batch},
  P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀ sys T B θ l d b →
    Exec.Stark.OneShardStatementHoldsPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod B b.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU.holds

/--
info: @P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK.holds : ∀ {key : P3.Wire.Key}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {B : Stark.BatchBounds} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {b : P3.Wire.Batch},
  P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK key sys T B θ l b →
    Exec.Stark.OneShardStatementHoldsFieldPlainBase P3.GoldilocksExt3.starkModel sys T P3.Goldilocks.toZMod B b.preamble
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK.holds

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK.holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK.holds

/--
info: @P3.VerifyBytesUnpinnedExtract.extractedFieldPlainBaseValidBytesU_of_accepts : ∀ {P : Stark.Profile}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {G : P3.DomainSep.KeyedInput → P3.Digest}
  {claimsBytes messagesBytes proofBytes : ByteArray} {k₀ : P3.Wire.Key} {d : P3.Digest},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toSystem = some (sys.withFixedCommit d)) →
      P.bounds.shards = 1 →
        1 < θ * 2 ^ P.fri.logBlowup →
          P.verifyBytesOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes messagesBytes
                proofBytes =
              true →
            P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesU k₀ sys T P.bounds θ l d
                (P3.ByteLinkSoundness.batchOf proofBytes) →
              P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T P.bounds θ l d
                (P3.ByteLinkSoundness.batchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractedFieldPlainBaseValidBytesU_of_accepts

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractedFieldPlainBaseValidBytesU_of_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractedFieldPlainBaseValidBytesU_of_accepts

/--
info: @P3.VerifyBytesUnpinnedExtract.extractedPlainBaseValidBytesU_of_accepts : ∀ {P : Stark.Profile}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {G : P3.DomainSep.KeyedInput → P3.Digest}
  {claimsBytes messagesBytes proofBytes : ByteArray} {k₀ : P3.Wire.Key} {d : P3.Digest},
  (∀ (d : P3.Digest),
      P3.Wire.decodeKey (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) =
        some (P3.ByteLinkPinnedFixed.keyWith k₀ d)) →
    (∀ (d : P3.Digest), (P3.ByteLinkPinnedFixed.keyWith k₀ d).toSystem = some (sys.withFixedCommit d)) →
      P.bounds.shards = 1 →
        1 < θ * 2 ^ P.fri.logBlowup →
          Stark.Admissible.constraintsPlainOk sys = true →
            Exec.Stark.fixedTraceOk sys T = true →
              P.verifyBytesOf G (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ d)) claimsBytes messagesBytes
                    proofBytes =
                  true →
                P3.VerifyBytesUnpinnedExtract.ExtractedValidBytesU k₀ sys T P.bounds θ l d
                    (P3.ByteLinkSoundness.batchOf proofBytes) →
                  P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀ sys T P.bounds θ l d
                    (P3.ByteLinkSoundness.batchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractedPlainBaseValidBytesU_of_accepts

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractedPlainBaseValidBytesU_of_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractedPlainBaseValidBytesU_of_accepts

/--
info: @P3.VerifyBytesUnpinnedExtract.extractedFieldPlainBaseValidBytesK_of_accepts : ∀ {P : Stark.Profile}
  {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks} {θ : ℝ}
  {l : Oracle.Log P3.ByteOracle.ByteAns} {G : P3.DomainSep.KeyedInput → P3.Digest}
  {claimsBytes messagesBytes proofBytes : ByteArray} {key : P3.Wire.Key},
  P3.Wire.decodeKey (P3.Wire.encodeKey key) = some key →
    key.toSystem = some sys →
      P.bounds.shards = 1 →
        1 < θ * 2 ^ P.fri.logBlowup →
          P.verifyBytesOf G (P3.Wire.encodeKey key) claimsBytes messagesBytes proofBytes = true →
            P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainValidBytesK key sys T P.bounds θ l
                (P3.ByteLinkSoundness.batchOf proofBytes) →
              P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK key sys T P.bounds θ l
                (P3.ByteLinkSoundness.batchOf proofBytes)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractedFieldPlainBaseValidBytesK_of_accepts

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractedFieldPlainBaseValidBytesK_of_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.extractedFieldPlainBaseValidBytesK_of_accepts

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                    (NT + N) verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G
                                                        (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                        (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                      true) ∧
                                                ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys
                                                    T P.bounds (569 / 1024) l out.1.1
                                                    (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                            (P3.ByteLink.byteExperiment verifyM
                                              (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                              (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                            [] ≤
                                          ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                                3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                              (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                  ↑(NT + Q + (NT + N))) /
                                                2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                (↑(c * (NT + Q + (NT + N))) + 1) /
                                              2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_unique : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀ sys
                                                        T P.bounds (569 / 1024) l out.1.1
                                                        (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                      ↑(NT + Q + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                    (↑(c * (NT + Q + (NT + N))) + 1) /
                                                  2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_unique

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base_unique

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                            P.statementChecks = true →
                              Stark.Admissible.constraintsPlainOk sys = true →
                                ∀ (s₀ : P3.Digest),
                                  have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                                  have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                                  have SQ :=
                                    P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                                  have c := P.bounds.shards + 11;
                                  ∃ verifyM,
                                    P3.ByteLink.ComputesByteVerifier
                                        (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T) (NT + N) verifyM ∧
                                      ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                          ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                            Oracle.OracleComp.prob
                                                (fun out l =>
                                                  (∃ G,
                                                      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                          List.dlookup x l = some y → G x = y) ∧
                                                        P.verifyBytesOf G
                                                            (P3.Wire.encodeKey
                                                              (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                            (output out.1.2).1 (output out.1.2).2.1
                                                            (output out.1.2).2.2 =
                                                          true) ∧
                                                    ¬∃ t,
                                                        (Exec.Stark.PlainWitness P3.GoldilocksExt3.starkModel sys T
                                                            (Exec.Stark.oneShardBounds sys P.bounds)
                                                            (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                            fun h p =>
                                                            Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                              (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys
                                                                (569 / 1024) l out.1.1 (output out.1.2).2.2 h p)) ∧
                                                          Exec.Stark.StageOneTables P3.GoldilocksExt3.starkModel sys T
                                                            P3.Goldilocks.toZMod
                                                            (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                            (fun h p =>
                                                              Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                                (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys
                                                                  (569 / 1024) l out.1.1 (output out.1.2).2.2 h p))
                                                            t)
                                                (P3.ByteLink.byteExperiment verifyM
                                                  (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                                  (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                                [] ≤
                                              ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                                    3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                                  (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) +
                                                      ↑(NT + Q + (NT + N))) /
                                                    2 ^ 256 +
                                                1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) *
                                                    (↑(c * (NT + Q + (NT + N))) + 1) /
                                                  2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_keyed_plain_base

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.multiArity = false →
              P.fri.logBlowup = 2 →
                128 ≤ P.fri.numQueries →
                  P.fri.queryPowBits = 20 →
                    P.fri.commitPowBits ≤ 64 →
                      sys.admissible = true →
                        Stark.Admissible.numericOk P3.Goldilocks.order 3 5 P.bounds sys = true →
                          Stark.Admissible.constraintsPlainOk sys = true →
                            ∀ (s₀ : P3.Digest),
                              have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                              have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                              have c := P.bounds.shards + 11;
                              ∃ verifyM,
                                P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                                  ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                    (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                      ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                        Oracle.OracleComp.prob
                                            (fun out l =>
                                              (∃ G,
                                                  (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                      List.dlookup x l = some y → G x = y) ∧
                                                    P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1
                                                        (output out.1).2.1 (output out.1).2.2 =
                                                      true) ∧
                                                ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k sys
                                                    (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (569 / 1024) l
                                                    (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                            (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                              P3.ByteLinkSoundness.batchOf (output a).2.2)
                                            [] ≤
                                          ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                                3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                              (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                            1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_v6_569_noFixed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                            P.bounds (77 / 256) l out.1.1
                                            (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique : ∀
  {P : Stark.Profile} {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest}
  {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀ sys T
                                                P.bounds (77 / 256) l out.1.1
                                                (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base_unique

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬∃ t,
                                                (Exec.Stark.PlainWitness P3.GoldilocksExt3.starkModel sys T
                                                    (Exec.Stark.oneShardBounds sys P.bounds)
                                                    (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                    fun h p =>
                                                    Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                      (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (77 / 256) l
                                                        out.1.1 (output out.1.2).2.2 h p)) ∧
                                                  Exec.Stark.StageOneTables P3.GoldilocksExt3.starkModel sys T
                                                    P3.Goldilocks.toZMod
                                                    (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                    (fun h p =>
                                                      Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                        (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (77 / 256) l
                                                          out.1.1 (output out.1.2).2.2 h p))
                                                    t)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_keyed_plain_base

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBBalanced →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                                (output out.1).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (77 / 256) l
                                            (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Balanced_noFixed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                            P.bounds (37 / 128) l out.1.1
                                            (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀ sys T
                                                P.bounds (37 / 128) l out.1.1
                                                (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base_unique

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬∃ t,
                                                (Exec.Stark.PlainWitness P3.GoldilocksExt3.starkModel sys T
                                                    (Exec.Stark.oneShardBounds sys P.bounds)
                                                    (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                    fun h p =>
                                                    Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                      (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (37 / 128) l
                                                        out.1.1 (output out.1.2).2.2 h p)) ∧
                                                  Exec.Stark.StageOneTables P3.GoldilocksExt3.starkModel sys T
                                                    P3.Goldilocks.toZMod
                                                    (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                    (fun h p =>
                                                      Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                        (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (37 / 128) l
                                                          out.1.1 (output out.1.2).2.2 h p))
                                                    t)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_keyed_plain_base

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base : ∀
  {P : Stark.Profile} {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.ultraCompact400KBZk →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 10 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                                (output out.1).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (37 / 128) l
                                            (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1UltraZk_noFixed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                            (NT + N) verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G
                                                (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesU k₀ sys T
                                            P.bounds (79 / 256) l out.1.1
                                            (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                    (P3.ByteLink.byteExperiment verifyM
                                      (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                      (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                    [] ≤
                                  ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                      (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                        2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_field_base

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬P3.VerifyBytesUnpinnedExtract.ExtractedPlainBaseValidBytesU k₀ sys T
                                                P.bounds (79 / 256) l out.1.1
                                                (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2))
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base_unique

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base : ∀ {P : Stark.Profile}
  {k₀ : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest} {T : Exec.Stark.FixedTrace P3.Goldilocks},
  k₀.wireOk = true →
    (P3.ByteLinkPinnedFixed.keyWith k₀ default).check = true →
      (P3.ByteLinkPinnedFixed.keyWith k₀ default).toSystem = some sys →
        Exec.Stark.fixedTraceOk sys T = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Exec.Stark.oneShardBalanceKeyOk P3.Goldilocks.order P.bounds sys = true →
                    P.statementChecks = true →
                      Stark.Admissible.constraintsPlainOk sys = true →
                        ∀ (s₀ : P3.Digest),
                          have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                          have NT := Exec.Stark.fixedRootQueries P3.GoldilocksExt3.starkModel sys T;
                          have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                          have c := P.bounds.shards + 11;
                          ∃ verifyM,
                            P3.ByteLink.ComputesByteVerifier (P3.ByteLinkUnpinnedFixed.fixedBatchCheckOf P k₀ sys T)
                                (NT + N) verifyM ∧
                              ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                                (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                  ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                    Oracle.OracleComp.prob
                                        (fun out l =>
                                          (∃ G,
                                              (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                                  List.dlookup x l = some y → G x = y) ∧
                                                P.verifyBytesOf G
                                                    (P3.Wire.encodeKey (P3.ByteLinkPinnedFixed.keyWith k₀ out.1.1))
                                                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 =
                                                  true) ∧
                                            ¬∃ t,
                                                (Exec.Stark.PlainWitness P3.GoldilocksExt3.starkModel sys T
                                                    (Exec.Stark.oneShardBounds sys P.bounds)
                                                    (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                    fun h p =>
                                                    Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                      (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (79 / 256) l
                                                        out.1.1 (output out.1.2).2.2 h p)) ∧
                                                  Exec.Stark.StageOneTables P3.GoldilocksExt3.starkModel sys T
                                                    P3.Goldilocks.toZMod
                                                    (P3.ByteLinkSoundness.batchOf (output out.1.2).2.2).preamble
                                                    (fun h p =>
                                                      Exec.Stark.projTuple1 (sys.circuits.getD p.1 default)
                                                        (P3.VerifyBytesUnpinnedExtract.extractBytesU k₀ sys (79 / 256) l
                                                          out.1.1 (output out.1.2).2.2 h p))
                                                    t)
                                        (P3.ByteLink.byteExperiment verifyM
                                          (P3.ByteLinkPinnedFixed.keyedAdversary k₀ sys T adv) fun p =>
                                          (p.1, P3.ByteLinkSoundness.batchOf (output p.2).2.2))
                                        [] ≤
                                      ↑(5 * (NT + Q + (NT + N)) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                            3 * ↑(c * (NT + Q + (NT + N)) + SQ + NT) ^ 2 / 2 ^ 257 +
                                          (↑(NT + Q + (NT + N)) * (↑(NT + Q + (NT + N)) - 1) + ↑(NT + Q + (NT + N))) /
                                            2 ^ 256 +
                                        1 / 2 ^ 256 * ↑(c * (NT + Q + (NT + N))) * (↑(c * (NT + Q + (NT + N))) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_keyed_plain_base

/--
info: @P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_base : ∀ {P : Stark.Profile}
  {k : P3.Wire.Key} {sys : Stark.System P3.Goldilocks P3.Digest},
  k.wireOk = true →
    k.check = true →
      k.toSystem = some sys →
        sys.preprocessedIndices.all Option.isNone = true →
          P.bounds.shards = 1 →
            P.fri = FriParams.compact400KBFast →
              sys.admissible = true →
                Stark.Admissible.numericOk P3.Goldilocks.order 3 8 P.bounds sys = true →
                  Stark.Admissible.constraintsPlainOk sys = true →
                    ∀ (s₀ : P3.Digest),
                      have N := P3.ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards;
                      have SQ := P.bounds.shards * Exec.Stark.shardQueriesPrunedSponge sys P.bounds.toBounds 32;
                      have c := P.bounds.shards + 11;
                      ∃ verifyM,
                        P3.ByteLink.ComputesByteVerifier (fun G b => P.batchCheckOf k sys G b) N verifyM ∧
                          ∀ (A : Type) (adv : ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns A) (Q : ℕ),
                            (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                              ∀ (output : A → ByteArray × ByteArray × ByteArray),
                                Oracle.OracleComp.prob
                                    (fun out l =>
                                      (∃ G,
                                          (∀ (x : P3.DomainSep.KeyedInput) (y : P3.Digest),
                                              List.dlookup x l = some y → G x = y) ∧
                                            P.verifyBytesOf G (P3.Wire.encodeKey k) (output out.1).1 (output out.1).2.1
                                                (output out.1).2.2 =
                                              true) ∧
                                        ¬P3.VerifyBytesUnpinnedExtract.ExtractedFieldPlainBaseValidBytesK k sys
                                            (P3.VerifyBytesPinnedNoFixed.emptyTrace sys) P.bounds (79 / 256) l
                                            (P3.ByteLinkSoundness.batchOf (output out.1).2.2))
                                    (P3.ByteLink.byteExperiment verifyM (adv (P3.Wire.encodeKey k)) fun a =>
                                      P3.ByteLinkSoundness.batchOf (output a).2.2)
                                    [] ≤
                                  ↑(5 * (Q + N) + SQ) * (3 / 4 / 2 ^ 128 + 1 / 2 ^ 150) +
                                        3 * ↑(c * (Q + N) + SQ) ^ 2 / 2 ^ 257 +
                                      (↑(Q + N) * (↑(Q + N) - 1) + ↑(Q + N)) / 2 ^ 256 +
                                    1 / 2 ^ 256 * ↑(c * (Q + N)) * (↑(c * (Q + N)) + 1) / 2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_base

/--
info: 'Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.P3.VerifyBytesUnpinnedExtract.verifyBytes_oneShard_knowledge_ep1Fast_noFixed_plain_field_base

end Cryptix.CertiFRI.Audit128
