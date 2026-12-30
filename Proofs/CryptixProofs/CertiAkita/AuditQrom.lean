import CryptixProofs.CertiAkita.ColumnCompleteness
import CryptixProofs.CertiAkita.TaggedComparison

/-!
# Statement locks for the two Akita QROM experiments

Keep the remaining PCS error, recorded-game term and the captured
sum-check comparisons visible when these theorems are imported.
-/

open Cryptix.CertiAkita

/--
info: def Cryptix.CertiAkita.Qrom.probability : {X Y W : Type} →
  [inst : Fintype X] →
    [DecidableEq X] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] → Qrom.Prover X Y W → (Y → Equiv.Perm Y) → ℕ → (W → (X → Y) → Prop) → ℝ :=
fun {X Y W} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W] A op Q P =>
  1 / ↑(Fintype.card (X → Y)) *
    ∑ H,
      Cryptix.CertiFRI.Qrom.measProb (fun a => P a.2.2 H)
        (A.step Q (Cryptix.CertiFRI.Qrom.runWithOracle H A.step (Cryptix.CertiFRI.Qrom.permOracleV op) A.init Q))
-/
#guard_msgs (whitespace := lax) in
#print Qrom.probability

/--
info: def Cryptix.CertiAkita.ColumnBatch.Prefix.wrong : ColumnBatch.Prefix → Prop :=
fun a => ∃ j < 2 ^ 6, ColumnBatch.targets a.z a.table j ≠ ColumnBatch.padded a.v j
-/
#guard_msgs (whitespace := lax) in
#print ColumnBatch.Prefix.wrong

/--
info: def Cryptix.CertiAkita.ColumnBatch.Prefix.exactAt : ColumnBatch.Prefix → List Fp128.F → Fp128.F → Bool :=
fun a r value => mle r a.table == value
-/
#guard_msgs (whitespace := lax) in
#print ColumnBatch.Prefix.exactAt

/--
info: def Cryptix.CertiAkita.ColumnBatch.checkWord : List Fp128.F →
  Vector Fp128.F 20 → (List Fp128.F → Fp128.F → Bool) → Qrom.Word → Bool :=
fun z v verify u =>
  if h : ↑u < Fp128.q then
    have s := ColumnBatch.powers 6 ⟨↑u, h⟩;
    verify (z ++ s) (ColumnBatch.expected s (ColumnBatch.padded v))
  else false
-/
#guard_msgs (whitespace := lax) in
#print ColumnBatch.checkWord

/--
info: def Cryptix.CertiAkita.ColumnBatch.Prefix.missed : ColumnBatch.Prefix → Cryptix.CertiBlake2b.Digest64 → Prop :=
fun a d => a.wrong ∧ ColumnBatch.checkThree a.z a.v a.exactAt d = true
-/
#guard_msgs (whitespace := lax) in
#print ColumnBatch.Prefix.missed

/--
info: def Cryptix.CertiAkita.ColumnBatch.Prefix.falseOpening : ColumnBatch.Prefix →
  (List Fp128.F → Fp128.F → Bool) → Cryptix.CertiBlake2b.Digest64 → Prop :=
fun a verify d =>
  have u := Qrom.unpack d;
  ∃ w ∈ [u.1, u.2.1, u.2.2.1],
    ColumnBatch.checkWord a.z a.v verify w = true ∧ ColumnBatch.checkWord a.z a.v a.exactAt w ≠ true
-/
#guard_msgs (whitespace := lax) in
#print ColumnBatch.Prefix.falseOpening

/--
info: def Cryptix.CertiAkita.ColumnBatch.checkThree : List Fp128.F →
  Vector Fp128.F 20 → (List Fp128.F → Fp128.F → Bool) → Cryptix.CertiBlake2b.Digest64 → Bool :=
fun z v verify d =>
  have u := Qrom.unpack d;
  ColumnBatch.checkWord z v verify u.1 && ColumnBatch.checkWord z v verify u.2.1 &&
    ColumnBatch.checkWord z v verify u.2.2.1
-/
#guard_msgs (whitespace := lax) in
#print ColumnBatch.checkThree

/--
info: @ColumnBatch.column_qrom_128 : ∀ {X W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype W]
  (data : X → ColumnBatch.Prefix) (key : W → X) (x₀ : X) (A : Qrom.Prover X Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Qrom.probability A Qrom.xor Q fun w H => (data (key w)).missed (H (key w))) ≤ (↑(Q + 1) / 2 ^ 128) ^ 2 / 2
-/
#guard_msgs (whitespace := lax) in
#check @ColumnBatch.column_qrom_128

/--
info: @ColumnBatch.checkThree_reduction : ∀ {X W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype W]
  (data : X → ColumnBatch.Prefix) (key : W → X) (x₀ : X) (A : Qrom.Prover X Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (verify : W → (X → Cryptix.CertiBlake2b.Digest64) → List Fp128.F → Fp128.F → Bool),
  (Qrom.probability A Qrom.xor Q fun w H =>
      have a := data (key w);
      a.wrong ∧ ColumnBatch.checkThree a.z a.v (verify w H) (H (key w)) = true) ≤
    (Qrom.probability A Qrom.xor Q fun w H => (data (key w)).falseOpening (verify w H) (H (key w))) +
      (↑(Q + 1) / 2 ^ 128) ^ 2 / 2
-/
#guard_msgs (whitespace := lax) in
#check @ColumnBatch.checkThree_reduction

/--
info: def Cryptix.CertiAkita.Qrom.accepts : {q : ℕ} →
  [NeZero q] → {σ X Y W : Type} → Params q → OracleReplay.Plan q σ X Y → (W → Qrom.Frame q) → W → (X → Y) → Prop :=
fun {q} [NeZero q] {σ X Y W} p d frame w H =>
  have f := frame w;
  Wire.verifyOpeningBytes p (d.oracle H) f.commitment f.point f.value f.bytes = true
-/
#guard_msgs (whitespace := lax) in
#print Qrom.accepts

/--
info: def Cryptix.CertiAkita.Qrom.recordedProbability : {q : ℕ} →
  [NeZero q] →
    {σ X Y W : Type} →
      Params q →
        OracleReplay.Plan q σ X Y →
          (W → Qrom.Frame q) →
            [inst : Fintype X] →
              [DecidableEq X] →
                [inst_2 : Fintype Y] →
                  [DecidableEq Y] →
                    [Nonempty Y] →
                      [inst_5 : Fintype W] → Qrom.Prover X Y W → (Y → Equiv.Perm Y) → X → Y → ℕ → (W → Prop) → ℝ :=
fun {q} [NeZero q] {σ X Y W} p d frame [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype W]
    A op x₀ y₀ Q bad =>
  have comp := fun a => Qrom.program p d frame y₀ a.2.2;
  have alg := Cryptix.CertiFRI.Qrom.verCOAlg comp op x₀ y₀ ⋯ ⋯ (Q + 1) (OracleReplay.budget p);
  Cryptix.CertiFRI.Qrom.measProb
    (fun s => Qrom.allCompletions p d frame bad (Cryptix.CertiFRI.Qrom.verSavedAdv s.1).2.2 s.2)
    (Cryptix.CertiFRI.Qrom.liftAdv (Cryptix.CertiFRI.Qrom.verFinalOfComp x₀ (OracleReplay.budget p))
      (Cryptix.CertiFRI.Qrom.runAlg alg (Q + 1 + OracleReplay.budget p)))
-/
#guard_msgs (whitespace := lax) in
#print Qrom.recordedProbability

/--
info: def Cryptix.CertiAkita.Qrom.allCompletions : {q : ℕ} →
  [NeZero q] →
    {σ X Y W : Type} →
      Params q → OracleReplay.Plan q σ X Y → (W → Qrom.Frame q) → (W → Prop) → W → (X → Option Y) → Prop :=
fun {q} [NeZero q] {σ X Y W} p d frame bad w D =>
  bad w ∧ ∀ (H : X → Y), (∀ (x : X) (y : Y), D x = some y → H x = y) → Qrom.accepts p d frame w H
-/
#guard_msgs (whitespace := lax) in
#print Qrom.allCompletions

/--
info: @Qrom.wire_recording : ∀ {q : ℕ} [inst : NeZero q] {σ X Y W : Type} (p : Params q) (d : OracleReplay.Plan q σ X Y)
  (frame : W → Qrom.Frame q) [inst_1 : Fintype X] [inst_2 : DecidableEq X] [inst_3 : Fintype Y] [inst_4 : DecidableEq Y]
  [inst_5 : Nonempty Y] [inst_6 : Fintype W] (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y),
  (∀ (u : Y), (op u) y₀ = u) →
    ∀ (Q : ℕ) (bad : W → Prop),
      (Qrom.probability A op Q fun w H => bad w ∧ Qrom.accepts p d frame w H) ≤
        Qrom.recordedProbability p d frame A op x₀ y₀ Q bad + 2 * ↑(OracleReplay.budget p) / ↑(Fintype.card Y)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.wire_recording

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.aligned : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries : ℕ) →
        (OracleReplay.Tagged.Key p tries → OracleReplay.Tagged.Word) →
          List (OracleReplay.Tagged.Key p tries × OracleReplay.Tagged.Word) →
            (OracleReplay.Tagged.Key p tries → Sumcheck.RoundPair q) → List (Sumcheck.RoundPair q × Fin q) → Prop :=
fun {q} [NeZero q] p tries H log predict steps =>
  ∀ e ∈ steps,
    ∀ (s : OracleReplay.Tagged.State),
      have x := OracleReplay.Tagged.stageKey p tries s e.1;
      (x, H x) ∈ log → OracleReplay.Tagged.digit q (H x) 0 = e.2 → predict x = e.1
-/
#guard_msgs (whitespace := lax) in
#print OracleReplay.Tagged.aligned

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.discrepancy : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries : ℕ) →
        (OracleReplay.Tagged.Key p tries → OracleReplay.Tagged.Word) →
          List (OracleReplay.Tagged.Key p tries × OracleReplay.Tagged.Word) →
            (OracleReplay.Tagged.Key p tries → Sumcheck.RoundPair q) → Qrom.Frame q → Opening q → Prop :=
fun {q} [NeZero q] p tries H log predict f a =>
  have d := (Params.replay ((OracleReplay.Tagged.plan p tries).oracle H) f.commitment f.point f.value a.proof).1;
  (∃ table,
      0 ≠ Sumcheck.rangeSum d table ∧
        a.proof.sClaim = mle d.virt table ∧
          OracleReplay.Tagged.aligned p tries H log predict (Sumcheck.compareRange a.proof d table)) ∨
    ∃ table,
      Sumcheck.claimedFused f.commitment f.value a.proof d ≠ Sumcheck.fusedSum p f.point d table ∧
        a.proof.wClaim = mle d.finalPoint.coords table ∧
          OracleReplay.Tagged.aligned p tries H log predict
            (Sumcheck.compareFused p f.commitment f.point f.value a.proof d table)
-/
#guard_msgs (whitespace := lax) in
#print OracleReplay.Tagged.discrepancy

/--
info: def Cryptix.CertiAkita.OracleReplay.Tagged.disputed : {q : ℕ} →
  [NeZero q] →
    (p : Params q) →
      (tries : ℕ) →
        (OracleReplay.Tagged.Key p tries → Sumcheck.RoundPair q) →
          {W : Type} → (W → Qrom.Frame q) → W → (OracleReplay.Tagged.Key p tries → OracleReplay.Tagged.Word) → Prop :=
fun {q} [NeZero q] p tries predict {W} frame w G =>
  have f := frame w;
  have o := (OracleReplay.Tagged.plan p tries).oracle G;
  have calls :=
    OracleReplay.trace G
      (OracleReplay.verify p (OracleReplay.Tagged.plan p tries) (0, 0) f.commitment f.point f.value f.bytes);
  Wire.verifyOpeningBytes p o f.commitment f.point f.value f.bytes = true ∧
    ∃ a, Wire.encodeOpening p o a = some f.bytes ∧ OracleReplay.Tagged.discrepancy p tries G calls predict f a
-/
#guard_msgs (whitespace := lax) in
#print OracleReplay.Tagged.disputed

/--
info: @OracleReplay.Tagged.disputed_bound : ∀ {q : ℕ} [inst : NeZero q] (p : Params q) (tries : ℕ)
  (predict : OracleReplay.Tagged.Key p tries → Sumcheck.RoundPair q) {W : Type} (frame : W → Qrom.Frame q)
  [inst_1 : Fintype W],
  Nat.Prime q →
    ∀ (A : Qrom.Prover (OracleReplay.Tagged.Key p tries) OracleReplay.Tagged.Word W)
      (op : OracleReplay.Tagged.Word → Equiv.Perm OracleReplay.Tagged.Word),
      (∀ (u : OracleReplay.Tagged.Word), (op u) (0, 0) = u) →
        ∀ (x₀ : OracleReplay.Tagged.Key p tries) (Q : ℕ),
          Qrom.probability A op Q (OracleReplay.Tagged.disputed p tries predict frame) ≤
            16 * ↑(Q + 1 + OracleReplay.budget p) ^ 2 * (3 / ↑q) + 2 * ↑(OracleReplay.budget p) / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#check @OracleReplay.Tagged.disputed_bound
