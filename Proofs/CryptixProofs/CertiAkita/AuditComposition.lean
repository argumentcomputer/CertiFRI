import CryptixProofs.CertiAkita.AirWorkClaim
import CryptixProofs.CertiAkita.BlindedBudget

/-!
# Statement and axiom locks for the composed verifier

The exposure bounds are per-adversary premises. The two-probability
accounting theorem does not claim that an Ix forgery implies either
component event. The 44,620-byte example uses full public disclosure.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir

/--
info: def Cryptix.CertiAkita.OuterAir.Sequence.Recovered : {X W : Type} →
  {n : ℕ} →
    (W → Sequence.Tape n X → Request → Option Trace) →
      (W → Request → Trace → Prop) → W → Sequence.Tape n X → Request → Trace → Prop :=
fun {X W} {n} extract related w H r t => extract w H r = some t ∧ related w r t ∧ r.value = eval r.point (packed n t)
-/
#guard_msgs (whitespace := lax) in
#print Sequence.Recovered

/--
info: def Cryptix.CertiAkita.OuterAir.Sequence.Requested : {X W : Type} →
  {n : ℕ} → (W → Sequence.Frame) → W → Sequence.Tape n X → Request → Prop :=
fun {X W} {n} f w H r => requestWith (H ∘ Sum.inl) (f w).ctx (f w).cm (f w).pre = some r
-/
#guard_msgs (whitespace := lax) in
#print Sequence.Requested

/--
info: def Cryptix.CertiAkita.OuterAir.Sequence.Failed : {X W : Type} →
  {n : ℕ} →
    Sequence.Backend X →
      (W → Sequence.Frame) →
        (W → Sequence.Tape n X → Request → Option Trace) →
          (W → Request → Trace → Prop) → W → Sequence.Tape n X → Prop :=
fun {X W} {n} B f extract related w H =>
  Sequence.accepts B (f w) H = true ∧
    ¬∃ r t,
        Sequence.Requested f w H r ∧ Sequence.Recovered extract related w H r t ∧ Valid n (f w).ctx (f w).cm t (f w).pre
-/
#guard_msgs (whitespace := lax) in
#print Sequence.Failed

/--
info: def Cryptix.CertiAkita.OuterAir.Sequence.Residual : {X W : Type} →
  {n : ℕ} →
    Sequence.Backend X →
      Reference →
        Sequence.Marks X →
          (W → Sequence.Frame) →
            (W → Sequence.Tape n X → Request → Option Trace) →
              (W → Request → Trace → Prop) → W → Sequence.Tape n X → Prop :=
fun {X W} {n} B ref other f extract related w H =>
  ∃ r,
    Sequence.Requested f w H r ∧
      Cryptix.CertiFRI.Oracle.OracleComp.run (H ∘ Sum.inr) (B (f w).cm r (f w).opening) = true ∧
        (∀ (k : X) (d : Cryptix.CertiBlake2b.Digest64),
            (k, d) ∈ OracleReplay.trace (H ∘ Sum.inr) (B (f w).cm r (f w).opening) → ¬other k d) ∧
          ¬∃ t, Sequence.Recovered extract related w H r t ∧ Aligned ref n (f w).ctx (f w).cm t
-/
#guard_msgs (whitespace := lax) in
#print Sequence.Residual

/--
info: def Cryptix.CertiAkita.OuterAir.AirBudget.information : {n baseRate : ℕ} → AirBudget n baseRate → ℕ → ℕ :=
fun {n baseRate} p q => 16 * p.count q ^ 2 * p.rate * 2 ^ 244 + 2 * p.verifier
-/
#guard_msgs (whitespace := lax) in
#print AirBudget.information

/--
info: def Cryptix.CertiAkita.OuterAir.AirBudget.check : {n baseRate : ℕ} → AirBudget n baseRate → ℕ → ℕ → Bool :=
fun {n baseRate} p q residual =>
  decide (n ≤ 252) && decide (p.count q ≤ 2 ^ 64) && decide (p.information q + residual ≤ p.target q)
-/
#guard_msgs (whitespace := lax) in
#print AirBudget.check

/--
info: def Cryptix.CertiAkita.OuterAir.AirBudget.checkPair : {n base : ℕ} → AirBudget n base → ℕ → ℕ → ℕ → ℕ → Bool :=
fun {n base} p Q inner N allowance =>
  decide (n ≤ 252) && decide (p.count Q ≤ N) && decide (inner ≤ N) && decide (N ≤ 2 ^ 64) &&
    decide (p.information Q + AirBudget.whir inner + allowance ≤ AirBudget.ceiling N)
-/
#guard_msgs (whitespace := lax) in
#print AirBudget.checkPair

/--
info: def Cryptix.CertiAkita.Fp128.CommitBinding.Mismatch : {n d : ℕ} →
  Fp128.CommitBinding.Setup →
    ℕ → (Fin n → Cryptix.CertiAkita.Poly Fp128.q d) → (Fin n → Cryptix.CertiAkita.Poly Fp128.q d) → Prop :=
fun {n d} s m x y =>
  x ≠ y ∧
    Fp128.CommitBinding.Bounded m x ∧
      Fp128.CommitBinding.Bounded m y ∧
        Fp128.directImage (Poly.read (Vector.get s)) x = Fp128.directImage (Poly.read (Vector.get s)) y
-/
#guard_msgs (whitespace := lax) in
#print Fp128.CommitBinding.Mismatch

/--
info: def Cryptix.CertiAkita.OuterAir.Disclosure.MapEvent : Disclosure.Setup →
  Disclosure.Grid → ByteArray → Fp128.CommitBinding.Stage → Prop :=
fun s g b stage =>
  ∃ t,
    Disclosure.decode? (Disclosure.openingBytes b) = some t ∧
      Fp128.CommitBinding.select s t g = some stage ∧ Fp128.CommitBinding.AtMap s t g stage
-/
#guard_msgs (whitespace := lax) in
#print Disclosure.MapEvent

/--
info: def Cryptix.CertiAkita.OuterAir.Disclosure.Extracted : Disclosure.Setup →
  OuterGkr.Context → Disclosure.Grid → ByteArray → Prop :=
fun s ctx g b => Disclosure.recover? b = some g ∧ Disclosure.Certified s ctx (Fp128.commit s g) b
-/
#guard_msgs (whitespace := lax) in
#print Disclosure.Extracted

/--
info: def Cryptix.CertiAkita.OuterAir.Disclosure.Within : {W : Type} →
  [inst : Fintype W] →
    Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W →
      ℕ → Disclosure.Setup → Disclosure.Grid → (W → ByteArray) → Disclosure.Limits → Prop :=
fun {W} [Fintype W] A Q s g input l =>
  ∀ (j : Fp128.CommitBinding.Stage),
    (Qrom.probability A Qrom.xor Q fun w x => Disclosure.supplies s g (input w) j) ≤ AirBudget.amount (l.atStage j)
-/
#guard_msgs (whitespace := lax) in
#print Disclosure.Within

/--
info: def Cryptix.CertiAkita.OuterAir.Disclosure.supplies : Disclosure.Setup →
  Disclosure.Grid → ByteArray → Fp128.CommitBinding.Stage → Prop :=
fun s g b j => ∃ e, Disclosure.evidence? s g b j = some e ∧ Fp128.CommitBinding.Evidence.check s e = true
-/
#guard_msgs (whitespace := lax) in
#print Disclosure.supplies

/--
info: def Cryptix.CertiAkita.OuterAir.Work.strict : {n : ℕ} → Key n → Bool :=
fun {n} x =>
  match x with
  | Key.batch h link point len targets width nonce => true
  | Key.draw h link past bound nonce => decide (past.length = n)
  | x => false
-/
#guard_msgs (whitespace := lax) in
#print Work.strict

/--
info: def Cryptix.CertiAkita.OuterAir.Work.passes : Cryptix.CertiBlake2b.Digest64 → Bool :=
fun d => decide (↑(Qrom.unpack d).2.2.2 < 2 ^ 125)
-/
#guard_msgs (whitespace := lax) in
#print Work.passes

/--
info: def Cryptix.CertiAkita.OuterAir.WorkRoot.Canonical : ByteArray → Prop :=
fun b =>
  b.size = 44620 ∧
    ∃ s a r g point,
      Fp128.setup? Fp128.seed = some s ∧
        parse? 9 (WorkRoot.pre b) = some a ∧
          Work.request? 9 Example.context Example.commitment (WorkRoot.pre b) = some r ∧
            point.coords = r.point ∧
              Disclosure.recover? (WorkRoot.core b) = some g ∧
                padded g = true ∧
                  Fp128.commit s g = Example.commitment ∧
                    r.value = eval r.point (packed 9 (asTrace g)) ∧ b = WorkRoot.pack s g a.encode point
-/
#guard_msgs (whitespace := lax) in
#print WorkRoot.Canonical

/--
info: def Cryptix.CertiAkita.OuterAir.WorkRoot.ConditionalRecovery : Prop :=
∀ (W : Type) [inst : Fintype W] (input : W → ByteArray) (A : Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (s : Disclosure.Setup) (l : Disclosure.Limits),
  AirBudget.strengthened.check Q l.total = true →
    Example.pin? = some s →
      Disclosure.Within A Q s (grid Example.rows) (fun w => WorkRoot.core (input w)) l →
        (Qrom.probability A Qrom.xor Q fun w H =>
              WorkRoot.modeled H (input w) = true ∧
                ¬Disclosure.Extracted s Example.context (grid Example.rows) (WorkRoot.core (input w))) ≤
            (↑(Q + 84) / 2 ^ 128) ^ 2 ∧
          (↑(Q + 84) / 2 ^ 128) ^ 2 ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print WorkRoot.ConditionalRecovery

/--
info: @Sequence.program_run : ∀ {X : Type} {n : ℕ} (B : Sequence.Backend X) (f : Sequence.Frame) (H : Sequence.Tape n X),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Sequence.program B f n) = Sequence.accepts B f H
-/
#guard_msgs (whitespace := lax) in
#check @Sequence.program_run

/--
info: @Sequence.program_cost : ∀ {X : Type} {n : ℕ} (B : Sequence.Backend X) (f : Sequence.Frame) {baseRate : ℕ}
  (p : AirBudget n baseRate),
  (∀ (cm : Commitment) (r : Request) (b : ByteArray),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (B cm r b) p.openingQueries) →
    Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Sequence.program B f n) p.verifier
-/
#guard_msgs (whitespace := lax) in
#check @Sequence.program_cost

/--
info: @Sequence.program_trace : ∀ {X : Type} {n : ℕ} (B : Sequence.Backend X) (f : Sequence.Frame) (H : Sequence.Tape n X),
  OracleReplay.trace H (Sequence.program B f n) =
    List.map (fun z => (Sum.inl z.1, z.2)) (OracleReplay.trace (H ∘ Sum.inl) (program n f.ctx f.cm f.pre)) ++
      match requestWith (H ∘ Sum.inl) f.ctx f.cm f.pre with
      | none => []
      | some req => List.map (fun z => (Sum.inr z.1, z.2)) (OracleReplay.trace (H ∘ Sum.inr) (B f.cm req f.opening))
-/
#guard_msgs (whitespace := lax) in
#check @Sequence.program_trace

/--
info: @Sequence.decompose : ∀ {X W : Type} {n : ℕ} (B : Sequence.Backend X) (ref : Reference) (other : Sequence.Marks X)
  (f : W → Sequence.Frame) (extract : W → Sequence.Tape n X → Request → Option Trace)
  (related : W → Request → Trace → Prop) (w : W) (H : Sequence.Tape n X),
  Sequence.Failed B f extract related w H →
    Sequence.Residual B ref other f extract related w H ∨ Sequence.Encounter B ref other f w H
-/
#guard_msgs (whitespace := lax) in
#check @Sequence.decompose

/--
info: @Sequence.reduction : ∀ {X W : Type} {n : ℕ} (B : Sequence.Backend X) (ref : Reference) (other : Sequence.Marks X)
  (f : W → Sequence.Frame) (extract : W → Sequence.Tape n X → Request → Option Trace)
  (related : W → Request → Trace → Prop) [inst : Fintype X] [inst_1 : Fintype W] [inst_2 : DecidableEq X]
  (p : AirBudget n 31),
  (∀ (cm : Commitment) (r : Request) (b : ByteArray),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (B cm r b) p.openingQueries) →
    (∀ (k : X), Cryptix.CertiFRI.Oracle.FractionLE (other k) (↑p.openingRate / 2 ^ 268)) →
      ∀ (A : Qrom.Prover (Sequence.Domain n X) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
        Qrom.probability A Qrom.xor Q (Sequence.Failed B f extract related) ≤
          Qrom.probability A Qrom.xor Q (Sequence.Residual B ref other f extract related) +
            AirBudget.amount (p.information Q)
-/
#guard_msgs (whitespace := lax) in
#check @Sequence.reduction

/--
info: @Sequence.checked_bound : ∀ {X W : Type} {n : ℕ} (B : Sequence.Backend X) (ref : Reference) (other : Sequence.Marks X)
  (f : W → Sequence.Frame) (extract : W → Sequence.Tape n X → Request → Option Trace)
  (related : W → Request → Trace → Prop) [inst : Fintype X] [inst_1 : Fintype W] [inst_2 : DecidableEq X]
  (p : AirBudget n 31),
  (∀ (cm : Commitment) (r : Request) (b : ByteArray),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (B cm r b) p.openingQueries) →
    (∀ (k : X), Cryptix.CertiFRI.Oracle.FractionLE (other k) (↑p.openingRate / 2 ^ 268)) →
      ∀ (A : Qrom.Prover (Sequence.Domain n X) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) {ticks : ℕ},
        p.check Q ticks = true →
          Qrom.probability A Qrom.xor Q (Sequence.Residual B ref other f extract related) ≤ AirBudget.amount ticks →
            Qrom.probability A Qrom.xor Q (Sequence.Failed B f extract related) ≤ p.curve Q ∧ p.curve Q ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Sequence.checked_bound

/--
info: @Sequence.reanswer_run : ∀ {X α : Type} (H : X → Cryptix.CertiBlake2b.Digest64)
  (gate : X → Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiBlake2b.Digest64) (c : Sequence.Comp X α),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Sequence.reanswer gate c) =
    Cryptix.CertiFRI.Oracle.OracleComp.run (fun k => gate k (H k)) c
-/
#guard_msgs (whitespace := lax) in
#check @Sequence.reanswer_run

/--
info: @Sequence.reanswer_cost : ∀ {X α : Type} (gate : X → Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiBlake2b.Digest64)
  (c : Sequence.Comp X α) {v : ℕ},
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound c v →
    Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Sequence.reanswer gate c) v
-/
#guard_msgs (whitespace := lax) in
#check @Sequence.reanswer_cost

/--
info: @Sequence.reanswer_trace : ∀ {X α : Type} (H : X → Cryptix.CertiBlake2b.Digest64)
  (gate : X → Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiBlake2b.Digest64) (c : Sequence.Comp X α),
  OracleReplay.trace (fun k => gate k (H k)) c =
    List.map (fun z => (z.1, gate z.1 z.2)) (OracleReplay.trace H (Sequence.reanswer gate c))
-/
#guard_msgs (whitespace := lax) in
#check @Sequence.reanswer_trace

/--
info: @AirBudget.checked : ∀ {n baseRate : ℕ} (p : AirBudget n baseRate) {q residual : ℕ},
  p.check q residual = true → AirBudget.amount residual + AirBudget.amount (p.information q) ≤ p.curve q
-/
#guard_msgs (whitespace := lax) in
#check @AirBudget.checked

/--
info: @AirBudget.remaining_iff : ∀ {n baseRate : ℕ} (p : AirBudget n baseRate) (q residual : ℕ),
  p.check q residual = true ↔ p.check q 0 = true ∧ residual ≤ p.remaining q
-/
#guard_msgs (whitespace := lax) in
#check @AirBudget.remaining_iff

/--
info: AirBudget.disclosure_boundary : AirBudget.disclosed.count AirBudget.publicLimit = 2 ^ 64 ∧
  AirBudget.disclosed.check AirBudget.publicLimit (AirBudget.disclosed.remaining AirBudget.publicLimit) = true ∧
    AirBudget.disclosed.check AirBudget.publicLimit (AirBudget.disclosed.remaining AirBudget.publicLimit + 1) = false ∧
      AirBudget.disclosed.check (AirBudget.publicLimit + 1) 0 = false
-/
#guard_msgs (whitespace := lax) in
#check @AirBudget.disclosure_boundary

/--
info: @AirBudget.useful : ∀ {n baseRate : ℕ} (p : AirBudget n baseRate) {q residual : ℕ},
  p.check q residual = true → p.curve q ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @AirBudget.useful

/--
info: @AirBudget.information_eq : ∀ {n baseRate : ℕ} (p : AirBudget n baseRate) (q : ℕ),
  AirBudget.amount (p.information q) = 16 * ↑(p.count q) ^ 2 * (↑p.rate / 2 ^ 268) + 2 * ↑p.verifier / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#check @AirBudget.information_eq

/--
info: @AirBudget.balance : ∀ {n base : ℕ} (p : AirBudget n base) {q inner N ticks : ℕ},
  p.checkPair q inner N ticks = true →
    AirBudget.amount (p.information q) + 62 / 64 * (↑inner / 2 ^ 128) ^ 2 + AirBudget.amount ticks ≤
        (↑N / 2 ^ 128) ^ 2 ∧
      (↑N / 2 ^ 128) ^ 2 ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @AirBudget.balance

/--
info: @AirBudget.reserve : ∀ {n : ℕ} (p : AirBudget n 5) {q inner N : ℕ},
  n ≤ 252 → p.openingRate ≤ 5 → p.count q ≤ N → inner ≤ N → N ≤ 2 ^ 64 → p.checkPair q inner N (N ^ 2 * 2 ^ 249) = true
-/
#guard_msgs (whitespace := lax) in
#check @AirBudget.reserve

/--
info: @AirBudget.old_overrun : ∀ {n q ticks : ℕ} (p : AirBudget n 31), p.checkPair q (p.count q) (p.count q) ticks = false
-/
#guard_msgs (whitespace := lax) in
#check @AirBudget.old_overrun

/--
info: AirBudget.boundary : AirBudget.disclosed.checkPair AirBudget.publicLimit (2 ^ 64) (2 ^ 64) 0 = false ∧
  AirBudget.strengthened.checkPair AirBudget.publicLimit (2 ^ 64) (2 ^ 64) (2 ^ 377) = true ∧
    AirBudget.strengthened.checkPair AirBudget.publicLimit (2 ^ 64) (2 ^ 64) (3 * 2 ^ 376 - 166) = true ∧
      AirBudget.strengthened.checkPair AirBudget.publicLimit (2 ^ 64) (2 ^ 64) (3 * 2 ^ 376 - 165) = false
-/
#guard_msgs (whitespace := lax) in
#check @AirBudget.boundary

/--
info: @BlindedHop.component_sum : ∀ {W : Type u_1} [inst : Fintype W]
  (point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5)
  {advU :
    ℕ →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k))
  {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) {Q Nv : ℕ},
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    ∀ (proofOf : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W → ByteArray)
      [inst_1 :
        DecidablePred
          (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (BlindedHop.context point targets) fun s =>
            proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))]
      {X T : Type} [inst_2 : Fintype X] [inst_3 : DecidableEq X] [inst_4 : Fintype T] {n : ℕ} (B : Sequence.Backend X)
      (ref : Reference) (other : Sequence.Marks X) (f : T → Sequence.Frame)
      (extract : T → Sequence.Tape n X → Request → Option Trace) (related : T → Request → Trace → Prop)
      (p : AirBudget n 5),
      (∀ (cm : Commitment) (r : Request) (b : ByteArray),
          Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (B cm r b) p.openingQueries) →
        (∀ (k : X), Cryptix.CertiFRI.Oracle.FractionLE (other k) (↑p.openingRate / 2 ^ 268)) →
          ∀ (A : Qrom.Prover (Sequence.Domain n X) Cryptix.CertiBlake2b.Digest64 T) (q : ℕ) {N ticks : ℕ},
            p.checkPair q (Q + Nv) N ticks = true →
              (Qrom.probability A Qrom.xor q fun w H => Sequence.Failed B f extract related w (Work.gated H)) +
                      Cryptix.CertiFRI.Qrom.measProb
                        (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (BlindedHop.context point targets) fun s =>
                          proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
                        (Cryptix.CertiWHIR.Qrom.runVerifierInQromGen (BlindedHop.context point targets) proofOf hAdvU hψ
                          Q Nv) +
                    AirBudget.amount ticks ≤
                  (Qrom.probability A Qrom.xor q fun w H =>
                      Sequence.Residual B ref other f extract related w (Work.gated H)) +
                    (↑N / 2 ^ 128) ^ 2 ∧
                (↑N / 2 ^ 128) ^ 2 ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @BlindedHop.component_sum

/--
info: Fp128.CommitBinding.commit_maps : ∀ (s : Fp128.CommitBinding.Setup) (x y : Fp128.CommitBinding.Grid),
  x ≠ y →
    Fp128.commit s x = Fp128.commit s y →
      ∃ stage, Fp128.CommitBinding.select s x y = some stage ∧ Fp128.CommitBinding.AtMap s x y stage
-/
#guard_msgs (whitespace := lax) in
#check @Fp128.CommitBinding.commit_maps

/--
info: Fp128.CommitBinding.select_iff : ∀ (s : Fp128.CommitBinding.Setup) (x y : Fp128.CommitBinding.Grid),
  (∃ stage, Fp128.CommitBinding.select s x y = some stage) ↔ x ≠ y ∧ Fp128.commit s x = Fp128.commit s y
-/
#guard_msgs (whitespace := lax) in
#check @Fp128.CommitBinding.select_iff

/--
info: @Fp128.CommitBinding.Evidence.check_iff : ∀ {stage : Fp128.CommitBinding.Stage} (s : Fp128.CommitBinding.Setup)
  (e : Fp128.CommitBinding.Evidence stage),
  Fp128.CommitBinding.Evidence.check s e = true ↔ Fp128.CommitBinding.Mismatch s stage.radius e.left e.right
-/
#guard_msgs (whitespace := lax) in
#check @Fp128.CommitBinding.Evidence.check_iff

/--
info: Disclosure.otherGrid_iff : ∀ (s : Disclosure.Setup) (g : Disclosure.Grid) (b : ByteArray),
  Disclosure.OtherGrid s g b ↔ ∃! stage, Disclosure.MapEvent s g b stage
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.otherGrid_iff

/--
info: Disclosure.stage_iff : ∀ (s : Disclosure.Setup) (g : Disclosure.Grid) (b : ByteArray)
  (stage : Fp128.CommitBinding.Stage), Disclosure.stage? s g b = some stage ↔ Disclosure.MapEvent s g b stage
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.stage_iff

/--
info: Disclosure.mapEvent_evidence : ∀ (s : Disclosure.Setup) (g : Disclosure.Grid) (b : ByteArray)
  (stage : Fp128.CommitBinding.Stage),
  Disclosure.MapEvent s g b stage →
    ∃ e, Disclosure.evidence? s g b stage = some e ∧ Fp128.CommitBinding.Evidence.check s e = true
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.mapEvent_evidence

/--
info: Disclosure.evidence_checked : ∀ (s : Disclosure.Setup) (g : Disclosure.Grid) (b : ByteArray)
  (stage : Fp128.CommitBinding.Stage) (e : Fp128.CommitBinding.Evidence stage),
  Disclosure.evidence? s g b stage = some e →
    Disclosure.MapEvent s g b stage ∧
      Fp128.CommitBinding.Evidence.check s e = true ∧
        ∃ t, Disclosure.decode? (Disclosure.openingBytes b) = some t ∧ e ∈ Fp128.CommitBinding.pairs s t g stage
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.evidence_checked

/--
info: Disclosure.recover_iff : ∀ (b : ByteArray) (g : Disclosure.Grid),
  Disclosure.recover? b = some g ↔
    b.size = Disclosure.frameSize ∧ Disclosure.Small g ∧ Disclosure.encode g = Disclosure.openingBytes b
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.recover_iff

/--
info: Example.pin_iff : ∀ (s : Disclosure.Setup),
  Example.pin? = some s ↔ Fp128.setup? Fp128.seed = some s ∧ Fp128.commit s (grid Example.rows) = Example.commitment
-/
#guard_msgs (whitespace := lax) in
#check @Example.pin_iff

/--
info: Example.alternate_iff : ∀ (b : ByteArray) (s : Disclosure.Setup),
  Fp128.setup? Fp128.seed = some s →
    Fp128.commit s (grid Example.rows) = Example.commitment →
      (Example.Alternate b ↔ ∃! stage, Disclosure.MapEvent s (grid Example.rows) b stage)
-/
#guard_msgs (whitespace := lax) in
#check @Example.alternate_iff

/--
info: Example.budgetOK_iff : ∀ (Q : ℕ) (l : Disclosure.Limits),
  Example.budgetOK Q l = true ↔
    l.fits Q = true ∧ ∃ s, Fp128.setup? Fp128.seed = some s ∧ Fp128.commit s (grid Example.rows) = Example.commitment
-/
#guard_msgs (whitespace := lax) in
#check @Example.budgetOK_iff

/--
info: @Disclosure.layer_partition : ∀ {W : Type} [inst : Fintype W] (A : Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (s : Disclosure.Setup) (g : Disclosure.Grid) (input : W → ByteArray) (event : W → Oracle 9 → Prop),
  (Qrom.probability A Qrom.xor Q fun w H => event w H ∧ Disclosure.OtherGrid s g (input w)) =
    Disclosure.layers A Q s g input event
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.layer_partition

/--
info: @Disclosure.bound_layers : ∀ {W : Type} [inst : Fintype W] (A : Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (s : Disclosure.Setup) (g : Disclosure.Grid) (input : W → ByteArray) (event : W → Oracle 9 → Prop)
  (l : Disclosure.Limits),
  Disclosure.Within A Q s g input l → Disclosure.layers A Q s g input event ≤ AirBudget.amount l.total
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.bound_layers

/--
info: @Disclosure.layer_reduction : ∀ {W : Type} [inst : Fintype W] (s : Disclosure.Setup) (ctx : OuterGkr.Context)
  (g : Disclosure.Grid) (input : W → ByteArray) (A : Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Disclosure.failure s ctx g input A Q ≤
    (Disclosure.layers A Q s g input fun w H => Disclosure.verifyWith H s ctx (Fp128.commit s g) (input w) = true) +
      AirBudget.amount (AirBudget.disclosed.information Q)
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.layer_reduction

/--
info: @Disclosure.certified_bound : ∀ {W : Type} [inst : Fintype W] (s : Disclosure.Setup) (ctx : OuterGkr.Context)
  (g : Disclosure.Grid) (input : W → ByteArray) (A : Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  {l : Disclosure.Limits},
  l.fits Q = true →
    Disclosure.Within A Q s g input l →
      Disclosure.failure s ctx g input A Q ≤ AirBudget.disclosed.curve Q ∧ AirBudget.disclosed.curve Q ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Disclosure.certified_bound

/--
info: @Example.checked_recovery : ∀ {W : Type} [inst : Fintype W] (input : W → ByteArray)
  (A : Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (l : Disclosure.Limits),
  Example.budgetOK Q l = true →
    (∀ (s : Disclosure.Setup), Example.pin? = some s → Disclosure.Within A Q s (grid Example.rows) input l) →
      (Qrom.probability A Qrom.xor Q fun w H =>
            Example.modeled H (input w) = true ∧
              ¬(Disclosure.recover? (input w) = some (grid Example.rows) ∧ Example.Correct (input w))) ≤
          (↑(Q + 84) / 2 ^ 128) ^ 2 ∧
        (↑(Q + 84) / 2 ^ 128) ^ 2 ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Example.checked_recovery

/--
info: Work.domains : [Work.freshPersonal, personal, commitDomain, OuterGkr.V2.personal, OuterGkr.rootDomain,
    OuterGkr.mixDomain, OuterGkr.lowDomain, OuterGkr.highDomain, OuterRound.personal].Nodup
-/
#guard_msgs (whitespace := lax) in
#check @Work.domains

/--
info: @Work.framed_injective : ∀ {n : ℕ} {x y : Key n}, Work.domain x ++ x.input = Work.domain y ++ y.input → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Work.framed_injective

/--
info: Work.reject_none : OuterRound.draw? Work.reject = none
-/
#guard_msgs (whitespace := lax) in
#check @Work.reject_none

/--
info: Work.reject_trials : ∀ (n tries : ℕ) (ctx : OuterGkr.Context) (cm : Commitment) (t : Trace),
  2 ^ 32 < tries → Work.generate? n tries ctx cm t = none ∧ Work.prove? n tries ctx cm t = none
-/
#guard_msgs (whitespace := lax) in
#check @Work.reject_trials

/--
info: @Work.search_eq : ∀ {n : ℕ} (tries : ℕ) (extra : Bool) (pre : ByteArray) (k : OuterGkr.V2.Nonce → Key n),
  (∀ (x : OuterGkr.V2.Nonce), Work.strict (k x) = extra) →
    (∀ (x : OuterGkr.V2.Nonce), (k x).domain = personal) →
      (∀ (x : OuterGkr.V2.Nonce), (k x).input = pre ++ ↑x) →
        Work.search? tries extra pre = WorkSearch.search tries fun x => Work.challenge (k x)
-/
#guard_msgs (whitespace := lax) in
#check @Work.search_eq

/--
info: @Work.weight_eq : ∀ {n : ℕ} (h : Head n) (tries : ℕ) (c : Cursor) (bound : c.past.length ≤ n),
  Work.weight? h tries c = WorkSearch.search tries fun x => Work.challenge (Key.draw h c.link c.past bound x)
-/
#guard_msgs (whitespace := lax) in
#check @Work.weight_eq

/--
info: @Work.batch_eq : ∀ {n : ℕ} (h : Head n) (tries : ℕ) (out : OuterRound.Result) (len : out.point.length = n)
  (targets : List Fp128.Ext) (width : targets.length = 32),
  Work.batch? h tries out targets =
    WorkSearch.search tries fun x => Work.challenge (Key.batch h out.link out.point len targets width x)
-/
#guard_msgs (whitespace := lax) in
#check @Work.batch_eq

/--
info: @Work.generate_checked : ∀ {n tries : ℕ} {ctx : OuterGkr.Context} {cm : Commitment} {t : Trace} {req : Request}
  {proof : ByteArray},
  Work.generate? n tries ctx cm t = some (proof, req) →
    Work.request? n ctx cm proof = some req ∧
      proof.size = byteSize n ∧ req.point.length = n + 5 ∧ req.value = eval req.point (packed n t)
-/
#guard_msgs (whitespace := lax) in
#check @Work.generate_checked

/--
info: @Work.generate_verify : ∀ {n tries : ℕ} {ctx : OuterGkr.Context} {cm : Commitment} {t : Trace} {req : Request}
  {proof : ByteArray},
  Work.generate? n tries ctx cm t = some (proof, req) →
    ∀ (opening : ByteArray) (check : Check), Work.verify n ctx cm proof opening check = check cm req opening
-/
#guard_msgs (whitespace := lax) in
#check @Work.generate_verify

/--
info: Work.self_check_eq : ∀ (n tries : ℕ) (ctx : OuterGkr.Context) (cm : Commitment) (t : Trace),
  Work.prove? n tries ctx cm t = Work.generate? n tries ctx cm t
-/
#guard_msgs (whitespace := lax) in
#check @Work.self_check_eq

/--
info: @Work.public_verify : ∀ {tries : ℕ} {ctx : OuterGkr.Context} {req : Request} {proof : ByteArray} (s : Disclosure.Setup)
  (g : Grid),
  Disclosure.Small g →
    padded g = true →
      Work.generate? 9 tries ctx (Fp128.commit s g) (asTrace g) = some (proof, req) →
        Disclosure.verifyWith Work.challenge s ctx (Fp128.commit s g) (proof ++ Disclosure.encode g) = true
-/
#guard_msgs (whitespace := lax) in
#check @Work.public_verify

/--
info: @Work.draw_rate : ∀ {n : ℕ} (k : Key n),
  Work.strict k = true →
    ∀ (s : Finset Fp128.Ext),
      s.card ≤ 31 →
        Cryptix.CertiFRI.Oracle.FractionLE (fun d => ∃ r, OuterRound.draw? (Work.filter k d) = some r ∧ r ∈ s)
          (5 / 2 ^ 268)
-/
#guard_msgs (whitespace := lax) in
#check @Work.draw_rate

/--
info: @Work.mark_rate : ∀ {n : ℕ} (ctx : OuterGkr.Context) (t : Trace) (k : Key n),
  Cryptix.CertiFRI.Oracle.FractionLE (fun d => mark ctx t k (Work.filter k d)) (5 / 2 ^ 268)
-/
#guard_msgs (whitespace := lax) in
#check @Work.mark_rate

/--
info: @Work.program_exact : ∀ {n : ℕ} {X : Type} (B : Sequence.Backend X) (a : Sequence.Frame) (H : Sequence.Tape n X),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Sequence.reanswer Work.gate (Sequence.program B a n)) =
    verifyWith (Work.coins (H ∘ Sum.inl)) a.ctx a.cm a.pre a.opening (Sequence.check B (H ∘ Sum.inr))
-/
#guard_msgs (whitespace := lax) in
#check @Work.program_exact

/--
info: @Work.reduction : ∀ {n : ℕ} {X W : Type} (B : Sequence.Backend X) (ref : Reference) (other : Sequence.Marks X)
  (f : W → Sequence.Frame) (extract : W → Sequence.Tape n X → Request → Option Trace)
  (related : W → Request → Trace → Prop) [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype W]
  (p : AirBudget n 5),
  (∀ (cm : Commitment) (r : Request) (b : ByteArray),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (B cm r b) p.openingQueries) →
    (∀ (k : X), Cryptix.CertiFRI.Oracle.FractionLE (other k) (↑p.openingRate / 2 ^ 268)) →
      ∀ (A : Qrom.Prover (Sequence.Domain n X) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
        (Qrom.probability A Qrom.xor Q fun w H => Sequence.Failed B f extract related w (Work.gated H)) ≤
          (Qrom.probability A Qrom.xor Q fun w H => Sequence.Residual B ref other f extract related w (Work.gated H)) +
            AirBudget.amount (p.information Q)
-/
#guard_msgs (whitespace := lax) in
#check @Work.reduction

/--
info: @Work.checked_bound : ∀ {n : ℕ} {X W : Type} (B : Sequence.Backend X) (ref : Reference) (other : Sequence.Marks X)
  (f : W → Sequence.Frame) (extract : W → Sequence.Tape n X → Request → Option Trace)
  (related : W → Request → Trace → Prop) [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype W]
  (p : AirBudget n 5),
  (∀ (cm : Commitment) (r : Request) (b : ByteArray),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (B cm r b) p.openingQueries) →
    (∀ (k : X), Cryptix.CertiFRI.Oracle.FractionLE (other k) (↑p.openingRate / 2 ^ 268)) →
      ∀ (A : Qrom.Prover (Sequence.Domain n X) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) {ticks : ℕ},
        p.check Q ticks = true →
          (Qrom.probability A Qrom.xor Q fun w H => Sequence.Residual B ref other f extract related w (Work.gated H)) ≤
              AirBudget.amount ticks →
            (Qrom.probability A Qrom.xor Q fun w H => Sequence.Failed B f extract related w (Work.gated H)) ≤
                p.curve Q ∧
              p.curve Q ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Work.checked_bound

/--
info: @Work.prefix_bound : ∀ {n : ℕ} {W : Type} [inst : Fintype W] (ctx : OuterGkr.Context) (cm : Commitment) (t : Trace)
  (pre : W → ByteArray) (a : Qrom.Prover (Key n) Cryptix.CertiBlake2b.Digest64 W) (q : ℕ),
  (Qrom.probability a Qrom.xor q fun w H => Miss n ctx cm t (pre w) (Work.coins H)) ≤
    AirBudget.amount ({ openingQueries := 0, openingRate := 0 }.information q)
-/
#guard_msgs (whitespace := lax) in
#check @Work.prefix_bound

/--
info: WorkRoot.verify_iff : ∀ (H : Oracle 9) (s : Disclosure.Setup) (ctx : OuterGkr.Context) (cm : Commitment)
  (b : ByteArray),
  WorkRoot.verifyWith H s ctx cm b = true ↔
    b.size = WorkRoot.size ∧
      ∃ r g,
        requestWith H ctx cm (WorkRoot.pre b) = some r ∧
          Disclosure.recover? (WorkRoot.core b) = some g ∧
            padded g = true ∧ Fp128.QuadraticRoot.check s g r (WorkRoot.payload b) = true ∧ Fp128.commit s g = cm
-/
#guard_msgs (whitespace := lax) in
#check @WorkRoot.verify_iff

/--
info: WorkRoot.accepts : ∀ (b : ByteArray),
  WorkRoot.verify b = true →
    b.size = WorkRoot.size ∧
      ∃ s r g,
        Fp128.setup? Fp128.seed = some s ∧
          Work.request? 9 Example.context Example.commitment (WorkRoot.pre b) = some r ∧
            Disclosure.recover? (WorkRoot.core b) = some g ∧
              padded g = true ∧
                Fp128.QuadraticRoot.check s g r (WorkRoot.payload b) = true ∧ Fp128.commit s g = Example.commitment
-/
#guard_msgs (whitespace := lax) in
#check @WorkRoot.accepts

/--
info: @WorkRoot.generate_accepts : ∀ {ctx : OuterGkr.Context} {s : Disclosure.Setup} {t : Grid} {b : ByteArray} {tries : ℕ}
  {r : Request},
  Disclosure.Small t →
    padded t = true →
      Work.generate? 9 tries ctx (Fp128.commit s t) (asTrace t) = some (b, r) →
        ∃ p,
          p.coords = r.point ∧
            WorkRoot.verifyWith Work.challenge s ctx (Fp128.commit s t) (WorkRoot.pack s t b p) = true
-/
#guard_msgs (whitespace := lax) in
#check @WorkRoot.generate_accepts

/--
info: @WorkRoot.accepted_rows : ∀ {ctx : OuterGkr.Context} {s : Disclosure.Setup} {cm : Commitment} {b : ByteArray}
  {H : Oracle 9},
  WorkRoot.verifyWith H s ctx cm b = true →
    ∃ r g,
      requestWith H ctx cm (WorkRoot.pre b) = some r ∧
        Disclosure.recover? (WorkRoot.core b) = some g ∧
          cm = Fp128.commit s g ∧
            ∃ p,
              r.point = p.coords ∧
                WorkRoot.payload b = Fp128.QuadraticRoot.encode (Fp128.QuadraticRoot.opening s g p) ∧
                  ∀ (c : Fin 8 → Cryptix.CertiAkita.Poly Fp128.q 64),
                    Fp128.QuadraticRoot.Rows (Poly.read (Vector.get s)) cm r (WorkRoot.payload b) c p
                      (Fp128.QuadraticRoot.slices s g) (Fp128.QuadraticRoot.digits (Fp128.QuadraticRoot.partials g p))
                      fun j => ((Fp128.packedResponse g c).get j).get
-/
#guard_msgs (whitespace := lax) in
#check @WorkRoot.accepted_rows

/--
info: @WorkRoot.core_pass : ∀ {ctx : OuterGkr.Context} {s : Disclosure.Setup} {cm : Commitment} {b : ByteArray}
  {H : Oracle 9}, WorkRoot.verifyWith H s ctx cm b = true → Disclosure.verifyWith H s ctx cm (WorkRoot.core b) = true
-/
#guard_msgs (whitespace := lax) in
#check @WorkRoot.core_pass

/--
info: WorkRoot.modeled_blake : ∀ (b : ByteArray), WorkRoot.modeled Work.raw b = WorkRoot.verify b
-/
#guard_msgs (whitespace := lax) in
#check @WorkRoot.modeled_blake

/--
info: @WorkRoot.layer_reduction : ∀ {W : Type} [inst : Fintype W] (s : Disclosure.Setup) (ctx : OuterGkr.Context) (g : Grid)
  (input : W → ByteArray) (A : Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Qrom.probability A Qrom.xor Q fun w H =>
      WorkRoot.accepted s ctx g input w H ∧ ¬Disclosure.Extracted s ctx g (WorkRoot.core (input w))) ≤
    Disclosure.layers A Q s g (fun w => WorkRoot.core (input w)) (WorkRoot.accepted s ctx g input) +
      AirBudget.amount (AirBudget.strengthened.information Q)
-/
#guard_msgs (whitespace := lax) in
#check @WorkRoot.layer_reduction

/--
info: @WorkRoot.checked_recovery : ∀ {W : Type} [inst : Fintype W] (s : Disclosure.Setup) (input : W → ByteArray)
  (A : Qrom.Prover (Key 9) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (limits : Disclosure.Limits),
  AirBudget.strengthened.check Q limits.total = true →
    Example.pin? = some s →
      Disclosure.Within A Q s (grid Example.rows) (fun w => WorkRoot.core (input w)) limits →
        (Qrom.probability A Qrom.xor Q fun w H =>
              WorkRoot.modeled H (input w) = true ∧
                ¬Disclosure.Extracted s Example.context (grid Example.rows) (WorkRoot.core (input w))) ≤
            (↑(Q + 84) / 2 ^ 128) ^ 2 ∧
          (↑(Q + 84) / 2 ^ 128) ^ 2 ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @WorkRoot.checked_recovery

/--
info: WorkRoot.accepts_and_bound : ∀ (b : ByteArray),
  WorkRoot.verify b = true → WorkRoot.Canonical b ∧ WorkRoot.modeled Work.raw b = true ∧ WorkRoot.ConditionalRecovery
-/
#guard_msgs (whitespace := lax) in
#check @WorkRoot.accepts_and_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Sequence.program_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sequence.program_run

/--
info: 'Cryptix.CertiAkita.OuterAir.Sequence.program_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sequence.program_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Sequence.program_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sequence.program_trace

/--
info: 'Cryptix.CertiAkita.OuterAir.Sequence.decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sequence.decompose

/--
info: 'Cryptix.CertiAkita.OuterAir.Sequence.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sequence.reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Sequence.checked_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sequence.checked_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Sequence.reanswer_run' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Sequence.reanswer_run

/--
info: 'Cryptix.CertiAkita.OuterAir.Sequence.reanswer_cost' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Sequence.reanswer_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Sequence.reanswer_trace' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Sequence.reanswer_trace

/--
info: 'Cryptix.CertiAkita.OuterAir.AirBudget.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AirBudget.checked

/--
info: 'Cryptix.CertiAkita.OuterAir.AirBudget.remaining_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AirBudget.remaining_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.AirBudget.disclosure_boundary' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms AirBudget.disclosure_boundary

/--
info: 'Cryptix.CertiAkita.OuterAir.AirBudget.useful' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AirBudget.useful

/--
info: 'Cryptix.CertiAkita.OuterAir.AirBudget.information_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AirBudget.information_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.AirBudget.balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AirBudget.balance

/--
info: 'Cryptix.CertiAkita.OuterAir.AirBudget.reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AirBudget.reserve

/--
info: 'Cryptix.CertiAkita.OuterAir.AirBudget.old_overrun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AirBudget.old_overrun

/--
info: 'Cryptix.CertiAkita.OuterAir.AirBudget.boundary' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms AirBudget.boundary

/--
info: 'Cryptix.CertiAkita.BlindedHop.component_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BlindedHop.component_sum

/--
info: 'Cryptix.CertiAkita.Fp128.CommitBinding.commit_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fp128.CommitBinding.commit_maps

/--
info: 'Cryptix.CertiAkita.Fp128.CommitBinding.select_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fp128.CommitBinding.select_iff

/--
info: 'Cryptix.CertiAkita.Fp128.CommitBinding.Evidence.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fp128.CommitBinding.Evidence.check_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.otherGrid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.otherGrid_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.stage_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.stage_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.mapEvent_evidence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.mapEvent_evidence

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.evidence_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.evidence_checked

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.recover_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.recover_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Example.pin_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Example.pin_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Example.alternate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Example.alternate_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Example.budgetOK_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Example.budgetOK_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.layer_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.layer_partition

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.bound_layers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.bound_layers

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.layer_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.layer_reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Disclosure.certified_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Disclosure.certified_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Example.checked_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Example.checked_recovery

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.domains' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.domains

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.framed_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.framed_injective

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.reject_none' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.reject_none

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.reject_trials' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.reject_trials

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.search_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.search_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.weight_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.weight_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.batch_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.batch_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.generate_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.generate_checked

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.generate_verify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.generate_verify

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.self_check_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.self_check_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.public_verify' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.public_verify

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.draw_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.draw_rate

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.mark_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.mark_rate

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.program_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.program_exact

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.checked_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.checked_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Work.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Work.prefix_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.WorkRoot.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WorkRoot.verify_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.WorkRoot.accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WorkRoot.accepts

/--
info: 'Cryptix.CertiAkita.OuterAir.WorkRoot.generate_accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WorkRoot.generate_accepts

/--
info: 'Cryptix.CertiAkita.OuterAir.WorkRoot.accepted_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WorkRoot.accepted_rows

/--
info: 'Cryptix.CertiAkita.OuterAir.WorkRoot.core_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WorkRoot.core_pass

/--
info: 'Cryptix.CertiAkita.OuterAir.WorkRoot.modeled_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WorkRoot.modeled_blake

/--
info: 'Cryptix.CertiAkita.OuterAir.WorkRoot.layer_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WorkRoot.layer_reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.WorkRoot.checked_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WorkRoot.checked_recovery

/--
info: 'Cryptix.CertiAkita.OuterAir.WorkRoot.accepts_and_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WorkRoot.accepts_and_bound
