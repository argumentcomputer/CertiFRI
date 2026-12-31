import CryptixProofs.CertiAkita.PairedPublicEp1

/-!
# Adaptive APQ2 oracle, authentication and resource statements

Each quantum query may address any public label. The grid assignment,
application policy and computational hypotheses are explicit.
-/

open Cryptix.CertiAkita.OuterAir.Paired

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Family.Prefix : Type → Type :=
fun S => S × Cryptix.CertiAkita.OuterAir.Key 9
-/
#guard_msgs (whitespace := lax) in
#print Family.Prefix

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Family.Last : Type → Type :=
fun S => (S × Ticket) × Fin 17
-/
#guard_msgs (whitespace := lax) in
#print Family.Last

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Family.Domain : Type → Type :=
fun S => Family.Prefix S ⊕ Family.Last S
-/
#guard_msgs (whitespace := lax) in
#print Family.Domain

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Family.Hash : Type → Type :=
fun S => Family.Domain S → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Family.Hash

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.airCoins : {S : Type} →
  (Family.Prefix S → Cryptix.CertiBlake2b.Digest64) → S → Cryptix.CertiAkita.OuterAir.Oracle 9 :=
fun {S} H i => Cryptix.CertiAkita.OuterAir.Work.coins (H ∘ Prod.mk i)
-/
#guard_msgs (whitespace := lax) in
#print Family.airCoins

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.last : {S : Type} →
  (Family.Last S → Cryptix.CertiBlake2b.Digest64) → S → Coins :=
fun {S} G i u => G ((i, u.1), u.2)
-/
#guard_msgs (whitespace := lax) in
#print Family.last

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.address : {S : Type} → S → Pinned.Domain → Family.Domain S :=
fun {S} i x =>
  match x with
  | Sum.inl k => Sum.inl (i, k)
  | Sum.inr (t, j) => Sum.inr ((i, t), j)
-/
#guard_msgs (whitespace := lax) in
#print Family.address

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.opening : {S : Type} →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (S → Cryptix.CertiAkita.OuterGkr.Context) →
      (S → Cryptix.CertiAkita.OuterAir.Grid) →
        S → ByteArray → (Family.Prefix S → Cryptix.CertiBlake2b.Digest64) → Ticket :=
fun {S} s ctx grid i b H => selected (Family.airCoins H i) (ctx i) (Cryptix.CertiAkita.Fp128.commit s (grid i)) b
-/
#guard_msgs (whitespace := lax) in
#print Family.opening

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.foldEvent : {S W : Type} →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (S → Cryptix.CertiAkita.OuterGkr.Context) →
      (S → Cryptix.CertiAkita.OuterAir.Grid) →
        (W → S) →
          (W → ByteArray) →
            W →
              (Family.Prefix S → Cryptix.CertiBlake2b.Digest64) →
                (Family.Last S → Cryptix.CertiBlake2b.Digest64) → Prop :=
fun {S W} s ctx grid statement packet w H G =>
  have i := statement w;
  CollisionEvent (grid i) (Family.opening s ctx grid i (packet w) H) (Family.last G i)
-/
#guard_msgs (whitespace := lax) in
#print Family.foldEvent

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.prefixEvent : {S W : Type} →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (S → Cryptix.CertiAkita.OuterGkr.Context) →
      (S → Cryptix.CertiAkita.OuterAir.Grid) →
        (W → S) →
          (W → ByteArray) →
            W →
              (Family.Prefix S → Cryptix.CertiBlake2b.Digest64) →
                (Family.Last S → Cryptix.CertiBlake2b.Digest64) → Prop :=
fun {S W} s ctx grid statement packet w H x =>
  have i := statement w;
  Cryptix.CertiAkita.OuterAir.Miss 9 (ctx i) (Cryptix.CertiAkita.Fp128.commit s (grid i))
    (Cryptix.CertiAkita.OuterAir.asTrace (grid i)) (airBytes (packet w)) (Family.airCoins H i)
-/
#guard_msgs (whitespace := lax) in
#print Family.prefixEvent

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.probe : {S : Type} →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (S → Cryptix.CertiAkita.OuterGkr.Context) →
      (S → Cryptix.CertiAkita.OuterAir.Grid) →
        S →
          ByteArray →
            Cryptix.CertiAkita.OuterAir.Sequence.Comp (S × Cryptix.CertiAkita.OuterAir.Key 9)
              (Option Cryptix.CertiAkita.OuterAir.Request) :=
fun {S} s ctx grid i b =>
  Cryptix.CertiAkita.OuterAir.Sequence.move (Prod.mk i)
    (Cryptix.CertiAkita.OuterAir.Sequence.reanswer Cryptix.CertiAkita.OuterAir.Work.filter
      (Cryptix.CertiAkita.OuterAir.program 9 (ctx i) (Cryptix.CertiAkita.Fp128.commit s (grid i)) (airBytes b)))
-/
#guard_msgs (whitespace := lax) in
#print Family.probe

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.marked : {S : Type} →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (S → Cryptix.CertiAkita.OuterGkr.Context) →
      (S → Cryptix.CertiAkita.OuterAir.Grid) → Family.Prefix S → Cryptix.CertiBlake2b.Digest64 → Prop :=
fun {S} s ctx grid k d =>
  Cryptix.CertiAkita.OuterAir.mark
    (Cryptix.CertiAkita.OuterAir.bindTrace 9 (ctx k.1) (Cryptix.CertiAkita.Fp128.commit s (grid k.1)))
    (Cryptix.CertiAkita.OuterAir.asTrace (grid k.1)) k.2 (Cryptix.CertiAkita.OuterAir.Work.filter k.2 d)
-/
#guard_msgs (whitespace := lax) in
#print Family.marked

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.accepts : {S : Type} →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (S → Cryptix.CertiAkita.OuterGkr.Context) →
      (S → Cryptix.CertiAkita.OuterAir.Grid) → S → ByteArray → Family.Hash S → Bool :=
fun {S} s ctx grid i b H =>
  verifyWith (Family.airCoins (H ∘ Sum.inl) i) (Family.last (H ∘ Sum.inr) i) s (ctx i)
    (Cryptix.CertiAkita.Fp128.commit s (grid i)) b
-/
#guard_msgs (whitespace := lax) in
#print Family.accepts

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.consistent : {S : Type} →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (S → Cryptix.CertiAkita.OuterGkr.Context) →
      (S → Cryptix.CertiAkita.OuterAir.Grid) → S → ByteArray → Family.Hash S → Prop :=
fun {S} s ctx grid i b H =>
  Consistent s (ctx i) (grid i) b (Family.airCoins (H ∘ Sum.inl) i) (Family.last (H ∘ Sum.inr) i)
-/
#guard_msgs (whitespace := lax) in
#print Family.consistent

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.failure : {S W : Type} →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (S → Cryptix.CertiAkita.OuterGkr.Context) →
      (S → Cryptix.CertiAkita.OuterAir.Grid) → (W → S) → (W → ByteArray) → W → Family.Hash S → Prop :=
fun {S W} s ctx grid statement packet w H =>
  Family.accepts s ctx grid (statement w) (packet w) H = true ∧ ¬Family.consistent s ctx grid (statement w) (packet w) H
-/
#guard_msgs (whitespace := lax) in
#print Family.failure

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.extract : {S : Type} →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (S → Cryptix.CertiAkita.OuterGkr.Context) →
      (S → Cryptix.CertiAkita.OuterAir.Grid) →
        S →
          ByteArray →
            Cryptix.CertiAkita.OuterAir.Sequence.Comp (Family.Domain S) (Option Pinned.MatrixWitness.Witness) :=
fun {S} s ctx grid i b =>
  Cryptix.CertiAkita.OuterAir.Sequence.move (Family.address i) (Pinned.MatrixWitness.extractPublic s (ctx i) (grid i) b)
-/
#guard_msgs (whitespace := lax) in
#print Family.extract

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.found : {S W : Type} →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (S → Cryptix.CertiAkita.OuterGkr.Context) →
      (S → Cryptix.CertiAkita.OuterAir.Grid) → (W → S) → (W → ByteArray) → W → Family.Hash S → Prop :=
fun {S W} s ctx grid statement packet w H =>
  Pinned.MatrixWitness.Success s
    (Cryptix.CertiFRI.Oracle.OracleComp.run H (Family.extract s ctx grid (statement w) (packet w)))
-/
#guard_msgs (whitespace := lax) in
#print Family.found

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.oldKey : Pinned.Domain → ByteArray :=
fun k => (Pinned.framed k).1 ++ (Pinned.framed k).2
-/
#guard_msgs (whitespace := lax) in
#print Family.oldKey

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.parts : Family.Domain Public.Statement →
  Public.Statement × Pinned.Domain :=
fun x =>
  match x with
  | Sum.inl (st, k) => (st, Sum.inl k)
  | Sum.inr ((st, t), i) => (st, Sum.inr (t, i))
-/
#guard_msgs (whitespace := lax) in
#print Family.parts

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.serialize : Family.Domain Public.Statement → ByteArray :=
fun k => Public.scopeBytes (Family.parts k).1 ++ Family.oldKey (Family.parts k).2
-/
#guard_msgs (whitespace := lax) in
#print Family.serialize

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Family.concrete : Family.Hash Public.Statement :=
fun k => Cryptix.CertiBlake2b.hashWithPersonal Public.freshDomain (Family.serialize k)
-/
#guard_msgs (whitespace := lax) in
#print Family.concrete

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver : Type :=
Public.Statement → Cryptix.CertiAkita.OuterAir.Grid
-/
#guard_msgs (whitespace := lax) in
#print Public.Resolver

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.label : ByteArray → Public.Statement :=
fun bs => (Option.map Prod.fst (Public.parse? bs)).getD Public.fallback
-/
#guard_msgs (whitespace := lax) in
#print Public.label

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.matchesTable : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Public.Resolver → Public.Statement → Prop :=
fun s table st => st.cm = Cryptix.CertiAkita.Fp128.commit s (table st)
-/
#guard_msgs (whitespace := lax) in
#print Public.matchesTable

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.packet : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Public.Resolver → ByteArray → ByteArray :=
fun s table bs =>
  match Public.parse? bs with
  | none => ByteArray.empty
  | some (st, b) => if Public.matchesTable s table st then b else ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#print Public.packet

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.extract : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
    Public.Resolver →
      ByteArray →
        Cryptix.CertiAkita.OuterAir.Sequence.Comp (Family.Domain Public.Statement)
          (Option Pinned.MatrixWitness.Witness) :=
fun s context table bs =>
  match Public.parse? bs with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure none
  | some (st, b) =>
    if Public.matchesTable s table st then Family.extract s (Public.contextOf context) table st b
    else Cryptix.CertiFRI.Oracle.OracleComp.pure none
-/
#guard_msgs (whitespace := lax) in
#print Public.extract

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.Recovered : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
    Public.Resolver → ByteArray → Public.Hash → Prop :=
fun s context table bs H =>
  ∃ st b,
    Public.parse? bs = some (st, b) ∧
      Public.matchesTable s table st ∧
        Consistent s (context st.claim) (table st) b (Family.airCoins (H ∘ Sum.inl) st) (Family.last (H ∘ Sum.inr) st)
-/
#guard_msgs (whitespace := lax) in
#print Public.Recovered

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.bad : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
    Public.Resolver → {W : Type} → (W → ByteArray) → W → Public.Hash → Prop :=
fun s context table {W} frame w H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.program s context (frame w)) = true ∧
    ¬Public.Recovered s context table (frame w) H
-/
#guard_msgs (whitespace := lax) in
#print Public.bad

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.mismatch : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
    Public.Resolver → {W : Type} → (W → ByteArray) → W → Public.Hash → Prop :=
fun s context table {W} frame w H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.program s context (frame w)) = true ∧
    ¬Public.matchesTable s table (Public.label (frame w))
-/
#guard_msgs (whitespace := lax) in
#print Public.mismatch

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.within : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
    Public.Resolver → {W : Type} → (W → ByteArray) → W → Public.Hash → Prop :=
fun s context table {W} frame w H =>
  Public.bad s context table frame w H ∧ Public.matchesTable s table (Public.label (frame w))
-/
#guard_msgs (whitespace := lax) in
#print Public.within

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.found : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
    Public.Resolver → {W : Type} → (W → ByteArray) → W → Public.Hash → Prop :=
fun s context table {W} frame w H =>
  Pinned.MatrixWitness.Success s (Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.extract s context table (frame w)))
-/
#guard_msgs (whitespace := lax) in
#print Public.found

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.real : (Public.Statement → Bool) →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
      ByteArray → Cryptix.CertiAkita.OuterAir.Sequence.Comp Public.Domain Bool :=
fun permit s context bs =>
  match Public.parse? bs with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure false
  | some (st, snd) =>
    if permit st = true then Public.program s context bs else Cryptix.CertiFRI.Oracle.OracleComp.pure false
-/
#guard_msgs (whitespace := lax) in
#print Public.real

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned : (Public.Statement → Bool) →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Public.Resolver → Prop :=
fun permit s table => ∀ (st : Public.Statement), permit st = true → Public.matchesTable s table st
-/
#guard_msgs (whitespace := lax) in
#print Public.Assigned

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.Relation : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
    Public.Statement → Cryptix.CertiAkita.OuterAir.Grid → Prop :=
fun s context st g =>
  have cfg := context st.claim;
  have t := Cryptix.CertiAkita.OuterAir.asTrace g;
  st.cm = Cryptix.CertiAkita.Fp128.commit s g ∧
    Cryptix.CertiAkita.OuterAir.GatesOK 9 t ∧
      ∃ den,
        Cryptix.CertiAkita.OuterLogUp.verify cfg.alpha cfg.beta 14 (Cryptix.CertiAkita.OuterAir.groups 9 t)
            cfg.publicEntries den =
          true
-/
#guard_msgs (whitespace := lax) in
#print Public.Relation

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.unsound : (Public.Statement → Bool) →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
      {W : Type} → (W → ByteArray) → W → Public.Hash → Prop :=
fun permit s context {W} frame w H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.real permit s context (frame w)) = true ∧
    ¬∃ g, Public.Relation s context (Public.label (frame w)) g
-/
#guard_msgs (whitespace := lax) in
#print Public.unsound

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.inaccurate : (Public.Statement → Bool) →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) →
      Public.Resolver → {W : Type} → (W → ByteArray) → W → Public.Hash → Prop :=
fun permit s context table {W} frame w H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.real permit s context (frame w)) = true ∧
    ¬Public.Recovered s context table (frame w) H
-/
#guard_msgs (whitespace := lax) in
#print Public.inaccurate

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.Security : (Public.Statement → Bool) →
  Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
    (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) → Public.Resolver → Prop :=
fun permit s context table =>
  (∀ (W : Type) [inst : Fintype W] (input : W → ByteArray)
      (adv : Cryptix.CertiAkita.Qrom.Prover Public.Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
      Cryptix.CertiAkita.Qrom.probability adv Cryptix.CertiAkita.Qrom.xor Q (Public.unsound permit s context input) ≤
        Cryptix.CertiAkita.Qrom.probability adv Cryptix.CertiAkita.Qrom.xor Q (Public.found s context table input) +
          21 / 256 * Pinned.target Q) ∧
    ∀ (m : ℕ) (input : Cryptix.CertiAkita.Meter.Word m → ByteArray)
      (implementation :
        Cryptix.CertiAkita.Meter.Realization (Cryptix.CertiAkita.Meter.Matrix.publicPorts m) input
          (Public.extract s context table) 100)
      (adv :
        Cryptix.CertiAkita.Meter.Circuit Public.Domain Cryptix.CertiBlake2b.Digest64 (Cryptix.CertiAkita.Meter.Word m))
      (cap : Cryptix.CertiAkita.Meter.Cost),
      (implementation.cost adv).Fits cap →
        adv.calls + 101 ≤ 2 ^ 64 →
          Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.Meter.Matrix.publicPorts m) s cap
              (235 / 256 * Pinned.target adv.calls) →
            adv.probability Cryptix.CertiAkita.Qrom.xor (Public.unsound permit s context input) ≤
                Pinned.target adv.calls ∧
              Pinned.target adv.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print Public.Security

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.permit : Public.Statement → Bool :=
fun st => decide (st = PublicFixture.expected)
-/
#guard_msgs (whitespace := lax) in
#print PublicFixture.permit

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.table : Public.Resolver :=
fun x => Cryptix.CertiAkita.OuterAir.grid Cryptix.CertiAkita.OuterAir.Example.rows
-/
#guard_msgs (whitespace := lax) in
#print PublicFixture.table

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.fromPin : Option Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  ByteArray → Cryptix.CertiAkita.OuterAir.Sequence.Comp Public.Domain Bool :=
fun o bs =>
  match o with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure false
  | some s => Public.real PublicFixture.permit s PublicFixture.context bs
-/
#guard_msgs (whitespace := lax) in
#print PublicFixture.fromPin

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.program : ByteArray →
  Cryptix.CertiAkita.OuterAir.Sequence.Comp Public.Domain Bool :=
PublicFixture.fromPin Cryptix.CertiAkita.OuterAir.Example.pin?
-/
#guard_msgs (whitespace := lax) in
#print PublicFixture.program

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.Good : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  ByteArray → Public.Hash → Prop :=
fun s bs H =>
  Public.Recovered s PublicFixture.context PublicFixture.table bs H ∧
    Public.Relation s PublicFixture.context PublicFixture.expected
      (Cryptix.CertiAkita.OuterAir.grid Cryptix.CertiAkita.OuterAir.Example.rows)
-/
#guard_msgs (whitespace := lax) in
#print PublicFixture.Good

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.failure : {W : Type} →
  (W → ByteArray) → Cryptix.CertiAkita.OuterAir.FirstFold.Setup → W → Public.Hash → Prop :=
fun {W} frame s w H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run H (PublicFixture.program (frame w)) = true ∧ ¬PublicFixture.Good s (frame w) H
-/
#guard_msgs (whitespace := lax) in
#print PublicFixture.failure

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.PublicCert.Security : Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Prop :=
fun s =>
  (∀ (b : ByteArray),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (PublicFixture.program b)
          (PublicCert.accounting.airCalls + PublicCert.accounting.foldCalls) ∧
        Cryptix.CertiFRI.Oracle.OracleComp.run Family.concrete (PublicFixture.program b) = PublicCert.checked b) ∧
    (∀ (W : Type) [inst : Fintype W] (frame : W → ByteArray)
        (A : Cryptix.CertiAkita.Qrom.Prover Public.Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (PublicFixture.failure frame s) ≤
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
              (Public.found s PublicFixture.context PublicFixture.table frame) +
            21 / 256 * Pinned.target Q) ∧
      ∀ (n : ℕ) (frame : Cryptix.CertiAkita.Meter.Word n → ByteArray)
        (M :
          Cryptix.CertiAkita.Meter.Realization (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) frame
            (Public.extract s PublicFixture.context PublicFixture.table) 100)
        (A :
          Cryptix.CertiAkita.Meter.Circuit Public.Domain Cryptix.CertiBlake2b.Digest64
            (Cryptix.CertiAkita.Meter.Word n))
        (cap : Cryptix.CertiAkita.Meter.Cost),
        (M.cost A).Fits cap →
          PublicCert.count A.calls ≤ 2 ^ 64 →
            Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) s cap
                (235 / 256 * Pinned.target A.calls) →
              A.probability Cryptix.CertiAkita.Qrom.xor (PublicFixture.failure frame s) ≤ Pinned.target A.calls ∧
                Pinned.target A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print PublicCert.Security

/--
info: @Family.on_path : ∀ {S W : Type} (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : S → Cryptix.CertiAkita.OuterGkr.Context) (grid : S → Cryptix.CertiAkita.OuterAir.Grid) (statement : W → S)
  (packet : W → ByteArray) (w : W) (H : Family.Prefix S → Cryptix.CertiBlake2b.Digest64)
  (G : Family.Last S → Cryptix.CertiBlake2b.Digest64),
  Family.prefixEvent s ctx grid statement packet w H G →
    ∃ k d,
      (k, d) ∈ Cryptix.CertiAkita.OracleReplay.trace H (Family.probe s ctx grid (statement w) (packet w)) ∧
        Family.marked s ctx grid k d
-/
#guard_msgs (whitespace := lax) in
#check @Family.on_path

/--
info: @Family.prefix_bound : ∀ {S W : Type} (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : S → Cryptix.CertiAkita.OuterGkr.Context) (grid : S → Cryptix.CertiAkita.OuterAir.Grid) (statement : W → S)
  (packet : W → ByteArray) [inst : Fintype S] [inst_1 : DecidableEq S] [inst_2 : Fintype W] (base : S)
  (A : Family.Strategy S W) (Q : ℕ),
  Cryptix.CertiAkita.Qrom.Joint.probability₂ A Cryptix.CertiAkita.Qrom.xor Q
      (Family.prefixEvent s ctx grid statement packet) ≤
    airCost Q
-/
#guard_msgs (whitespace := lax) in
#check @Family.prefix_bound

/--
info: @Family.fold_bound : ∀ {S W : Type} (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : S → Cryptix.CertiAkita.OuterGkr.Context) (grid : S → Cryptix.CertiAkita.OuterAir.Grid) (statement : W → S)
  (packet : W → ByteArray) [inst : Fintype S] [inst_1 : DecidableEq S] [inst_2 : Fintype W] (base : S)
  (A : Family.Strategy S W) (Q : ℕ),
  Cryptix.CertiAkita.Qrom.Joint.probability₂ A Cryptix.CertiAkita.Qrom.xor Q
      (Family.foldEvent s ctx grid statement packet) ≤
    foldCost Q
-/
#guard_msgs (whitespace := lax) in
#check @Family.fold_bound

/--
info: @Family.cost : ∀ {S : Type} (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : S → Cryptix.CertiAkita.OuterGkr.Context) (grid : S → Cryptix.CertiAkita.OuterAir.Grid) (i : S) (b : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Family.extract s ctx grid i b) 100
-/
#guard_msgs (whitespace := lax) in
#check @Family.cost

/--
info: @Family.witness_iff : ∀ {S : Type} (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : S → Cryptix.CertiAkita.OuterGkr.Context) (grid : S → Cryptix.CertiAkita.OuterAir.Grid) (i : S) (b : ByteArray)
  (H : Family.Hash S),
  Pinned.MatrixWitness.Success s (Cryptix.CertiFRI.Oracle.OracleComp.run H (Family.extract s ctx grid i b)) ↔
    Family.accepts s ctx grid i b H = true ∧
      Cryptix.CertiAkita.OuterAir.Paired.Matrix s (ctx i) (grid i) b (Family.airCoins (H ∘ Sum.inl) i)
        (Family.last (H ∘ Sum.inr) i)
-/
#guard_msgs (whitespace := lax) in
#check @Family.witness_iff

/--
info: @Family.cases_of_failure : ∀ {S W : Type} (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : S → Cryptix.CertiAkita.OuterGkr.Context) (grid : S → Cryptix.CertiAkita.OuterAir.Grid) (statement : W → S)
  (packet : W → ByteArray) (w : W) (H : Family.Prefix S → Cryptix.CertiBlake2b.Digest64)
  (G : Family.Last S → Cryptix.CertiBlake2b.Digest64),
  Family.failure s ctx grid statement packet w (Sum.elim H G) →
    Family.found s ctx grid statement packet w (Sum.elim H G) ∨
      Family.foldEvent s ctx grid statement packet w H G ∨ Family.prefixEvent s ctx grid statement packet w H G
-/
#guard_msgs (whitespace := lax) in
#check @Family.cases_of_failure

/--
info: @Family.reduction : ∀ {S W : Type} (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : S → Cryptix.CertiAkita.OuterGkr.Context) (grid : S → Cryptix.CertiAkita.OuterAir.Grid) (statement : W → S)
  (packet : W → ByteArray) [inst : Fintype S] [inst_1 : DecidableEq S] [inst_2 : Fintype W] (base : S)
  (A : Cryptix.CertiAkita.Qrom.Prover (Family.Domain S) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Family.failure s ctx grid statement packet) ≤
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Family.found s ctx grid statement packet) +
      21 / 256 * Pinned.target Q
-/
#guard_msgs (whitespace := lax) in
#check @Family.reduction

/--
info: Family.oldKey_injective : Function.Injective Family.oldKey
-/
#guard_msgs (whitespace := lax) in
#check @Family.oldKey_injective

/--
info: Family.oldKey_size : ∀ (k : Pinned.Domain), (Family.oldKey k).size ≤ 17717
-/
#guard_msgs (whitespace := lax) in
#check @Family.oldKey_size

/--
info: Family.parts_inverse : ∀ (k : Family.Domain Public.Statement), Family.address (Family.parts k).1 (Family.parts k).2 = k
-/
#guard_msgs (whitespace := lax) in
#check @Family.parts_inverse

/--
info: Family.serialize_injective : Function.Injective Family.serialize
-/
#guard_msgs (whitespace := lax) in
#check @Family.serialize_injective

/--
info: Family.serialize_size : ∀ (k : Family.Domain Public.Statement), (Family.serialize k).size ≤ 18037
-/
#guard_msgs (whitespace := lax) in
#check @Family.serialize_size

/--
info: Family.concrete_air : ∀ (st : Public.Statement) (k : Cryptix.CertiAkita.OuterAir.Key 9),
  Family.concrete (Sum.inl (st, k)) = Public.raw st k
-/
#guard_msgs (whitespace := lax) in
#check @Family.concrete_air

/--
info: Family.concrete_fold : ∀ (st : Public.Statement) (t : Ticket) (i : Fin 17),
  Family.concrete (Sum.inr ((st, t), i)) = Public.fold st (t, i)
-/
#guard_msgs (whitespace := lax) in
#check @Family.concrete_fold

/--
info: Public.extract_cost : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver)
  (bs : ByteArray), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Public.extract s context table bs) 100
-/
#guard_msgs (whitespace := lax) in
#check @Public.extract_cost

/--
info: Public.extract_eq : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver)
  (bs : ByteArray),
  Public.extract s context table bs =
    Family.extract s (Public.contextOf context) table (Public.label bs) (Public.packet s table bs)
-/
#guard_msgs (whitespace := lax) in
#check @Public.extract_eq

/--
info: Public.extraction_iff : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver)
  (bs : ByteArray) (H : Family.Hash Public.Statement),
  Pinned.MatrixWitness.Success s (Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.extract s context table bs)) ↔
    ∃ st b,
      Public.parse? bs = some (st, b) ∧
        Public.matchesTable s table st ∧
          verifyWith (Family.airCoins (H ∘ Sum.inl) st) (Family.last (H ∘ Sum.inr) st) s (context st.claim) st.cm b =
              true ∧
            Cryptix.CertiAkita.OuterAir.Paired.Matrix s (context st.claim) (table st) b
              (Family.airCoins (H ∘ Sum.inl) st) (Family.last (H ∘ Sum.inr) st)
-/
#guard_msgs (whitespace := lax) in
#check @Public.extraction_iff

/--
info: Public.split : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver) {W : Type}
  (frame : W → ByteArray) (w : W) (H : Public.Hash),
  Public.bad s context table frame w H →
    Public.mismatch s context table frame w H ∨ Public.within s context table frame w H
-/
#guard_msgs (whitespace := lax) in
#check @Public.split

/--
info: Public.to_family : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver) {W : Type}
  (frame : W → ByteArray) (w : W) (H : Public.Hash),
  Public.within s context table frame w H →
    Family.failure s (Public.contextOf context) table (Public.label ∘ frame) (Public.packet s table ∘ frame) w H
-/
#guard_msgs (whitespace := lax) in
#check @Public.to_family

/--
info: Public.found_eq : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver) {W : Type}
  (frame : W → ByteArray),
  Public.found s context table frame =
    Family.found s (Public.contextOf context) table (Public.label ∘ frame) (Public.packet s table ∘ frame)
-/
#guard_msgs (whitespace := lax) in
#check @Public.found_eq

/--
info: @Public.mono : ∀ {W : Type} [inst : Fintype W] {X Y : Type} [inst_1 : Fintype X] [inst_2 : Fintype Y]
  [inst_3 : DecidableEq X] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  {P R : W → (X → Y) → Prop},
  (∀ (w : W) (H : X → Y), P w H → R w H) →
    Cryptix.CertiAkita.Qrom.probability A op Q P ≤ Cryptix.CertiAkita.Qrom.probability A op Q R
-/
#guard_msgs (whitespace := lax) in
#check @Public.mono

/--
info: Public.authenticated : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver) {W : Type}
  (frame : W → ByteArray) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover Public.Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Public.within s context table frame) ≤
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Public.found s context table frame) +
      21 / 256 * Pinned.target Q
-/
#guard_msgs (whitespace := lax) in
#check @Public.authenticated

/--
info: Public.reduction : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver) {W : Type}
  (frame : W → ByteArray) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover Public.Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Public.bad s context table frame) ≤
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Public.mismatch s context table frame) +
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Public.found s context table frame) +
      21 / 256 * Pinned.target Q
-/
#guard_msgs (whitespace := lax) in
#check @Public.reduction

/--
info: Public.real_cost : ∀ (permit : Public.Statement → Bool) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Public.real permit s context bs) 100
-/
#guard_msgs (whitespace := lax) in
#check @Public.real_cost

/--
info: Public.real_iff : ∀ (permit : Public.Statement → Bool) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray) (H : Public.Hash),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.real permit s context bs) = true ↔
    Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.program s context bs) = true ∧
      ∃ st b, Public.parse? bs = some (st, b) ∧ permit st = true
-/
#guard_msgs (whitespace := lax) in
#check @Public.real_iff

/--
info: Public.real_concrete : ∀ (permit : Public.Statement → Bool) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.run Family.concrete (Public.real permit s context bs) =
    Public.verifyAuthorized permit s context bs
-/
#guard_msgs (whitespace := lax) in
#check @Public.real_concrete

/--
info: Public.consistent_relation : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) {st : Public.Statement}
  {g : Cryptix.CertiAkita.OuterAir.Grid} {b : ByteArray} {H : Cryptix.CertiAkita.OuterAir.Oracle 9} {G : Coins},
  st.cm = Cryptix.CertiAkita.Fp128.commit s g → Consistent s (context st.claim) g b H G → Public.Relation s context st g
-/
#guard_msgs (whitespace := lax) in
#check @Public.consistent_relation

/--
info: Public.recovered_relation : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver)
  {bs : ByteArray} {H : Public.Hash},
  Public.Recovered s context table bs H → Public.Relation s context (Public.label bs) (table (Public.label bs))
-/
#guard_msgs (whitespace := lax) in
#check @Public.recovered_relation

/--
info: Public.inconsistent : ∀ (permit : Public.Statement → Bool) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver) {W : Type}
  (frame : W → ByteArray) (w : W) (H : Public.Hash),
  Public.unsound permit s context frame w H → Public.inaccurate permit s context table frame w H
-/
#guard_msgs (whitespace := lax) in
#check @Public.inconsistent

/--
info: Public.authorized : ∀ (permit : Public.Statement → Bool) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver) {W : Type}
  (frame : W → ByteArray),
  Public.Assigned permit s table →
    ∀ (w : W) (H : Public.Hash),
      Public.inaccurate permit s context table frame w H → Public.within s context table frame w H
-/
#guard_msgs (whitespace := lax) in
#check @Public.authorized

/--
info: Public.relation_bound : ∀ (permit : Public.Statement → Bool) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context) (table : Public.Resolver) {W : Type}
  (frame : W → ByteArray) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover Public.Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Public.Assigned permit s table →
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Public.unsound permit s context frame) ≤
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Public.found s context table frame) +
        21 / 256 * Pinned.target Q
-/
#guard_msgs (whitespace := lax) in
#check @Public.relation_bound

/--
info: @Public.measured : ∀ {n : ℕ} {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context} {table : Public.Resolver}
  {frame : Cryptix.CertiAkita.Meter.Word n → ByteArray}
  (M :
    Cryptix.CertiAkita.Meter.Realization (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) frame
      (Public.extract s context table) 100)
  (A : Cryptix.CertiAkita.Meter.Circuit Public.Domain Cryptix.CertiBlake2b.Digest64 (Cryptix.CertiAkita.Meter.Word n)),
  A.probability Cryptix.CertiAkita.Qrom.xor (M.plan.success (Pinned.MatrixWitness.Success s)) =
    A.probability Cryptix.CertiAkita.Qrom.xor (Public.found s context table frame)
-/
#guard_msgs (whitespace := lax) in
#check @Public.measured

/--
info: @Public.metered : ∀ {n : ℕ} {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context} {table : Public.Resolver}
  (permit : Public.Statement → Bool) {frame : Cryptix.CertiAkita.Meter.Word n → ByteArray}
  (M :
    Cryptix.CertiAkita.Meter.Realization (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) frame
      (Public.extract s context table) 100)
  (A : Cryptix.CertiAkita.Meter.Circuit Public.Domain Cryptix.CertiBlake2b.Digest64 (Cryptix.CertiAkita.Meter.Word n)),
  Public.Assigned permit s table →
    A.probability Cryptix.CertiAkita.Qrom.xor (Public.unsound permit s context frame) ≤
      A.probability Cryptix.CertiAkita.Qrom.xor (M.plan.success (Pinned.MatrixWitness.Success s)) +
        21 / 256 * Pinned.target A.calls
-/
#guard_msgs (whitespace := lax) in
#check @Public.metered

/--
info: @Public.with_limit : ∀ {n : ℕ} {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context} {table : Public.Resolver}
  (permit : Public.Statement → Bool) {frame : Cryptix.CertiAkita.Meter.Word n → ByteArray}
  (M :
    Cryptix.CertiAkita.Meter.Realization (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) frame
      (Public.extract s context table) 100)
  (A : Cryptix.CertiAkita.Meter.Circuit Public.Domain Cryptix.CertiBlake2b.Digest64 (Cryptix.CertiAkita.Meter.Word n)),
  Public.Assigned permit s table →
    ∀ {cap : Cryptix.CertiAkita.Meter.Cost} {ε : ℝ},
      (M.cost A).Fits cap →
        Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) s cap ε →
          A.probability Cryptix.CertiAkita.Qrom.xor (Public.unsound permit s context frame) ≤
            ε + 21 / 256 * Pinned.target A.calls
-/
#guard_msgs (whitespace := lax) in
#check @Public.with_limit

/--
info: @Public.at_64 : ∀ {n : ℕ} {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context} {table : Public.Resolver}
  (permit : Public.Statement → Bool) {frame : Cryptix.CertiAkita.Meter.Word n → ByteArray}
  (M :
    Cryptix.CertiAkita.Meter.Realization (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) frame
      (Public.extract s context table) 100)
  (A : Cryptix.CertiAkita.Meter.Circuit Public.Domain Cryptix.CertiBlake2b.Digest64 (Cryptix.CertiAkita.Meter.Word n)),
  Public.Assigned permit s table →
    ∀ {cap : Cryptix.CertiAkita.Meter.Cost},
      (M.cost A).Fits cap →
        A.calls + 101 ≤ 2 ^ 64 →
          Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) s cap
              (235 / 256 * Pinned.target A.calls) →
            A.probability Cryptix.CertiAkita.Qrom.xor (Public.unsound permit s context frame) ≤ Pinned.target A.calls ∧
              Pinned.target A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Public.at_64

/--
info: @Public.security : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {context : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context} {table : Public.Resolver}
  (permit : Public.Statement → Bool), Public.Assigned permit s table → Public.Security permit s context table
-/
#guard_msgs (whitespace := lax) in
#check @Public.security

/--
info: @PublicFixture.assigned : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s → Public.Assigned PublicFixture.permit s PublicFixture.table
-/
#guard_msgs (whitespace := lax) in
#check @PublicFixture.assigned

/--
info: PublicFixture.program_cost : ∀ (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (PublicFixture.program bs) 100
-/
#guard_msgs (whitespace := lax) in
#check @PublicFixture.program_cost

/--
info: @PublicFixture.run_at : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    ∀ (bs : ByteArray) (H : Public.Hash),
      Cryptix.CertiFRI.Oracle.OracleComp.run H (PublicFixture.program bs) =
        Cryptix.CertiFRI.Oracle.OracleComp.run H (Public.real PublicFixture.permit s PublicFixture.context bs)
-/
#guard_msgs (whitespace := lax) in
#check @PublicFixture.run_at

/--
info: @PublicFixture.specialize : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    ∀ (bs : ByteArray),
      Cryptix.CertiFRI.Oracle.OracleComp.run Family.concrete (PublicFixture.program bs) = PublicFixture.verify bs
-/
#guard_msgs (whitespace := lax) in
#check @PublicFixture.specialize

/--
info: @PublicFixture.wrong : ∀ {W : Type} (frame : W → ByteArray) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup),
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    ∀ (w : W) (H : Public.Hash),
      PublicFixture.failure frame s w H →
        Public.inaccurate PublicFixture.permit s PublicFixture.context PublicFixture.table frame w H
-/
#guard_msgs (whitespace := lax) in
#check @PublicFixture.wrong

/--
info: @PublicFixture.reduction : ∀ {W : Type} (frame : W → ByteArray) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  [inst : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover Public.Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (PublicFixture.failure frame s) ≤
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
          (Public.found s PublicFixture.context PublicFixture.table frame) +
        21 / 256 * Pinned.target Q
-/
#guard_msgs (whitespace := lax) in
#check @PublicFixture.reduction

/--
info: PublicFixture.charged : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) {n : ℕ}
  {input : Cryptix.CertiAkita.Meter.Word n → ByteArray}
  (M :
    Cryptix.CertiAkita.Meter.Realization (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) input
      (Public.extract s PublicFixture.context PublicFixture.table) 100)
  (adv :
    Cryptix.CertiAkita.Meter.Circuit Public.Domain Cryptix.CertiBlake2b.Digest64 (Cryptix.CertiAkita.Meter.Word n)),
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    ∀ {cap : Cryptix.CertiAkita.Meter.Cost} {ε : ℝ},
      (M.cost adv).Fits cap →
        Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) s cap ε →
          adv.probability Cryptix.CertiAkita.Qrom.xor (PublicFixture.failure input s) ≤
            ε + 21 / 256 * Pinned.target adv.calls
-/
#guard_msgs (whitespace := lax) in
#check @PublicFixture.charged

/--
info: PublicFixture.conditional : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) {n : ℕ}
  {input : Cryptix.CertiAkita.Meter.Word n → ByteArray}
  (M :
    Cryptix.CertiAkita.Meter.Realization (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) input
      (Public.extract s PublicFixture.context PublicFixture.table) 100)
  (adv :
    Cryptix.CertiAkita.Meter.Circuit Public.Domain Cryptix.CertiBlake2b.Digest64 (Cryptix.CertiAkita.Meter.Word n)),
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    ∀ {cap : Cryptix.CertiAkita.Meter.Cost},
      (M.cost adv).Fits cap →
        adv.calls + 101 ≤ 2 ^ 64 →
          Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.Meter.Matrix.publicPorts n) s cap
              (235 / 256 * Pinned.target adv.calls) →
            adv.probability Cryptix.CertiAkita.Qrom.xor (PublicFixture.failure input s) ≤ Pinned.target adv.calls ∧
              Pinned.target adv.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @PublicFixture.conditional

/--
info: PublicCert.program_eq : ∀ (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.run Family.concrete (PublicFixture.program bs) = PublicCert.checked bs
-/
#guard_msgs (whitespace := lax) in
#check @PublicCert.program_eq

/--
info: @PublicCert.security : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s → PublicCert.Security s
-/
#guard_msgs (whitespace := lax) in
#check @PublicCert.security

/--
info: PublicCert.checked_sound_ep1 : ∀ (bs : ByteArray),
  PublicCert.checked bs = true →
    bs.size < 100000 ∧
      PublicCert.checkOK = true ∧
        ∃ s o,
          PublicCert.pin? = some s ∧
            Public.parse? bs = some (PublicFixture.expected, encode o) ∧
              Public.encode PublicFixture.expected (encode o) = bs ∧
                Fits o ∧
                  (encode o).size < 99676 ∧
                    Public.verifyFor PublicFixture.expected s PublicFixture.context bs = true ∧
                      Cryptix.CertiFRI.Oracle.OracleComp.run Family.concrete (PublicFixture.program bs) = true ∧
                        PublicCert.Security s
-/
#guard_msgs (whitespace := lax) in
#check @PublicCert.checked_sound_ep1

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.on_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.on_path

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.prefix_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.fold_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.fold_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.witness_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.witness_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.cases_of_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.cases_of_failure

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.oldKey_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.oldKey_injective

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.oldKey_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.oldKey_size

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.parts_inverse' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.parts_inverse

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.serialize_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.serialize_injective

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.serialize_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.serialize_size

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.concrete_air' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.concrete_air

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Family.concrete_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Family.concrete_fold

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.extract_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.extract_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.extract_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.extract_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.extraction_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.extraction_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.split

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.to_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.to_family

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.found_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.found_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.mono

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.authenticated

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.real_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.real_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.real_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.real_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.real_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.real_concrete

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.consistent_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.consistent_relation

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.recovered_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.recovered_relation

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.inconsistent

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.authorized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.authorized

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.relation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.relation_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.measured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.measured

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.metered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.metered

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.with_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.with_limit

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.at_64

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.security' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Public.security

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.assigned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicFixture.assigned

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.program_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicFixture.program_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.run_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicFixture.run_at

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.specialize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicFixture.specialize

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.wrong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicFixture.wrong

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicFixture.reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.charged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicFixture.charged

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicFixture.conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicFixture.conditional

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.program_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicCert.program_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.security' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicCert.security

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.PublicCert.checked_sound_ep1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PublicCert.checked_sound_ep1
