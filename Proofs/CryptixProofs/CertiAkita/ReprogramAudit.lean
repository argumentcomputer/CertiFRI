import CryptixProofs.CertiAkita.ReprogramExtraction

/-!
# The measured ticket, work factor and interactive handoff

The last inequality is a high-success bound. The explicit cutoff
concerns this argument alone. It is independent of any assumption
about the public commitment matrices.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir.Paired.Public

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Reprogram.Slot : ℕ → Type :=
fun Q => Option (Fin Q × Bool)
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.Slot

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.ask : {X Y W : Type} →
  (Y → Equiv.Perm Y) →
    (X → Y) →
      Cryptix.CertiFRI.Qrom.QState (Qrom.Reprogram.Space X Y W) →
        Cryptix.CertiFRI.Qrom.QState (Qrom.Reprogram.Space X Y W) :=
fun {X Y W} op H ψ t => ψ (t.1, (Equiv.symm (op (H t.1))) t.2.1, t.2.2)
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.ask

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.before : {X Y W : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] →
        Qrom.Prover X Y W → (Y → Equiv.Perm Y) → (X → Y) → ℕ → Cryptix.CertiFRI.Qrom.QState (X × Y × W) :=
fun {X Y W} [Fintype X] [Fintype Y] [Fintype W] A op H j =>
  Cryptix.CertiFRI.Qrom.runWithOracle H A.step (Cryptix.CertiFRI.Qrom.permOracleV op) A.init j
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.before

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.finish : {X Y W : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] →
        Qrom.Prover X Y W →
          (Y → Equiv.Perm Y) →
            (X → Y) →
              ℕ →
                ℕ →
                  Cryptix.CertiFRI.Qrom.QState (Qrom.Reprogram.Space X Y W) →
                    Cryptix.CertiFRI.Qrom.QState (Qrom.Reprogram.Space X Y W) :=
fun {X Y W} [Fintype X] [Fintype Y] [Fintype W] A op G i x x_1 =>
  Nat.brecOn (motive := fun x =>
    ℕ →
      Cryptix.CertiFRI.Qrom.QState (Qrom.Reprogram.Space X Y W) →
        Cryptix.CertiFRI.Qrom.QState (Qrom.Reprogram.Space X Y W))
    x (Qrom.Reprogram.finish._f A op G) i x_1
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.finish

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.measure : {X Y W : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] →
        Qrom.Prover X Y W →
          (Y → Equiv.Perm Y) →
            [DecidableEq X] → (X → Y) → ℕ → X → Cryptix.CertiFRI.Qrom.QState (Qrom.Reprogram.Space X Y W) :=
fun {X Y W} [Fintype X] [Fintype Y] [Fintype W] A op [DecidableEq X] H j x =>
  Cryptix.CertiFRI.Qrom.proj (fun t => t.1 = x) (A.step j (Qrom.Reprogram.before A op H j))
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.measure

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.branch : {X Y W : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] →
        Qrom.Prover X Y W →
          (Y → Equiv.Perm Y) →
            [DecidableEq X] →
              (X → Y) → (X → Y) → X → ℕ → ℕ → Bool → Cryptix.CertiFRI.Qrom.QState (Qrom.Reprogram.Space X Y W) :=
fun {X Y W} [Fintype X] [Fintype Y] [Fintype W] A op [DecidableEq X] H G x j r useFresh =>
  Qrom.Reprogram.finish A op G (j + 1) r
    (Qrom.Reprogram.ask op (if useFresh = true then G else H) (Qrom.Reprogram.measure A op H j x))
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.branch

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.trial : {X Y W : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] →
        Qrom.Prover X Y W →
          (Y → Equiv.Perm Y) →
            [DecidableEq X] →
              (Q : ℕ) →
                (X → Y) → X → Y → Qrom.Reprogram.Slot Q → Cryptix.CertiFRI.Qrom.QState (Qrom.Reprogram.Space X Y W) :=
fun {X Y W} [Fintype X] [Fintype Y] [Fintype W] A op [DecidableEq X] Q H x y x_1 =>
  match x_1 with
  | none => A.step Q (Qrom.Reprogram.before A op H Q)
  | some (j, b) => Qrom.Reprogram.branch A op H (Function.update H x y) x (↑j) (Q - 1 - ↑j) b
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.trial

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.amplitude : {Z : Type} →
  [Fintype Z] → (P : Z → Prop) → [DecidablePred P] → Cryptix.CertiFRI.Qrom.QState Z → ℝ :=
fun {Z} [Fintype Z] P [DecidablePred P] s => Cryptix.CertiFRI.Qrom.normQ (Cryptix.CertiFRI.Qrom.proj P s)
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.amplitude

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.accept : {X Y W : Type} →
  (W → X) → (W → (X → Y) → Prop) → X → (X → Y) → Qrom.Reprogram.Space X Y W → Prop :=
fun {X Y W} key P x H t => key t.2.2 = x ∧ P t.2.2 H
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.accept

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.outcome : {X Y W : Type} →
  [inst : Fintype X] →
    [DecidableEq X] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Qrom.Prover X Y W →
            (Y → Equiv.Perm Y) → (Q : ℕ) → (W → X) → (W → (X → Y) → Prop) → (X → Y) → Y → Qrom.Reprogram.Slot Q → ℝ :=
fun {X Y W} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W] A op Q key P H y slot =>
  ∑ x,
    Cryptix.CertiFRI.Qrom.measProb (Qrom.Reprogram.accept key P x (Function.update H x y))
      (Qrom.Reprogram.trial A op Q H x y slot)
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.outcome

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.game : {X Y W : Type} →
  [inst : Fintype X] →
    [DecidableEq X] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] → Qrom.Prover X Y W → (Y → Equiv.Perm Y) → ℕ → (W → X) → (W → (X → Y) → Prop) → ℝ :=
fun {X Y W} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W] A op Q key P =>
  Cryptix.CertiFRI.Oracle.Program.avg fun H =>
    Cryptix.CertiFRI.Oracle.Program.avg fun y =>
      Cryptix.CertiFRI.Oracle.Program.avg (Qrom.Reprogram.outcome A op Q key P H y)
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.game

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.mass : {X Y W : Type} →
  [inst : Fintype X] →
    [DecidableEq X] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Qrom.Prover X Y W → (Y → Equiv.Perm Y) → (Q : ℕ) → (W → X) → (X → Y) → Qrom.Reprogram.Slot Q → X → ℝ :=
fun {X Y W} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W] A op Q key H slot x =>
  match slot with
  | none => Cryptix.CertiFRI.Qrom.measProb (fun t => key t.2.2 = x) (A.step Q (Qrom.Reprogram.before A op H Q))
  | some (j, snd) => Cryptix.CertiFRI.Qrom.sqNorm (Qrom.Reprogram.measure A op H (↑j) x)
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.mass

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.calls : (Q : ℕ) → Qrom.Reprogram.Slot Q → ℕ :=
fun Q s =>
  match s with
  | none => Q
  | some (i, snd) => ↑i + 1 + (Q - 1 - ↑i)
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.calls

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.Indexed.read : {L X Y W : Type} →
  {k : ℕ} → Qrom.Reprogram.Indexed.Work L X Y W k → W :=
fun {L X Y W} {k} w => w.2.2.2.2.2.2
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.Indexed.read

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.Indexed.join : {L X Y : Type} →
  {k : ℕ} → (L → Y) → (X → Fin k → Y) → Qrom.Reprogram.Indexed.Domain L X k → Y :=
fun {L X Y} {k} H G => Sum.elim H (Function.uncurry G)
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.Indexed.join

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.Indexed.calls : ℕ → ℕ :=
fun Q => 2 * (2 * Q)
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.Indexed.calls

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.Indexed.simulator : {L X Y W : Type} →
  {k : ℕ} →
    [inst : Fintype L] →
      [inst_1 : Fintype X] →
        [inst_2 : Fintype Y] →
          [inst_3 : Fintype W] →
            [DecidableEq Y] →
              Qrom.Prover (Qrom.Reprogram.Indexed.Domain L X k) Y W →
                (Y → Equiv.Perm Y) →
                  L → X × Fin k → Y → ℕ → (L → Y) → Qrom.Prover X (Fin k → Y) (Qrom.Reprogram.Indexed.Work L X Y W k) :=
fun {L X Y W} {k} [Fintype L] [Fintype X] [Fintype Y] [Fintype W] [DecidableEq Y] A op l₀ t₀ y₀ Q H =>
  have joint := Qrom.JointSum.simulator A op l₀ t₀ y₀ Q;
  Qrom.VectorOracle.simulator (joint.right op (2 * Q) H) op y₀
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.Indexed.simulator

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.Indexed.event : {L X Y W : Type} →
  {k : ℕ} →
    (W → (Qrom.Reprogram.Indexed.Domain L X k → Y) → Prop) →
      (L → Y) → Qrom.Reprogram.Indexed.Work L X Y W k → (X → Fin k → Y) → Prop :=
fun {L X Y W} {k} P H w G => P (Qrom.Reprogram.Indexed.read w) (Qrom.Reprogram.Indexed.join H G)
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.Indexed.event

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.Indexed.experiment : {L X Y W : Type} →
  {k : ℕ} →
    [inst : Fintype L] →
      [inst_1 : Fintype X] →
        [inst_2 : Fintype Y] →
          [inst_3 : Fintype W] →
            [DecidableEq Y] →
              Qrom.Prover (Qrom.Reprogram.Indexed.Domain L X k) Y W →
                (Y → Equiv.Perm Y) →
                  L →
                    X × Fin k →
                      Y →
                        ℕ →
                          [DecidableEq L] →
                            [DecidableEq X] →
                              ((L → Y) → W → X) → (W → (Qrom.Reprogram.Indexed.Domain L X k → Y) → Prop) → ℝ :=
fun {L X Y W} {k} [Fintype L] [Fintype X] [Fintype Y] [Fintype W] [DecidableEq Y] A op l₀ t₀ y₀ Q [DecidableEq L]
    [DecidableEq X] key P =>
  Cryptix.CertiFRI.Oracle.Program.avg fun H =>
    Qrom.Reprogram.game (Qrom.Reprogram.Indexed.simulator A op l₀ t₀ y₀ Q H) (Qrom.VectorOracle.operation op)
      (Qrom.Reprogram.Indexed.calls Q) (key H ∘ Qrom.Reprogram.Indexed.read) (Qrom.Reprogram.Indexed.event P H)
-/
#guard_msgs (whitespace := lax) in
#print Qrom.Reprogram.Indexed.experiment

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Address : Type :=
Statement × OuterAir.Paired.Ticket
-/
#guard_msgs (whitespace := lax) in
#print FS.Address

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.packetBytes : ByteArray → ByteArray :=
fun bs => (Option.map Prod.snd (parse? bs)).getD ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#print FS.packetBytes

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.choose : (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
  FS.Front → ByteArray → FS.Address :=
fun context H bs =>
  have st := label bs;
  (st, OuterAir.Paired.selected (OuterAir.Paired.Family.airCoins H st) (context st.claim) st.cm (FS.packetBytes bs))
-/
#guard_msgs (whitespace := lax) in
#print FS.choose

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.reply : ByteArray → Bool → FS.Reply :=
fun bs other =>
  match OuterAir.Paired.decode? (FS.packetBytes bs) with
  | none => (Vector.replicate 8 (Vector.replicate 512 0), Vector.replicate 52 (Vector.replicate 512 0))
  | some o => (o.first.inputs, if other = true then o.second else o.first.z)
-/
#guard_msgs (whitespace := lax) in
#print FS.reply

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.seed : OuterAir.Paired.Answers → Bool → Quantum.Track.Seed :=
fun h other =>
  if other = true then (Quantum.Track.words fun i => h ⟨8 + ↑i, ⋯⟩).1 else (Quantum.Track.words fun i => h ⟨↑i, ⋯⟩).1
-/
#guard_msgs (whitespace := lax) in
#print FS.seed

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.passes : OuterAir.FirstFold.Setup →
  FS.Address → OuterAir.Paired.Answers → ByteArray → Prop :=
fun s x h bs =>
  x.1.cm = x.2.1.cm ∧
    OuterAir.Paired.work (h 16) = true ∧
      ∀ (other : Bool), Quantum.Track.Adaptive.check s x.2 (FS.seed h other) (FS.reply bs other)
-/
#guard_msgs (whitespace := lax) in
#print FS.passes

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.Rest : Type :=
Quantum.Track.Tail × (Fin 9 → Cryptix.CertiBlake2b.Digest64)
-/
#guard_msgs (whitespace := lax) in
#print FS.Rest

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.lanes : OuterAir.Paired.Answers ≃ Quantum.Track.Seed × FS.Rest :=
(finSumFinEquiv.symm.arrowCongr (Equiv.refl Cryptix.CertiBlake2b.Digest64)).trans
  ((Equiv.sumArrowEquivProdArrow (Fin 8) (Fin 9) Cryptix.CertiBlake2b.Digest64).trans
    ((Quantum.Track.words.prodCongr (Equiv.refl (Fin 9 → Cryptix.CertiBlake2b.Digest64))).trans
      (Equiv.prodAssoc Quantum.Track.Seed Quantum.Track.Tail (Fin 9 → Cryptix.CertiBlake2b.Digest64))))
-/
#guard_msgs (whitespace := lax) in
#print FS.lanes

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.fill : FS.Rest → Quantum.Track.Seed → OuterAir.Paired.Answers :=
fun u c => FS.lanes.symm (c, u)
-/
#guard_msgs (whitespace := lax) in
#print FS.fill

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.success : {W : Type} →
  OuterAir.FirstFold.Setup →
    (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) → (W → ByteArray) → (W → Hash → Prop) → W → Hash → Prop :=
fun {W} s context frame extra w H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run H (program s context (frame w)) = true ∧ extra w H
-/
#guard_msgs (whitespace := lax) in
#print FS.success

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.selectKey : {W : Type} →
  (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) → (W → ByteArray) → FS.Front → FS.Memory W → FS.Address :=
fun {W} context frame H w => FS.choose context H (frame (Qrom.Reprogram.Indexed.read w))
-/
#guard_msgs (whitespace := lax) in
#print FS.selectKey

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.predicate : {W : Type} →
  OuterAir.FirstFold.Setup →
    (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
      (W → ByteArray) → (W → Hash → Prop) → FS.Front → FS.Memory W → FS.Table → Prop :=
fun {W} s context frame extra H => Qrom.Reprogram.Indexed.event (FS.success s context frame extra) H
-/
#guard_msgs (whitespace := lax) in
#print FS.predicate

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.result : {W : Type} →
  (W → ByteArray) → Bool → Quantum.Track.Seed → FS.Register W → FS.Reply :=
fun {W} frame other x t => FS.reply (frame (Qrom.Reprogram.Indexed.read t.2.2)) other
-/
#guard_msgs (whitespace := lax) in
#print FS.result

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.continuation : {W : Type} →
  [inst : Fintype W] →
    Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W →
      ℕ → FS.Front → Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W) :=
fun {W} [Fintype W] A Q H =>
  Qrom.Reprogram.Indexed.simulator A Qrom.xor FS.start FS.initial Cryptix.CertiBlake2b.Digest64.zero Q H
-/
#guard_msgs (whitespace := lax) in
#print FS.continuation

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.measured : {W : Type} →
  OuterAir.FirstFold.Setup →
    (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
      (W → ByteArray) →
        (W → Hash → Prop) → [inst : Fintype W] → Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W → ℕ → ℝ :=
fun {W} s context frame extra [Fintype W] A Q =>
  Cryptix.CertiFRI.Oracle.Program.avg fun H =>
    Qrom.Reprogram.game (FS.continuation A Q H) FS.operation (Qrom.Reprogram.Indexed.calls Q)
      (FS.selectKey context frame H) (FS.predicate s context frame extra H)
-/
#guard_msgs (whitespace := lax) in
#print FS.measured

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.weight : {W : Type} →
  [inst : Fintype W] →
    (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
      (W → ByteArray) →
        Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W) →
          (Q : ℕ) → FS.Front → FS.Table → Qrom.Reprogram.Slot Q → FS.Address → ℝ :=
fun {W} [Fintype W] context frame V Q H G slot x =>
  Qrom.Reprogram.mass V FS.operation Q (FS.selectKey context frame H) G slot x
-/
#guard_msgs (whitespace := lax) in
#print FS.weight

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.startState : {W : Type} →
  [inst : Fintype W] →
    (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
      (W → ByteArray) →
        Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W) →
          (Q : ℕ) → FS.Front → FS.Table → Qrom.Reprogram.Slot Q → FS.Address → Quantum.State (FS.Register W) :=
fun {W} [Fintype W] context frame V Q H G slot x =>
  Qrom.Reprogram.normalized V FS.operation Q (FS.selectKey context frame H) G slot x
-/
#guard_msgs (whitespace := lax) in
#print FS.startState

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.responder : {W : Type} →
  [inst : Fintype W] →
    (W → ByteArray) →
      Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W) →
        (Q : ℕ) →
          FS.Table →
            Qrom.Reprogram.Slot Q →
              FS.Address → FS.Rest → Quantum.Strategy (FS.Register W) Quantum.Track.Seed FS.Reply :=
fun {W} [Fintype W] frame V Q G slot x u =>
  Qrom.Reprogram.strategy V FS.operation Q G slot x (FS.fill u) (FS.result frame false)
-/
#guard_msgs (whitespace := lax) in
#print FS.responder

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.shot : {W : Type} →
  [inst : Fintype W] →
    OuterAir.FirstFold.Setup →
      (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
        (W → ByteArray) →
          Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W) →
            (Q : ℕ) → FS.Front → FS.Table → Qrom.Reprogram.Slot Q → FS.Address → FS.Rest → ℝ :=
fun {W} [Fintype W] s context frame V Q H G slot x u =>
  Quantum.Track.Adaptive.oneShot s x.2 (FS.responder frame V Q G slot x u) (FS.startState context frame V Q H G slot x)
-/
#guard_msgs (whitespace := lax) in
#print FS.shot

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.observed : {W : Type} →
  [inst : Fintype W] →
    OuterAir.FirstFold.Setup →
      (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
        (W → ByteArray) →
          (W → Hash → Prop) →
            Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W) →
              (Q : ℕ) → FS.Front → FS.Table → Qrom.Reprogram.Slot Q → FS.Address → OuterAir.Paired.Answers → ℝ :=
fun {W} [Fintype W] s context frame extra V Q H G slot x h =>
  Cryptix.CertiFRI.Qrom.measProb
    (Qrom.Reprogram.accept (FS.selectKey context frame H) (FS.predicate s context frame extra H) x
      (Function.update G x h))
    (Qrom.Reprogram.trial V FS.operation Q G x h slot)
-/
#guard_msgs (whitespace := lax) in
#print FS.observed

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.shotStat : {W : Type} →
  [inst : Fintype W] → OuterAir.FirstFold.Setup → FS.Statistic W :=
fun {W} [Fintype W] s x => Quantum.Track.Adaptive.oneShot s x.2
-/
#guard_msgs (whitespace := lax) in
#print FS.shotStat

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.atSlot : {W : Type} →
  [inst : Fintype W] →
    (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
      (W → ByteArray) →
        Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W) →
          (n : ℕ) → FS.Front → FS.Table → Qrom.Reprogram.Slot n → FS.Statistic W → ℝ :=
fun {W} [Fintype W] context frame V n H G slot f =>
  ∑ x,
    FS.weight context frame V n H G slot x *
      Cryptix.CertiFRI.Oracle.Program.avg fun u =>
        f x (FS.responder frame V n G slot x (FS.embed u)) (FS.startState context frame V n H G slot x)
-/
#guard_msgs (whitespace := lax) in
#print FS.atSlot

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.mean : {W : Type} →
  [inst : Fintype W] →
    (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
      (W → ByteArray) → Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W → ℕ → FS.Statistic W → ℝ :=
fun {W} [Fintype W] context frame A Q f =>
  Cryptix.CertiFRI.Oracle.Program.avg fun H =>
    Cryptix.CertiFRI.Oracle.Program.avg fun G =>
      Cryptix.CertiFRI.Oracle.Program.avg fun slot =>
        FS.atSlot context frame (FS.continuation A Q H) (Qrom.Reprogram.Indexed.calls Q) H G slot f
-/
#guard_msgs (whitespace := lax) in
#print FS.mean

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.loss : ℕ → ℝ :=
fun Q => ↑(8 * Q + 1) ^ 2 / 2 ^ 18
-/
#guard_msgs (whitespace := lax) in
#print FS.loss

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.openStat : {W : Type} →
  [inst : Fintype W] → OuterAir.FirstFold.Setup → FS.Statistic W :=
fun {W} [Fintype W] s x => Quantum.Track.Adaptive.opens s x.2
-/
#guard_msgs (whitespace := lax) in
#print FS.openStat

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.readStat : {W : Type} →
  [inst : Fintype W] → OuterAir.FirstFold.Setup → FS.Statistic W :=
fun {W} [Fintype W] s x => Quantum.Track.Adaptive.advantage s x.2
-/
#guard_msgs (whitespace := lax) in
#print FS.readStat

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.digitStat : {W : Type} →
  [inst : Fintype W] → OuterAir.FirstFold.Setup → FS.Statistic W :=
fun {W} [Fintype W] s x => Quantum.Track.Adaptive.recode s x.2
-/
#guard_msgs (whitespace := lax) in
#print FS.digitStat

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Public.FS.matrixStat : {W : Type} →
  [inst : Fintype W] → OuterAir.FirstFold.Setup → FS.Statistic W :=
fun {W} [Fintype W] s x => Quantum.Track.Adaptive.matrix s x.2
-/
#guard_msgs (whitespace := lax) in
#print FS.matrixStat

/--
info: @Qrom.Reprogram.ask_unitary : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (op : Y → Equiv.Perm Y) (H : X → Y), Cryptix.CertiFRI.Qrom.IsUnitary (Qrom.Reprogram.ask op H)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.ask_unitary

/--
info: @Qrom.Reprogram.before_step : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (H : X → Y) (j : ℕ),
  Qrom.Reprogram.before A op H (j + 1) = Qrom.Reprogram.ask op H (A.step j (Qrom.Reprogram.before A op H j))
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.before_step

/--
info: @Qrom.Reprogram.finish_unitary : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (G : X → Y) (i r : ℕ),
  Cryptix.CertiFRI.Qrom.IsUnitary (Qrom.Reprogram.finish A op G i r)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.finish_unitary

/--
info: @Qrom.Reprogram.full : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (G : X → Y) (i r : ℕ),
  Qrom.Reprogram.finish A op G i r (Qrom.Reprogram.before A op G i) =
    A.step (i + r) (Qrom.Reprogram.before A op G (i + r))
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.full

/--
info: @Qrom.Reprogram.exchange : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) [inst_3 : DecidableEq X] (H : X → Y) (x : X) (y : Y) (j r : ℕ),
  have G := Function.update H x y;
  Qrom.Reprogram.finish A op G j (r + 1) (Qrom.Reprogram.before A op H j) =
    Qrom.Reprogram.finish A op G (j + 1) r (Qrom.Reprogram.before A op H (j + 1)) +
      (Qrom.Reprogram.branch A op H G x j r true - Qrom.Reprogram.branch A op H G x j r false)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.exchange

/--
info: @Qrom.Reprogram.triangle : ∀ {Z : Type} [inst : Fintype Z] (P : Z → Prop) [inst_1 : DecidablePred P]
  (a b c : Cryptix.CertiFRI.Qrom.QState Z),
  Qrom.Reprogram.amplitude P (a + (b - c)) ≤
    Qrom.Reprogram.amplitude P a + (Qrom.Reprogram.amplitude P b + Qrom.Reprogram.amplitude P c)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.triangle

/--
info: @Qrom.Reprogram.squared : ∀ {Z : Type} [inst : Fintype Z] (P : Z → Prop) [inst_1 : DecidablePred P] {I : Type}
  [inst_2 : Fintype I] (s : Cryptix.CertiFRI.Qrom.QState Z) (f : I → Cryptix.CertiFRI.Qrom.QState Z),
  Qrom.Reprogram.amplitude P s ≤ ∑ i, Qrom.Reprogram.amplitude P (f i) →
    Cryptix.CertiFRI.Qrom.measProb P s ≤ ↑(Fintype.card I) * ∑ i, Cryptix.CertiFRI.Qrom.measProb P (f i)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.squared

/--
info: @Qrom.Reprogram.telescope : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : DecidableEq X] (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (H : X → Y) (x : X) (y : Y)
  (event : Qrom.Reprogram.Space X Y W → Prop) [inst_4 : DecidablePred event] (i n : ℕ),
  Qrom.Reprogram.amplitude event
      (Qrom.Reprogram.finish A op (Function.update H x y) i n (Qrom.Reprogram.before A op H i)) ≤
    Qrom.Reprogram.amplitude event (A.step (i + n) (Qrom.Reprogram.before A op H (i + n))) +
      ∑ j ∈ Finset.range n, Qrom.Reprogram.pair A op H x y event (i + n) (i + j)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.telescope

/--
info: @Qrom.Reprogram.slots : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : DecidableEq X] (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (H : X → Y) (x : X) (y : Y)
  (event : Qrom.Reprogram.Space X Y W → Prop) [inst_4 : DecidablePred event] (Q : ℕ),
  Qrom.Reprogram.amplitude event (A.step Q (Qrom.Reprogram.before A op (Function.update H x y) Q)) ≤
    ∑ slot, Qrom.Reprogram.amplitude event (Qrom.Reprogram.trial A op Q H x y slot)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.slots

/--
info: Qrom.Reprogram.slot_count : ∀ (Q : ℕ), Fintype.card (Qrom.Reprogram.Slot Q) = 2 * Q + 1
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.slot_count

/--
info: @Qrom.Reprogram.pointwise : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : DecidableEq X] (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (H : X → Y) (x : X) (y : Y)
  (event : Qrom.Reprogram.Space X Y W → Prop) [inst_4 : DecidablePred event] (Q : ℕ),
  Cryptix.CertiFRI.Qrom.measProb event (A.step Q (Qrom.Reprogram.before A op (Function.update H x y) Q)) ≤
    ↑(2 * Q + 1) * ∑ slot, Cryptix.CertiFRI.Qrom.measProb event (Qrom.Reprogram.trial A op Q H x y slot)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.pointwise

/--
info: @Qrom.Reprogram.probability_eq : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y]
  [Nonempty Y] [inst_4 : Fintype W] (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X)
  (P : W → (X → Y) → Prop),
  Qrom.probability A op Q P =
    Cryptix.CertiFRI.Oracle.Program.avg fun H =>
      Cryptix.CertiFRI.Oracle.Program.avg fun y =>
        ∑ x,
          Cryptix.CertiFRI.Qrom.measProb (Qrom.Reprogram.accept key P x (Function.update H x y))
            (A.step Q (Qrom.Reprogram.before A op (Function.update H x y) Q))
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.probability_eq

/--
info: @Qrom.Reprogram.fixed_bound : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X) (P : W → (X → Y) → Prop)
  (H : X → Y) (y : Y),
  ∑ x,
      Cryptix.CertiFRI.Qrom.measProb (Qrom.Reprogram.accept key P x (Function.update H x y))
        (A.step Q (Qrom.Reprogram.before A op (Function.update H x y) Q)) ≤
    ↑(2 * Q + 1) ^ 2 * Cryptix.CertiFRI.Oracle.Program.avg (Qrom.Reprogram.outcome A op Q key P H y)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.fixed_bound

/--
info: @Qrom.Reprogram.bound : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y] [Nonempty Y]
  [inst_4 : Fintype W] (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X) (P : W → (X → Y) → Prop),
  Qrom.probability A op Q P ≤ ↑(2 * Q + 1) ^ 2 * Qrom.Reprogram.game A op Q key P
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.bound

/--
info: @Qrom.Reprogram.before_unit : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (H : X → Y) (i : ℕ),
  Cryptix.CertiFRI.Qrom.IsUnitState (A.step i (Qrom.Reprogram.before A op H i))
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.before_unit

/--
info: @Qrom.Reprogram.total : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X) (H : X → Y)
  (slot : Qrom.Reprogram.Slot Q), ∑ x, Qrom.Reprogram.mass A op Q key H slot x = 1
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.total

/--
info: @Qrom.Reprogram.no_postselection : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X) (P : W → (X → Y) → Prop)
  (H : X → Y) (y : Y) (slot : Qrom.Reprogram.Slot Q) (x : X),
  Cryptix.CertiFRI.Qrom.measProb (Qrom.Reprogram.accept key P x (Function.update H x y))
      (Qrom.Reprogram.trial A op Q H x y slot) ≤
    Qrom.Reprogram.mass A op Q key H slot x
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.no_postselection

/--
info: @Qrom.Reprogram.outcome_bounds : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X) (P : W → (X → Y) → Prop)
  (H : X → Y) (y : Y) (slot : Qrom.Reprogram.Slot Q),
  0 ≤ Qrom.Reprogram.outcome A op Q key P H y slot ∧ Qrom.Reprogram.outcome A op Q key P H y slot ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.outcome_bounds

/--
info: @Qrom.Reprogram.game_bounds : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (A : Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X) (P : W → (X → Y) → Prop)
  [Nonempty Y], 0 ≤ Qrom.Reprogram.game A op Q key P ∧ Qrom.Reprogram.game A op Q key P ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.game_bounds

/--
info: Qrom.Reprogram.calls_exact : ∀ (Q : ℕ) (slot : Qrom.Reprogram.Slot Q), Qrom.Reprogram.calls Q slot = Q
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.calls_exact

/--
info: @Qrom.Reprogram.Indexed.exact_probability : ∀ {L X Y W : Type} {k : ℕ} [inst : Fintype L] [inst_1 : Fintype X]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : DecidableEq Y]
  (A : Qrom.Prover (Qrom.Reprogram.Indexed.Domain L X k) Y W) (op : Y → Equiv.Perm Y) (l₀ : L) (t₀ : X × Fin k) (y₀ : Y)
  (Q : ℕ) [inst_5 : DecidableEq L] [inst_6 : DecidableEq X] (P : W → (Qrom.Reprogram.Indexed.Domain L X k → Y) → Prop),
  (∀ (u : Y), (op u) y₀ = u) →
    (∀ (u : Y), Function.Involutive ⇑(op u)) →
      Qrom.probability A op Q P =
        Cryptix.CertiFRI.Oracle.Program.avg fun H =>
          Qrom.probability (Qrom.Reprogram.Indexed.simulator A op l₀ t₀ y₀ Q H) (Qrom.VectorOracle.operation op)
            (Qrom.Reprogram.Indexed.calls Q) (Qrom.Reprogram.Indexed.event P H)
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.Indexed.exact_probability

/--
info: @Qrom.Reprogram.Indexed.bound : ∀ {L X Y W : Type} {k : ℕ} [inst : Fintype L] [inst_1 : Fintype X] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] [inst_4 : DecidableEq Y] (A : Qrom.Prover (Qrom.Reprogram.Indexed.Domain L X k) Y W)
  (op : Y → Equiv.Perm Y) (l₀ : L) (t₀ : X × Fin k) (y₀ : Y) (Q : ℕ) [inst_5 : DecidableEq L] [inst_6 : DecidableEq X]
  [Nonempty Y] (key : (L → Y) → W → X) (P : W → (Qrom.Reprogram.Indexed.Domain L X k → Y) → Prop),
  (∀ (u : Y), (op u) y₀ = u) →
    (∀ (u : Y), Function.Involutive ⇑(op u)) →
      Qrom.probability A op Q P ≤ ↑(8 * Q + 1) ^ 2 * Qrom.Reprogram.Indexed.experiment A op l₀ t₀ y₀ Q key P
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.Indexed.bound

/--
info: @Qrom.Reprogram.Indexed.normalized : ∀ {L X Y W : Type} {k : ℕ} [inst : Fintype L] [inst_1 : Fintype X]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : DecidableEq Y]
  (A : Qrom.Prover (Qrom.Reprogram.Indexed.Domain L X k) Y W) (op : Y → Equiv.Perm Y) (l₀ : L) (t₀ : X × Fin k) (y₀ : Y)
  (Q : ℕ) [inst_5 : DecidableEq L] [inst_6 : DecidableEq X] [Nonempty Y] (key : (L → Y) → W → X)
  (P : W → (Qrom.Reprogram.Indexed.Domain L X k → Y) → Prop),
  0 ≤ Qrom.Reprogram.Indexed.experiment A op l₀ t₀ y₀ Q key P ∧
    Qrom.Reprogram.Indexed.experiment A op l₀ t₀ y₀ Q key P ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Qrom.Reprogram.Indexed.normalized

/--
info: FS.seed_left : ∀ (h : OuterAir.Paired.Answers), Quantum.Track.sample (FS.seed h false) = OuterAir.Paired.left h
-/
#guard_msgs (whitespace := lax) in
#check @FS.seed_left

/--
info: FS.seed_right : ∀ (h : OuterAir.Paired.Answers), Quantum.Track.sample (FS.seed h true) = OuterAir.Paired.right h
-/
#guard_msgs (whitespace := lax) in
#check @FS.seed_right

/--
info: @FS.accepted : ∀ {s : OuterAir.FirstFold.Setup} {context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context}
  {bs : ByteArray} {H : FS.Front} {G : FS.Table},
  Cryptix.CertiFRI.Oracle.OracleComp.run (Qrom.Reprogram.Indexed.join H G) (program s context bs) = true →
    FS.passes s (FS.choose context H bs) (G (FS.choose context H bs)) bs
-/
#guard_msgs (whitespace := lax) in
#check @FS.accepted

/--
info: @FS.at_query : ∀ {s : OuterAir.FirstFold.Setup} {context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context}
  {bs : ByteArray} {H : FS.Front} {G : FS.Table} {x : FS.Address} {h : OuterAir.Paired.Answers},
  FS.choose context H bs = x →
    Cryptix.CertiFRI.Oracle.OracleComp.run (Qrom.Reprogram.Indexed.join H (Function.update G x h))
          (program s context bs) =
        true →
      FS.passes s x h bs
-/
#guard_msgs (whitespace := lax) in
#check @FS.at_query

/--
info: FS.first_lanes : ∀ (h : OuterAir.Paired.Answers), (FS.lanes h).1 = FS.seed h false
-/
#guard_msgs (whitespace := lax) in
#check @FS.first_lanes

/--
info: FS.seed_fill : ∀ (u : FS.Rest) (c : Quantum.Track.Seed), FS.seed (FS.fill u c) false = c
-/
#guard_msgs (whitespace := lax) in
#check @FS.seed_fill

/--
info: FS.lanes_average : ∀ (f : OuterAir.Paired.Answers → ℝ),
  Cryptix.CertiFRI.Oracle.Program.avg f =
    Cryptix.CertiFRI.Oracle.Program.avg fun u => Cryptix.CertiFRI.Oracle.Program.avg fun c => f (FS.fill u c)
-/
#guard_msgs (whitespace := lax) in
#check @FS.lanes_average

/--
info: FS.work_lane : ∀ (u : FS.Rest) (c : Quantum.Track.Seed), FS.fill u c 16 = u.2 8
-/
#guard_msgs (whitespace := lax) in
#check @FS.work_lane

/--
info: @FS.covers : ∀ {W : Type} (s : OuterAir.FirstFold.Setup) (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context)
  (frame : W → ByteArray) (extra : W → Hash → Prop) (H : FS.Front) (G : FS.Table) (x : FS.Address) (u : FS.Rest)
  (c : Quantum.Track.Seed) (t : FS.Register W),
  Qrom.Reprogram.accept (FS.selectKey context frame H) (FS.predicate s context frame extra H) x
      (Function.update G x (FS.fill u c)) t →
    OuterAir.Paired.work (u.2 8) = true ∧ Quantum.Track.Adaptive.check s x.2 c (FS.result frame false c t)
-/
#guard_msgs (whitespace := lax) in
#check @FS.covers

/--
info: @FS.reduction : ∀ {W : Type} (s : OuterAir.FirstFold.Setup) (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context)
  (frame : W → ByteArray) (extra : W → Hash → Prop) [inst : Fintype W]
  (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Qrom.probability A Qrom.xor Q (FS.success s context frame extra) ≤
    ↑(8 * Q + 1) ^ 2 * FS.measured s context frame extra A Q
-/
#guard_msgs (whitespace := lax) in
#check @FS.reduction

/--
info: @FS.mass_bounds : ∀ {W : Type} (s : OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (frame : W → ByteArray) (extra : W → Hash → Prop)
  [inst : Fintype W] (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  0 ≤ FS.measured s context frame extra A Q ∧ FS.measured s context frame extra A Q ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @FS.mass_bounds

/--
info: @FS.seeded : ∀ {W : Type} [inst : Fintype W] (s : OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (frame : W → ByteArray) (extra : W → Hash → Prop)
  (V : Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W)) (Q : ℕ) (H : FS.Front) (G : FS.Table)
  (slot : Qrom.Reprogram.Slot Q) (x : FS.Address) (u : FS.Rest) (c : Quantum.Track.Seed),
  FS.observed s context frame extra V Q H G slot x (FS.fill u c) ≤
    FS.weight context frame V Q H G slot x *
      ‖(FS.responder frame V Q G slot x u).accept (Quantum.Track.Adaptive.check s x.2) c
            (FS.startState context frame V Q H G slot x)‖ ^
        2
-/
#guard_msgs (whitespace := lax) in
#check @FS.seeded

/--
info: @FS.unpaid : ∀ {W : Type} [inst : Fintype W] (s : OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (frame : W → ByteArray) (extra : W → Hash → Prop)
  (V : Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W)) (Q : ℕ) (H : FS.Front) (G : FS.Table)
  (slot : Qrom.Reprogram.Slot Q) (x : FS.Address) (u : FS.Rest),
  OuterAir.Paired.work (u.2 8) ≠ true →
    ∀ (c : Quantum.Track.Seed), FS.observed s context frame extra V Q H G slot x (FS.fill u c) = 0
-/
#guard_msgs (whitespace := lax) in
#check @FS.unpaid

/--
info: @FS.gate : ∀ {W : Type} [inst : Fintype W] (s : OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (frame : W → ByteArray) (extra : W → Hash → Prop)
  (V : Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W)) (Q : ℕ) (H : FS.Front) (G : FS.Table)
  (slot : Qrom.Reprogram.Slot Q) (x : FS.Address) (u : FS.Rest),
  (Cryptix.CertiFRI.Oracle.Program.avg fun c => FS.observed s context frame extra V Q H G slot x (FS.fill u c)) ≤
    if OuterAir.Paired.work (u.2 8) = true then
      FS.weight context frame V Q H G slot x * FS.shot s context frame V Q H G slot x u
    else 0
-/
#guard_msgs (whitespace := lax) in
#check @FS.gate

/--
info: @FS.paid_bound : ∀ {W : Type} [inst : Fintype W] (s : OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (frame : W → ByteArray) (extra : W → Hash → Prop)
  (V : Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W)) (Q : ℕ) (H : FS.Front) (G : FS.Table)
  (slot : Qrom.Reprogram.Slot Q) (x : FS.Address),
  Cryptix.CertiFRI.Oracle.Program.avg (FS.observed s context frame extra V Q H G slot x) ≤
    1 / 2 ^ 18 *
      (FS.weight context frame V Q H G slot x *
        Cryptix.CertiFRI.Oracle.Program.avg fun u => FS.shot s context frame V Q H G slot x (FS.embed u))
-/
#guard_msgs (whitespace := lax) in
#check @FS.paid_bound

/--
info: @FS.slot_bound : ∀ {W : Type} [inst : Fintype W] (s : OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (frame : W → ByteArray) (extra : W → Hash → Prop)
  (V : Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W)) (n : ℕ) (H : FS.Front) (G : FS.Table)
  (slot : Qrom.Reprogram.Slot n),
  (Cryptix.CertiFRI.Oracle.Program.avg fun h =>
      Qrom.Reprogram.outcome V FS.operation n (FS.selectKey context frame H) (FS.predicate s context frame extra H) G h
        slot) ≤
    1 / 2 ^ 18 * FS.atSlot context frame V n H G slot (FS.shotStat s)
-/
#guard_msgs (whitespace := lax) in
#check @FS.slot_bound

/--
info: @FS.measured_bound : ∀ {W : Type} [inst : Fintype W] (s : OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (frame : W → ByteArray) (extra : W → Hash → Prop)
  (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  FS.measured s context frame extra A Q ≤ 1 / 2 ^ 18 * FS.mean context frame A Q (FS.shotStat s)
-/
#guard_msgs (whitespace := lax) in
#check @FS.measured_bound

/--
info: @FS.one_shot : ∀ {W : Type} [inst : Fintype W] (s : OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (frame : W → ByteArray) (extra : W → Hash → Prop)
  (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Qrom.probability A Qrom.xor Q (FS.success s context frame extra) ≤
    FS.loss Q * FS.mean context frame A Q (FS.shotStat s)
-/
#guard_msgs (whitespace := lax) in
#check @FS.one_shot

/--
info: @FS.weight_nonneg : ∀ {W : Type} [inst : Fintype W] (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context)
  (frame : W → ByteArray) (V : Qrom.Prover FS.Address OuterAir.Paired.Answers (FS.Memory W)) (n : ℕ) (H : FS.Front)
  (G : FS.Table) (slot : Qrom.Reprogram.Slot n) (x : FS.Address), 0 ≤ FS.weight context frame V n H G slot x
-/
#guard_msgs (whitespace := lax) in
#check @FS.weight_nonneg

/--
info: @FS.mean_mono : ∀ {W : Type} [inst : Fintype W] (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context)
  (frame : W → ByteArray) (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (f g : FS.Statistic W),
  (∀ (x : FS.Address) (U : Quantum.Strategy (FS.Register W) Quantum.Track.Seed FS.Reply)
      (ψ : Quantum.State (FS.Register W)), ‖ψ‖ ^ 2 = 1 → f x U ψ ≤ g x U ψ) →
    FS.mean context frame A Q f ≤ FS.mean context frame A Q g
-/
#guard_msgs (whitespace := lax) in
#check @FS.mean_mono

/--
info: @FS.mean_add : ∀ {W : Type} [inst : Fintype W] (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context)
  (frame : W → ByteArray) (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (f g : FS.Statistic W),
  (FS.mean context frame A Q fun x U ψ => f x U ψ + g x U ψ) = FS.mean context frame A Q f + FS.mean context frame A Q g
-/
#guard_msgs (whitespace := lax) in
#check @FS.mean_add

/--
info: @FS.mean_const : ∀ {W : Type} [inst : Fintype W] (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context)
  (frame : W → ByteArray) (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (a : ℝ),
  (FS.mean context frame A Q fun x x_1 x_2 => a) = a
-/
#guard_msgs (whitespace := lax) in
#check @FS.mean_const

/--
info: @FS.mean_scale : ∀ {W : Type} [inst : Fintype W] (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context)
  (frame : W → ByteArray) (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (f : FS.Statistic W) (a : ℝ),
  (FS.mean context frame A Q fun x U ψ => a * f x U ψ) = a * FS.mean context frame A Q f
-/
#guard_msgs (whitespace := lax) in
#check @FS.mean_scale

/--
info: @FS.mean_bounds : ∀ {W : Type} [inst : Fintype W] (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context)
  (frame : W → ByteArray) (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (f : FS.Statistic W),
  (∀ (x : FS.Address) (U : Quantum.Strategy (FS.Register W) Quantum.Track.Seed FS.Reply)
      (ψ : Quantum.State (FS.Register W)), ‖ψ‖ ^ 2 = 1 → 0 ≤ f x U ψ ∧ f x U ψ ≤ 1) →
    0 ≤ FS.mean context frame A Q f ∧ FS.mean context frame A Q f ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @FS.mean_bounds

/--
info: @FS.shot_bound : ∀ {W : Type} [inst : Fintype W] (s : OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (frame : W → ByteArray)
  (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  0 ≤ FS.mean context frame A Q (FS.shotStat s) ∧ FS.mean context frame A Q (FS.shotStat s) ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @FS.shot_bound

/--
info: @FS.extraction : ∀ {W : Type} [inst : Fintype W] (s : OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (frame : W → ByteArray)
  (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  36 * FS.mean context frame A Q (FS.shotStat s) ≤
    35 + FS.mean context frame A Q (FS.openStat s) + 8 * FS.mean context frame A Q (FS.readStat s) +
        FS.mean context frame A Q (FS.digitStat s) +
      FS.mean context frame A Q (FS.matrixStat s)
-/
#guard_msgs (whitespace := lax) in
#check @FS.extraction

/--
info: @FS.fs_to_tape : ∀ {W : Type} [inst : Fintype W] (s : OuterAir.FirstFold.Setup)
  (context : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (frame : W → ByteArray) (extra : W → Hash → Prop)
  (A : Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  36 * Qrom.probability A Qrom.xor Q (FS.success s context frame extra) ≤
    FS.loss Q *
      (35 + FS.mean context frame A Q (FS.openStat s) + 8 * FS.mean context frame A Q (FS.readStat s) +
          FS.mean context frame A Q (FS.digitStat s) +
        FS.mean context frame A Q (FS.matrixStat s))
-/
#guard_msgs (whitespace := lax) in
#check @FS.fs_to_tape

/--
info: FS.high_success_only : ∀ (Q : ℕ), 65 ≤ Q → 36 < FS.loss Q * 35
-/
#guard_msgs (whitespace := lax) in
#check @FS.high_success_only

/--
info: FS.exact_cutoff : ∀ (Q : ℕ), 36 < FS.loss Q * 35 ↔ 65 ≤ Q
-/
#guard_msgs (whitespace := lax) in
#check @FS.exact_cutoff

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.ask_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.ask_unitary

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.before_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.before_step

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.finish_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.finish_unitary

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.full

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.exchange

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.triangle

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.squared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.squared

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.telescope

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.slots

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.slot_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.slot_count

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.pointwise

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.probability_eq

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.fixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.fixed_bound

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.bound

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.before_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.before_unit

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.total

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.no_postselection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.no_postselection

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.outcome_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.outcome_bounds

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.game_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.game_bounds

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.calls_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.calls_exact

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.Indexed.exact_probability' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.Indexed.exact_probability

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.Indexed.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.Indexed.bound

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.Indexed.normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Qrom.Reprogram.Indexed.normalized

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.seed_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.seed_left

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.seed_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.seed_right

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.accepted

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.at_query' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.at_query

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.first_lanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.first_lanes

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.seed_fill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.seed_fill

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.lanes_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.lanes_average

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.work_lane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.work_lane

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.covers

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.mass_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.mass_bounds

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.seeded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.seeded

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.unpaid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.unpaid

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.gate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.gate

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.paid_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.paid_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.slot_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.slot_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.measured_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.measured_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.one_shot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.one_shot

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.weight_nonneg

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.mean_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.mean_mono

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.mean_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.mean_add

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.mean_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.mean_const

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.mean_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.mean_scale

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.mean_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.mean_bounds

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.shot_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.shot_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.extraction

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.fs_to_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.fs_to_tape

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.high_success_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.high_success_only

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Public.FS.exact_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FS.exact_cutoff
