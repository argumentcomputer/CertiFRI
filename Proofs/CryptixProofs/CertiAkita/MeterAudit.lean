import CryptixProofs.CertiAkita.MeterMatrixFormat

/-!
# Metered matrix experiment

The finite circuit, deterministic packet and recorded processor all
use explicit instruction sets. These checks pin their costs, events and
conditional reductions. The format, implementation and computational
limit remain explicit inputs.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.OuterAir.Paired.Pinned
  Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle Cryptix.CertiBlake2b

/--
info: inductive Cryptix.CertiAkita.Meter.Gate : Type → Type
number of parameters: 1
constructors:
Cryptix.CertiAkita.Meter.Gate.swap : {S : Type} → S → S → Meter.Gate S
Cryptix.CertiAkita.Meter.Gate.mix : {S : Type} → (a b : S) → a ≠ b → Meter.Gate S
Cryptix.CertiAkita.Meter.Gate.phase : {S : Type} → S → Bool → Meter.Gate S
-/
#guard_msgs (whitespace := lax) in
#print Meter.Gate

/--
info: def Cryptix.CertiAkita.Meter.Gate.hadamard : {S : Type} → S → S → QState S → S → ℂ :=
fun {S} a b ψ s => if s = a then (ψ a + ψ b) / ↑√2 else if s = b then (ψ a - ψ b) / ↑√2 else ψ s
-/
#guard_msgs (whitespace := lax) in
#print Meter.Gate.hadamard

/--
info: def Cryptix.CertiAkita.Meter.Gate.turn : Bool → ℂ :=
fun adjoint => if adjoint = true then -Complex.I else Complex.I
-/
#guard_msgs (whitespace := lax) in
#print Meter.Gate.turn

/--
info: def Cryptix.CertiAkita.Meter.Gate.run : {S : Type} → Meter.Gate S → QState S → QState S :=
fun {S} x =>
  match (motive := Meter.Gate S → QState S → QState S) x with
  | Meter.Gate.swap a b => permUnitary (Equiv.swap a b)
  | Meter.Gate.mix a b ne => Meter.Gate.hadamard a b
  | Meter.Gate.phase a d => fun ψ s => if s = a then Meter.Gate.turn d * ψ s else ψ s
-/
#guard_msgs (whitespace := lax) in
#print Meter.Gate.run

/--
info: def Cryptix.CertiAkita.Meter.Gate.inverse : {S : Type} → Meter.Gate S → Meter.Gate S :=
fun {S} x =>
  match x with
  | Meter.Gate.swap a b => Meter.Gate.swap a b
  | Meter.Gate.mix a b ne => Meter.Gate.mix a b ne
  | Meter.Gate.phase a d => Meter.Gate.phase a !d
-/
#guard_msgs (whitespace := lax) in
#print Meter.Gate.inverse

/--
info: def Cryptix.CertiAkita.Meter.Block.run : {S : Type} → List (Meter.Gate S) → QState S → QState S :=
fun {S} gs ψ => List.foldl (fun state g => g.run state) ψ gs
-/
#guard_msgs (whitespace := lax) in
#print Meter.Block.run

/--
info: def Cryptix.CertiAkita.Meter.Block.inverse : {S : Type} → List (Meter.Gate S) → List (Meter.Gate S) :=
fun {S} gs => List.map Meter.Gate.inverse gs.reverse
-/
#guard_msgs (whitespace := lax) in
#print Meter.Block.inverse

/--
info: structure Cryptix.CertiAkita.Meter.Cost : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.Meter.Cost.time : ℕ
  Cryptix.CertiAkita.Meter.Cost.width : ℕ
  Cryptix.CertiAkita.Meter.Cost.calls : ℕ
constructor:
  Cryptix.CertiAkita.Meter.Cost.mk (time width calls : ℕ) : Meter.Cost
-/
#guard_msgs (whitespace := lax) in
#print Meter.Cost

/--
info: def Cryptix.CertiAkita.Meter.Cost.seq : Meter.Cost → Meter.Cost → Meter.Cost :=
fun a b => { time := a.time + b.time, width := max a.width b.width, calls := a.calls + b.calls }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Cost.seq

/--
info: def Cryptix.CertiAkita.Meter.Cost.Fits : Meter.Cost → Meter.Cost → Prop :=
fun a cap => a.time ≤ cap.time ∧ a.width ≤ cap.width ∧ a.calls ≤ cap.calls
-/
#guard_msgs (whitespace := lax) in
#print Meter.Cost.Fits

/--
info: def Cryptix.CertiAkita.Meter.bits : (S : Type) → [Fintype S] → ℕ :=
fun S [Fintype S] => Nat.clog 2 (Fintype.card S)
-/
#guard_msgs (whitespace := lax) in
#print Meter.bits

/--
info: inductive Cryptix.CertiAkita.Meter.Step : Type → Type → Type → Type
number of parameters: 3
constructors:
Cryptix.CertiAkita.Meter.Step.gate : {X Y W : Type} → Meter.Gate (X × Y × W) → Meter.Step X Y W
Cryptix.CertiAkita.Meter.Step.call : {X Y W : Type} → Meter.Step X Y W
-/
#guard_msgs (whitespace := lax) in
#print Meter.Step

/--
info: def Cryptix.CertiAkita.Meter.Step.calls : {X Y W : Type} → List (Meter.Step X Y W) → ℕ :=
fun {X Y W} ops =>
  List.countP
    (fun op =>
      match op with
      | Meter.Step.gate g => false
      | Meter.Step.call => true)
    ops
-/
#guard_msgs (whitespace := lax) in
#print Meter.Step.calls

/--
info: def Cryptix.CertiAkita.Meter.Step.gates : {X Y W : Type} → List (Meter.Gate (X × Y × W)) → List (Meter.Step X Y W) :=
fun {X Y W} gs => List.map Meter.Step.gate gs
-/
#guard_msgs (whitespace := lax) in
#print Meter.Step.gates

/--
info: def Cryptix.CertiAkita.Meter.Step.run : {X Y W : Type} →
  (Y → Equiv.Perm Y) → (X → Y) → Meter.Step X Y W → QState (X × Y × W) → QState (X × Y × W) :=
fun {X Y W} op H x =>
  match (motive := Meter.Step X Y W → QState (X × Y × W) → QState (X × Y × W)) x with
  | Meter.Step.gate g => g.run
  | Meter.Step.call => permUnitary (stdOraclePerm op H)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Step.run

/--
info: def Cryptix.CertiAkita.Meter.Step.undo : {X Y W : Type} →
  (Y → Equiv.Perm Y) → (X → Y) → Meter.Step X Y W → QState (X × Y × W) → QState (X × Y × W) :=
fun {X Y W} op H x =>
  match (motive := Meter.Step X Y W → QState (X × Y × W) → QState (X × Y × W)) x with
  | Meter.Step.gate g => g.inverse.run
  | Meter.Step.call => permUnitary (Equiv.symm (stdOraclePerm op H))
-/
#guard_msgs (whitespace := lax) in
#print Meter.Step.undo

/--
info: def Cryptix.CertiAkita.Meter.Step.exec : {X Y W : Type} →
  (Y → Equiv.Perm Y) → (X → Y) → List (Meter.Step X Y W) → QState (X × Y × W) → QState (X × Y × W) :=
fun {X Y W} op H ops ψ => List.foldl (fun state s => Meter.Step.run op H s state) ψ ops
-/
#guard_msgs (whitespace := lax) in
#print Meter.Step.exec

/--
info: structure Cryptix.CertiAkita.Meter.Circuit (X Y W : Type) : Type
number of parameters: 3
fields:
  Cryptix.CertiAkita.Meter.Circuit.initial : X × Y × W
  Cryptix.CertiAkita.Meter.Circuit.calls : ℕ
  Cryptix.CertiAkita.Meter.Circuit.blocks : Fin (self.calls + 1) → List (Meter.Gate (X × Y × W))
constructor:
  Cryptix.CertiAkita.Meter.Circuit.mk {X Y W : Type} (initial : X × Y × W) (calls : ℕ)
    (blocks : Fin (calls + 1) → List (Meter.Gate (X × Y × W))) : Meter.Circuit X Y W
-/
#guard_msgs (whitespace := lax) in
#print Meter.Circuit

/--
info: def Cryptix.CertiAkita.Meter.Circuit.block : {X Y W : Type} → Meter.Circuit X Y W → ℕ → List (Meter.Gate (X × Y × W)) :=
fun {X Y W} A n => if h : n < A.calls + 1 then A.blocks ⟨n, h⟩ else []
-/
#guard_msgs (whitespace := lax) in
#print Meter.Circuit.block

/--
info: def Cryptix.CertiAkita.Meter.Circuit.partialTape : {X Y W : Type} → Meter.Circuit X Y W → ℕ → List (Meter.Step X Y W) :=
fun {X Y W} A x => Nat.brecOn x (Meter.Circuit.partialTape._f A)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Circuit.partialTape

/--
info: def Cryptix.CertiAkita.Meter.Circuit.tape : {X Y W : Type} → Meter.Circuit X Y W → List (Meter.Step X Y W) :=
fun {X Y W} A => A.partialTape A.calls ++ Meter.Step.gates (A.block A.calls)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Circuit.tape

/--
info: def Cryptix.CertiAkita.Meter.Circuit.init : {X Y W : Type} → Meter.Circuit X Y W → QState (X × Y × W) :=
fun {X Y W} A s => if s = A.initial then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Meter.Circuit.init

/--
info: def Cryptix.CertiAkita.Meter.Circuit.cost : {X Y W : Type} →
  Meter.Circuit X Y W → [Fintype X] → [Fintype Y] → [Fintype W] → Meter.Cost :=
fun {X Y W} A [Fintype X] [Fintype Y] [Fintype W] =>
  have width := Meter.bits X + Meter.bits Y + Meter.bits W;
  { time := width + A.tape.length + Meter.bits W, width := width, calls := A.calls }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Circuit.cost

/--
info: def Cryptix.CertiAkita.Meter.Circuit.prover : {X Y W : Type} →
  Meter.Circuit X Y W → [inst : Fintype X] → [inst_1 : Fintype Y] → [inst_2 : Fintype W] → Qrom.Prover X Y W :=
fun {X Y W} A [Fintype X] [Fintype Y] [Fintype W] =>
  { init := A.init, norm := ⋯, step := fun n => Meter.Block.run (A.block n), unitary := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Circuit.prover

/--
info: def Cryptix.CertiAkita.Meter.Circuit.probability : {X Y W : Type} →
  Meter.Circuit X Y W →
    [Fintype X] → [Fintype Y] → [Fintype W] → (Y → Equiv.Perm Y) → [DecidableEq X] → (W → (X → Y) → Prop) → ℝ :=
fun {X Y W} A [Fintype X] [Fintype Y] [Fintype W] op [DecidableEq X] P => Qrom.probability A.prover op A.calls P
-/
#guard_msgs (whitespace := lax) in
#print Meter.Circuit.probability

/--
info: @[reducible] def Cryptix.CertiAkita.Meter.Word : ℕ → Type :=
fun n => Fin n → Bool
-/
#guard_msgs (whitespace := lax) in
#print Meter.Word

/--
info: structure Cryptix.CertiAkita.Meter.Output (α : Type) : Type
number of parameters: 1
fields:
  Cryptix.CertiAkita.Meter.Output.width : ℕ
  Cryptix.CertiAkita.Meter.Output.code : α → Option (Meter.Word self.width)
  Cryptix.CertiAkita.Meter.Output.unique : ∀ {a b : α} {v : Meter.Word self.width},
      self.code a = some v → self.code b = some v → a = b
constructor:
  Cryptix.CertiAkita.Meter.Output.mk {α : Type} (width : ℕ) (code : α → Option (Meter.Word width))
    (unique : ∀ {a b : α} {v : Meter.Word width}, code a = some v → code b = some v → a = b) : Meter.Output α
-/
#guard_msgs (whitespace := lax) in
#print Meter.Output

/--
info: structure Cryptix.CertiAkita.Meter.Format (X Y W α : Type) [Fintype X] [Fintype Y] [Fintype W] : Type
number of parameters: 7
fields:
  Cryptix.CertiAkita.Meter.Format.keyWidth : ℕ
  Cryptix.CertiAkita.Meter.Format.key : X ↪ Meter.Word self.keyWidth
  Cryptix.CertiAkita.Meter.Format.answer : Y ↪ Meter.Word (Meter.bits Y)
  Cryptix.CertiAkita.Meter.Format.work : W ↪ Meter.Word (Meter.bits W)
  Cryptix.CertiAkita.Meter.Format.result : Meter.Output α
constructor:
  Cryptix.CertiAkita.Meter.Format.mk {X Y W α : Type} [Fintype X] [Fintype Y] [Fintype W] (keyWidth : ℕ)
    (key : X ↪ Meter.Word keyWidth) (answer : Y ↪ Meter.Word (Meter.bits Y)) (work : W ↪ Meter.Word (Meter.bits W))
    (result : Meter.Output α) : Meter.Format X Y W α
-/
#guard_msgs (whitespace := lax) in
#print Meter.Format

/--
info: def Cryptix.CertiAkita.Meter.Circuit.portCost : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] → [inst_2 : Fintype W] → Meter.Circuit X Y W → Meter.Format X Y W α → Meter.Cost :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] A F =>
  have width := F.keyWidth + Meter.bits Y + Meter.bits W;
  { time := width + A.tape.length + Meter.bits W, width := width, calls := A.calls }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Circuit.portCost

/--
info: def Cryptix.CertiAkita.Meter.load : {n : ℕ} → {I : Type} → (I ↪ Fin n) → (I → Bool) → Meter.Word n → Meter.Word n :=
fun {n} {I} dst v s => Function.extend (⇑dst) v s
-/
#guard_msgs (whitespace := lax) in
#print Meter.load

/--
info: inductive Cryptix.CertiAkita.Meter.BitOp : ℕ → Type
number of parameters: 1
constructors:
Cryptix.CertiAkita.Meter.BitOp.lit : {n : ℕ} → Fin n → Bool → Meter.BitOp n
Cryptix.CertiAkita.Meter.BitOp.nand : {n : ℕ} → Fin n → Fin n → Fin n → Meter.BitOp n
-/
#guard_msgs (whitespace := lax) in
#print Meter.BitOp

/--
info: def Cryptix.CertiAkita.Meter.BitOp.step : {n : ℕ} → Meter.BitOp n → Meter.Word n → Meter.Word n :=
fun {n} x x_1 =>
  match x, x_1 with
  | Meter.BitOp.lit out b, s => Function.update s out b
  | Meter.BitOp.nand out l r, s => Function.update s out !(s l && s r)
-/
#guard_msgs (whitespace := lax) in
#print Meter.BitOp.step

/--
info: def Cryptix.CertiAkita.Meter.BitOp.run : {n : ℕ} → List (Meter.BitOp n) → Meter.Word n → Meter.Word n :=
fun {n} ops s => List.foldl (fun m op => op.step m) s ops
-/
#guard_msgs (whitespace := lax) in
#print Meter.BitOp.run

/--
info: def Cryptix.CertiAkita.Meter.Packet.bit : {k : ℕ} → ByteArray → Fin k × Fin 9 → Bool :=
fun {k} b p => if h : ↑p.1 < b.size then if ↑p.2 = 0 then true else b[↑p.1].toBitVec.getLsbD (↑p.2 - 1) else false
-/
#guard_msgs (whitespace := lax) in
#print Meter.Packet.bit

/--
info: @[reducible] def Cryptix.CertiAkita.Meter.Packet.Wires : ℕ → ℕ → Type :=
fun n k => Fin k × Fin 9 ↪ Fin n
-/
#guard_msgs (whitespace := lax) in
#print Meter.Packet.Wires

/--
info: def Cryptix.CertiAkita.Meter.Packet.Emits : {n k : ℕ} → Meter.Packet.Wires n k → Meter.Word n → ByteArray → Prop :=
fun {n k} out s b => b.size ≤ k ∧ ∀ (p : Fin k × Fin 9), s (out p) = Meter.Packet.bit b p
-/
#guard_msgs (whitespace := lax) in
#print Meter.Packet.Emits

/--
info: def Cryptix.CertiAkita.Meter.Packet.clean : {n k : ℕ} → Meter.Packet.Wires n k → Meter.Word n → Meter.Word n :=
fun {n k} out s => Meter.load out (s ∘ ⇑out) fun x => false
-/
#guard_msgs (whitespace := lax) in
#print Meter.Packet.clean

/--
info: inductive Cryptix.CertiAkita.Meter.Command : ℕ → Type
number of parameters: 1
constructors:
Cryptix.CertiAkita.Meter.Command.bit : {n : ℕ} → Meter.BitOp n → Meter.Command n
Cryptix.CertiAkita.Meter.Command.ask : {n : ℕ} → Fin n → Meter.Command n
-/
#guard_msgs (whitespace := lax) in
#print Meter.Command

/--
info: structure Cryptix.CertiAkita.Meter.Trail (X Y : Type) (n : ℕ) : Type
number of parameters: 3
fields:
  Cryptix.CertiAkita.Meter.Trail.memory : Meter.Word n
  Cryptix.CertiAkita.Meter.Trail.log : List (X × Y)
  Cryptix.CertiAkita.Meter.Trail.ticks : ℕ
constructor:
  Cryptix.CertiAkita.Meter.Trail.mk {X Y : Type} {n : ℕ} (memory : Meter.Word n) (log : List (X × Y)) (ticks : ℕ) :
    Meter.Trail X Y n
-/
#guard_msgs (whitespace := lax) in
#print Meter.Trail

/--
info: structure Cryptix.CertiAkita.Meter.Bus (keyWidth : ℕ) (Y : Type) [Fintype Y] (n : ℕ) : Type
number of parameters: 4
fields:
  Cryptix.CertiAkita.Meter.Bus.key : Fin keyWidth ↪ Fin n
  Cryptix.CertiAkita.Meter.Bus.answer : Fin (Meter.bits Y) ↪ Fin n
constructor:
  Cryptix.CertiAkita.Meter.Bus.mk {keyWidth : ℕ} {Y : Type} [Fintype Y] {n : ℕ} (key : Fin keyWidth ↪ Fin n)
    (answer : Fin (Meter.bits Y) ↪ Fin n) : Meter.Bus keyWidth Y n
-/
#guard_msgs (whitespace := lax) in
#print Meter.Bus

/--
info: def Cryptix.CertiAkita.Meter.Trail.join : {X Y : Type} →
  {n : ℕ} → Meter.Trail X Y n → Meter.Trail X Y n → Meter.Trail X Y n :=
fun {X Y} {n} a b => { memory := b.memory, log := a.log ++ b.log, ticks := a.ticks + b.ticks }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Trail.join

/--
info: def Cryptix.CertiAkita.Meter.logWidth : ℕ → (Y : Type) → [Fintype Y] → ℕ :=
fun keyWidth Y [Fintype Y] => 1 + keyWidth + Meter.bits Y
-/
#guard_msgs (whitespace := lax) in
#print Meter.logWidth

/--
info: def Cryptix.CertiAkita.Meter.ioTicks : ℕ → (Y : Type) → [Fintype Y] → ℕ :=
fun keyWidth Y [Fintype Y] => keyWidth + Meter.bits Y + Meter.logWidth keyWidth Y
-/
#guard_msgs (whitespace := lax) in
#print Meter.ioTicks

/--
info: def Cryptix.CertiAkita.Meter.Trail.before : {X Y : Type} →
  {n : ℕ} → [Fintype Y] → ℕ → Option (X × Y) → Meter.Trail X Y n → Meter.Trail X Y n :=
fun {X Y} {n} [Fintype Y] keyWidth entry t =>
  match entry with
  | none => { memory := t.memory, log := t.log, ticks := 1 + t.ticks }
  | some pair => { memory := t.memory, log := pair :: t.log, ticks := 1 + Meter.ioTicks keyWidth Y + t.ticks }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Trail.before

/--
info: def Cryptix.CertiAkita.Meter.Format.decode : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] → [inst_2 : Fintype W] → (F : Meter.Format X Y W α) → Meter.Word F.keyWidth → Option X :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] F v => if h : ∃ x, F.key x = v then some h.choose else none
-/
#guard_msgs (whitespace := lax) in
#print Meter.Format.decode

/--
info: def Cryptix.CertiAkita.Meter.Command.step : {X Y W α : Type} →
  {n : ℕ} →
    [inst : Fintype X] →
      [inst_1 : Fintype Y] →
        [inst_2 : Fintype W] →
          (F : Meter.Format X Y W α) →
            Meter.Bus F.keyWidth Y n →
              (X → Y) → Meter.Command n → Meter.Word n → Option (Meter.Word n × Option (X × Y)) :=
fun {X Y W α} {n} [Fintype X] [Fintype Y] [Fintype W] F io H x x_1 =>
  match x, x_1 with
  | Meter.Command.bit op, s => some (op.step s, none)
  | Meter.Command.ask enable, s =>
    if s enable = true then
      Option.map (fun x => (Meter.load io.answer (F.answer (H x)) s, some (x, H x))) (F.decode (s ∘ ⇑io.key))
    else some (s, none)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Command.step

/--
info: def Cryptix.CertiAkita.Meter.Command.run : {X Y W α : Type} →
  {n : ℕ} →
    [inst : Fintype X] →
      [inst_1 : Fintype Y] →
        [inst_2 : Fintype W] →
          (F : Meter.Format X Y W α) →
            Meter.Bus F.keyWidth Y n → (X → Y) → List (Meter.Command n) → Meter.Word n → Option (Meter.Trail X Y n) :=
fun {X Y W α} {n} [Fintype X] [Fintype Y] [Fintype W] F io H x x_1 =>
  List.brecOn (motive := fun x => Meter.Word n → Option (Meter.Trail X Y n)) x (Meter.Command.run._f F io H) x_1
-/
#guard_msgs (whitespace := lax) in
#print Meter.Command.run

/--
info: @[reducible] def Cryptix.CertiAkita.Meter.Script : Type → Type → Type → Type :=
fun X Y α => ByteArray → OracleComp (fun x => Y) α
-/
#guard_msgs (whitespace := lax) in
#print Meter.Script

/--
info: structure Cryptix.CertiAkita.Meter.Plan {X Y W α : Type} [Fintype X] [Fintype Y] [Fintype W]
  (F : Meter.Format X Y W α) : Type
number of parameters: 8
fields:
  Cryptix.CertiAkita.Meter.Plan.width : ℕ
  Cryptix.CertiAkita.Meter.Plan.capacity : ℕ
  Cryptix.CertiAkita.Meter.Plan.input : Fin (Meter.bits W) ↪ Fin self.width
  Cryptix.CertiAkita.Meter.Plan.packet : Meter.Packet.Wires self.width self.capacity
  Cryptix.CertiAkita.Meter.Plan.output : Fin F.result.width ↪ Fin self.width
  Cryptix.CertiAkita.Meter.Plan.bus : Meter.Bus F.keyWidth Y self.width
  Cryptix.CertiAkita.Meter.Plan.prepare : List (Meter.BitOp self.width)
  Cryptix.CertiAkita.Meter.Plan.code : List (Meter.Command self.width)
constructor:
  Cryptix.CertiAkita.Meter.Plan.mk {X Y W α : Type} [Fintype X] [Fintype Y] [Fintype W] {F : Meter.Format X Y W α}
    (width capacity : ℕ) (input : Fin (Meter.bits W) ↪ Fin width) (packet : Meter.Packet.Wires width capacity)
    (output : Fin F.result.width ↪ Fin width) (bus : Meter.Bus F.keyWidth Y width) (prepare : List (Meter.BitOp width))
    (code : List (Meter.Command width)) : Meter.Plan F
-/
#guard_msgs (whitespace := lax) in
#print Meter.Plan

/--
info: def Cryptix.CertiAkita.Meter.Plan.materialize : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] → {F : Meter.Format X Y W α} → (p : Meter.Plan F) → W → Meter.Word p.width :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] {F} p w =>
  Meter.BitOp.run p.prepare (Meter.load p.input (F.work w) fun x => false)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Plan.materialize

/--
info: def Cryptix.CertiAkita.Meter.Plan.run : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] →
        {F : Meter.Format X Y W α} → (p : Meter.Plan F) → W → (X → Y) → Option (Meter.Trail X Y p.width) :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] {F} p w H =>
  Meter.Command.run F p.bus H p.code (Meter.Packet.clean p.packet (p.materialize w))
-/
#guard_msgs (whitespace := lax) in
#print Meter.Plan.run

/--
info: def Cryptix.CertiAkita.Meter.Plan.returns : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] → {F : Meter.Format X Y W α} → (p : Meter.Plan F) → Meter.Trail X Y p.width → α → Prop :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] {F} p t a => F.result.code a = some (t.memory ∘ ⇑p.output)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Plan.returns

/--
info: def Cryptix.CertiAkita.Meter.Plan.success : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] → {F : Meter.Format X Y W α} → Meter.Plan F → (α → Prop) → W → (X → Y) → Prop :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] {F} p event w H => ∃ t a, p.run w H = some t ∧ p.returns t a ∧ event a
-/
#guard_msgs (whitespace := lax) in
#print Meter.Plan.success

/--
info: def Cryptix.CertiAkita.Meter.Plan.packetCost : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] → [inst_2 : Fintype W] → {F : Meter.Format X Y W α} → Meter.Plan F → Meter.Cost :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] {F} p =>
  { time := p.width + Meter.bits W + p.prepare.length, width := Meter.bits W + p.width, calls := 0 }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Plan.packetCost

/--
info: def Cryptix.CertiAkita.Meter.Plan.processCost : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] → [inst_2 : Fintype W] → {F : Meter.Format X Y W α} → Meter.Plan F → ℕ → ℕ → ℕ → Meter.Cost :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] {F} p N ticks calls =>
  have log := N * Meter.logWidth F.keyWidth Y;
  { time := p.width + 9 * p.capacity + log + ticks + F.result.width,
    width := 2 * p.width + F.keyWidth + Meter.bits Y + log + F.result.width, calls := calls }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Plan.processCost

/--
info: def Cryptix.CertiAkita.Meter.Plan.actual : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] →
        {F : Meter.Format X Y W α} → (p : Meter.Plan F) → ℕ → Meter.Trail X Y p.width → Meter.Cost :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] {F} p N t => p.packetCost.seq (p.processCost N t.ticks t.log.length)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Plan.actual

/--
info: def Cryptix.CertiAkita.Meter.Plan.reserve : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] → [inst_2 : Fintype W] → {F : Meter.Format X Y W α} → Meter.Plan F → ℕ → Meter.Cost :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] {F} p N =>
  p.packetCost.seq (p.processCost N (p.code.length + N * Meter.ioTicks F.keyWidth Y) N)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Plan.reserve

/--
info: structure Cryptix.CertiAkita.Meter.Realization {X Y W α : Type} [Fintype X] [Fintype Y] [Fintype W]
  (F : Meter.Format X Y W α) (packet : W → ByteArray) (process : Meter.Script X Y α) (N : ℕ) : Type
number of parameters: 11
fields:
  Cryptix.CertiAkita.Meter.Realization.plan : Meter.Plan F
  Cryptix.CertiAkita.Meter.Realization.bounded : ∀ (b : ByteArray), (process b).QueryBound N
  Cryptix.CertiAkita.Meter.Realization.emits : ∀ (w : W),
      Meter.Packet.Emits self.plan.packet (self.plan.materialize w) (packet w)
  Cryptix.CertiAkita.Meter.Realization.executes : ∀ (w : W) (H : X → Y),
      ∃ t,
        self.plan.run w H = some t ∧
          t.log = OracleReplay.trace H (process (packet w)) ∧
            self.plan.returns t (OracleComp.run H (process (packet w)))
constructor:
  Cryptix.CertiAkita.Meter.Realization.mk {X Y W α : Type} [Fintype X] [Fintype Y] [Fintype W]
    {F : Meter.Format X Y W α} {packet : W → ByteArray} {process : Meter.Script X Y α} {N : ℕ} (plan : Meter.Plan F)
    (bounded : ∀ (b : ByteArray), (process b).QueryBound N)
    (emits : ∀ (w : W), Meter.Packet.Emits plan.packet (plan.materialize w) (packet w))
    (executes :
      ∀ (w : W) (H : X → Y),
        ∃ t,
          plan.run w H = some t ∧
            t.log = OracleReplay.trace H (process (packet w)) ∧
              plan.returns t (OracleComp.run H (process (packet w)))) :
    Meter.Realization F packet process N
-/
#guard_msgs (whitespace := lax) in
#print Meter.Realization

/--
info: def Cryptix.CertiAkita.Meter.Realization.cost : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] →
        {F : Meter.Format X Y W α} →
          {packet : W → ByteArray} →
            {process : Meter.Script X Y α} →
              {N : ℕ} → Meter.Realization F packet process N → Meter.Circuit X Y W → Meter.Cost :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] {F} {packet} {process} {N} M A =>
  (A.portCost F).seq (M.plan.reserve N)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Realization.cost

/--
info: def Cryptix.CertiAkita.Meter.Realization.probability : {X Y W α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] →
        {F : Meter.Format X Y W α} →
          {packet : W → ByteArray} →
            {process : Meter.Script X Y α} →
              {N : ℕ} →
                Meter.Realization F packet process N →
                  Meter.Circuit X Y W → [DecidableEq X] → (Y → Equiv.Perm Y) → (α → Prop) → ℝ :=
fun {X Y W α} [Fintype X] [Fintype Y] [Fintype W] {F} {packet} {process} {N} M A [DecidableEq X] op event =>
  A.probability op (M.plan.success event)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Realization.probability

/--
info: @[reducible] def Cryptix.CertiAkita.Meter.Matrix.Ports : (W : Type) → [Fintype W] → Type :=
fun W [Fintype W] => Meter.Format Domain Digest64 W (Option MatrixWitness.Witness)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Matrix.Ports

/--
info: @[reducible] def Cryptix.CertiAkita.Meter.Matrix.Prefix : Type → Type :=
fun W => Meter.Circuit Domain Digest64 W
-/
#guard_msgs (whitespace := lax) in
#print Meter.Matrix.Prefix

/--
info: def Cryptix.CertiAkita.Meter.Matrix.Within : {W : Type} →
  [inst : Fintype W] →
    {X : Type} →
      [inst_1 : Fintype X] →
        {F : Meter.Format X Digest64 W (Option MatrixWitness.Witness)} →
          Meter.Circuit X Digest64 W → Meter.Plan F → Meter.Cost → Prop :=
fun {W} [Fintype W] {X} [Fintype X] {F} A p cap =>
  ∃ N,
    ∀ (w : W) (H : X → Digest64),
      ∃ t, p.run w H = some t ∧ t.log.length ≤ N ∧ ((A.portCost F).seq (p.actual N t)).Fits cap
-/
#guard_msgs (whitespace := lax) in
#print Meter.Matrix.Within

/--
info: def Cryptix.CertiAkita.Meter.Matrix.Limit : {W : Type} →
  [inst : Fintype W] →
    {X : Type} →
      [inst_1 : Fintype X] →
        [DecidableEq X] →
          Meter.Format X Digest64 W (Option MatrixWitness.Witness) → FirstFold.Setup → Meter.Cost → ℝ → Prop :=
fun {W} [Fintype W] {X} [Fintype X] [DecidableEq X] F s cap ε =>
  ∀ (A : Meter.Circuit X Digest64 W) (p : Meter.Plan F),
    Meter.Matrix.Within A p cap → A.probability Qrom.xor (p.success (MatrixWitness.Success s)) ≤ ε
-/
#guard_msgs (whitespace := lax) in
#print Meter.Matrix.Limit

/--
info: def Cryptix.CertiAkita.Meter.Matrix.realize : {W : Type} →
  [inst : Fintype W] →
    {F : Meter.Matrix.Ports W} →
      {packet : W → ByteArray} →
        {s : FirstFold.Setup} →
          (p : Meter.Plan F) →
            (∀ (w : W), Meter.Packet.Emits p.packet (p.materialize w) (packet w)) →
              (∀ (w : W) (H : Domain → Digest64),
                  ∃ t,
                    p.run w H = some t ∧
                      t.log = OracleReplay.trace H (MatrixWitness.extract s (packet w)) ∧
                        p.returns t (OracleComp.run H (MatrixWitness.extract s (packet w)))) →
                Meter.Realization F packet (MatrixWitness.extract s) 100 :=
fun {W} [Fintype W] {F} {packet} {s} p emit compute => { plan := p, bounded := ⋯, emits := emit, executes := compute }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Matrix.realize

/--
info: def Cryptix.CertiAkita.Meter.Matrix.slots : (cap : ℕ) → ByteArray → Meter.Word (cap * 9) :=
fun cap b => Meter.Packet.bit b ∘ ⇑finProdFinEquiv.symm
-/
#guard_msgs (whitespace := lax) in
#print Meter.Matrix.slots

/--
info: def Cryptix.CertiAkita.Meter.Matrix.answerBits : Digest64 → Meter.Word (64 * 8) :=
fun d i =>
  let p := finProdFinEquiv.symm i;
  d.toBytes[↑p.1].toBitVec.getLsbD ↑p.2
-/
#guard_msgs (whitespace := lax) in
#print Meter.Matrix.answerBits

/--
info: def Cryptix.CertiAkita.Meter.Matrix.portCast : {m n : ℕ} → m = n → Meter.Word m ≃ Meter.Word n :=
fun {m n} h => (finCongr h).arrowCongr (Equiv.refl Bool)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Matrix.portCast

/--
info: def Cryptix.CertiAkita.Meter.Matrix.ofBytes : {X : Type} →
  [inst : Fintype X] →
    (n cap : ℕ) →
      (bytes : X → ByteArray) →
        Function.Injective bytes →
          (∀ (x : X), (bytes x).size ≤ cap) → Meter.Format X Digest64 (Meter.Word n) (Option MatrixWitness.Witness) :=
fun {X} [Fintype X] n cap bytes inj fit =>
  { keyWidth := cap * 9, key := { toFun := Meter.Matrix.slots cap ∘ bytes, inj' := ⋯ },
    answer :=
      { toFun := Meter.Matrix.answerBits, inj' := Meter.Matrix.answerBits_injective }.trans
        (Meter.Matrix.portCast Meter.Matrix.ofBytes._proof_2).toEmbedding,
    work := (Meter.Matrix.portCast ⋯).toEmbedding, result := MatrixWitness.output }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Matrix.ofBytes

/--
info: def Cryptix.CertiAkita.Meter.Matrix.pinnedPorts : (n : ℕ) → Meter.Matrix.Ports (Meter.Word n) :=
fun n => Meter.Matrix.ofBytes n 17717 Paired.Family.oldKey Paired.Family.oldKey_injective Paired.Family.oldKey_size
-/
#guard_msgs (whitespace := lax) in
#print Meter.Matrix.pinnedPorts

/--
info: def Cryptix.CertiAkita.Meter.Matrix.publicPorts : (n : ℕ) →
  Meter.Format (Paired.Family.Domain Paired.Public.Statement) Digest64 (Meter.Word n) (Option MatrixWitness.Witness) :=
fun n =>
  Meter.Matrix.ofBytes n 18037 Paired.Family.serialize Paired.Family.serialize_injective Paired.Family.serialize_size
-/
#guard_msgs (whitespace := lax) in
#print Meter.Matrix.publicPorts

/--
info: @Meter.Gate.reversible : ∀ {S : Type} (g : Meter.Gate S) (ψ : QState S), g.inverse.run (g.run ψ) = ψ
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Gate.reversible

/--
info: @Meter.Gate.unitary : ∀ {S : Type} [inst : Fintype S] (g : Meter.Gate S), IsUnitary g.run
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Gate.unitary

/--
info: @Meter.Block.append : ∀ {S : Type} (gs hs : List (Meter.Gate S)) (ψ : QState S),
  Meter.Block.run (gs ++ hs) ψ = Meter.Block.run hs (Meter.Block.run gs ψ)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Block.append

/--
info: @Meter.Block.reversible : ∀ {S : Type} (gs : List (Meter.Gate S)) (ψ : QState S),
  Meter.Block.run (Meter.Block.inverse gs) (Meter.Block.run gs ψ) = ψ
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Block.reversible

/--
info: @Meter.Block.unitary : ∀ {S : Type} [inst : Fintype S] (gs : List (Meter.Gate S)), IsUnitary (Meter.Block.run gs)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Block.unitary

/--
info: Meter.Cost.seq_assoc : ∀ (a b c : Meter.Cost), (a.seq b).seq c = a.seq (b.seq c)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Cost.seq_assoc

/--
info: @Meter.Cost.Fits.seq : ∀ {a b c d : Meter.Cost}, a.Fits c → b.Fits d → (a.seq b).Fits (c.seq d)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Cost.Fits.seq

/--
info: @Meter.Cost.Fits.trans : ∀ {a b c : Meter.Cost}, a.Fits b → b.Fits c → a.Fits c
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Cost.Fits.trans

/--
info: Meter.enough : ∀ (S : Type) [inst : Fintype S], Fintype.card S ≤ 2 ^ Meter.bits S
-/
#guard_msgs (whitespace := lax) in
#check @Meter.enough

/--
info: @Meter.Step.restore : ∀ {X Y W : Type} (op : Y → Equiv.Perm Y) (H : X → Y) (ops : List (Meter.Step X Y W))
  (ψ : QState (X × Y × W)), List.foldr (Meter.Step.undo op H) (Meter.Step.exec op H ops ψ) ops = ψ
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Step.restore

/--
info: @Meter.Step.unitary : ∀ {X Y W : Type} (op : Y → Equiv.Perm Y) (H : X → Y) [inst : Fintype X] [inst_1 : Fintype Y]
  [inst_2 : Fintype W] (ops : List (Meter.Step X Y W)), IsUnitary (Meter.Step.exec op H ops)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Step.unitary

/--
info: @Meter.Circuit.tape_calls : ∀ {X Y W : Type} (A : Meter.Circuit X Y W), Meter.Step.calls A.tape = A.calls
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Circuit.tape_calls

/--
info: @Meter.Circuit.tape_length : ∀ {X Y W : Type} (A : Meter.Circuit X Y W),
  A.tape.length = A.calls + ∑ i ∈ Finset.range (A.calls + 1), (A.block i).length
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Circuit.tape_length

/--
info: @Meter.Circuit.resources : ∀ {X Y W : Type} (A : Meter.Circuit X Y W) [inst : Fintype X] [inst_1 : Fintype Y]
  [inst_2 : Fintype W],
  A.cost =
    {
      time :=
        Meter.bits X + Meter.bits Y + Meter.bits W + (A.calls + ∑ i ∈ Finset.range (A.calls + 1), (A.block i).length) +
          Meter.bits W,
      width := Meter.bits X + Meter.bits Y + Meter.bits W, calls := Meter.Step.calls A.tape }
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Circuit.resources

/--
info: @Meter.Circuit.init_unit : ∀ {X Y W : Type} (A : Meter.Circuit X Y W) [inst : Fintype X] [inst_1 : Fintype Y]
  [inst_2 : Fintype W], IsUnitState A.init
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Circuit.init_unit

/--
info: @Meter.Circuit.tape_run : ∀ {X Y W : Type} (A : Meter.Circuit X Y W) [inst : Fintype X] [inst_1 : Fintype Y]
  [inst_2 : Fintype W] (op : Y → Equiv.Perm Y) (H : X → Y),
  Meter.Step.exec op H A.tape A.init =
    A.prover.step A.calls (runWithOracle H A.prover.step (permOracleV op) A.prover.init A.calls)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Circuit.tape_run

/--
info: @Meter.Circuit.measured : ∀ {X Y W : Type} (A : Meter.Circuit X Y W) [inst : Fintype X] [inst_1 : Fintype Y]
  [inst_2 : Fintype W] (op : Y → Equiv.Perm Y) [inst_3 : DecidableEq X] (P : W → (X → Y) → Prop),
  A.probability op P =
    1 / ↑(Fintype.card (X → Y)) * ∑ H, measProb (fun a => P a.2.2 H) (Meter.Step.exec op H A.tape A.init)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Circuit.measured

/--
info: @Meter.Format.key_fits : ∀ {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (F : Meter.Format X Y W α), Meter.bits X ≤ F.keyWidth
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Format.key_fits

/--
info: @Meter.Circuit.cost_le_port : ∀ {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (A : Meter.Circuit X Y W) (F : Meter.Format X Y W α), A.cost.Fits (A.portCost F)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Circuit.cost_le_port

/--
info: @Meter.load_at : ∀ {n : ℕ} {I : Type} (dst : I ↪ Fin n) (v : I → Bool) (s : Meter.Word n) (i : I),
  Meter.load dst v s (dst i) = v i
-/
#guard_msgs (whitespace := lax) in
#check @Meter.load_at

/--
info: @Meter.load_off : ∀ {n : ℕ} {I : Type} (dst : I ↪ Fin n) (v : I → Bool) (s : Meter.Word n) (j : Fin n),
  (∀ (i : I), dst i ≠ j) → Meter.load dst v s j = s j
-/
#guard_msgs (whitespace := lax) in
#check @Meter.load_off

/--
info: @Meter.BitOp.append : ∀ {n : ℕ} (a b : List (Meter.BitOp n)) (s : Meter.Word n),
  Meter.BitOp.run (a ++ b) s = Meter.BitOp.run b (Meter.BitOp.run a s)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.BitOp.append

/--
info: @Meter.Packet.present : ∀ {n k : ℕ} (out : Meter.Packet.Wires n k) (s : Meter.Word n) (b : ByteArray),
  Meter.Packet.Emits out s b → ∀ (i : Fin k), s (out (i, 0)) = true ↔ ↑i < b.size
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Packet.present

/--
info: @Meter.Packet.unique : ∀ {n k : ℕ} {out : Meter.Packet.Wires n k} {s : Meter.Word n} {b c : ByteArray},
  Meter.Packet.Emits out s b → Meter.Packet.Emits out s c → b = c
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Packet.unique

/--
info: @Meter.Packet.only_packet : ∀ {n k : ℕ} {out : Meter.Packet.Wires n k} {s : Meter.Word n} {b : ByteArray},
  Meter.Packet.Emits out s b → Meter.Packet.clean out s = Meter.load out (Meter.Packet.bit b) fun x => false
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Packet.only_packet

/--
info: @Meter.Format.decode_iff : ∀ {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (F : Meter.Format X Y W α) (v : Meter.Word F.keyWidth) (x : X), F.decode v = some x ↔ F.key x = v
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Format.decode_iff

/--
info: @Meter.Command.ask_enabled : ∀ {X Y W α : Type} {n : ℕ} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (F : Meter.Format X Y W α) (io : Meter.Bus F.keyWidth Y n) (H : X → Y) (s : Meter.Word n) (enable : Fin n) (x : X),
  s enable = true →
    s ∘ ⇑io.key = F.key x →
      Meter.Command.step F io H (Meter.Command.ask enable) s =
        some (Meter.load io.answer (F.answer (H x)) s, some (x, H x))
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Command.ask_enabled

/--
info: @Meter.Command.append : ∀ {X Y W α : Type} {n : ℕ} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (F : Meter.Format X Y W α) (io : Meter.Bus F.keyWidth Y n) (H : X → Y) {a b : List (Meter.Command n)}
  {s : Meter.Word n} {t u : Meter.Trail X Y n},
  Meter.Command.run F io H a s = some t →
    Meter.Command.run F io H b t.memory = some u → Meter.Command.run F io H (a ++ b) s = some (t.join u)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Command.append

/--
info: @Meter.Command.timing : ∀ {X Y W α : Type} {n : ℕ} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (F : Meter.Format X Y W α) (io : Meter.Bus F.keyWidth Y n) (H : X → Y) {ops : List (Meter.Command n)}
  {s : Meter.Word n} {t : Meter.Trail X Y n},
  Meter.Command.run F io H ops s = some t →
    t.ticks = ops.length + t.log.length * Meter.ioTicks F.keyWidth Y ∧
      t.log.length ≤ ops.length ∧ ∀ pair ∈ t.log, H pair.1 = pair.2
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Command.timing

/--
info: @Meter.Plan.fits : ∀ {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  {F : Meter.Format X Y W α} (p : Meter.Plan F) {N : ℕ} {w : W} {H : X → Y} {t : Meter.Trail X Y p.width},
  p.run w H = some t → t.log.length ≤ N → (p.actual N t).Fits (p.reserve N)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Plan.fits

/--
info: @Meter.Realization.cost_calls : ∀ {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  {F : Meter.Format X Y W α} {packet : W → ByteArray} {process : Meter.Script X Y α} {N : ℕ}
  (M : Meter.Realization F packet process N) (A : Meter.Circuit X Y W), (M.cost A).calls = A.calls + N
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Realization.cost_calls

/--
info: @Meter.Realization.charged : ∀ {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  {F : Meter.Format X Y W α} {packet : W → ByteArray} {process : Meter.Script X Y α} {N : ℕ}
  (M : Meter.Realization F packet process N) (A : Meter.Circuit X Y W) (w : W) (H : X → Y),
  ∃ t,
    M.plan.run w H = some t ∧
      t.log = OracleReplay.trace H (process (packet w)) ∧
        M.plan.returns t (OracleComp.run H (process (packet w))) ∧
          t.ticks = M.plan.code.length + t.log.length * Meter.ioTicks F.keyWidth Y ∧
            ((A.portCost F).seq (M.plan.actual N t)).calls = A.calls + t.log.length ∧
              ((A.portCost F).seq (M.plan.actual N t)).Fits (M.cost A)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Realization.charged

/--
info: @Meter.Realization.from_packet : ∀ {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  {F : Meter.Format X Y W α} {packet : W → ByteArray} {process : Meter.Script X Y α} {N : ℕ}
  (M : Meter.Realization F packet process N) (w : W) (H : X → Y),
  M.plan.run w H =
    Meter.Command.run F M.plan.bus H M.plan.code (Meter.load M.plan.packet (Meter.Packet.bit (packet w)) fun x => false)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Realization.from_packet

/--
info: @Meter.Realization.success_iff : ∀ {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  {F : Meter.Format X Y W α} {packet : W → ByteArray} {process : Meter.Script X Y α} {N : ℕ}
  (M : Meter.Realization F packet process N) (event : α → Prop) (w : W) (H : X → Y),
  M.plan.success event w H ↔ event (OracleComp.run H (process (packet w)))
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Realization.success_iff

/--
info: @Meter.Realization.probability_eq : ∀ {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  {F : Meter.Format X Y W α} {packet : W → ByteArray} {process : Meter.Script X Y α} {N : ℕ}
  (M : Meter.Realization F packet process N) (A : Meter.Circuit X Y W) [inst_3 : DecidableEq X] (op : Y → Equiv.Perm Y)
  (event : α → Prop),
  M.probability A op event = A.probability op fun w H => event (OracleComp.run H (process (packet w)))
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Realization.probability_eq

/--
info: @Meter.Matrix.within : ∀ {W : Type} [inst : Fintype W] {X : Type} [inst_1 : Fintype X]
  {F : Meter.Format X Digest64 W (Option MatrixWitness.Witness)} {packet : W → ByteArray}
  {process : Meter.Script X Digest64 (Option MatrixWitness.Witness)} {N : ℕ} (M : Meter.Realization F packet process N)
  (A : Meter.Circuit X Digest64 W) {cap : Meter.Cost}, (M.cost A).Fits cap → Meter.Matrix.Within A M.plan cap
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.within

/--
info: @Meter.Matrix.script_bound : ∀ {W : Type} [inst : Fintype W] {X : Type} [inst_1 : Fintype X]
  {F : Meter.Format X Digest64 W (Option MatrixWitness.Witness)} {packet : W → ByteArray}
  {process : Meter.Script X Digest64 (Option MatrixWitness.Witness)} {N : ℕ} (M : Meter.Realization F packet process N)
  (A : Meter.Circuit X Digest64 W) [inst_2 : DecidableEq X] {s : FirstFold.Setup} {cap : Meter.Cost} {ε : ℝ},
  (M.cost A).Fits cap →
    Meter.Matrix.Limit F s cap ε →
      (Qrom.probability A.prover Qrom.xor A.calls fun w H =>
          MatrixWitness.Success s (OracleComp.run H (process (packet w)))) ≤
        ε
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.script_bound

/--
info: @Meter.Matrix.resources : ∀ {W : Type} [inst : Fintype W] {F : Meter.Matrix.Ports W} {packet : W → ByteArray}
  {s : FirstFold.Setup} (M : Meter.Realization F packet (MatrixWitness.extract s) 100) (A : Meter.Matrix.Prefix W),
  (M.cost A).time = (Meter.Circuit.portCost A F).time + (M.plan.reserve 100).time ∧
    (M.cost A).width = max (Meter.Circuit.portCost A F).width (M.plan.reserve 100).width ∧
      (M.cost A).calls = A.calls + 100
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.resources

/--
info: @Meter.Matrix.success : ∀ {W : Type} [inst : Fintype W] {F : Meter.Matrix.Ports W} {packet : W → ByteArray}
  {s : FirstFold.Setup} (M : Meter.Realization F packet (MatrixWitness.extract s) 100) (A : Meter.Matrix.Prefix W),
  Meter.Circuit.probability A Qrom.xor (M.plan.success (MatrixWitness.Success s)) =
    Qrom.probability (Meter.Circuit.prover A) Qrom.xor A.calls (MatrixWitness.event packet s)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.success

/--
info: @Meter.Matrix.binding_eq : ∀ {W : Type} [inst : Fintype W] {F : Meter.Matrix.Ports W} {packet : W → ByteArray}
  {s : FirstFold.Setup} (M : Meter.Realization F packet (MatrixWitness.extract s) 100) (A : Meter.Matrix.Prefix W),
  Example.pin? = some s →
    Qrom.probability (Meter.Circuit.prover A) Qrom.xor A.calls (binding packet s) =
      Meter.Circuit.probability A Qrom.xor (M.plan.success (MatrixWitness.Success s))
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.binding_eq

/--
info: @Meter.Matrix.reduction : ∀ {W : Type} [inst : Fintype W] {F : Meter.Matrix.Ports W} {packet : W → ByteArray}
  {s : FirstFold.Setup} (M : Meter.Realization F packet (MatrixWitness.extract s) 100) (A : Meter.Matrix.Prefix W),
  Example.pin? = some s →
    Meter.Circuit.probability A Qrom.xor (bad packet s) ≤
      Meter.Circuit.probability A Qrom.xor (M.plan.success (MatrixWitness.Success s)) +
        21 / 256 * Paired.Pinned.target A.calls
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.reduction

/--
info: @Meter.Matrix.bound : ∀ {W : Type} [inst : Fintype W] {F : Meter.Matrix.Ports W} {packet : W → ByteArray}
  {s : FirstFold.Setup} (M : Meter.Realization F packet (MatrixWitness.extract s) 100) (A : Meter.Matrix.Prefix W)
  {cap : Meter.Cost} {ε : ℝ},
  Example.pin? = some s →
    (M.cost A).Fits cap →
      Meter.Matrix.Limit F s cap ε →
        Meter.Circuit.probability A Qrom.xor (bad packet s) ≤ ε + 21 / 256 * Paired.Pinned.target A.calls
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.bound

/--
info: @Meter.Matrix.conditional : ∀ {W : Type} [inst : Fintype W] {F : Meter.Matrix.Ports W} {packet : W → ByteArray}
  {s : FirstFold.Setup} (M : Meter.Realization F packet (MatrixWitness.extract s) 100) (A : Meter.Matrix.Prefix W)
  {cap : Meter.Cost},
  Example.pin? = some s →
    (M.cost A).Fits cap →
      A.calls + 101 ≤ 2 ^ 64 →
        Meter.Matrix.Limit F s cap (235 / 256 * Paired.Pinned.target A.calls) →
          Meter.Circuit.probability A Qrom.xor (bad packet s) ≤ Paired.Pinned.target A.calls ∧
            Paired.Pinned.target A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.conditional

/--
info: @Meter.Matrix.slots_emit : ∀ {cap : ℕ} {b : ByteArray},
  b.size ≤ cap → Meter.Packet.Emits finProdFinEquiv.toEmbedding (Meter.Matrix.slots cap b) b
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.slots_emit

/--
info: @Meter.Matrix.slots_inj : ∀ {cap : ℕ} {b c : ByteArray},
  b.size ≤ cap → c.size ≤ cap → Meter.Matrix.slots cap b = Meter.Matrix.slots cap c → b = c
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.slots_inj

/--
info: Meter.Matrix.word_width : ∀ (n : ℕ), Meter.bits (Meter.Word n) = n
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.word_width

/--
info: Meter.Matrix.answer_width : Meter.bits Digest64 = 512
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.answer_width

/--
info: Meter.Matrix.answerBits_injective : Function.Injective Meter.Matrix.answerBits
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.answerBits_injective

/--
info: @Meter.Matrix.portCast_bit : ∀ {m n : ℕ} (h : m = n) (v : Meter.Word m) (i : Fin n),
  (Meter.Matrix.portCast h) v i = v (Fin.cast ⋯ i)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.portCast_bit

/--
info: @Meter.Matrix.key_bit : ∀ {X : Type} [inst : Fintype X] (n cap : ℕ) (bytes : X → ByteArray)
  (inj : Function.Injective bytes) (fit : ∀ (x : X), (bytes x).size ≤ cap) (x : X) (i : Fin cap × Fin 9),
  (Meter.Matrix.ofBytes n cap bytes inj fit).key x (finProdFinEquiv i) = Meter.Packet.bit (bytes x) i
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.key_bit

/--
info: @Meter.Matrix.port_resources : ∀ {X : Type} [inst : Fintype X] (n cap : ℕ) (bytes : X → ByteArray)
  (inj : Function.Injective bytes) (fit : ∀ (x : X), (bytes x).size ≤ cap)
  (A : Meter.Circuit X Digest64 (Meter.Word n)),
  have F := Meter.Matrix.ofBytes n cap bytes inj fit;
  A.portCost F = { time := cap * 9 + 512 + n + A.tape.length + n, width := cap * 9 + 512 + n, calls := A.calls } ∧
    Meter.logWidth F.keyWidth Digest64 = 1 + cap * 9 + 512 ∧
      Meter.ioTicks F.keyWidth Digest64 = cap * 9 + 512 + (1 + cap * 9 + 512) ∧ F.result.width = 532483
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.port_resources

/--
info: Meter.Matrix.pinned_key : ∀ (n : ℕ) (x : Domain) (i : Fin 17717 × Fin 9),
  (Meter.Matrix.pinnedPorts n).key x (finProdFinEquiv i) = Meter.Packet.bit (Paired.Family.oldKey x) i
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.pinned_key

/--
info: Meter.Matrix.public_key : ∀ (n : ℕ) (x : Paired.Family.Domain Paired.Public.Statement) (i : Fin 18037 × Fin 9),
  (Meter.Matrix.publicPorts n).key x (finProdFinEquiv i) = Meter.Packet.bit (Paired.Family.serialize x) i
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.public_key

/--
info: Meter.Matrix.pinned_charges : ∀ (n : ℕ),
  (Meter.Matrix.pinnedPorts n).keyWidth = 159453 ∧
    Meter.logWidth (Meter.Matrix.pinnedPorts n).keyWidth Digest64 = 159966 ∧
      Meter.ioTicks (Meter.Matrix.pinnedPorts n).keyWidth Digest64 = 319931 ∧
        (Meter.Matrix.pinnedPorts n).result = MatrixWitness.output
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.pinned_charges

/--
info: Meter.Matrix.public_charges : ∀ (n : ℕ),
  (Meter.Matrix.publicPorts n).keyWidth = 162333 ∧
    Meter.logWidth (Meter.Matrix.publicPorts n).keyWidth Digest64 = 162846 ∧
      Meter.ioTicks (Meter.Matrix.publicPorts n).keyWidth Digest64 = 325691 ∧
        (Meter.Matrix.publicPorts n).result = MatrixWitness.output
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.public_charges

/--
info: @Meter.Matrix.public_budget : ∀ {n : ℕ} {packet : Meter.Word n → ByteArray}
  {process : Meter.Script (Paired.Family.Domain Paired.Public.Statement) Digest64 (Option MatrixWitness.Witness)}
  (M : Meter.Realization (Meter.Matrix.publicPorts n) packet process 100)
  (A : Meter.Circuit (Paired.Family.Domain Paired.Public.Statement) Digest64 (Meter.Word n)),
  have p := M.plan;
  M.cost A =
    {
      time :=
        162845 + n + A.tape.length + n +
          (p.width + n + p.prepare.length +
            (p.width + 9 * p.capacity + 16284600 + (p.code.length + 32569100) + 532483)),
      width := max (162845 + n) (max (n + p.width) (2 * p.width + 162333 + 512 + 16284600 + 532483)),
      calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Matrix.public_budget

/--
info: 'Cryptix.CertiAkita.Meter.Gate.reversible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Gate.reversible

/--
info: 'Cryptix.CertiAkita.Meter.Gate.unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Gate.unitary

/--
info: 'Cryptix.CertiAkita.Meter.Block.append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Block.append

/--
info: 'Cryptix.CertiAkita.Meter.Block.reversible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Block.reversible

/--
info: 'Cryptix.CertiAkita.Meter.Block.unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Block.unitary

/--
info: 'Cryptix.CertiAkita.Meter.Cost.seq_assoc' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Cost.seq_assoc

/--
info: 'Cryptix.CertiAkita.Meter.Cost.Fits.seq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Cost.Fits.seq

/--
info: 'Cryptix.CertiAkita.Meter.Cost.Fits.trans' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Cost.Fits.trans

/--
info: 'Cryptix.CertiAkita.Meter.enough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.enough

/--
info: 'Cryptix.CertiAkita.Meter.Step.restore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Step.restore

/--
info: 'Cryptix.CertiAkita.Meter.Step.unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Step.unitary

/--
info: 'Cryptix.CertiAkita.Meter.Circuit.tape_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Circuit.tape_calls

/--
info: 'Cryptix.CertiAkita.Meter.Circuit.tape_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Circuit.tape_length

/--
info: 'Cryptix.CertiAkita.Meter.Circuit.resources' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Circuit.resources

/--
info: 'Cryptix.CertiAkita.Meter.Circuit.init_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Circuit.init_unit

/--
info: 'Cryptix.CertiAkita.Meter.Circuit.tape_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Circuit.tape_run

/--
info: 'Cryptix.CertiAkita.Meter.Circuit.measured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Circuit.measured

/--
info: 'Cryptix.CertiAkita.Meter.Format.key_fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Format.key_fits

/--
info: 'Cryptix.CertiAkita.Meter.Circuit.cost_le_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Circuit.cost_le_port

/--
info: 'Cryptix.CertiAkita.Meter.load_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.load_at

/--
info: 'Cryptix.CertiAkita.Meter.load_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.load_off

/--
info: 'Cryptix.CertiAkita.Meter.BitOp.append' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.BitOp.append

/--
info: 'Cryptix.CertiAkita.Meter.Packet.present' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Packet.present

/--
info: 'Cryptix.CertiAkita.Meter.Packet.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Packet.unique

/--
info: 'Cryptix.CertiAkita.Meter.Packet.only_packet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Packet.only_packet

/--
info: 'Cryptix.CertiAkita.Meter.Format.decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Format.decode_iff

/--
info: 'Cryptix.CertiAkita.Meter.Command.ask_enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Command.ask_enabled

/--
info: 'Cryptix.CertiAkita.Meter.Command.append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Command.append

/--
info: 'Cryptix.CertiAkita.Meter.Command.timing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Command.timing

/--
info: 'Cryptix.CertiAkita.Meter.Plan.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Plan.fits

/--
info: 'Cryptix.CertiAkita.Meter.Realization.cost_calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Realization.cost_calls

/--
info: 'Cryptix.CertiAkita.Meter.Realization.charged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Realization.charged

/--
info: 'Cryptix.CertiAkita.Meter.Realization.from_packet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Realization.from_packet

/--
info: 'Cryptix.CertiAkita.Meter.Realization.success_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Realization.success_iff

/--
info: 'Cryptix.CertiAkita.Meter.Realization.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Realization.probability_eq

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.within' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.within

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.script_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.script_bound

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.resources' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.resources

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.success' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.success

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.binding_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.binding_eq

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.reduction

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.bound

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.conditional

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.slots_emit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.slots_emit

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.slots_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.slots_inj

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.word_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.word_width

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.answer_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.answer_width

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.answerBits_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.answerBits_injective

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.portCast_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.portCast_bit

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.key_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.key_bit

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.port_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.port_resources

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.pinned_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.pinned_key

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.public_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.public_key

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.pinned_charges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.pinned_charges

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.public_charges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.public_charges

/--
info: 'Cryptix.CertiAkita.Meter.Matrix.public_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Matrix.public_budget
