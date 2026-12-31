import CryptixProofs.CertiAkita.MeterGuardFixture

/-!
# Guarded APQ2 suffix compilation

These declarations cover the command rewrites, output masking, log
semantics and full reserve. The source body must still implement every
claim and inner byte string in the bounded pinned family.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.OuterAir.Paired.Pinned
  Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle Cryptix.CertiBlake2b

/--
info: def Cryptix.CertiAkita.Meter.Guard.place : (n : ℕ) → Fin n ↪ Fin (n + 2) :=
fun n => Fin.castAddEmb 2
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.place

/--
info: def Cryptix.CertiAkita.Meter.Guard.control : (n : ℕ) → Meter.Compile.Test (n + 2) :=
fun n => { flag := ⟨n, ⋯⟩, tmp := ⟨n + 1, ⋯⟩, distinct := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.control

/--
info: def Cryptix.CertiAkita.Meter.Guard.low : {n : ℕ} → Meter.Word (n + 2) → Meter.Word n :=
fun {n} s => s ∘ ⇑(Meter.Guard.place n)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.low

/--
info: def Cryptix.CertiAkita.Meter.Guard.liftBit : {n : ℕ} → Meter.BitOp n → Meter.BitOp (n + 2) :=
fun {n} x =>
  match x with
  | Meter.BitOp.lit i v => Meter.BitOp.lit ((Meter.Guard.place n) i) v
  | Meter.BitOp.nand i j k =>
    Meter.BitOp.nand ((Meter.Guard.place n) i) ((Meter.Guard.place n) j) ((Meter.Guard.place n) k)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.liftBit

/--
info: def Cryptix.CertiAkita.Meter.Guard.enable : {n : ℕ} → Fin n → List (Meter.BitOp (n + 2)) :=
fun {n} i =>
  [Meter.BitOp.nand (Meter.Guard.control n).tmp (Meter.Guard.control n).flag ((Meter.Guard.place n) i),
    Meter.BitOp.nand (Meter.Guard.control n).tmp (Meter.Guard.control n).tmp (Meter.Guard.control n).tmp]
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.enable

/--
info: def Cryptix.CertiAkita.Meter.Guard.bus : {n width : ℕ} →
  {Y : Type} → [inst : Fintype Y] → Meter.Bus width Y n → Meter.Bus width Y (n + 2) :=
fun {n width} {Y} [Fintype Y] io =>
  { key := io.key.trans (Meter.Guard.place n), answer := io.answer.trans (Meter.Guard.place n) }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.bus

/--
info: def Cryptix.CertiAkita.Meter.Guard.command : {n : ℕ} → Meter.Command n → List (Meter.Command (n + 2)) :=
fun {n} x =>
  match x with
  | Meter.Command.bit g => [Meter.Command.bit (Meter.Guard.liftBit g)]
  | Meter.Command.ask i =>
    List.map Meter.Command.bit (Meter.Guard.enable i) ++ [Meter.Command.ask (Meter.Guard.control n).tmp]
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.command

/--
info: def Cryptix.CertiAkita.Meter.Guard.sites : {n : ℕ} → List (Meter.Command n) → ℕ :=
fun {n} x => List.brecOn x Meter.Guard.sites._f
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.sites

/--
info: def Cryptix.CertiAkita.Meter.Guard.guarded : {n : ℕ} → List (Meter.Command n) → List (Meter.Command (n + 2)) :=
fun {n} ops => List.flatMap Meter.Guard.command ops
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.guarded

/--
info: def Cryptix.CertiAkita.Meter.Guard.output : {n k : ℕ} → (Fin k ↪ Fin n) → Fin k ↪ Fin (n + 2) :=
fun {n k} dst => dst.trans (Meter.Guard.place n)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.output

/--
info: def Cryptix.CertiAkita.Meter.Guard.maskOut : {n k : ℕ} → (Fin k ↪ Fin n) → List (Meter.BitOp (n + 2)) :=
fun {n k} dst =>
  Meter.Compile.maskAll (Meter.Guard.control n).flag (List.map (⇑(Meter.Guard.output dst)) (List.finRange k))
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.maskOut

/--
info: def Cryptix.CertiAkita.Meter.Guard.protect : {n k : ℕ} →
  (Fin k ↪ Fin n) → List (Meter.Command n) → List (Meter.Command (n + 2)) :=
fun {n k} dst ops => Meter.Guard.guarded ops ++ List.map Meter.Command.bit (Meter.Guard.maskOut dst)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.protect

/--
info: def Cryptix.CertiAkita.Meter.Guard.extend : {X Y α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      {k : ℕ} → {F : Meter.Format X Y (Meter.Word (k * 9)) α} → Meter.Compile.Body k F → Meter.Compile.Body k F :=
fun {X Y α} [Fintype X] [Fintype Y] {k} {F} B =>
  { width := B.width + 2, packet := Function.Embedding.trans B.packet (Meter.Guard.place B.width),
    output := Meter.Guard.output B.output, bus := Meter.Guard.bus B.bus, code := Meter.Guard.protect B.output B.code }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.extend

/--
info: def Cryptix.CertiAkita.Meter.Guard.guardedMemory : (B : Meter.Compile.APQ2.Processor) →
  ByteArray → Meter.Word (Meter.Guard.extend B).width :=
fun B bs => Meter.Compile.APQ2.Front.afterGuard (Meter.Guard.extend B) (Meter.Guard.control B.width) bs
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.guardedMemory

/--
info: def Cryptix.CertiAkita.Meter.Guard.Handles : Meter.Compile.APQ2.Processor →
  FirstFold.Setup → (Digest64 → OuterGkr.Context) → Prop :=
fun B s ctx =>
  ∀ (d : Digest64) (b : ByteArray),
    b.size < 99676 →
      ∀ (H : Paired.Public.Hash),
        have st := { claim := d, cm := Example.commitment };
        have c := Paired.Family.extract s (Paired.Public.contextOf ctx) Paired.PublicFixture.table st b;
        ∃ u,
          Meter.Compile.Body.exec B (Paired.Public.encode st b) H = some u ∧
            u.log = OracleReplay.trace H c ∧
              Meter.Compile.APQ2.Ports.result.code (OracleComp.run H c) = some (u.memory ∘ ⇑B.output)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.Handles

/--
info: def Cryptix.CertiAkita.Meter.Guard.guardedProcessor : Meter.Compile.APQ2.Processor → Meter.Compile.APQ2.Processor :=
fun B => Meter.Compile.APQ2.Front.prepend (Meter.Guard.extend B) (Meter.Guard.control B.width)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.guardedProcessor

/--
info: def Cryptix.CertiAkita.Meter.Guard.charge : Meter.Compile.APQ2.Processor → Meter.Compile.APQ2.Strategy → Meter.Cost :=
fun B A =>
  { time := (Meter.Circuit.tape A).length + B.code.length + 2 * Meter.Guard.sites B.code + 2 * B.width + 56020187,
    width := 2 * B.width + 16979932, calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.charge

/--
info: def Cryptix.CertiAkita.Meter.Guard.realization : {B : Meter.Compile.APQ2.Processor} →
  {s : FirstFold.Setup} →
    {ctx : Digest64 → OuterGkr.Context} →
      Example.pin? = some s →
        Meter.Guard.Handles B s ctx →
          Meter.Realization Meter.Compile.APQ2.Ports (Meter.Compile.packet Meter.Compile.APQ2.cap)
            (Paired.Public.extract s ctx Paired.PublicFixture.table) 100 :=
fun {B} {s} {ctx} pin works => Meter.Compile.APQ2.implementation (Meter.Guard.guardedProcessor B) ⋯
-/
#guard_msgs (whitespace := lax) in
#print Meter.Guard.realization

/--
info: @Meter.Guard.safe : ∀ {n : ℕ} (i : Fin n), (Meter.Guard.control n).safe ((Meter.Guard.place n) i)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.safe

/--
info: @Meter.Guard.low_update : ∀ {n : ℕ} (s : Meter.Word (n + 2)) (i : Fin n) (v : Bool),
  Meter.Guard.low (Function.update s ((Meter.Guard.place n) i) v) = Function.update (Meter.Guard.low s) i v
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.low_update

/--
info: @Meter.Guard.flag_update : ∀ {n : ℕ} (s : Meter.Word (n + 2)) (i : Fin n) (v : Bool),
  Function.update s ((Meter.Guard.place n) i) v (Meter.Guard.control n).flag = s (Meter.Guard.control n).flag
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.flag_update

/--
info: @Meter.Guard.low_load : ∀ {n : ℕ} {I : Type} (dst : I ↪ Fin n) (v : I → Bool) (s : Meter.Word (n + 2)),
  Meter.Guard.low (Meter.load (dst.trans (Meter.Guard.place n)) v s) = Meter.load dst v (Meter.Guard.low s)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.low_load

/--
info: @Meter.Guard.flag_load : ∀ {n : ℕ} {I : Type} (dst : I ↪ Fin n) (v : I → Bool) (s : Meter.Word (n + 2)),
  Meter.load (dst.trans (Meter.Guard.place n)) v s (Meter.Guard.control n).flag = s (Meter.Guard.control n).flag
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.flag_load

/--
info: @Meter.Guard.low_bit : ∀ {n : ℕ} (g : Meter.BitOp n) (s : Meter.Word (n + 2)),
  Meter.Guard.low ((Meter.Guard.liftBit g).step s) = g.step (Meter.Guard.low s)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.low_bit

/--
info: @Meter.Guard.flag_bit : ∀ {n : ℕ} (g : Meter.BitOp n) (s : Meter.Word (n + 2)),
  (Meter.Guard.liftBit g).step s (Meter.Guard.control n).flag = s (Meter.Guard.control n).flag
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.flag_bit

/--
info: @Meter.Guard.enable_low : ∀ {n : ℕ} (i : Fin n) (s : Meter.Word (n + 2)),
  Meter.Guard.low (Meter.BitOp.run (Meter.Guard.enable i) s) = Meter.Guard.low s
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.enable_low

/--
info: @Meter.Guard.enable_flag : ∀ {n : ℕ} (i : Fin n) (s : Meter.Word (n + 2)),
  Meter.BitOp.run (Meter.Guard.enable i) s (Meter.Guard.control n).flag = s (Meter.Guard.control n).flag
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.enable_flag

/--
info: @Meter.Guard.enable_value : ∀ {n : ℕ} (i : Fin n) (s : Meter.Word (n + 2)),
  Meter.BitOp.run (Meter.Guard.enable i) s (Meter.Guard.control n).tmp =
    (s (Meter.Guard.control n).flag && Meter.Guard.low s i)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.enable_value

/--
info: @Meter.Guard.enabled_step : ∀ {n : ℕ} {X Y W α : Type} [inst : Fintype Y] [inst_1 : Fintype X] [inst_2 : Fintype W]
  (F : Meter.Format X Y W α) (io : Meter.Bus F.keyWidth Y n) (H : X → Y) (i : Fin n) {s : Meter.Word (n + 2)}
  {v : Meter.Word n} {entry : Option (X × Y)},
  s (Meter.Guard.control n).flag = true →
    Meter.Command.step F io H (Meter.Command.ask i) (Meter.Guard.low s) = some (v, entry) →
      ∃ u,
        Meter.Command.step F (Meter.Guard.bus io) H (Meter.Command.ask (Meter.Guard.control n).tmp)
              (Meter.BitOp.run (Meter.Guard.enable i) s) =
            some (u, entry) ∧
          Meter.Guard.low u = v ∧ u (Meter.Guard.control n).flag = true
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.enabled_step

/--
info: @Meter.Guard.enabled_command : ∀ {n : ℕ} {X Y W α : Type} [inst : Fintype Y] [inst_1 : Fintype X] [inst_2 : Fintype W]
  (F : Meter.Format X Y W α) (io : Meter.Bus F.keyWidth Y n) (H : X → Y) {g : Meter.Command n} {s : Meter.Word (n + 2)}
  {v : Meter.Word n} {entry : Option (X × Y)},
  s (Meter.Guard.control n).flag = true →
    Meter.Command.step F io H g (Meter.Guard.low s) = some (v, entry) →
      ∃ t,
        Meter.Command.run F (Meter.Guard.bus io) H (Meter.Guard.command g) s = some t ∧
          Meter.Guard.low t.memory = v ∧ t.log = entry.toList ∧ t.memory (Meter.Guard.control n).flag = true
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.enabled_command

/--
info: @Meter.Guard.disabled_command : ∀ {n : ℕ} {X Y W α : Type} [inst : Fintype Y] [inst_1 : Fintype X] [inst_2 : Fintype W]
  (F : Meter.Format X Y W α) (io : Meter.Bus F.keyWidth Y n) (H : X → Y) (g : Meter.Command n) {s : Meter.Word (n + 2)},
  s (Meter.Guard.control n).flag = false →
    ∃ t,
      Meter.Command.run F (Meter.Guard.bus io) H (Meter.Guard.command g) s = some t ∧
        t.log = [] ∧ t.memory (Meter.Guard.control n).flag = false
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.disabled_command

/--
info: @Meter.Guard.length : ∀ {n : ℕ} (ops : List (Meter.Command n)),
  (Meter.Guard.guarded ops).length = ops.length + 2 * Meter.Guard.sites ops
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.length

/--
info: @Meter.Guard.enabled : ∀ {n : ℕ} {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (F : Meter.Format X Y W α) (io : Meter.Bus F.keyWidth Y n) (H : X → Y) {ops : List (Meter.Command n)}
  {s : Meter.Word (n + 2)} {t : Meter.Trail X Y n},
  s (Meter.Guard.control n).flag = true →
    Meter.Command.run F io H ops (Meter.Guard.low s) = some t →
      ∃ u,
        Meter.Command.run F (Meter.Guard.bus io) H (Meter.Guard.guarded ops) s = some u ∧
          Meter.Guard.low u.memory = t.memory ∧ u.log = t.log ∧ u.memory (Meter.Guard.control n).flag = true
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.enabled

/--
info: @Meter.Guard.disabled : ∀ {n : ℕ} {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (F : Meter.Format X Y W α) (io : Meter.Bus F.keyWidth Y n) (H : X → Y) (ops : List (Meter.Command n))
  {s : Meter.Word (n + 2)},
  s (Meter.Guard.control n).flag = false →
    ∃ u,
      Meter.Command.run F (Meter.Guard.bus io) H (Meter.Guard.guarded ops) s = some u ∧
        u.log = [] ∧ u.memory (Meter.Guard.control n).flag = false
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.disabled

/--
info: @Meter.Guard.mask_length : ∀ {n k : ℕ} (dst : Fin k ↪ Fin n), (Meter.Guard.maskOut dst).length = 2 * k
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.mask_length

/--
info: @Meter.Guard.protect_length : ∀ {n k : ℕ} (dst : Fin k ↪ Fin n) (ops : List (Meter.Command n)),
  (Meter.Guard.protect dst ops).length = ops.length + 2 * Meter.Guard.sites ops + 2 * k
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.protect_length

/--
info: @Meter.Guard.mask_read : ∀ {n k : ℕ} (dst : Fin k ↪ Fin n) (s : Meter.Word (n + 2)) (i : Fin k),
  Meter.BitOp.run (Meter.Guard.maskOut dst) s ((Meter.Guard.output dst) i) =
    (s (Meter.Guard.control n).flag && Meter.Guard.low s (dst i))
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.mask_read

/--
info: @Meter.Guard.pass : ∀ {n k : ℕ} (dst : Fin k ↪ Fin n) {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y]
  [inst_2 : Fintype W] (F : Meter.Format X Y W α) (io : Meter.Bus F.keyWidth Y n) (H : X → Y)
  {ops : List (Meter.Command n)} {s : Meter.Word (n + 2)} {t : Meter.Trail X Y n},
  s (Meter.Guard.control n).flag = true →
    Meter.Command.run F io H ops (Meter.Guard.low s) = some t →
      ∃ u,
        Meter.Command.run F (Meter.Guard.bus io) H (Meter.Guard.protect dst ops) s = some u ∧
          u.log = t.log ∧
            u.memory ∘ ⇑(Meter.Guard.output dst) = t.memory ∘ ⇑dst ∧
              u.ticks = t.ticks + 2 * Meter.Guard.sites ops + 2 * k
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.pass

/--
info: @Meter.Guard.reject : ∀ {n k : ℕ} (dst : Fin k ↪ Fin n) {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y]
  [inst_2 : Fintype W] (F : Meter.Format X Y W α) (io : Meter.Bus F.keyWidth Y n) (H : X → Y)
  (ops : List (Meter.Command n)) {s : Meter.Word (n + 2)},
  s (Meter.Guard.control n).flag = false →
    ∃ u,
      Meter.Command.run F (Meter.Guard.bus io) H (Meter.Guard.protect dst ops) s = some u ∧
        u.log = [] ∧
          (u.memory ∘ ⇑(Meter.Guard.output dst) = fun x => false) ∧
            u.ticks = ops.length + 2 * Meter.Guard.sites ops + 2 * k
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.reject

/--
info: @Meter.Guard.overhead : ∀ {X Y α : Type} [inst : Fintype X] [inst_1 : Fintype Y] {k : ℕ}
  {F : Meter.Format X Y (Meter.Word (k * 9)) α} (B : Meter.Compile.Body k F),
  (Meter.Guard.extend B).width = B.width + 2 ∧
    (Meter.Guard.extend B).code.length = B.code.length + 2 * Meter.Guard.sites B.code + 2 * F.result.width
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.overhead

/--
info: Meter.Guard.separate : ∀ (B : Meter.Compile.APQ2.Processor),
  Meter.Compile.APQ2.Front.Disjoint (Meter.Guard.extend B).packet (Meter.Guard.control B.width)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.separate

/--
info: @Meter.Guard.low_front : ∀ {n : ℕ} (out : Meter.Packet.Wires (n + 2) Meter.Compile.APQ2.cap) (m : Meter.Word (n + 2)),
  Meter.Guard.low (Meter.Compile.APQ2.Front.run out (Meter.Guard.control n) m) = Meter.Guard.low m
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.low_front

/--
info: Meter.Guard.low_guarded : ∀ (B : Meter.Compile.APQ2.Processor) (bs : ByteArray),
  Meter.Guard.low (Meter.Guard.guardedMemory B bs) = Meter.load B.packet (Meter.Packet.bit bs) fun x => false
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.low_guarded

/--
info: Meter.Guard.frame_memory : ∀ (B : Meter.Compile.APQ2.Processor) (bs : ByteArray),
  bs.size ≤ Meter.Compile.APQ2.cap →
    Meter.Packet.Emits (Meter.Guard.extend B).packet (Meter.Guard.guardedMemory B bs) bs
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.frame_memory

/--
info: Meter.Guard.zero_code : Meter.Compile.APQ2.Ports.result.code none = some fun x => false
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.zero_code

/--
info: Meter.Guard.inactive : ∀ (B : Meter.Compile.APQ2.Processor) (bs : ByteArray) (H : Paired.Public.Hash),
  Meter.Guard.guardedMemory B bs (Meter.Guard.control B.width).flag = false →
    Meter.Compile.APQ2.Front.Implements (Meter.Guard.extend B) (Meter.Guard.guardedMemory B bs) H (OracleComp.pure none)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.inactive

/--
info: Meter.Guard.active : ∀ (B : Meter.Compile.APQ2.Processor) {bs : ByteArray} (H : Paired.Public.Hash),
  Meter.Guard.guardedMemory B bs (Meter.Guard.control B.width).flag = true →
    ∀ (script : Sequence.Comp Paired.Public.Domain (Option MatrixWitness.Witness)),
      (∃ u,
          Meter.Compile.Body.exec B bs H = some u ∧
            u.log = OracleReplay.trace H script ∧
              Meter.Compile.APQ2.Ports.result.code (OracleComp.run H script) = some (u.memory ∘ ⇑B.output)) →
        Meter.Compile.APQ2.Front.Implements (Meter.Guard.extend B) (Meter.Guard.guardedMemory B bs) H script
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.active

/--
info: Meter.Guard.charge_eq : ∀ (B : Meter.Compile.APQ2.Processor) (A : Meter.Compile.APQ2.Strategy),
  Meter.Compile.APQ2.cost (Meter.Guard.guardedProcessor B) A = Meter.Guard.charge B A
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.charge_eq

/--
info: @Meter.Guard.pass_iff : ∀ {s : FirstFold.Setup},
  Example.pin? = some s →
    ∀ (bs : ByteArray),
      Meter.Compile.APQ2.Front.Pass s bs ↔
        ∃ d b, b.size < 99676 ∧ Paired.Public.encode { claim := d, cm := Example.commitment } b = bs
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.pass_iff

/--
info: @Meter.Guard.continues : ∀ {B : Meter.Compile.APQ2.Processor} {s : FirstFold.Setup} {ctx : Digest64 → OuterGkr.Context},
  Meter.Guard.Handles B s ctx →
    Meter.Compile.APQ2.Front.Continues (Meter.Guard.extend B) (Meter.Guard.control B.width) s ctx
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.continues

/--
info: @Meter.Guard.cost_eq : ∀ {B : Meter.Compile.APQ2.Processor} {s : FirstFold.Setup} {ctx : Digest64 → OuterGkr.Context}
  (pin : Example.pin? = some s) (works : Meter.Guard.Handles B s ctx) (A : Meter.Compile.APQ2.Strategy),
  (Meter.Guard.realization pin works).cost A = Meter.Guard.charge B A
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.cost_eq

/--
info: @Meter.Guard.at_64 : ∀ {B : Meter.Compile.APQ2.Processor} {s : FirstFold.Setup},
  Example.pin? = some s →
    Meter.Guard.Handles B s Paired.PublicFixture.context →
      ∀ (A : Meter.Compile.APQ2.Strategy) {ceiling : Meter.Cost},
        (Meter.Guard.charge B A).Fits ceiling →
          A.calls + 101 ≤ 2 ^ 64 →
            Meter.Matrix.Limit Meter.Compile.APQ2.Ports s ceiling (235 / 256 * Paired.Pinned.target A.calls) →
              Meter.Circuit.probability A Qrom.xor
                    (Paired.PublicFixture.failure (Meter.Compile.packet Meter.Compile.APQ2.cap) s) ≤
                  Paired.Pinned.target A.calls ∧
                Paired.Pinned.target A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Guard.at_64

/--
info: 'Cryptix.CertiAkita.Meter.Guard.safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.safe

/--
info: 'Cryptix.CertiAkita.Meter.Guard.low_update' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.low_update

/--
info: 'Cryptix.CertiAkita.Meter.Guard.flag_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.flag_update

/--
info: 'Cryptix.CertiAkita.Meter.Guard.low_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.low_load

/--
info: 'Cryptix.CertiAkita.Meter.Guard.flag_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.flag_load

/--
info: 'Cryptix.CertiAkita.Meter.Guard.low_bit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.low_bit

/--
info: 'Cryptix.CertiAkita.Meter.Guard.flag_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.flag_bit

/--
info: 'Cryptix.CertiAkita.Meter.Guard.enable_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.enable_low

/--
info: 'Cryptix.CertiAkita.Meter.Guard.enable_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.enable_flag

/--
info: 'Cryptix.CertiAkita.Meter.Guard.enable_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.enable_value

/--
info: 'Cryptix.CertiAkita.Meter.Guard.enabled_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.enabled_step

/--
info: 'Cryptix.CertiAkita.Meter.Guard.enabled_command' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.enabled_command

/--
info: 'Cryptix.CertiAkita.Meter.Guard.disabled_command' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.disabled_command

/--
info: 'Cryptix.CertiAkita.Meter.Guard.length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.length

/--
info: 'Cryptix.CertiAkita.Meter.Guard.enabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.enabled

/--
info: 'Cryptix.CertiAkita.Meter.Guard.disabled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.disabled

/--
info: 'Cryptix.CertiAkita.Meter.Guard.mask_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.mask_length

/--
info: 'Cryptix.CertiAkita.Meter.Guard.protect_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.protect_length

/--
info: 'Cryptix.CertiAkita.Meter.Guard.mask_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.mask_read

/--
info: 'Cryptix.CertiAkita.Meter.Guard.pass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.pass

/--
info: 'Cryptix.CertiAkita.Meter.Guard.reject' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.reject

/--
info: 'Cryptix.CertiAkita.Meter.Guard.overhead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.overhead

/--
info: 'Cryptix.CertiAkita.Meter.Guard.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.separate

/--
info: 'Cryptix.CertiAkita.Meter.Guard.low_front' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.low_front

/--
info: 'Cryptix.CertiAkita.Meter.Guard.low_guarded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.low_guarded

/--
info: 'Cryptix.CertiAkita.Meter.Guard.frame_memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.frame_memory

/--
info: 'Cryptix.CertiAkita.Meter.Guard.zero_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.zero_code

/--
info: 'Cryptix.CertiAkita.Meter.Guard.inactive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.inactive

/--
info: 'Cryptix.CertiAkita.Meter.Guard.active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.active

/--
info: 'Cryptix.CertiAkita.Meter.Guard.charge_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.charge_eq

/--
info: 'Cryptix.CertiAkita.Meter.Guard.pass_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.pass_iff

/--
info: 'Cryptix.CertiAkita.Meter.Guard.continues' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.continues

/--
info: 'Cryptix.CertiAkita.Meter.Guard.cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.cost_eq

/--
info: 'Cryptix.CertiAkita.Meter.Guard.at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Guard.at_64
