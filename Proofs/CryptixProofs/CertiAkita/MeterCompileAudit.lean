import CryptixProofs.CertiAkita.MeterCompilePublic

/-!
# Linear APQ2 measured packet compiler

These checks pin all packet bits, in-place NAND gates and costs.
The body still has to produce the extractor output and the exact ordered
trace on every bounded input. The computational limit is independent.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.OuterAir.Paired.Pinned
  Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle Cryptix.CertiBlake2b

/--
info: def Cryptix.CertiAkita.Meter.Compile.octet : (Fin 8 → Bool) → UInt8 :=
fun f => { toBitVec := BitVec.cast ⋯ (BitVec.ofBoolListLE (List.ofFn f)) }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.octet

/--
info: def Cryptix.CertiAkita.Meter.Compile.row : (cap : ℕ) → Meter.Word (cap * 9) → Fin cap → Fin 9 → Bool :=
fun cap w i j => w (finProdFinEquiv (i, j))
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.row

/--
info: def Cryptix.CertiAkita.Meter.Compile.gap : (cap : ℕ) → Meter.Word (cap * 9) → ℕ → Prop :=
fun cap w n => ∀ (h : n < cap), Meter.Compile.row cap w ⟨n, h⟩ 0 = false
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.gap

/--
info: def Cryptix.CertiAkita.Meter.Compile.extent : (cap : ℕ) → Meter.Word (cap * 9) → ℕ :=
fun cap w => Nat.find ⋯
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.extent

/--
info: def Cryptix.CertiAkita.Meter.Compile.packet : (cap : ℕ) → Meter.Word (cap * 9) → ByteArray :=
fun cap w => { data := Array.ofFn fun i => Meter.Compile.octet fun j => Meter.Compile.row cap w ⟨↑i, ⋯⟩ j.succ }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.packet

/--
info: def Cryptix.CertiAkita.Meter.Compile.mask : {n : ℕ} → Fin n → Fin n → List (Meter.BitOp n) :=
fun {n} control dst => [Meter.BitOp.nand dst control dst, Meter.BitOp.nand dst dst dst]
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.mask

/--
info: def Cryptix.CertiAkita.Meter.Compile.maskAll : {n : ℕ} → Fin n → List (Fin n) → List (Meter.BitOp n) :=
fun {n} control dst => List.flatMap (Meter.Compile.mask control) dst
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.maskAll

/--
info: def Cryptix.CertiAkita.Meter.Compile.dataWires : {n cap : ℕ} → Meter.Packet.Wires n cap → Fin cap → List (Fin n) :=
fun {n cap} wires i => List.map (fun j => wires (i, j.succ)) (List.finRange 8)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.dataWires

/--
info: def Cryptix.CertiAkita.Meter.Compile.previous : {cap : ℕ} → Fin cap → Fin cap :=
fun {cap} i => ⟨↑i - 1, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.previous

/--
info: def Cryptix.CertiAkita.Meter.Compile.slot : {n cap : ℕ} → Meter.Packet.Wires n cap → Fin cap → List (Meter.BitOp n) :=
fun {n cap} wires i =>
  Meter.Compile.mask (wires (Meter.Compile.previous i, 0)) (wires (i, 0)) ++
    Meter.Compile.maskAll (wires (i, 0)) (Meter.Compile.dataWires wires i)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.slot

/--
info: def Cryptix.CertiAkita.Meter.Compile.segment : {n cap : ℕ} → Meter.Packet.Wires n cap → ℕ → List (Meter.BitOp n) :=
fun {n cap} wires m =>
  List.flatMap (fun i => if h : i < cap then Meter.Compile.slot wires ⟨i, h⟩ else []) (List.range m)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.segment

/--
info: def Cryptix.CertiAkita.Meter.Compile.normalize : {n cap : ℕ} → Meter.Packet.Wires n cap → List (Meter.BitOp n) :=
fun {n cap} wires => Meter.Compile.segment wires cap
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.normalize

/--
info: structure Cryptix.CertiAkita.Meter.Compile.Body {X Y α : Type} [Fintype X] [Fintype Y] (cap : ℕ)
  (F : Meter.Format X Y (Meter.Word (cap * 9)) α) : Type
number of parameters: 7
fields:
  Cryptix.CertiAkita.Meter.Compile.Body.width : ℕ
  Cryptix.CertiAkita.Meter.Compile.Body.packet : Meter.Packet.Wires self.width cap
  Cryptix.CertiAkita.Meter.Compile.Body.output : Fin F.result.width ↪ Fin self.width
  Cryptix.CertiAkita.Meter.Compile.Body.bus : Meter.Bus F.keyWidth Y self.width
  Cryptix.CertiAkita.Meter.Compile.Body.code : List (Meter.Command self.width)
constructor:
  Cryptix.CertiAkita.Meter.Compile.Body.mk {X Y α : Type} [Fintype X] [Fintype Y] {cap : ℕ}
    {F : Meter.Format X Y (Meter.Word (cap * 9)) α} (width : ℕ) (packet : Meter.Packet.Wires width cap)
    (output : Fin F.result.width ↪ Fin width) (bus : Meter.Bus F.keyWidth Y width) (code : List (Meter.Command width)) :
    Meter.Compile.Body cap F
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Body

/--
info: def Cryptix.CertiAkita.Meter.Compile.direct : {X Y α : Type} →
  [inst : Fintype X] → [inst_1 : Fintype Y] → {cap : ℕ} → Meter.Format X Y (Meter.Word (cap * 9)) α → Prop :=
fun {X Y α} [Fintype X] [Fintype Y] {cap} F => F.work = (Meter.Matrix.portCast ⋯).toEmbedding
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.direct

/--
info: def Cryptix.CertiAkita.Meter.Compile.Body.input : {X Y α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      {cap : ℕ} →
        {F : Meter.Format X Y (Meter.Word (cap * 9)) α} →
          (B : Meter.Compile.Body cap F) → Fin (Meter.bits (Meter.Word (cap * 9))) ↪ Fin B.width :=
fun {X Y α} [Fintype X] [Fintype Y] {cap} {F} B => ((finCongr ⋯).trans finProdFinEquiv.symm).toEmbedding.trans B.packet
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Body.input

/--
info: def Cryptix.CertiAkita.Meter.Compile.Body.plan : {X Y α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      {cap : ℕ} → {F : Meter.Format X Y (Meter.Word (cap * 9)) α} → Meter.Compile.Body cap F → Meter.Plan F :=
fun {X Y α} [Fintype X] [Fintype Y] {cap} {F} B =>
  { width := B.width, capacity := cap, input := B.input, packet := B.packet, output := B.output, bus := B.bus,
    prepare := Meter.Compile.normalize B.packet, code := B.code }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Body.plan

/--
info: def Cryptix.CertiAkita.Meter.Compile.Body.exec : {X Y α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      {cap : ℕ} →
        {F : Meter.Format X Y (Meter.Word (cap * 9)) α} →
          (B : Meter.Compile.Body cap F) → ByteArray → (X → Y) → Option (Meter.Trail X Y B.width) :=
fun {X Y α} [Fintype X] [Fintype Y] {cap} {F} B b H =>
  Meter.Command.run F B.bus H B.code (Meter.load B.packet (Meter.Packet.bit b) fun x => false)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Body.exec

/--
info: def Cryptix.CertiAkita.Meter.Compile.Body.Realizes : {X Y α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      {cap : ℕ} →
        {F : Meter.Format X Y (Meter.Word (cap * 9)) α} → Meter.Compile.Body cap F → Meter.Script X Y α → Prop :=
fun {X Y α} [Fintype X] [Fintype Y] {cap} {F} B process =>
  ∀ (b : ByteArray),
    b.size ≤ cap →
      ∀ (H : X → Y),
        ∃ t,
          B.exec b H = some t ∧
            t.log = OracleReplay.trace H (process b) ∧
              F.result.code (OracleComp.run H (process b)) = some (t.memory ∘ ⇑B.output)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Body.Realizes

/--
info: def Cryptix.CertiAkita.Meter.Compile.Body.realize : {X Y α : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      {cap : ℕ} →
        {F : Meter.Format X Y (Meter.Word (cap * 9)) α} →
          (B : Meter.Compile.Body cap F) →
            Meter.Compile.direct F →
              {N : ℕ} →
                {process : Meter.Script X Y α} →
                  (∀ (b : ByteArray), (process b).QueryBound N) →
                    B.Realizes process → Meter.Realization F (Meter.Compile.packet cap) process N :=
fun {X Y α} [Fintype X] [Fintype Y] {cap} {F} B bitsDirect {N} {process} bound body =>
  { plan := B.plan, bounded := bound, emits := ⋯, executes := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Body.realize

/--
info: def Cryptix.CertiAkita.Meter.Compile.left : {n l r : ℕ} → Meter.Packet.Wires n (l + r) → Meter.Packet.Wires n l :=
fun {n l r} out => ((Fin.castAddEmb r).prodMap (Function.Embedding.refl (Fin 9))).trans out
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.left

/--
info: def Cryptix.CertiAkita.Meter.Compile.right : {n l r : ℕ} → Meter.Packet.Wires n (l + r) → Meter.Packet.Wires n r :=
fun {n l r} out => ((Fin.natAddEmb l).prodMap (Function.Embedding.refl (Fin 9))).trans out
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.right

/--
info: @[reducible] def Cryptix.CertiAkita.Meter.Compile.APQ2.cap : ℕ :=
99999
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.cap

/--
info: @[reducible] def Cryptix.CertiAkita.Meter.Compile.APQ2.Register : Type :=
Meter.Word (Meter.Compile.APQ2.cap * 9)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Register

/--
info: @[reducible] def Cryptix.CertiAkita.Meter.Compile.APQ2.Ports : Meter.Format
  (Paired.Family.Domain Paired.Public.Statement) Digest64 (Meter.Word (Meter.Compile.APQ2.cap * 9))
  (Option MatrixWitness.Witness) :=
Meter.Matrix.publicPorts (Meter.Compile.APQ2.cap * 9)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Ports

/--
info: @[reducible] def Cryptix.CertiAkita.Meter.Compile.APQ2.Processor : Type :=
Meter.Compile.Body Meter.Compile.APQ2.cap Meter.Compile.APQ2.Ports
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Processor

/--
info: @[reducible] def Cryptix.CertiAkita.Meter.Compile.APQ2.Request : Type :=
Meter.Script (Paired.Family.Domain Paired.Public.Statement) Digest64 (Option MatrixWitness.Witness)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Request

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Fields : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → Meter.Word n → Paired.Public.Statement → ByteArray → Prop :=
fun {n} out s st b =>
  have afterTag := Meter.Compile.right out;
  have afterClaim := Meter.Compile.right afterTag;
  Meter.Packet.Emits (Meter.Compile.left out) s Paired.Public.header ∧
    Meter.Packet.Emits (Meter.Compile.left afterTag) s st.claim.toBytes ∧
      Meter.Packet.Emits (Meter.Compile.left afterClaim) s (Fp128.encode st.cm) ∧
        Meter.Packet.Emits (Meter.Compile.right afterClaim) s b
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Fields

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.realize : (B : Meter.Compile.APQ2.Processor) →
  {process : Meter.Compile.APQ2.Request} →
    (∀ (b : ByteArray), (process b).QueryBound 100) →
      Meter.Compile.Body.Realizes B process →
        Meter.Realization Meter.Compile.APQ2.Ports (Meter.Compile.packet Meter.Compile.APQ2.cap) process 100 :=
fun B {process} bound body => Meter.Compile.Body.realize B Meter.Compile.APQ2.realize._proof_1 bound body
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.realize

/--
info: @[reducible] def Cryptix.CertiAkita.Meter.Compile.APQ2.Strategy : Type :=
Meter.Circuit Paired.Public.Domain Digest64 Meter.Compile.APQ2.Register
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Strategy

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.cost : Meter.Compile.APQ2.Processor →
  Meter.Compile.APQ2.Strategy → Meter.Cost :=
fun B A =>
  { time := (Meter.Circuit.tape A).length + B.code.length + 2 * B.width + 54948974, width := 2 * B.width + 16979928,
    calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.cost

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.implementation : {s : FirstFold.Setup} →
  {context : Digest64 → OuterGkr.Context} →
    {table : Paired.Public.Resolver} →
      (B : Meter.Compile.APQ2.Processor) →
        Meter.Compile.Body.Realizes B (Paired.Public.extract s context table) →
          Meter.Realization Meter.Compile.APQ2.Ports (Meter.Compile.packet Meter.Compile.APQ2.cap)
            (Paired.Public.extract s context table) 100 :=
fun {s} {context} {table} B body => Meter.Compile.APQ2.realize B ⋯ body
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.implementation

/--
info: Meter.Compile.octet_bit : ∀ (f : Fin 8 → Bool) (j : Fin 8), (Meter.Compile.octet f).toBitVec.getLsbD ↑j = f j
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.octet_bit

/--
info: Meter.Compile.gap_exists : ∀ (cap : ℕ) (w : Meter.Word (cap * 9)), ∃ n, Meter.Compile.gap cap w n
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.gap_exists

/--
info: Meter.Compile.extent_le : ∀ (cap : ℕ) (w : Meter.Word (cap * 9)), Meter.Compile.extent cap w ≤ cap
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.extent_le

/--
info: Meter.Compile.live : ∀ (cap : ℕ) (w : Meter.Word (cap * 9)) (i : Fin cap),
  ↑i < Meter.Compile.extent cap w ↔ ↑i ≤ Meter.Compile.extent cap w ∧ Meter.Compile.row cap w i 0 = true
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.live

/--
info: Meter.Compile.packet_size : ∀ (cap : ℕ) (w : Meter.Word (cap * 9)),
  (Meter.Compile.packet cap w).size = Meter.Compile.extent cap w
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.packet_size

/--
info: Meter.Compile.packet_bit : ∀ (cap : ℕ) (w : Meter.Word (cap * 9)) (i : Fin cap) (j : Fin 9),
  Meter.Packet.bit (Meter.Compile.packet cap w) (i, j) =
    (decide (↑i < Meter.Compile.extent cap w) && Meter.Compile.row cap w i j)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.packet_bit

/--
info: Meter.Compile.row_slots : ∀ (cap : ℕ) (b : ByteArray) (i : Fin cap) (j : Fin 9),
  Meter.Compile.row cap (Meter.Matrix.slots cap b) i j = Meter.Packet.bit b (i, j)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.row_slots

/--
info: Meter.Compile.extent_slots : ∀ (cap : ℕ) {b : ByteArray},
  b.size ≤ cap → Meter.Compile.extent cap (Meter.Matrix.slots cap b) = b.size
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.extent_slots

/--
info: Meter.Compile.packet_slots : ∀ (cap : ℕ) {b : ByteArray},
  b.size ≤ cap → Meter.Compile.packet cap (Meter.Matrix.slots cap b) = b
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.packet_slots

/--
info: Meter.Compile.packet_empty : ∀ (v : Meter.Word (0 * 9)), Meter.Compile.packet 0 v = ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.packet_empty

/--
info: @Meter.Compile.mask_run : ∀ {n : ℕ} (control dst : Fin n) (s : Meter.Word n) (x : Fin n),
  Meter.BitOp.run (Meter.Compile.mask control dst) s x = if x = dst then s control && s x else s x
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.mask_run

/--
info: @Meter.Compile.maskAll_length : ∀ {n : ℕ} (control : Fin n) (dst : List (Fin n)),
  (Meter.Compile.maskAll control dst).length = 2 * dst.length
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.maskAll_length

/--
info: @Meter.Compile.maskAll_run : ∀ {n : ℕ} (control : Fin n) (dst : List (Fin n)) (s : Meter.Word n) (x : Fin n),
  Meter.BitOp.run (Meter.Compile.maskAll control dst) s x = if x ∈ dst then s control && s x else s x
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.maskAll_run

/--
info: @Meter.Compile.slot_length : ∀ {n cap : ℕ} (wires : Meter.Packet.Wires n cap) (i : Fin cap),
  (Meter.Compile.slot wires i).length = 18
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.slot_length

/--
info: @Meter.Compile.slot_off : ∀ {n cap : ℕ} (wires : Meter.Packet.Wires n cap) (i : Fin cap) (s : Meter.Word n) (x : Fin n),
  (∀ (j : Fin 9), x ≠ wires (i, j)) → Meter.BitOp.run (Meter.Compile.slot wires i) s x = s x
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.slot_off

/--
info: @Meter.Compile.slot_run : ∀ {n cap : ℕ} (wires : Meter.Packet.Wires n cap) (i : Fin cap) (s : Meter.Word n) (j : Fin 9),
  Meter.BitOp.run (Meter.Compile.slot wires i) s (wires (i, j)) =
    (s (wires (Meter.Compile.previous i, 0)) && s (wires (i, 0)) && s (wires (i, j)))
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.slot_run

/--
info: @Meter.Compile.segment_next : ∀ {n cap : ℕ} (wires : Meter.Packet.Wires n cap) {m : ℕ} (h : m < cap),
  Meter.Compile.segment wires (m + 1) = Meter.Compile.segment wires m ++ Meter.Compile.slot wires ⟨m, h⟩
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.segment_next

/--
info: @Meter.Compile.segment_length : ∀ {n cap : ℕ} (wires : Meter.Packet.Wires n cap) {m : ℕ},
  m ≤ cap → (Meter.Compile.segment wires m).length = 18 * m
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.segment_length

/--
info: @Meter.Compile.normalize_length : ∀ {n cap : ℕ} (wires : Meter.Packet.Wires n cap),
  (Meter.Compile.normalize wires).length = 18 * cap
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.normalize_length

/--
info: @Meter.Compile.normalize_empty : ∀ {n : ℕ} (out : Meter.Packet.Wires n 0), Meter.Compile.normalize out = []
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.normalize_empty

/--
info: @Meter.Compile.normalize_off : ∀ {n cap : ℕ} (wires : Meter.Packet.Wires n cap) (s : Meter.Word n) (x : Fin n),
  (∀ (p : Fin cap × Fin 9), x ≠ wires p) → Meter.BitOp.run (Meter.Compile.normalize wires) s x = s x
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.normalize_off

/--
info: @Meter.Compile.active : ∀ {cap : ℕ} (w : Meter.Word (cap * 9)) (i : Fin cap),
  ((if ↑(Meter.Compile.previous i) < ↑i then Meter.Packet.bit (Meter.Compile.packet cap w) (Meter.Compile.previous i, 0)
      else Meter.Compile.row cap w (Meter.Compile.previous i) 0) &&
      Meter.Compile.row cap w i 0) =
    decide (↑i < Meter.Compile.extent cap w)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.active

/--
info: @Meter.Compile.segment_run : ∀ {n cap : ℕ} (wires : Meter.Packet.Wires n cap) (w : Meter.Word (cap * 9))
  (s : Meter.Word n),
  (∀ (i : Fin cap) (j : Fin 9), s (wires (i, j)) = Meter.Compile.row cap w i j) →
    ∀ {m : ℕ},
      m ≤ cap →
        ∀ (i : Fin cap) (j : Fin 9),
          Meter.BitOp.run (Meter.Compile.segment wires m) s (wires (i, j)) =
            if ↑i < m then Meter.Packet.bit (Meter.Compile.packet cap w) (i, j) else Meter.Compile.row cap w i j
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.segment_run

/--
info: @Meter.Compile.normalize_emits : ∀ {n cap : ℕ} (wires : Meter.Packet.Wires n cap) (w : Meter.Word (cap * 9))
  (s : Meter.Word n),
  (∀ (i : Fin cap) (j : Fin 9), s (wires (i, j)) = Meter.Compile.row cap w i j) →
    Meter.Packet.Emits wires (Meter.BitOp.run (Meter.Compile.normalize wires) s) (Meter.Compile.packet cap w)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.normalize_emits

/--
info: @Meter.Compile.Body.width_min : ∀ {X Y α : Type} [inst : Fintype X] [inst_1 : Fintype Y] {cap : ℕ}
  {F : Meter.Format X Y (Meter.Word (cap * 9)) α} (B : Meter.Compile.Body cap F), cap * 9 ≤ B.width
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Body.width_min

/--
info: @Meter.Compile.Body.loaded : ∀ {X Y α : Type} [inst : Fintype X] [inst_1 : Fintype Y] {cap : ℕ}
  {F : Meter.Format X Y (Meter.Word (cap * 9)) α} (B : Meter.Compile.Body cap F),
  Meter.Compile.direct F →
    ∀ (w : Meter.Word (cap * 9)) (i : Fin cap) (j : Fin 9),
      Meter.load B.input (F.work w) (fun x => false) (B.packet (i, j)) = Meter.Compile.row cap w i j
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Body.loaded

/--
info: @Meter.Compile.Body.emits : ∀ {X Y α : Type} [inst : Fintype X] [inst_1 : Fintype Y] {cap : ℕ}
  {F : Meter.Format X Y (Meter.Word (cap * 9)) α} (B : Meter.Compile.Body cap F),
  Meter.Compile.direct F →
    ∀ (w : Meter.Word (cap * 9)), Meter.Packet.Emits B.plan.packet (B.plan.materialize w) (Meter.Compile.packet cap w)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Body.emits

/--
info: @Meter.Compile.Body.packet_cost : ∀ {X Y α : Type} [inst : Fintype X] [inst_1 : Fintype Y] {cap : ℕ}
  {F : Meter.Format X Y (Meter.Word (cap * 9)) α} (B : Meter.Compile.Body cap F),
  B.plan.packetCost = { time := B.width + cap * 9 + 18 * cap, width := cap * 9 + B.width, calls := 0 }
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Body.packet_cost

/--
info: @Meter.Compile.Body.from_word : ∀ {X Y α : Type} [inst : Fintype X] [inst_1 : Fintype Y] {cap : ℕ}
  {F : Meter.Format X Y (Meter.Word (cap * 9)) α} (B : Meter.Compile.Body cap F),
  Meter.Compile.direct F →
    ∀ (w : Meter.Word (cap * 9)) (H : X → Y), B.plan.run w H = B.exec (Meter.Compile.packet cap w) H
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Body.from_word

/--
info: @Meter.Compile.Body.from_bytes : ∀ {X Y α : Type} [inst : Fintype X] [inst_1 : Fintype Y] {cap : ℕ}
  {F : Meter.Format X Y (Meter.Word (cap * 9)) α} (B : Meter.Compile.Body cap F),
  Meter.Compile.direct F →
    ∀ {b : ByteArray}, b.size ≤ cap → ∀ (H : X → Y), B.plan.run (Meter.Matrix.slots cap b) H = B.exec b H
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Body.from_bytes

/--
info: @Meter.Compile.Body.realizes_iff : ∀ {X Y α : Type} [inst : Fintype X] [inst_1 : Fintype Y] {cap : ℕ}
  {F : Meter.Format X Y (Meter.Word (cap * 9)) α} (B : Meter.Compile.Body cap F),
  Meter.Compile.direct F →
    ∀ (process : Meter.Script X Y α),
      B.Realizes process ↔
        ∀ (w : Meter.Word (cap * 9)) (H : X → Y),
          ∃ t,
            B.plan.run w H = some t ∧
              t.log = OracleReplay.trace H (process (Meter.Compile.packet cap w)) ∧
                B.plan.returns t (OracleComp.run H (process (Meter.Compile.packet cap w)))
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Body.realizes_iff

/--
info: @Meter.Compile.left_bit : ∀ {l r : ℕ} {a : ByteArray} (b : ByteArray),
  a.size = l → ∀ (i : Fin l) (j : Fin 9), Meter.Packet.bit (a ++ b) (Fin.castAdd r i, j) = Meter.Packet.bit a (i, j)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.left_bit

/--
info: @Meter.Compile.right_bit : ∀ {l r : ℕ} {a : ByteArray} (b : ByteArray),
  a.size = l → ∀ (i : Fin r) (j : Fin 9), Meter.Packet.bit (a ++ b) (Fin.natAdd l i, j) = Meter.Packet.bit b (i, j)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.right_bit

/--
info: @Meter.Compile.split_iff : ∀ {n l r : ℕ} (out : Meter.Packet.Wires n (l + r)) (s : Meter.Word n) {a : ByteArray},
  a.size = l →
    ∀ (b : ByteArray),
      Meter.Packet.Emits out s (a ++ b) ↔
        Meter.Packet.Emits (Meter.Compile.left out) s a ∧ Meter.Packet.Emits (Meter.Compile.right out) s b
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.split_iff

/--
info: Meter.Compile.APQ2.measured_iff : ∀ (b : ByteArray),
  (∃ w, Meter.Compile.packet Meter.Compile.APQ2.cap w = b) ↔ b.size < 100000
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.measured_iff

/--
info: @Meter.Compile.APQ2.parse_iff : ∀ {n : ℕ} {out : Meter.Packet.Wires n Meter.Compile.APQ2.cap} {s : Meter.Word n}
  {bs : ByteArray},
  Meter.Packet.Emits out s bs →
    ∀ (st : Paired.Public.Statement) (b : ByteArray),
      Paired.Public.parse? bs = some (st, b) ↔ Meter.Compile.APQ2.Fields out s st b
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.parse_iff

/--
info: Meter.Compile.APQ2.emitted : ∀ (B : Meter.Compile.APQ2.Processor) (w : Meter.Compile.APQ2.Register),
  Meter.Packet.Emits B.packet ((Meter.Compile.Body.plan B).materialize w)
    (Meter.Compile.packet Meter.Compile.APQ2.cap w)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.emitted

/--
info: Meter.Compile.APQ2.parsed : ∀ (B : Meter.Compile.APQ2.Processor) (w : Meter.Compile.APQ2.Register)
  (st : Paired.Public.Statement) (b : ByteArray),
  Paired.Public.parse? (Meter.Compile.packet Meter.Compile.APQ2.cap w) = some (st, b) ↔
    Meter.Compile.APQ2.Fields B.packet ((Meter.Compile.Body.plan B).materialize w) st b
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.parsed

/--
info: Meter.Compile.APQ2.packet_resources : ∀ (B : Meter.Compile.APQ2.Processor),
  899991 ≤ B.width ∧
    (Meter.Compile.Body.plan B).prepare.length = 1799982 ∧
      (Meter.Compile.Body.plan B).packetCost = { time := B.width + 2699973, width := 899991 + B.width, calls := 0 }
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.packet_resources

/--
info: Meter.Compile.APQ2.bill : ∀ (B : Meter.Compile.APQ2.Processor) {process : Meter.Compile.APQ2.Request}
  (bound : ∀ (b : ByteArray), (process b).QueryBound 100) (body : Meter.Compile.Body.Realizes B process)
  (A : Meter.Circuit (Paired.Family.Domain Paired.Public.Statement) Digest64 Meter.Compile.APQ2.Register),
  (Meter.Compile.APQ2.realize B bound body).cost A =
    { time := A.tape.length + B.code.length + 2 * B.width + 54948974, width := 2 * B.width + 16979928,
      calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.bill

/--
info: @Meter.Compile.APQ2.cost_eq : ∀ {s : FirstFold.Setup} {context : Digest64 → OuterGkr.Context}
  {table : Paired.Public.Resolver} (B : Meter.Compile.APQ2.Processor) (A : Meter.Compile.APQ2.Strategy)
  (body : Meter.Compile.Body.Realizes B (Paired.Public.extract s context table)),
  (Meter.Compile.APQ2.implementation B body).cost A = Meter.Compile.APQ2.cost B A
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.cost_eq

/--
info: @Meter.Compile.APQ2.public_at_64 : ∀ {s : FirstFold.Setup} {context : Digest64 → OuterGkr.Context}
  {table : Paired.Public.Resolver} (B : Meter.Compile.APQ2.Processor) (A : Meter.Compile.APQ2.Strategy)
  (permit : Paired.Public.Statement → Bool),
  Meter.Compile.Body.Realizes B (Paired.Public.extract s context table) →
    Paired.Public.Assigned permit s table →
      ∀ {ceiling : Meter.Cost},
        (Meter.Compile.APQ2.cost B A).Fits ceiling →
          A.calls + 101 ≤ 2 ^ 64 →
            Meter.Matrix.Limit Meter.Compile.APQ2.Ports s ceiling (235 / 256 * Paired.Pinned.target A.calls) →
              Meter.Circuit.probability A Qrom.xor
                    (Paired.Public.unsound permit s context (Meter.Compile.packet Meter.Compile.APQ2.cap)) ≤
                  Paired.Pinned.target A.calls ∧
                Paired.Pinned.target A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.public_at_64

/--
info: @Meter.Compile.APQ2.fixture_at_64 : ∀ {s : FirstFold.Setup} (B : Meter.Compile.APQ2.Processor)
  (A : Meter.Compile.APQ2.Strategy),
  Meter.Compile.Body.Realizes B (Paired.Public.extract s Paired.PublicFixture.context Paired.PublicFixture.table) →
    Example.pin? = some s →
      ∀ {ceiling : Meter.Cost},
        (Meter.Compile.APQ2.cost B A).Fits ceiling →
          A.calls + 101 ≤ 2 ^ 64 →
            Meter.Matrix.Limit Meter.Compile.APQ2.Ports s ceiling (235 / 256 * Paired.Pinned.target A.calls) →
              Meter.Circuit.probability A Qrom.xor
                    (Paired.PublicFixture.failure (Meter.Compile.packet Meter.Compile.APQ2.cap) s) ≤
                  Paired.Pinned.target A.calls ∧
                Paired.Pinned.target A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.fixture_at_64

/--
info: 'Cryptix.CertiAkita.Meter.Compile.octet_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.octet_bit

/--
info: 'Cryptix.CertiAkita.Meter.Compile.gap_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.gap_exists

/--
info: 'Cryptix.CertiAkita.Meter.Compile.extent_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.extent_le

/--
info: 'Cryptix.CertiAkita.Meter.Compile.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.live

/--
info: 'Cryptix.CertiAkita.Meter.Compile.packet_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.packet_size

/--
info: 'Cryptix.CertiAkita.Meter.Compile.packet_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.packet_bit

/--
info: 'Cryptix.CertiAkita.Meter.Compile.row_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.row_slots

/--
info: 'Cryptix.CertiAkita.Meter.Compile.extent_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.extent_slots

/--
info: 'Cryptix.CertiAkita.Meter.Compile.packet_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.packet_slots

/--
info: 'Cryptix.CertiAkita.Meter.Compile.packet_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.packet_empty

/--
info: 'Cryptix.CertiAkita.Meter.Compile.mask_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.mask_run

/--
info: 'Cryptix.CertiAkita.Meter.Compile.maskAll_length' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.maskAll_length

/--
info: 'Cryptix.CertiAkita.Meter.Compile.maskAll_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.maskAll_run

/--
info: 'Cryptix.CertiAkita.Meter.Compile.slot_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.slot_length

/--
info: 'Cryptix.CertiAkita.Meter.Compile.slot_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.slot_off

/--
info: 'Cryptix.CertiAkita.Meter.Compile.slot_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.slot_run

/--
info: 'Cryptix.CertiAkita.Meter.Compile.segment_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.segment_next

/--
info: 'Cryptix.CertiAkita.Meter.Compile.segment_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.segment_length

/--
info: 'Cryptix.CertiAkita.Meter.Compile.normalize_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.normalize_length

/--
info: 'Cryptix.CertiAkita.Meter.Compile.normalize_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.normalize_empty

/--
info: 'Cryptix.CertiAkita.Meter.Compile.normalize_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.normalize_off

/--
info: 'Cryptix.CertiAkita.Meter.Compile.active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.active

/--
info: 'Cryptix.CertiAkita.Meter.Compile.segment_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.segment_run

/--
info: 'Cryptix.CertiAkita.Meter.Compile.normalize_emits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.normalize_emits

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Body.width_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Body.width_min

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Body.loaded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Body.loaded

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Body.emits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Body.emits

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Body.packet_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Body.packet_cost

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Body.from_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Body.from_word

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Body.from_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Body.from_bytes

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Body.realizes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Body.realizes_iff

/--
info: 'Cryptix.CertiAkita.Meter.Compile.left_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.left_bit

/--
info: 'Cryptix.CertiAkita.Meter.Compile.right_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.right_bit

/--
info: 'Cryptix.CertiAkita.Meter.Compile.split_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.split_iff

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.measured_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.measured_iff

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.parse_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.parse_iff

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.emitted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.emitted

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.parsed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.parsed

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.packet_resources' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.packet_resources

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.bill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.bill

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.cost_eq

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.public_at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.public_at_64

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.fixture_at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.fixture_at_64
