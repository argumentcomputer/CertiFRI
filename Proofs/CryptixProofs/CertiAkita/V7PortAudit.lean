import CryptixProofs.CertiAkita.V7PortBound

/-!
# Tagged postprocessor semantics and reservation checks

Address and work registers, log transport and the exact price are
pinned separately from the remaining byte implementation and
computational hypotheses.
-/

set_option pp.proofs true
open Cryptix.CertiAkita.V7.Port

/--
info: def Cryptix.CertiAkita.V7.Port.encoding : {Z : Type} →
  {z : ℕ} →
    (Z ↪ Cryptix.CertiAkita.Meter.Word z) →
      Cryptix.CertiAkita.OuterAir.Paired.Family.Domain Cryptix.CertiAkita.OuterAir.Paired.Public.Statement ⊕ Z →
        Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.Meter.Compile.APQ2.Ports.keyWidth + (z + 1)) :=
fun {Z} {z} inner x =>
  match x with
  | Sum.inl x => Fin.append (Cryptix.CertiAkita.Meter.Compile.APQ2.Ports.key x) fun x => false
  | Sum.inr y => Fin.append (fun x => false) (Fin.cons true (inner y))
-/
#guard_msgs (whitespace := lax) in
#print encoding

/--
info: def Cryptix.CertiAkita.V7.Port.format : {Z : Type} →
  [inst : Fintype Z] →
    {z : ℕ} →
      (Z ↪ Cryptix.CertiAkita.Meter.Word z) →
        Cryptix.CertiAkita.Meter.Format
          (Cryptix.CertiAkita.OuterAir.Paired.Family.Domain Cryptix.CertiAkita.OuterAir.Paired.Public.Statement ⊕ Z)
          Cryptix.CertiBlake2b.Digest64 (OutputWord (z + 1))
          (Option Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Witness) :=
fun {Z} [Fintype Z] {z} inner =>
  { keyWidth := Cryptix.CertiAkita.Meter.Compile.APQ2.Ports.keyWidth + (z + 1),
    key := { toFun := encoding inner, inj' := injective inner },
    answer := Cryptix.CertiAkita.Meter.Compile.APQ2.Ports.answer,
    work := (Cryptix.CertiAkita.Meter.Matrix.portCast format._proof_1).toEmbedding,
    result := Cryptix.CertiAkita.Meter.Compile.APQ2.Ports.result }
-/
#guard_msgs (whitespace := lax) in
#print format

/--
info: def Cryptix.CertiAkita.V7.Port.frame : {j : ℕ} → OutputWord j → ByteArray :=
fun {j} w =>
  Cryptix.CertiAkita.Meter.Compile.packet Cryptix.CertiAkita.Meter.Compile.APQ2.cap fun i => w (Fin.castAdd j i)
-/
#guard_msgs (whitespace := lax) in
#print frame

/--
info: def Cryptix.CertiAkita.V7.Port.loadMap : (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) →
  (j : ℕ) → Fin (Cryptix.CertiAkita.Meter.Compile.APQ2.cap * 9 + j) ↪ Fin (B.width + j) :=
fun B j =>
  have left := finProdFinEquiv.symm.toEmbedding.trans B.packet;
  finSumFinEquiv.symm.toEmbedding.trans
    ((left.sumMap (Function.Embedding.refl (Fin j))).trans finSumFinEquiv.toEmbedding)
-/
#guard_msgs (whitespace := lax) in
#print loadMap

/--
info: def Cryptix.CertiAkita.V7.Port.input : (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) →
  (j : ℕ) → Fin (Cryptix.CertiAkita.Meter.bits (OutputWord j)) ↪ Fin (B.width + j) :=
fun B j => (finCongr (input._proof_1 j)).toEmbedding.trans (loadMap B j)
-/
#guard_msgs (whitespace := lax) in
#print input

/--
info: def Cryptix.CertiAkita.V7.Port.positions : (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) →
  (j : ℕ) → Cryptix.CertiAkita.Meter.Packet.Wires (B.width + j) Cryptix.CertiAkita.Meter.Compile.APQ2.cap :=
fun B j => Function.Embedding.trans B.packet (Fin.castAddEmb j)
-/
#guard_msgs (whitespace := lax) in
#print positions

/--
info: def Cryptix.CertiAkita.V7.Port.cost : {Z : Type} →
  [inst : Fintype Z] →
    Cryptix.CertiAkita.Meter.Compile.APQ2.Processor → {j : ℕ} → Strategy Z j → Cryptix.CertiAkita.Meter.Cost :=
fun {Z} [Fintype Z] B {j} A =>
  { time := (Cryptix.CertiAkita.Meter.Circuit.tape A).length + B.code.length + 2 * B.width + 54948974 + 306 * j,
    width := 2 * B.width + 16979928 + 103 * j, calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#print cost

/--
info: def Cryptix.CertiAkita.V7.Port.plan : {Z : Type} →
  [inst : Fintype Z] →
    {z : ℕ} →
      (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z) →
        Cryptix.CertiAkita.Meter.Compile.APQ2.Processor → Cryptix.CertiAkita.Meter.Plan (format inner) :=
fun {Z} [Fintype Z] {z} inner B =>
  { width := B.width + (z + 1), capacity := Cryptix.CertiAkita.Meter.Compile.APQ2.cap, input := input B (z + 1),
    packet := positions B (z + 1), output := Cryptix.CertiAkita.Meter.V7Bus.wires (z + 1) B.output,
    bus := (adapt inner).bus B.bus, prepare := Cryptix.CertiAkita.Meter.Compile.normalize (positions B (z + 1)),
    code := Cryptix.CertiAkita.Meter.V7Bus.code (z + 1) B.code }
-/
#guard_msgs (whitespace := lax) in
#print plan

/--
info: def Cryptix.CertiAkita.V7.Port.lift : {Z : Type} →
  [inst : Fintype Z] →
    {z : ℕ} →
      (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z) →
        (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) →
          (script : Cryptix.CertiAkita.Meter.Compile.APQ2.Request) →
            Cryptix.CertiAkita.Meter.Compile.Body.Realizes B script →
              (∀ (b : ByteArray), (script b).QueryBound 100) →
                Cryptix.CertiAkita.Meter.Realization (format inner) frame
                  (fun b => Cryptix.CertiAkita.OuterAir.Sequence.move Sum.inl (script b)) 100 :=
fun {Z} [Fintype Z] {z} inner B script body bound =>
  { plan := plan inner B, bounded := lift._proof_1 script bound, emits := normalized inner B,
    executes := execute inner B script body }
-/
#guard_msgs (whitespace := lax) in
#print lift

/--
info: def Cryptix.CertiAkita.V7.Port.realized : {sys : Cryptix.CertiAkita.V7.System5} →
  {b : Cryptix.CertiFRI.Stark.BatchBounds} →
    {z : ℕ} →
      (inner : Cryptix.CertiAkita.V7.Checked.Index sys b ↪ Cryptix.CertiAkita.Meter.Word z) →
        {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} →
          {ctx : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context} →
            {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} →
              (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) →
                Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
                    (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) →
                  Cryptix.CertiAkita.Meter.Realization (format inner) frame
                    (Cryptix.CertiAkita.V7.Combined.extractor sys b s ctx table) 100 :=
fun {sys} {b} {z} inner {s} {ctx} {table} B body =>
  lift inner B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) body
    (Cryptix.CertiAkita.OuterAir.Paired.Public.extract_cost s ctx table)
-/
#guard_msgs (whitespace := lax) in
#print realized

/--
info: @disjoint : ∀ {Z : Type} {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z)
  (x : Cryptix.CertiAkita.OuterAir.Paired.Family.Domain Cryptix.CertiAkita.OuterAir.Paired.Public.Statement) (y : Z),
  encoding inner (Sum.inl x) ≠ encoding inner (Sum.inr y)
-/
#guard_msgs (whitespace := lax) in
#check @disjoint

/--
info: @injective : ∀ {Z : Type} {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z), Function.Injective (encoding inner)
-/
#guard_msgs (whitespace := lax) in
#check @injective

/--
info: @lengths : ∀ {Z : Type} [inst : Fintype Z] {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z),
  (format inner).keyWidth = 162333 + (z + 1) ∧
    Cryptix.CertiAkita.Meter.logWidth (format inner).keyWidth Cryptix.CertiBlake2b.Digest64 = 162846 + (z + 1) ∧
      Cryptix.CertiAkita.Meter.ioTicks (format inner).keyWidth Cryptix.CertiBlake2b.Digest64 = 325691 + 2 * (z + 1) ∧
        (format inner).result.width = 532483
-/
#guard_msgs (whitespace := lax) in
#check @lengths

/--
info: @frame_append : ∀ {j : ℕ} (u : Cryptix.CertiAkita.Meter.Compile.APQ2.Register) (v : Cryptix.CertiAkita.Meter.Word j),
  frame (Fin.append u v) = Cryptix.CertiAkita.Meter.Compile.packet Cryptix.CertiAkita.Meter.Compile.APQ2.cap u
-/
#guard_msgs (whitespace := lax) in
#check @frame_append

/--
info: @cover : ∀ {j : ℕ} (b : ByteArray) (v : Cryptix.CertiAkita.Meter.Word j),
  b.size < 100000 →
    ∃ w, frame w = b ∧ ∀ (i : Fin j), w (Fin.natAdd (Cryptix.CertiAkita.Meter.Compile.APQ2.cap * 9) i) = v i
-/
#guard_msgs (whitespace := lax) in
#check @cover

/--
info: loadMap_left : ∀ (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (j : ℕ)
  (i : Fin Cryptix.CertiAkita.Meter.Compile.APQ2.cap × Fin 9),
  (loadMap B j) (Fin.castAdd j (finProdFinEquiv i)) = Fin.castAdd j (B.packet i)
-/
#guard_msgs (whitespace := lax) in
#check @loadMap_left

/--
info: loadMap_right : ∀ (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (j : ℕ) (i : Fin j),
  (loadMap B j) (Fin.natAdd (Cryptix.CertiAkita.Meter.Compile.APQ2.cap * 9) i) = Fin.natAdd B.width i
-/
#guard_msgs (whitespace := lax) in
#check @loadMap_right

/--
info: @Cryptix.CertiAkita.V7.Port.read : ∀ {Z : Type} [inst : Fintype Z] {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z)
  (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (w : OutputWord (z + 1))
  (i : Fin (Cryptix.CertiAkita.Meter.Compile.APQ2.cap * 9 + (z + 1))),
  Cryptix.CertiAkita.Meter.load (input B (z + 1)) ((format inner).work w) (fun x => false) ((loadMap B (z + 1)) i) = w i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Port.read

/--
info: @emitted : ∀ {Z : Type} [inst : Fintype Z] {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z)
  (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (w : OutputWord (z + 1)),
  have out := positions B (z + 1);
  have mem := Cryptix.CertiAkita.Meter.load (input B (z + 1)) ((format inner).work w) fun x => false;
  Cryptix.CertiAkita.Meter.Packet.Emits out
    (Cryptix.CertiAkita.Meter.BitOp.run (Cryptix.CertiAkita.Meter.Compile.normalize out) mem) (frame w)
-/
#guard_msgs (whitespace := lax) in
#check @emitted

/--
info: @account : ∀ {Z : Type} [inst : Fintype Z] {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z)
  (p : Cryptix.CertiAkita.Meter.Plan (format inner)) (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
  (A : Strategy Z (z + 1)),
  p.width = B.width + (z + 1) →
    p.capacity = Cryptix.CertiAkita.Meter.Compile.APQ2.cap →
      p.prepare.length = 18 * Cryptix.CertiAkita.Meter.Compile.APQ2.cap →
        p.code.length = B.code.length →
          (Cryptix.CertiAkita.Meter.Circuit.portCost A (format inner)).seq (p.reserve 100) = cost B A
-/
#guard_msgs (whitespace := lax) in
#check @account

/--
info: @adapt : ∀ {Z : Type} [inst : Fintype Z] {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z),
  Cryptix.CertiAkita.Meter.V7Bus.Extension Cryptix.CertiAkita.Meter.Compile.APQ2.Ports (format inner) (z + 1)
-/
#guard_msgs (whitespace := lax) in
#check @adapt

/--
info: @normalized : ∀ {Z : Type} [inst : Fintype Z] {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z)
  (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (w : OutputWord (z + 1)),
  Cryptix.CertiAkita.Meter.Packet.Emits (plan inner B).packet ((plan inner B).materialize w) (frame w)
-/
#guard_msgs (whitespace := lax) in
#check @normalized

/--
info: @measured_cost : ∀ {Z : Type} [inst : Fintype Z] {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z)
  (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (A : Strategy Z (z + 1)),
  (Cryptix.CertiAkita.Meter.Circuit.portCost A (format inner)).seq ((plan inner B).reserve 100) = cost B A
-/
#guard_msgs (whitespace := lax) in
#check @measured_cost

/--
info: @run : ∀ {Z : Type} [inst : Fintype Z] {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z)
  (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (w : OutputWord (z + 1))
  (H :
    Cryptix.CertiAkita.OuterAir.Paired.Family.Domain Cryptix.CertiAkita.OuterAir.Paired.Public.Statement ⊕ Z →
      Cryptix.CertiBlake2b.Digest64),
  (plan inner B).run w H =
    Cryptix.CertiAkita.Meter.Command.run (format inner) ((adapt inner).bus B.bus) H
      (Cryptix.CertiAkita.Meter.V7Bus.code (z + 1) B.code)
      (Cryptix.CertiAkita.Meter.load (Cryptix.CertiAkita.Meter.V7Bus.wires (z + 1) B.packet)
        (Cryptix.CertiAkita.Meter.Packet.bit (frame w)) fun x => false)
-/
#guard_msgs (whitespace := lax) in
#check @run

/--
info: @execute : ∀ {Z : Type} [inst : Fintype Z] {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z)
  (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (script : Cryptix.CertiAkita.Meter.Compile.APQ2.Request),
  Cryptix.CertiAkita.Meter.Compile.Body.Realizes B script →
    ∀ (w : OutputWord (z + 1))
      (H :
        Cryptix.CertiAkita.OuterAir.Paired.Family.Domain Cryptix.CertiAkita.OuterAir.Paired.Public.Statement ⊕ Z →
          Cryptix.CertiBlake2b.Digest64),
      ∃ t,
        (plan inner B).run w H = some t ∧
          t.log =
              Cryptix.CertiAkita.OracleReplay.trace H
                (Cryptix.CertiAkita.OuterAir.Sequence.move Sum.inl (script (frame w))) ∧
            (plan inner B).returns t
              (Cryptix.CertiFRI.Oracle.OracleComp.run H
                (Cryptix.CertiAkita.OuterAir.Sequence.move Sum.inl (script (frame w))))
-/
#guard_msgs (whitespace := lax) in
#check @execute

/--
info: @bill : ∀ {Z : Type} [inst : Fintype Z] {z : ℕ} (inner : Z ↪ Cryptix.CertiAkita.Meter.Word z)
  (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (script : Cryptix.CertiAkita.Meter.Compile.APQ2.Request)
  (body : Cryptix.CertiAkita.Meter.Compile.Body.Realizes B script)
  (bound : ∀ (b : ByteArray), (script b).QueryBound 100) (A : Strategy Z (z + 1)),
  (lift inner B script body bound).cost A = cost B A
-/
#guard_msgs (whitespace := lax) in
#check @bill

/--
info: @charged_cost : ∀ {sys : Cryptix.CertiAkita.V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {z : ℕ}
  (inner : Cryptix.CertiAkita.V7.Checked.Index sys b ↪ Cryptix.CertiAkita.Meter.Word z)
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
  (body :
    Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table))
  (A : Strategy (Cryptix.CertiAkita.V7.Checked.Index sys b) (z + 1)), (realized inner B body).cost A = cost B A
-/
#guard_msgs (whitespace := lax) in
#check @charged_cost

/--
info: @conditional : ∀ {sys : Cryptix.CertiAkita.V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {z : ℕ}
  (inner : Cryptix.CertiAkita.V7.Checked.Index sys b ↪ Cryptix.CertiAkita.Meter.Word z)
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor),
  Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) →
    ∀ (A : Strategy (Cryptix.CertiAkita.V7.Checked.Index sys b) (z + 1)) (init : Cryptix.CertiFRI.P3.Digest64)
      (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
      (attempt : OutputWord (z + 1) → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
      Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned permit s table →
        Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
          Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
            ∀ {ceiling : Cryptix.CertiAkita.Meter.Cost},
              (cost B A).Fits ceiling →
                Cryptix.CertiAkita.V7.Combined.total sys b A.calls ≤ 2 ^ 64 →
                  Cryptix.CertiAkita.Meter.Matrix.Limit (format inner) s ceiling
                      (41 / 256 * Cryptix.CertiAkita.V7.Combined.share sys b A.calls) →
                    Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                          (Cryptix.CertiAkita.V7.Combined.bad sys b init permit s ctx frame attempt) ≤
                        Cryptix.CertiAkita.V7.Combined.share sys b A.calls ∧
                      Cryptix.CertiAkita.V7.Combined.share sys b A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @conditional

/--
info: 'Cryptix.CertiAkita.V7.Port.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms disjoint

/--
info: 'Cryptix.CertiAkita.V7.Port.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms injective

/--
info: 'Cryptix.CertiAkita.V7.Port.lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lengths

/--
info: 'Cryptix.CertiAkita.V7.Port.frame_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frame_append

/--
info: 'Cryptix.CertiAkita.V7.Port.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cover

/--
info: 'Cryptix.CertiAkita.V7.Port.loadMap_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms loadMap_left

/--
info: 'Cryptix.CertiAkita.V7.Port.loadMap_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms loadMap_right

/--
info: 'Cryptix.CertiAkita.V7.Port.read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Port.read

/--
info: 'Cryptix.CertiAkita.V7.Port.emitted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms emitted

/--
info: 'Cryptix.CertiAkita.V7.Port.account' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms account

/--
info: 'Cryptix.CertiAkita.V7.Port.adapt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adapt

/--
info: 'Cryptix.CertiAkita.V7.Port.normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalized

/--
info: 'Cryptix.CertiAkita.V7.Port.measured_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measured_cost

/--
info: 'Cryptix.CertiAkita.V7.Port.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms run

/--
info: 'Cryptix.CertiAkita.V7.Port.execute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms execute

/--
info: 'Cryptix.CertiAkita.V7.Port.bill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bill

/--
info: 'Cryptix.CertiAkita.V7.Port.charged_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms charged_cost

/--
info: 'Cryptix.CertiAkita.V7.Port.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms conditional
