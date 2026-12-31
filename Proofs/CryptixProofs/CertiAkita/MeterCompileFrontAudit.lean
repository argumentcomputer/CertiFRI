import CryptixProofs.CertiAkita.MeterCompileAudit
import CryptixProofs.CertiAkita.MeterCompileGuarded

/-!
# Pinned APQ2 guard and body composition

The guard reads the normalized minimum-length bit, tag and commitment.
The suffix is charged and must implement the inner extractor on the
actual claim, as well as the zero-call branch for rejected frames.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir Cryptix.CertiAkita.OuterAir.Paired.Pinned
  Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Oracle Cryptix.CertiBlake2b

/--
info: structure Cryptix.CertiAkita.Meter.Compile.Test (n : ℕ) : Type
number of parameters: 1
fields:
  Cryptix.CertiAkita.Meter.Compile.Test.flag : Fin n
  Cryptix.CertiAkita.Meter.Compile.Test.tmp : Fin n
  Cryptix.CertiAkita.Meter.Compile.Test.distinct : self.flag ≠ self.tmp
constructor:
  Cryptix.CertiAkita.Meter.Compile.Test.mk {n : ℕ} (flag tmp : Fin n) (distinct : flag ≠ tmp) : Meter.Compile.Test n
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Test

/--
info: def Cryptix.CertiAkita.Meter.Compile.Test.safe : {n : ℕ} → Meter.Compile.Test n → Fin n → Prop :=
fun {n} t i => i ≠ t.flag ∧ i ≠ t.tmp
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Test.safe

/--
info: def Cryptix.CertiAkita.Meter.Compile.Test.agree : {n : ℕ} → Meter.Word n → List (Fin n × Bool) → Prop :=
fun {n} s xs => ∀ x ∈ xs, s x.1 = x.2
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Test.agree

/--
info: def Cryptix.CertiAkita.Meter.Compile.Test.start : {n : ℕ} → Meter.Compile.Test n → Fin n → List (Meter.BitOp n) :=
fun {n} t src => [Meter.BitOp.nand t.flag src src, Meter.BitOp.nand t.flag t.flag t.flag]
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Test.start

/--
info: def Cryptix.CertiAkita.Meter.Compile.Test.literal : {n : ℕ} →
  Meter.Compile.Test n → Fin n × Bool → List (Meter.BitOp n) :=
fun {n} t x =>
  if x.2 = true then Meter.BitOp.lit t.tmp false :: Meter.Compile.mask x.1 t.flag
  else Meter.BitOp.nand t.tmp x.1 x.1 :: Meter.Compile.mask t.tmp t.flag
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Test.literal

/--
info: def Cryptix.CertiAkita.Meter.Compile.Test.tests : {n : ℕ} →
  Meter.Compile.Test n → List (Fin n × Bool) → List (Meter.BitOp n) :=
fun {n} t xs => List.flatMap t.literal xs
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Test.tests

/--
info: def Cryptix.CertiAkita.Meter.Compile.Test.code : {n : ℕ} →
  Meter.Compile.Test n → Fin n → List (Fin n × Bool) → List (Meter.BitOp n) :=
fun {n} t src xs => t.start src ++ t.tests xs ++ [Meter.BitOp.lit t.tmp false]
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.Test.code

/--
info: def Cryptix.CertiAkita.Meter.Compile.checks : {n k : ℕ} → Meter.Packet.Wires n k → ByteArray → List (Fin n × Bool) :=
fun {n k} out b =>
  List.map
    (fun z =>
      have p := finProdFinEquiv.symm z;
      (out (p.1, p.2.succ), Meter.Packet.bit b (p.1, p.2.succ)))
    (List.finRange (k * 8))
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.checks

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.tag : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → Meter.Packet.Wires n 4 :=
fun {n} out => Meter.Compile.left out
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.tag

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.rest : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → Meter.Packet.Wires n 99995 :=
fun {n} out => Meter.Compile.right out
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.rest

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.claim : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → Meter.Packet.Wires n 64 :=
fun {n} out => Meter.Compile.left (Meter.Compile.APQ2.Front.rest out)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.claim

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.tailBytes : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → Meter.Packet.Wires n 99931 :=
fun {n} out => Meter.Compile.right (Meter.Compile.APQ2.Front.rest out)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.tailBytes

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.commitment : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → Meter.Packet.Wires n 256 :=
fun {n} out => Meter.Compile.left (Meter.Compile.APQ2.Front.tailBytes out)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.commitment

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.payload : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → Meter.Packet.Wires n 99675 :=
fun {n} out => Meter.Compile.right (Meter.Compile.APQ2.Front.tailBytes out)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.payload

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.labels : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → List (Fin n × Bool) :=
fun {n} out =>
  Meter.Compile.checks (Meter.Compile.APQ2.Front.tag out) Paired.Public.header ++
    Meter.Compile.checks (Meter.Compile.APQ2.Front.commitment out) (Fp128.encode Example.commitment)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.labels

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.Pass : FirstFold.Setup → ByteArray → Prop :=
fun s bs => ∃ st b, Paired.Public.parse? bs = some (st, b) ∧ Paired.Public.matchesTable s Paired.PublicFixture.table st
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.Pass

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.Disjoint : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → Meter.Compile.Test n → Prop :=
fun {n} out t => ∀ (p : Fin Meter.Compile.APQ2.cap × Fin 9), t.safe (out p)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.Disjoint

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.code : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → Meter.Compile.Test n → List (Meter.BitOp n) :=
fun {n} out t => t.code (out (323, 0)) (Meter.Compile.APQ2.Front.labels out)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.code

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.run : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → Meter.Compile.Test n → Meter.Word n → Meter.Word n :=
fun {n} out t m => Meter.BitOp.run (Meter.Compile.APQ2.Front.code out t) m
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.run

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.commands : {n : ℕ} →
  Meter.Packet.Wires n Meter.Compile.APQ2.cap → Meter.Compile.Test n → List (Meter.Command n) :=
fun {n} out t => List.map Meter.Command.bit (Meter.Compile.APQ2.Front.code out t)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.commands

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.layout : {n : ℕ} →
  Meter.Compile.APQ2.cap * 9 + 2 ≤ n → Meter.Packet.Wires n Meter.Compile.APQ2.cap :=
fun {n} space => finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb ⋯)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.layout

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.control : {n : ℕ} →
  Meter.Compile.APQ2.cap * 9 + 2 ≤ n → Meter.Compile.Test n :=
fun {n} space => { flag := ⟨Meter.Compile.APQ2.cap * 9, ⋯⟩, tmp := ⟨Meter.Compile.APQ2.cap * 9 + 1, ⋯⟩, distinct := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.control

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.prepend : (B : Meter.Compile.APQ2.Processor) →
  Meter.Compile.Test B.width → Meter.Compile.APQ2.Processor :=
fun B t =>
  { width := B.width, packet := B.packet, output := B.output, bus := B.bus,
    code := Meter.Compile.APQ2.Front.commands B.packet t ++ B.code }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.prepend

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.afterGuard : (B : Meter.Compile.APQ2.Processor) →
  Meter.Compile.Test B.width → ByteArray → Meter.Word B.width :=
fun B t bs => Meter.Compile.APQ2.Front.run B.packet t (Meter.load B.packet (Meter.Packet.bit bs) fun x => false)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.afterGuard

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.Implements : (B : Meter.Compile.APQ2.Processor) →
  Meter.Word B.width → Paired.Public.Hash → Sequence.Comp Paired.Public.Domain (Option MatrixWitness.Witness) → Prop :=
fun B m H script =>
  ∃ u,
    Meter.Command.run Meter.Compile.APQ2.Ports B.bus H B.code m = some u ∧
      u.log = OracleReplay.trace H script ∧
        Meter.Compile.APQ2.Ports.result.code (OracleComp.run H script) = some (u.memory ∘ ⇑B.output)
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.Implements

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.Continues : (B : Meter.Compile.APQ2.Processor) →
  Meter.Compile.Test B.width → FirstFold.Setup → (Digest64 → OuterGkr.Context) → Prop :=
fun B t s ctx =>
  ∀ (bs : ByteArray),
    bs.size ≤ Meter.Compile.APQ2.cap →
      ∀ (H : Paired.Public.Hash),
        have m := Meter.Compile.APQ2.Front.afterGuard B t bs;
        (m t.flag = false → Meter.Compile.APQ2.Front.Implements B m H (OracleComp.pure none)) ∧
          (m t.flag = true →
            ∀ (st : Paired.Public.Statement) (b : ByteArray),
              Meter.Compile.APQ2.Fields B.packet m st b →
                st.cm = Example.commitment →
                  Meter.Compile.APQ2.Front.Implements B m H
                    (Paired.Family.extract s (Paired.Public.contextOf ctx) Paired.PublicFixture.table st b))
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.Continues

/--
info: def Cryptix.CertiAkita.Meter.Compile.APQ2.Front.charge : Meter.Compile.APQ2.Processor →
  Meter.Compile.APQ2.Strategy → Meter.Cost :=
fun B A =>
  { time := (Meter.Circuit.tape A).length + B.code.length + 2 * B.width + 54955217, width := 2 * B.width + 16979928,
    calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#print Meter.Compile.APQ2.Front.charge

/--
info: @Meter.Compile.Test.tests_length : ∀ {n : ℕ} (t : Meter.Compile.Test n) (xs : List (Fin n × Bool)),
  (t.tests xs).length = 3 * xs.length
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Test.tests_length

/--
info: @Meter.Compile.Test.code_length : ∀ {n : ℕ} (t : Meter.Compile.Test n) (src : Fin n) (xs : List (Fin n × Bool)),
  (t.code src xs).length = 2 + 3 * xs.length + 1
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Test.code_length

/--
info: @Meter.Compile.Test.literal_off : ∀ {n : ℕ} (t : Meter.Compile.Test n) (s : Meter.Word n) (x : Fin n × Bool)
  {i : Fin n}, t.safe i → Meter.BitOp.run (t.literal x) s i = s i
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Test.literal_off

/--
info: @Meter.Compile.Test.literal_flag : ∀ {n : ℕ} (t : Meter.Compile.Test n) (s : Meter.Word n) (x : Fin n × Bool),
  t.safe x.1 → (Meter.BitOp.run (t.literal x) s t.flag = true ↔ s t.flag = true ∧ s x.1 = x.2)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Test.literal_flag

/--
info: @Meter.Compile.Test.tests_flag : ∀ {n : ℕ} (t : Meter.Compile.Test n) (s : Meter.Word n) (xs : List (Fin n × Bool)),
  (∀ x ∈ xs, t.safe x.1) →
    (Meter.BitOp.run (t.tests xs) s t.flag = true ↔ s t.flag = true ∧ Meter.Compile.Test.agree s xs)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Test.tests_flag

/--
info: @Meter.Compile.Test.tests_off : ∀ {n : ℕ} (t : Meter.Compile.Test n) (s : Meter.Word n) (xs : List (Fin n × Bool))
  {i : Fin n}, t.safe i → Meter.BitOp.run (t.tests xs) s i = s i
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Test.tests_off

/--
info: @Meter.Compile.Test.start_off : ∀ {n : ℕ} (t : Meter.Compile.Test n) (s : Meter.Word n) (src : Fin n) {i : Fin n},
  t.safe i → Meter.BitOp.run (t.start src) s i = s i
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Test.start_off

/--
info: @Meter.Compile.Test.start_flag : ∀ {n : ℕ} (t : Meter.Compile.Test n) (s : Meter.Word n) (src : Fin n),
  Meter.BitOp.run (t.start src) s t.flag = s src
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Test.start_flag

/--
info: @Meter.Compile.Test.result : ∀ {n : ℕ} (t : Meter.Compile.Test n) (s : Meter.Word n) (src : Fin n)
  (xs : List (Fin n × Bool)),
  (∀ x ∈ xs, t.safe x.1) →
    (Meter.BitOp.run (t.code src xs) s t.flag = true ↔ s src = true ∧ Meter.Compile.Test.agree s xs)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Test.result

/--
info: @Meter.Compile.Test.unchanged : ∀ {n : ℕ} (t : Meter.Compile.Test n) (s : Meter.Word n) (src : Fin n)
  (xs : List (Fin n × Bool)) {i : Fin n}, t.safe i → Meter.BitOp.run (t.code src xs) s i = s i
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Test.unchanged

/--
info: @Meter.Compile.Test.cleared : ∀ {n : ℕ} (t : Meter.Compile.Test n) (s : Meter.Word n) (src : Fin n)
  (xs : List (Fin n × Bool)), Meter.BitOp.run (t.code src xs) s t.tmp = false
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.Test.cleared

/--
info: @Meter.Compile.checks_length : ∀ {n k : ℕ} (out : Meter.Packet.Wires n k) (b : ByteArray),
  (Meter.Compile.checks out b).length = k * 8
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.checks_length

/--
info: @Meter.Compile.checks_safe : ∀ {n k : ℕ} {t : Meter.Compile.Test n} {out : Meter.Packet.Wires n k},
  (∀ (p : Fin k × Fin 9), t.safe (out p)) → ∀ (b : ByteArray), ∀ x ∈ Meter.Compile.checks out b, t.safe x.1
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.checks_safe

/--
info: @Meter.Compile.checks_iff : ∀ {n k : ℕ} {s : Meter.Word n} {out : Meter.Packet.Wires n k} {b : ByteArray},
  b.size = k →
    (∀ (i : Fin k), s (out (i, 0)) = true) →
      (Meter.Compile.Test.agree s (Meter.Compile.checks out b) ↔ Meter.Packet.Emits out s b)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.checks_iff

/--
info: @Meter.Compile.split_checks : ∀ {n : ℕ} (s : Meter.Word n) (a b : List (Fin n × Bool)),
  Meter.Compile.Test.agree s (a ++ b) ↔ Meter.Compile.Test.agree s a ∧ Meter.Compile.Test.agree s b
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.split_checks

/--
info: @Meter.Compile.local_commands : ∀ {n : ℕ} {X Y W α : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  (F : Meter.Format X Y W α) (bus : Meter.Bus F.keyWidth Y n) (H : X → Y) (ops : List (Meter.BitOp n))
  (s : Meter.Word n),
  Meter.Command.run F bus H (List.map Meter.Command.bit ops) s =
    some { memory := Meter.BitOp.run ops s, log := [], ticks := ops.length }
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.local_commands

/--
info: @Meter.Compile.cut : ∀ {n l r : ℕ} {out : Meter.Packet.Wires n (l + r)} {m : Meter.Word n} {b : ByteArray},
  Meter.Packet.Emits out m b →
    l ≤ b.size →
      ∃ a c,
        a.size = l ∧
          b.size = l + c.size ∧
            Meter.Packet.Emits (Meter.Compile.left out) m a ∧ Meter.Packet.Emits (Meter.Compile.right out) m c
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.cut

/--
info: @Meter.Compile.APQ2.Front.digest : ∀ {c : ByteArray}, c.size = 64 → ∃ d, d.toBytes = c
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.digest

/--
info: @Meter.Compile.APQ2.Front.split : ∀ {n : ℕ} {out : Meter.Packet.Wires n Meter.Compile.APQ2.cap} {m : Meter.Word n}
  {bs : ByteArray},
  Meter.Packet.Emits out m bs →
    324 ≤ bs.size →
      ∃ a c d b,
        a.size = 4 ∧
          c.size = 64 ∧
            d.size = 256 ∧
              Meter.Packet.Emits (Meter.Compile.APQ2.Front.tag out) m a ∧
                Meter.Packet.Emits (Meter.Compile.APQ2.Front.claim out) m c ∧
                  Meter.Packet.Emits (Meter.Compile.APQ2.Front.commitment out) m d ∧
                    Meter.Packet.Emits (Meter.Compile.APQ2.Front.payload out) m b
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.split

/--
info: @Meter.Compile.APQ2.Front.matches_iff : ∀ {s : FirstFold.Setup},
  Example.pin? = some s →
    ∀ (st : Paired.Public.Statement),
      Paired.Public.matchesTable s Paired.PublicFixture.table st ↔ st.cm = Example.commitment
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.matches_iff

/--
info: @Meter.Compile.APQ2.Front.fields_iff : ∀ {n : ℕ} {out : Meter.Packet.Wires n Meter.Compile.APQ2.cap} {m : Meter.Word n}
  {bs : ByteArray} {s : FirstFold.Setup},
  Example.pin? = some s →
    Meter.Packet.Emits out m bs →
      (Meter.Compile.APQ2.Front.Pass s bs ↔
        324 ≤ bs.size ∧
          Meter.Packet.Emits (Meter.Compile.APQ2.Front.tag out) m Paired.Public.header ∧
            Meter.Packet.Emits (Meter.Compile.APQ2.Front.commitment out) m (Fp128.encode Example.commitment))
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.fields_iff

/--
info: @Meter.Compile.APQ2.Front.checks_iff_pass : ∀ {n : ℕ} {out : Meter.Packet.Wires n Meter.Compile.APQ2.cap}
  {m : Meter.Word n} {bs : ByteArray} {s : FirstFold.Setup},
  Example.pin? = some s →
    Meter.Packet.Emits out m bs →
      (m (out (323, 0)) = true ∧ Meter.Compile.Test.agree m (Meter.Compile.APQ2.Front.labels out) ↔
        Meter.Compile.APQ2.Front.Pass s bs)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.checks_iff_pass

/--
info: @Meter.Compile.APQ2.Front.counts : ∀ {n : ℕ} (out : Meter.Packet.Wires n Meter.Compile.APQ2.cap),
  (Meter.Compile.checks (Meter.Compile.APQ2.Front.tag out) Paired.Public.header).length = 32 ∧
    (Meter.Compile.checks (Meter.Compile.APQ2.Front.commitment out) (Fp128.encode Example.commitment)).length = 2048 ∧
      (Meter.Compile.APQ2.Front.labels out).length = 2080
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.counts

/--
info: @Meter.Compile.APQ2.Front.cost : ∀ {n : ℕ} (out : Meter.Packet.Wires n Meter.Compile.APQ2.cap)
  (t : Meter.Compile.Test n), (Meter.Compile.APQ2.Front.commands out t).length = 6243
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.cost

/--
info: @Meter.Compile.APQ2.Front.executed : ∀ {n : ℕ} (out : Meter.Packet.Wires n Meter.Compile.APQ2.cap)
  (t : Meter.Compile.Test n) (bus : Meter.Bus Meter.Compile.APQ2.Ports.keyWidth Digest64 n) (H : Paired.Public.Hash)
  (m : Meter.Word n),
  Meter.Command.run Meter.Compile.APQ2.Ports bus H (Meter.Compile.APQ2.Front.commands out t) m =
    some { memory := Meter.Compile.APQ2.Front.run out t m, log := [], ticks := 6243 }
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.executed

/--
info: @Meter.Compile.APQ2.Front.labels_safe : ∀ {n : ℕ} {out : Meter.Packet.Wires n Meter.Compile.APQ2.cap}
  {t : Meter.Compile.Test n},
  Meter.Compile.APQ2.Front.Disjoint out t → ∀ x ∈ Meter.Compile.APQ2.Front.labels out, t.safe x.1
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.labels_safe

/--
info: @Meter.Compile.APQ2.Front.clean : ∀ {n : ℕ} {out : Meter.Packet.Wires n Meter.Compile.APQ2.cap}
  {t : Meter.Compile.Test n} {m : Meter.Word n} {bs : ByteArray},
  Meter.Compile.APQ2.Front.Disjoint out t →
    Meter.Packet.Emits out m bs →
      Meter.Packet.Emits out (Meter.Compile.APQ2.Front.run out t m) bs ∧
        Meter.Compile.APQ2.Front.run out t m t.tmp = false
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.clean

/--
info: @Meter.Compile.APQ2.Front.decides : ∀ {n : ℕ} {out : Meter.Packet.Wires n Meter.Compile.APQ2.cap}
  {t : Meter.Compile.Test n} {m : Meter.Word n} {bs : ByteArray} {s : FirstFold.Setup},
  Example.pin? = some s →
    Meter.Compile.APQ2.Front.Disjoint out t →
      Meter.Packet.Emits out m bs →
        (Meter.Compile.APQ2.Front.run out t m t.flag = true ↔
          ∃ st b, Paired.Public.parse? bs = some (st, b) ∧ Paired.Public.matchesTable s Paired.PublicFixture.table st)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.decides

/--
info: @Meter.Compile.APQ2.Front.accepted : ∀ {n : ℕ} {out : Meter.Packet.Wires n Meter.Compile.APQ2.cap}
  {t : Meter.Compile.Test n} {m : Meter.Word n} {bs : ByteArray} {s : FirstFold.Setup},
  Example.pin? = some s →
    Meter.Compile.APQ2.Front.Disjoint out t →
      Meter.Packet.Emits out m bs →
        Meter.Compile.APQ2.Front.run out t m t.flag = true →
          ∀ (ctx : Digest64 → OuterGkr.Context),
            ∃ st b,
              Meter.Compile.APQ2.Fields out (Meter.Compile.APQ2.Front.run out t m) st b ∧
                st.cm = Example.commitment ∧
                  Paired.Public.extract s ctx Paired.PublicFixture.table bs =
                    Paired.Family.extract s (Paired.Public.contextOf ctx) Paired.PublicFixture.table st b
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.accepted

/--
info: @Meter.Compile.APQ2.Front.rejected : ∀ {n : ℕ} {out : Meter.Packet.Wires n Meter.Compile.APQ2.cap}
  {t : Meter.Compile.Test n} {m : Meter.Word n} {bs : ByteArray} {s : FirstFold.Setup},
  Example.pin? = some s →
    Meter.Compile.APQ2.Front.Disjoint out t →
      Meter.Packet.Emits out m bs →
        Meter.Compile.APQ2.Front.run out t m t.flag = false →
          ∀ (ctx : Digest64 → OuterGkr.Context),
            Paired.Public.extract s ctx Paired.PublicFixture.table bs = OracleComp.pure none
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.rejected

/--
info: @Meter.Compile.APQ2.Front.placed : ∀ {n : ℕ} (space : Meter.Compile.APQ2.cap * 9 + 2 ≤ n),
  Meter.Compile.APQ2.Front.Disjoint (Meter.Compile.APQ2.Front.layout space) (Meter.Compile.APQ2.Front.control space)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.placed

/--
info: Meter.Compile.APQ2.Front.charge_eq : ∀ (B : Meter.Compile.APQ2.Processor) (t : Meter.Compile.Test B.width)
  (A : Meter.Compile.APQ2.Strategy),
  Meter.Compile.APQ2.cost (Meter.Compile.APQ2.Front.prepend B t) A = Meter.Compile.APQ2.Front.charge B A
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.charge_eq

/--
info: @Meter.Compile.APQ2.Front.dispatch : ∀ {B : Meter.Compile.APQ2.Processor} {t : Meter.Compile.Test B.width}
  {s : FirstFold.Setup} {ctx : Digest64 → OuterGkr.Context},
  Example.pin? = some s →
    Meter.Compile.APQ2.Front.Disjoint B.packet t →
      Meter.Compile.APQ2.Front.Continues B t s ctx →
        ∀ (bs : ByteArray),
          bs.size ≤ Meter.Compile.APQ2.cap →
            ∀ (H : Paired.Public.Hash),
              Meter.Compile.APQ2.Front.Implements B (Meter.Compile.APQ2.Front.afterGuard B t bs) H
                (Paired.Public.extract s ctx Paired.PublicFixture.table bs)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.dispatch

/--
info: @Meter.Compile.APQ2.Front.realizes : ∀ {B : Meter.Compile.APQ2.Processor} {t : Meter.Compile.Test B.width}
  {s : FirstFold.Setup} {ctx : Digest64 → OuterGkr.Context},
  Example.pin? = some s →
    Meter.Compile.APQ2.Front.Disjoint B.packet t →
      Meter.Compile.APQ2.Front.Continues B t s ctx →
        Meter.Compile.Body.Realizes (Meter.Compile.APQ2.Front.prepend B t)
          (Paired.Public.extract s ctx Paired.PublicFixture.table)
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.realizes

/--
info: @Meter.Compile.APQ2.Front.guarded_at_64 : ∀ {B : Meter.Compile.APQ2.Processor} {t : Meter.Compile.Test B.width}
  {s : FirstFold.Setup},
  Example.pin? = some s →
    Meter.Compile.APQ2.Front.Disjoint B.packet t →
      Meter.Compile.APQ2.Front.Continues B t s Paired.PublicFixture.context →
        ∀ (A : Meter.Compile.APQ2.Strategy) {ceiling : Meter.Cost},
          (Meter.Compile.APQ2.Front.charge B A).Fits ceiling →
            A.calls + 101 ≤ 2 ^ 64 →
              Meter.Matrix.Limit Meter.Compile.APQ2.Ports s ceiling (235 / 256 * Paired.Pinned.target A.calls) →
                Meter.Circuit.probability A Qrom.xor
                      (Paired.PublicFixture.failure (Meter.Compile.packet Meter.Compile.APQ2.cap) s) ≤
                    Paired.Pinned.target A.calls ∧
                  Paired.Pinned.target A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Meter.Compile.APQ2.Front.guarded_at_64

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Test.tests_length' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Test.tests_length

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Test.code_length' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Test.code_length

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Test.literal_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Test.literal_off

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Test.literal_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Test.literal_flag

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Test.tests_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Test.tests_flag

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Test.tests_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Test.tests_off

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Test.start_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Test.start_off

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Test.start_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Test.start_flag

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Test.result' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Test.result

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Test.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Test.unchanged

/--
info: 'Cryptix.CertiAkita.Meter.Compile.Test.cleared' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.Test.cleared

/--
info: 'Cryptix.CertiAkita.Meter.Compile.checks_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.checks_length

/--
info: 'Cryptix.CertiAkita.Meter.Compile.checks_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.checks_safe

/--
info: 'Cryptix.CertiAkita.Meter.Compile.checks_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.checks_iff

/--
info: 'Cryptix.CertiAkita.Meter.Compile.split_checks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.split_checks

/--
info: 'Cryptix.CertiAkita.Meter.Compile.local_commands' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.local_commands

/--
info: 'Cryptix.CertiAkita.Meter.Compile.cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.cut

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.digest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.digest

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.split

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.matches_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.matches_iff

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.fields_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.fields_iff

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.checks_iff_pass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.checks_iff_pass

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.counts

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.cost

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.executed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.executed

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.labels_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.labels_safe

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.clean

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.decides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.decides

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.accepted

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.rejected

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.placed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.placed

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.charge_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.charge_eq

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.dispatch

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.realizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.realizes

/--
info: 'Cryptix.CertiAkita.Meter.Compile.APQ2.Front.guarded_at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Meter.Compile.APQ2.Front.guarded_at_64
