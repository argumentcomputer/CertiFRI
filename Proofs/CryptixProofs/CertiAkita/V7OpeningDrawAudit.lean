import CryptixProofs.CertiAkita.V7OpeningDraw

/-!
# First v7 stage-1 field draw locks

The 41-block window starts at counter zero of the round-one state.
The two probability transfers bound successful tested draws only.
The success bit is necessary because the executable returns zero
also on sampler failure.
-/

open Cryptix.CertiAkita.V7

/--
info: @[reducible] def Cryptix.CertiAkita.V7.OpeningDraw.Stream : Type :=
Fin (2 ^ 64) → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print OpeningDraw.Stream

/--
info: def Cryptix.CertiAkita.V7.OpeningDraw.stream : Physical.Hash → Cryptix.CertiFRI.P3.Digest64 → OpeningDraw.Stream :=
fun H d i => Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (H (Physical.Key.squeeze 1 d (↑i).toUInt64))
-/
#guard_msgs (whitespace := lax) in
#print OpeningDraw.stream

/--
info: def Cryptix.CertiAkita.V7.OpeningDraw.lane : Fin 41 → Fin (2 ^ 64) :=
fun i => Fin.castLE OpeningDraw.lane._proof_1 i
-/
#guard_msgs (whitespace := lax) in
#print OpeningDraw.lane

/--
info: def Cryptix.CertiAkita.V7.OpeningDraw.short : OpeningDraw.Stream → Fin 41 → Cryptix.CertiFRI.P3.Digest64 :=
fun v i => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (v (OpeningDraw.lane i))
-/
#guard_msgs (whitespace := lax) in
#print OpeningDraw.short

/--
info: def Cryptix.CertiAkita.V7.OpeningDraw.read41 : (Fin 41 → Cryptix.CertiFRI.P3.Digest64) →
  Option Cryptix.CertiFRI.P3.Fp5Model :=
fun v =>
  Option.map Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (Cryptix.CertiAkita.V7Sample.ext 64 (Physical.gather 0 v))
-/
#guard_msgs (whitespace := lax) in
#print OpeningDraw.read41

/--
info: def Cryptix.CertiAkita.V7.OpeningDraw.read : OpeningDraw.Stream → Option Cryptix.CertiFRI.P3.Fp5Model :=
fun v => OpeningDraw.read41 (OpeningDraw.short v)
-/
#guard_msgs (whitespace := lax) in
#print OpeningDraw.read

/--
info: OpeningDraw.short_balanced : Cryptix.CertiFRI.Oracle.Balanced OpeningDraw.short
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.short_balanced

/--
info: OpeningDraw.point41 : ∀ (x : Cryptix.CertiFRI.P3.Fp5Model),
  (Cryptix.CertiFRI.Oracle.Program.avg fun v => if OpeningDraw.read41 v = some x then 1 else 0) =
    (1 - Cryptix.CertiAkita.V7Sample.exhaust64) ^ 5 / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.point41

/--
info: OpeningDraw.subuniform41 : Fair.Subuniform OpeningDraw.read41
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.subuniform41

/--
info: OpeningDraw.subuniform : Fair.Subuniform OpeningDraw.read
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.subuniform

/--
info: @OpeningDraw.rate41 : ∀ {P : Cryptix.CertiFRI.P3.Fp5Model → Prop} {ε : ℝ},
  Cryptix.CertiFRI.Oracle.FractionLE P ε →
    Cryptix.CertiFRI.Oracle.FractionLE (fun v => ∃ z, OpeningDraw.read41 v = some z ∧ P z) ε
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.rate41

/--
info: @OpeningDraw.rate : ∀ {P : Cryptix.CertiFRI.P3.Fp5Model → Prop} {ε : ℝ},
  Cryptix.CertiFRI.Oracle.FractionLE P ε →
    Cryptix.CertiFRI.Oracle.FractionLE (fun v => ∃ z, OpeningDraw.read v = some z ∧ P z) ε
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.rate

/--
info: OpeningDraw.window_eq : ∀ (H : Physical.Hash) (d : Cryptix.CertiFRI.P3.Digest64),
  Physical.gather 0 (OpeningDraw.short (OpeningDraw.stream H d)) = Physical.window H 1 d 0 0
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.window_eq

/--
info: OpeningDraw.cursor : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Physical.Cursor H 1 (H (Physical.nextKey H sys vk a)) 0 0
    (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.flush (Physical.firstInput H sys vk a).inner))
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.cursor

/--
info: OpeningDraw.tape : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Physical.input H 320 (Physical.firstInput H sys vk a).inner =
    Physical.window H 1 (H (Physical.nextKey H sys vk a)) 0 0
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.tape

/--
info: OpeningDraw.ext_eq : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  Cryptix.CertiAkita.V7Sample.ext 64 (Physical.window H 1 (H (Physical.nextKey H sys vk a)) 0 0) =
    if (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.firstProgram sys vk a)).2.ok = true then
      some (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.firstProgram sys vk a)).1
    else none
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.ext_eq

/--
info: OpeningDraw.read_eq : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  OpeningDraw.read (OpeningDraw.stream H (H (Physical.nextKey H sys vk a))) =
    if (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.firstProgram sys vk a)).2.ok = true then
      some (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.firstProgram sys vk a)).1.toModel
    else none
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.read_eq

/--
info: OpeningDraw.success : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.firstProgram sys vk a)).2.ok = true →
    OpeningDraw.read (OpeningDraw.stream H (H (Physical.nextKey H sys vk a))) =
      some (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.firstProgram sys vk a)).1.toModel
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.success

/--
info: OpeningDraw.success_iff : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt) (x : Cryptix.CertiFRI.P3.Fp5Model),
  OpeningDraw.read (OpeningDraw.stream H (H (Physical.nextKey H sys vk a))) = some x ↔
    (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.firstProgram sys vk a)).2.ok = true ∧
      (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.firstProgram sys vk a)).1.toModel = x
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.success_iff

/--
info: OpeningDraw.failure_iff : ∀ (H : Physical.Hash) (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  OpeningDraw.read (OpeningDraw.stream H (H (Physical.nextKey H sys vk a))) = none ↔
    (Cryptix.CertiFRI.Oracle.OracleComp.run H (Physical.firstProgram sys vk a)).2.ok = false
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.failure_iff

/--
info: OpeningDraw.concrete_eq : ∀ (sys : Physical.Sys) (vk : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7Duplex.Attempt),
  have z :=
    Cryptix.CertiAkita.V7Duplex.zDraw Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger
      (Cryptix.CertiAkita.V7Duplex.start sys vk) sys a;
  OpeningDraw.read (OpeningDraw.stream Physical.concrete (Physical.concrete (Physical.firstKey sys vk a))) =
    if z.2.ok = true then some z.1.toModel else none
-/
#guard_msgs (whitespace := lax) in
#check @OpeningDraw.concrete_eq

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.short_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.short_balanced

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.point41' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.point41

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.subuniform41' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.subuniform41

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.subuniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.subuniform

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.rate41' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.rate41

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.rate

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.window_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.window_eq

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.cursor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.cursor

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.tape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.tape

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.ext_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.ext_eq

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.read_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.read_eq

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.success' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.success

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.success_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.success_iff

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.failure_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.failure_iff

/--
info: 'Cryptix.CertiAkita.V7.OpeningDraw.concrete_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OpeningDraw.concrete_eq
