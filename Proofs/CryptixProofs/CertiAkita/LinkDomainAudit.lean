import CryptixProofs.CertiAkita.LinkResult
import CryptixProofs.CertiAkita.LinkPathSecurity

/-! Exact framed addresses, counter rows and the ambient oracle. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.LinkDigest.put : ByteArray → ByteArray → ByteArray :=
fun acc part => Cryptix.CertiFRI.P3.V7.pushU64LE acc part.size.toUInt64 ++ part
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.put

/--
info: def Cryptix.CertiAkita.LinkDigest.payload : List ByteArray → ByteArray :=
fun xs => List.foldl Cryptix.CertiAkita.LinkDigest.put ByteArray.empty xs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.payload

/--
info: def Cryptix.CertiAkita.LinkDigest.label : Cryptix.CertiAkita.LinkDigest.Addr → ByteArray × ByteArray :=
fun a =>
  ((Cryptix.CertiAkita.LinkDigest.tag a).toUTF8,
    Cryptix.CertiAkita.LinkDigest.payload (Cryptix.CertiAkita.LinkDigest.parts a))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.label

/--
info: def Cryptix.CertiAkita.LinkDigest.concrete : ByteArray × ByteArray → Cryptix.CertiBlake2b.Digest64 :=
fun v => Cryptix.CertiBlake2b.hashWithPersonal v.1 v.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.concrete

/--
info: def Cryptix.CertiAkita.LinkDigest.fullLabel : Cryptix.CertiAkita.LinkDigest.FullAddr → ByteArray × ByteArray :=
fun a =>
  ((Cryptix.CertiAkita.LinkDigest.fullTag a).toUTF8,
    Cryptix.CertiAkita.LinkDigest.payload (Cryptix.CertiAkita.LinkDigest.fullParts a))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.fullLabel

/--
info: structure Cryptix.CertiAkita.LinkDigest.Seed : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkDigest.Seed.ctx : ByteArray
  Cryptix.CertiAkita.LinkDigest.Seed.root : Cryptix.CertiBlake2b.Digest64
  Cryptix.CertiAkita.LinkDigest.Seed.air : ByteArray
  Cryptix.CertiAkita.LinkDigest.Seed.nonce : Fin 16
  Cryptix.CertiAkita.LinkDigest.Seed.ctxSize : self.ctx.size = 280
  Cryptix.CertiAkita.LinkDigest.Seed.airBound : self.air.size ≤ 2 ^ 20
constructor:
  Cryptix.CertiAkita.LinkDigest.Seed.mk (ctx : ByteArray) (root : Cryptix.CertiBlake2b.Digest64) (air : ByteArray)
    (nonce : Fin 16) (ctxSize : ctx.size = 280) (airBound : air.size ≤ 2 ^ 20) : Cryptix.CertiAkita.LinkDigest.Seed
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.Seed

/--
info: structure Cryptix.CertiAkita.LinkDigest.Bind : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkDigest.Bind.seed : Cryptix.CertiBlake2b.Digest64
  Cryptix.CertiAkita.LinkDigest.Bind.reports : ByteArray
  Cryptix.CertiAkita.LinkDigest.Bind.size : self.reports.size = 17904
constructor:
  Cryptix.CertiAkita.LinkDigest.Bind.mk (seed : Cryptix.CertiBlake2b.Digest64) (reports : ByteArray)
    (size : reports.size = 17904) : Cryptix.CertiAkita.LinkDigest.Bind
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.Bind

/--
info: inductive Cryptix.CertiAkita.LinkDigest.Key : Type
number of parameters: 0
constructors:
Cryptix.CertiAkita.LinkDigest.Key.start : Cryptix.CertiAkita.LinkDigest.Seed → Cryptix.CertiAkita.LinkDigest.Key
Cryptix.CertiAkita.LinkDigest.Key.bind : Cryptix.CertiAkita.LinkDigest.Bind → Cryptix.CertiAkita.LinkDigest.Key
Cryptix.CertiAkita.LinkDigest.Key.step : Cryptix.CertiAkita.LinkDigest.Message → Cryptix.CertiAkita.LinkDigest.Key
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.Key

/--
info: def Cryptix.CertiAkita.LinkDigest.Key.prev : Cryptix.CertiAkita.LinkDigest.Key → Cryptix.CertiBlake2b.Digest64 :=
fun x =>
  match x with
  | Cryptix.CertiAkita.LinkDigest.Key.start x => x.root
  | Cryptix.CertiAkita.LinkDigest.Key.bind x => x.seed
  | Cryptix.CertiAkita.LinkDigest.Key.step x => x.prev
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.Key.prev

/--
info: @[reducible] def Cryptix.CertiAkita.LinkDigest.FullAddr : Type :=
Cryptix.CertiAkita.Qrom.Chain.Address Cryptix.CertiAkita.LinkDigest.Key 15
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.FullAddr

/--
info: @[reducible] def Cryptix.CertiAkita.LinkDigest.Full : Type :=
Cryptix.CertiAkita.Qrom.Chain.Oracle Cryptix.CertiAkita.LinkDigest.Key 15
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.Full

/--
info: def Cryptix.CertiAkita.LinkDigest.fullTag : Cryptix.CertiAkita.LinkDigest.FullAddr → String :=
fun x =>
  match x with
  | Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.start x) => "IX.Akita.LSeed01"
  | Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.bind x) => "IX.Akita.LBody01"
  | Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.step x) => Cryptix.CertiAkita.LinkDigest.tag (Sum.inl x)
  | Sum.inr t => Cryptix.CertiAkita.LinkDigest.tag (Sum.inr t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.fullTag

/--
info: def Cryptix.CertiAkita.LinkDigest.fullParts : Cryptix.CertiAkita.LinkDigest.FullAddr → List ByteArray :=
fun x =>
  match x with
  | Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.start x) =>
    [x.ctx, x.root.toBytes, x.air, Cryptix.CertiAkita.Fp128.le 4 ↑x.nonce]
  | Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.bind x) => [x.seed.toBytes, x.reports]
  | Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.step x) => Cryptix.CertiAkita.LinkDigest.parts (Sum.inl x)
  | Sum.inr t => Cryptix.CertiAkita.LinkDigest.parts (Sum.inr t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.fullParts

/--
info: def Cryptix.CertiAkita.LinkDigest.fullHash : Cryptix.CertiAkita.LinkDigest.Full :=
fun a =>
  Cryptix.CertiAkita.LinkDigest.toDigest
    (Cryptix.CertiAkita.WideAir.hashParts (Cryptix.CertiAkita.LinkDigest.fullTag a)
      (Cryptix.CertiAkita.LinkDigest.fullParts a))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.fullHash

/--
info: @[reducible] def Cryptix.CertiAkita.LinkDigest.toDigest : Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ →
  Cryptix.CertiBlake2b.Digest64 :=
Cryptix.CertiBlake2b.P3Bridge.ofP3Digest
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.toDigest

/--
info: structure Cryptix.CertiAkita.LinkDigest.Message : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkDigest.Message.prev : Cryptix.CertiBlake2b.Digest64
  Cryptix.CertiAkita.LinkDigest.Message.index : Fin 32
  Cryptix.CertiAkita.LinkDigest.Message.c0 : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.LinkDigest.Message.c2 : Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.LinkDigest.Message.mk (prev : Cryptix.CertiBlake2b.Digest64) (index : Fin 32)
    (c0 c2 : Cryptix.CertiAkita.Fp128.F) : Cryptix.CertiAkita.LinkDigest.Message
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.Message

/--
info: @[reducible] def Cryptix.CertiAkita.LinkDigest.Addr : Type :=
Cryptix.CertiAkita.Qrom.Chain.Address Cryptix.CertiAkita.LinkDigest.Message 15
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.Addr

/--
info: @[reducible] def Cryptix.CertiAkita.LinkDigest.Oracle : Type :=
Cryptix.CertiAkita.Qrom.Chain.Oracle Cryptix.CertiAkita.LinkDigest.Message 15
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.Oracle

/--
info: @[reducible] def Cryptix.CertiAkita.LinkDigest.Row : Type :=
Cryptix.CertiAkita.Qrom.Chain.Row 15
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.Row

/--
info: def Cryptix.CertiAkita.LinkDigest.row : Cryptix.CertiAkita.LinkDigest.Oracle →
  Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkDigest.Row :=
fun H d i => H (Sum.inr (((), d), i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.row

/--
info: def Cryptix.CertiAkita.LinkDigest.body : Cryptix.CertiAkita.LinkDigest.Message → ByteArray :=
fun m => Cryptix.CertiAkita.Fp128.le 16 ↑m.c0 ++ Cryptix.CertiAkita.Fp128.le 16 ↑m.c2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.body

/--
info: def Cryptix.CertiAkita.LinkDigest.tag : Cryptix.CertiAkita.LinkDigest.Addr → String :=
fun x =>
  match x with
  | Sum.inl val => "IX.Akita.LStep01"
  | Sum.inr val => "IX.Akita.LDraw01"
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.tag

/--
info: def Cryptix.CertiAkita.LinkDigest.parts : Cryptix.CertiAkita.LinkDigest.Addr → List ByteArray :=
fun x =>
  match x with
  | Sum.inl m => [m.prev.toBytes, Cryptix.CertiAkita.Fp128.le 4 ↑m.index, Cryptix.CertiAkita.LinkDigest.body m]
  | Sum.inr ((fst, d), i) => [d.toBytes, Cryptix.CertiAkita.Fp128.le 4 3, Cryptix.CertiAkita.Fp128.le 4 ↑i]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.parts

/--
info: def Cryptix.CertiAkita.LinkDigest.hash : Cryptix.CertiAkita.LinkDigest.Oracle :=
fun a =>
  Cryptix.CertiAkita.LinkDigest.toDigest
    (Cryptix.CertiAkita.WideAir.hashParts (Cryptix.CertiAkita.LinkDigest.tag a) (Cryptix.CertiAkita.LinkDigest.parts a))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.hash

/--
info: def Cryptix.CertiAkita.LinkDigest.trial : Cryptix.CertiAkita.LinkDigest.Row → ℕ → Option Cryptix.CertiAkita.Fp128.F :=
fun v i => if hi : i < 16 then Cryptix.CertiAkita.Fp128.readScalar? (v ⟨i, hi⟩).toBytes 0 else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.trial

/--
info: def Cryptix.CertiAkita.LinkDigest.read : Cryptix.CertiAkita.LinkDigest.Row → Option Cryptix.CertiAkita.Fp128.F :=
fun v => List.findSome? (Cryptix.CertiAkita.LinkDigest.trial v) (List.range 16)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.read

/--
info: structure Cryptix.CertiAkita.LinkDigest.Space : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkDigest.Space.personal : ByteArray
  Cryptix.CertiAkita.LinkDigest.Space.message : ByteArray
  Cryptix.CertiAkita.LinkDigest.Space.personalSize : self.personal.size = 16
  Cryptix.CertiAkita.LinkDigest.Space.messageBound : self.message.size ≤ 2 ^ 20 + 380
constructor:
  Cryptix.CertiAkita.LinkDigest.Space.mk (personal message : ByteArray) (personalSize : personal.size = 16)
    (messageBound : message.size ≤ 2 ^ 20 + 380) : Cryptix.CertiAkita.LinkDigest.Space
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.Space

/--
info: def Cryptix.CertiAkita.LinkDigest.Space.label : Cryptix.CertiAkita.LinkDigest.Space → ByteArray × ByteArray :=
fun x => (x.personal, x.message)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.Space.label

/--
info: def Cryptix.CertiAkita.LinkDigest.blake : Cryptix.CertiAkita.LinkDigest.Space → Cryptix.CertiBlake2b.Digest64 :=
fun x => Cryptix.CertiBlake2b.hashWithPersonal x.personal x.message
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.blake

/--
info: def Cryptix.CertiAkita.LinkDigest.place : Cryptix.CertiAkita.LinkDigest.FullAddr ↪
  Cryptix.CertiAkita.LinkDigest.Space :=
{
  toFun := fun a =>
    { personal := (Cryptix.CertiAkita.LinkDigest.fullLabel a).1,
      message := (Cryptix.CertiAkita.LinkDigest.fullLabel a).2,
      personalSize := Cryptix.CertiAkita.LinkDigest.place._proof_1 a,
      messageBound := Cryptix.CertiAkita.LinkDigest.place._proof_2 a },
  inj' := Cryptix.CertiAkita.LinkDigest.place._proof_3 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.place

/--
info: def Cryptix.CertiAkita.LinkDigest.messageBytes : Cryptix.CertiAkita.LinkDigest.FullAddr → ℕ :=
fun x =>
  match x with
  | Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.start s) => 380 + s.air.size
  | Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.bind x) => 17984
  | Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.step x) => 124
  | Sum.inr val => 96
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkDigest.messageBytes

/--
info: Cryptix.CertiAkita.LinkDigest.concrete_eq : ∀ (s : String) (xs : List ByteArray),
  Cryptix.CertiAkita.LinkDigest.concrete (s.toUTF8, Cryptix.CertiAkita.LinkDigest.payload xs) =
    Cryptix.CertiAkita.LinkDigest.toDigest (Cryptix.CertiAkita.WideAir.hashParts s xs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.concrete_eq

/--
info: Cryptix.CertiAkita.LinkDigest.hash_label : ∀ (a : Cryptix.CertiAkita.LinkDigest.Addr),
  Cryptix.CertiAkita.LinkDigest.hash a = Cryptix.CertiAkita.LinkDigest.concrete (Cryptix.CertiAkita.LinkDigest.label a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.hash_label

/--
info: Cryptix.CertiAkita.LinkDigest.put_size : ∀ (a b : ByteArray),
  (Cryptix.CertiAkita.LinkDigest.put a b).size = a.size + 8 + b.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.put_size

/--
info: @Cryptix.CertiAkita.LinkDigest.put_inj : ∀ {a b x y : ByteArray},
  Cryptix.CertiAkita.LinkDigest.put a x = Cryptix.CertiAkita.LinkDigest.put b y →
    a.size = b.size ∨ x.size = y.size → a = b ∧ x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.put_inj

/--
info: @Cryptix.CertiAkita.LinkDigest.index_inj : ∀ {n : ℕ},
  n ≤ 32 → ∀ {i j : Fin n}, Cryptix.CertiAkita.Fp128.le 4 ↑i = Cryptix.CertiAkita.Fp128.le 4 ↑j → i = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.index_inj

/--
info: @Cryptix.CertiAkita.LinkDigest.step_inj : ∀ {x y : Cryptix.CertiAkita.LinkDigest.Message},
  Cryptix.CertiAkita.LinkDigest.payload (Cryptix.CertiAkita.LinkDigest.parts (Sum.inl x)) =
      Cryptix.CertiAkita.LinkDigest.payload (Cryptix.CertiAkita.LinkDigest.parts (Sum.inl y)) →
    x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.step_inj

/--
info: @Cryptix.CertiAkita.LinkDigest.draw_inj : ∀ {a b : (Unit × Cryptix.CertiBlake2b.Digest64) × Fin 16},
  Cryptix.CertiAkita.LinkDigest.payload (Cryptix.CertiAkita.LinkDigest.parts (Sum.inr a)) =
      Cryptix.CertiAkita.LinkDigest.payload (Cryptix.CertiAkita.LinkDigest.parts (Sum.inr b)) →
    a = b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.draw_inj

/--
info: Cryptix.CertiAkita.LinkDigest.label_injective : Function.Injective Cryptix.CertiAkita.LinkDigest.label
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.label_injective

/--
info: Cryptix.CertiAkita.LinkDigest.fullHash_label : ∀ (a : Cryptix.CertiAkita.LinkDigest.FullAddr),
  Cryptix.CertiAkita.LinkDigest.fullHash a =
    Cryptix.CertiAkita.LinkDigest.concrete (Cryptix.CertiAkita.LinkDigest.fullLabel a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.fullHash_label

/--
info: @Cryptix.CertiAkita.LinkDigest.start_inj : ∀ {x y : Cryptix.CertiAkita.LinkDigest.Seed},
  Cryptix.CertiAkita.LinkDigest.payload
        (Cryptix.CertiAkita.LinkDigest.fullParts (Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.start x))) =
      Cryptix.CertiAkita.LinkDigest.payload
        (Cryptix.CertiAkita.LinkDigest.fullParts (Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.start y))) →
    x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.start_inj

/--
info: @Cryptix.CertiAkita.LinkDigest.bind_inj : ∀ {x y : Cryptix.CertiAkita.LinkDigest.Bind},
  Cryptix.CertiAkita.LinkDigest.payload
        (Cryptix.CertiAkita.LinkDigest.fullParts (Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.bind x))) =
      Cryptix.CertiAkita.LinkDigest.payload
        (Cryptix.CertiAkita.LinkDigest.fullParts (Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.bind y))) →
    x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.bind_inj

/--
info: Cryptix.CertiAkita.LinkDigest.fullLabel_injective : Function.Injective Cryptix.CertiAkita.LinkDigest.fullLabel
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.fullLabel_injective

/--
info: Cryptix.CertiAkita.LinkDigest.fullLabel_size : ∀ (a : Cryptix.CertiAkita.LinkDigest.FullAddr),
  (Cryptix.CertiAkita.LinkDigest.fullLabel a).1.size = 16 ∧
    (Cryptix.CertiAkita.LinkDigest.fullLabel a).2.size ≤ 2 ^ 20 + 380
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.fullLabel_size

/--
info: Cryptix.CertiAkita.LinkDigest.start_hash : ∀ (ctx : ByteArray) (d : Cryptix.CertiFRI.P3.Digest64) (air : ByteArray)
  (nonce : Fin 16) (size : ctx.size = 280) (bound : air.size ≤ 2 ^ 20),
  Cryptix.CertiAkita.LinkDigest.fullHash
      (Sum.inl
        (Cryptix.CertiAkita.LinkDigest.Key.start
          { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest d, air := air, nonce := nonce, ctxSize := size,
            airBound := bound })) =
    Cryptix.CertiAkita.LinkDigest.toDigest (Cryptix.CertiAkita.LinkWire.seedHash ctx d air ↑nonce)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.start_hash

/--
info: Cryptix.CertiAkita.LinkDigest.bind_hash : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (wire : ByteArray)
  (size : (wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart).size = 17904),
  Cryptix.CertiAkita.LinkDigest.fullHash
      (Sum.inl
        (Cryptix.CertiAkita.LinkDigest.Key.bind
          { seed := Cryptix.CertiAkita.LinkDigest.toDigest d,
            reports := wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart, size := size })) =
    Cryptix.CertiAkita.LinkDigest.toDigest (Cryptix.CertiAkita.LinkWire.bodyHash d wire)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.bind_hash

/--
info: Cryptix.CertiAkita.LinkDigest.full_step : ∀ (m : Cryptix.CertiAkita.LinkDigest.Message),
  Cryptix.CertiAkita.LinkDigest.fullHash (Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.step m)) =
    Cryptix.CertiAkita.LinkDigest.hash (Sum.inl m)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.full_step

/--
info: Cryptix.CertiAkita.LinkDigest.full_draw : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 16),
  Cryptix.CertiAkita.LinkDigest.fullHash (Sum.inr (((), d), i)) =
    Cryptix.CertiAkita.LinkDigest.row Cryptix.CertiAkita.LinkDigest.hash d i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.full_draw

/--
info: Cryptix.CertiAkita.LinkDigest.step_hash : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : Fin 32)
  (x y : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.LinkDigest.hash
      (Sum.inl { prev := Cryptix.CertiAkita.LinkDigest.toDigest d, index := i, c0 := x, c2 := y }) =
    Cryptix.CertiAkita.LinkDigest.toDigest
      (Cryptix.CertiAkita.LinkWire.stepHash d (↑i)
        (Cryptix.CertiAkita.Fp128.le 16 ↑x ++ Cryptix.CertiAkita.Fp128.le 16 ↑y))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.step_hash

/--
info: Cryptix.CertiAkita.LinkDigest.draw_hash : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : Fin 16),
  Cryptix.CertiAkita.LinkDigest.row Cryptix.CertiAkita.LinkDigest.hash (Cryptix.CertiAkita.LinkDigest.toDigest d) i =
    Cryptix.CertiAkita.LinkDigest.toDigest
      (Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LDraw01"
        [d.toBytes, Cryptix.CertiAkita.Fp128.le 4 3, Cryptix.CertiAkita.Fp128.le 4 ↑i])
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.draw_hash

/--
info: Cryptix.CertiAkita.LinkDigest.read_hash : ∀ (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.LinkDigest.read
      (Cryptix.CertiAkita.LinkDigest.row Cryptix.CertiAkita.LinkDigest.hash
        (Cryptix.CertiAkita.LinkDigest.toDigest d)) =
    Cryptix.CertiAkita.LinkWire.draw? d 3
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.read_hash

/--
info: Cryptix.CertiAkita.LinkDigest.digest_rate : ∀ (x : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiFRI.Oracle.FractionLE (fun d => Cryptix.CertiAkita.Fp128.readScalar? d.toBytes 0 = some x) (1 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.digest_rate

/--
info: Cryptix.CertiAkita.LinkDigest.trial_rate : ∀ (x : Cryptix.CertiAkita.Fp128.F),
  ∀ i < 16, Cryptix.CertiFRI.Oracle.FractionLE (fun v => Cryptix.CertiAkita.LinkDigest.trial v i = some x) (1 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.trial_rate

/--
info: Cryptix.CertiAkita.LinkDigest.read_rate : ∀ (x : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiFRI.Oracle.FractionLE (fun v => Cryptix.CertiAkita.LinkDigest.read v = some x) (16 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.read_rate

/--
info: Cryptix.CertiAkita.LinkDigest.Space.label_injective : Function.Injective Cryptix.CertiAkita.LinkDigest.Space.label
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.Space.label_injective

/--
info: Cryptix.CertiAkita.LinkDigest.Space.covers : ∀ (p m : ByteArray),
  (∃ x, x.label = (p, m)) ↔ p.size = 16 ∧ m.size ≤ 2 ^ 20 + 380
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.Space.covers

/--
info: Cryptix.CertiAkita.LinkDigest.input_width : ∀ (x : Cryptix.CertiAkita.LinkDigest.Space),
  x.personal.size = 16 ∧ x.message.size ≤ 2 ^ 20 + 380 ∧ (Cryptix.CertiAkita.LinkDigest.blake x).toBytes.size = 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.input_width

/--
info: Cryptix.CertiAkita.LinkDigest.place_label : ∀ (a : Cryptix.CertiAkita.LinkDigest.FullAddr),
  (Cryptix.CertiAkita.LinkDigest.place a).label = Cryptix.CertiAkita.LinkDigest.fullLabel a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.place_label

/--
info: Cryptix.CertiAkita.LinkDigest.place_hash : Cryptix.CertiAkita.LinkDigest.blake ∘ ⇑Cryptix.CertiAkita.LinkDigest.place =
  Cryptix.CertiAkita.LinkDigest.fullHash
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.place_hash

/--
info: @Cryptix.CertiAkita.LinkDigest.distinct : ∀ {a b : Cryptix.CertiAkita.LinkDigest.FullAddr},
  a ≠ b → (Cryptix.CertiAkita.LinkDigest.place a).label ≠ (Cryptix.CertiAkita.LinkDigest.place b).label
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.distinct

/--
info: Cryptix.CertiAkita.LinkDigest.place_start : ∀ (s : Cryptix.CertiAkita.LinkDigest.Seed),
  (Cryptix.CertiAkita.LinkDigest.place (Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.start s))).label =
    ("IX.Akita.LSeed01".toUTF8,
      Cryptix.CertiAkita.LinkDigest.payload [s.ctx, s.root.toBytes, s.air, Cryptix.CertiAkita.Fp128.le 4 ↑s.nonce])
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.place_start

/--
info: Cryptix.CertiAkita.LinkDigest.place_bind : ∀ (b : Cryptix.CertiAkita.LinkDigest.Bind),
  (Cryptix.CertiAkita.LinkDigest.place (Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.bind b))).label =
    ("IX.Akita.LBody01".toUTF8, Cryptix.CertiAkita.LinkDigest.payload [b.seed.toBytes, b.reports])
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.place_bind

/--
info: Cryptix.CertiAkita.LinkDigest.place_step : ∀ (m : Cryptix.CertiAkita.LinkDigest.Message),
  (Cryptix.CertiAkita.LinkDigest.place (Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.step m))).label =
    ("IX.Akita.LStep01".toUTF8,
      Cryptix.CertiAkita.LinkDigest.payload
        [m.prev.toBytes, Cryptix.CertiAkita.Fp128.le 4 ↑m.index,
          Cryptix.CertiAkita.Fp128.le 16 ↑m.c0 ++ Cryptix.CertiAkita.Fp128.le 16 ↑m.c2])
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.place_step

/--
info: Cryptix.CertiAkita.LinkDigest.place_draw : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 16),
  (Cryptix.CertiAkita.LinkDigest.place (Sum.inr (((), d), i))).label =
    ("IX.Akita.LDraw01".toUTF8,
      Cryptix.CertiAkita.LinkDigest.payload
        [d.toBytes, Cryptix.CertiAkita.Fp128.le 4 3, Cryptix.CertiAkita.Fp128.le 4 ↑i])
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.place_draw

/--
info: Cryptix.CertiAkita.LinkDigest.place_width : ∀ (a : Cryptix.CertiAkita.LinkDigest.FullAddr),
  (Cryptix.CertiAkita.LinkDigest.place a).personal.size = 16 ∧
    (Cryptix.CertiAkita.LinkDigest.place a).message.size = Cryptix.CertiAkita.LinkDigest.messageBytes a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkDigest.place_width

/--
info: 'Cryptix.CertiAkita.LinkDigest.concrete_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.concrete_eq

/--
info: 'Cryptix.CertiAkita.LinkDigest.hash_label' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.hash_label

/--
info: 'Cryptix.CertiAkita.LinkDigest.put_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.put_size

/--
info: 'Cryptix.CertiAkita.LinkDigest.put_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.put_inj

/--
info: 'Cryptix.CertiAkita.LinkDigest.index_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.index_inj

/--
info: 'Cryptix.CertiAkita.LinkDigest.step_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.step_inj

/--
info: 'Cryptix.CertiAkita.LinkDigest.draw_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.draw_inj

/--
info: 'Cryptix.CertiAkita.LinkDigest.label_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.label_injective

/--
info: 'Cryptix.CertiAkita.LinkDigest.fullHash_label' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.fullHash_label

/--
info: 'Cryptix.CertiAkita.LinkDigest.start_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.start_inj

/--
info: 'Cryptix.CertiAkita.LinkDigest.bind_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.bind_inj

/--
info: 'Cryptix.CertiAkita.LinkDigest.fullLabel_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.fullLabel_injective

/--
info: 'Cryptix.CertiAkita.LinkDigest.fullLabel_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.fullLabel_size

/--
info: 'Cryptix.CertiAkita.LinkDigest.start_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.start_hash

/--
info: 'Cryptix.CertiAkita.LinkDigest.bind_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.bind_hash

/--
info: 'Cryptix.CertiAkita.LinkDigest.full_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.full_step

/--
info: 'Cryptix.CertiAkita.LinkDigest.full_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.full_draw

/--
info: 'Cryptix.CertiAkita.LinkDigest.step_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.step_hash

/--
info: 'Cryptix.CertiAkita.LinkDigest.draw_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.draw_hash

/--
info: 'Cryptix.CertiAkita.LinkDigest.read_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.read_hash

/--
info: 'Cryptix.CertiAkita.LinkDigest.digest_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.digest_rate

/--
info: 'Cryptix.CertiAkita.LinkDigest.trial_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.trial_rate

/--
info: 'Cryptix.CertiAkita.LinkDigest.read_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.read_rate

/--
info: 'Cryptix.CertiAkita.LinkDigest.Space.label_injective' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.Space.label_injective

/--
info: 'Cryptix.CertiAkita.LinkDigest.Space.covers' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.Space.covers

/--
info: 'Cryptix.CertiAkita.LinkDigest.input_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.input_width

/--
info: 'Cryptix.CertiAkita.LinkDigest.place_label' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.place_label

/--
info: 'Cryptix.CertiAkita.LinkDigest.place_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.place_hash

/--
info: 'Cryptix.CertiAkita.LinkDigest.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.distinct

/--
info: 'Cryptix.CertiAkita.LinkDigest.place_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.place_start

/--
info: 'Cryptix.CertiAkita.LinkDigest.place_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.place_bind

/--
info: 'Cryptix.CertiAkita.LinkDigest.place_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.place_step

/--
info: 'Cryptix.CertiAkita.LinkDigest.place_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.place_draw

/--
info: 'Cryptix.CertiAkita.LinkDigest.place_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkDigest.place_width
