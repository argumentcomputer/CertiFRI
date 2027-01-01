import CryptixProofs.CertiAkita.QuadProduct

/-! Canonical extension values and the certified p275 field model. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.QuadField.read? : ByteArray → ℕ → Option Cryptix.CertiAkita.QuadField.E :=
fun b off => do
  let x ← Cryptix.CertiAkita.Fp128.readBounded? Cryptix.CertiAkita.QuadField.p b off
  let y ← Cryptix.CertiAkita.Fp128.readBounded? Cryptix.CertiAkita.QuadField.p b (off + 16)
  pure { re := x, im := y }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.read?

/--
info: @[reducible] def Cryptix.CertiAkita.QuadField.p : ℕ :=
340282366920938463463374607431768211181
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.p

/--
info: @[reducible] def Cryptix.CertiAkita.QuadField.F : Type :=
Fin Cryptix.CertiAkita.QuadField.p
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.F

/--
info: structure Cryptix.CertiAkita.QuadField.E : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadField.E.re : Cryptix.CertiAkita.QuadField.F
  Cryptix.CertiAkita.QuadField.E.im : Cryptix.CertiAkita.QuadField.F
constructor:
  Cryptix.CertiAkita.QuadField.E.mk (re im : Cryptix.CertiAkita.QuadField.F) : Cryptix.CertiAkita.QuadField.E
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.E

/--
info: def Cryptix.CertiAkita.QuadField.embed : Cryptix.CertiAkita.QuadField.F → Cryptix.CertiAkita.QuadField.E :=
fun x => { re := x, im := 0 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.embed

/--
info: def Cryptix.CertiAkita.QuadField.u : Cryptix.CertiAkita.QuadField.E :=
{ re := 0, im := 1 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.u

/--
info: def Cryptix.CertiAkita.QuadField.E.norm : Cryptix.CertiAkita.QuadField.E → Cryptix.CertiAkita.QuadField.F :=
fun x => x.re * x.re - 2 * x.im * x.im
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.E.norm

/--
info: def Cryptix.CertiAkita.QuadField.E.conj : Cryptix.CertiAkita.QuadField.E → Cryptix.CertiAkita.QuadField.E :=
fun x => { re := x.re, im := -x.im }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.E.conj

/--
info: def Cryptix.CertiAkita.QuadField.half : Cryptix.CertiAkita.QuadField.F :=
Fin.ofNat Cryptix.CertiAkita.QuadField.p ((Cryptix.CertiAkita.QuadField.p + 1) / 2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.half

/--
info: def Cryptix.CertiAkita.QuadField.encode : Cryptix.CertiAkita.QuadField.E → ByteArray :=
fun x => Cryptix.CertiAkita.Fp128.le 16 ↑x.re ++ Cryptix.CertiAkita.Fp128.le 16 ↑x.im
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.encode

/--
info: @[reducible] def Cryptix.CertiAkita.QuadRing.Slots : ℕ → Type :=
fun n => Fin n → Cryptix.CertiAkita.QuadField.E × Cryptix.CertiAkita.QuadField.E
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRing.Slots

/--
info: @[reducible] def Cryptix.CertiAkita.QuadRing.Packed : ℕ → Type :=
fun n => Fin 4 → Fin n → Cryptix.CertiAkita.QuadField.F
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRing.Packed

/--
info: def Cryptix.CertiAkita.QuadRing.psi : {n : ℕ} →
  Cryptix.CertiAkita.QuadRing.Slots n → Cryptix.CertiAkita.QuadRing.Packed n :=
fun {n} v k i =>
  match ↑k with
  | 0 => (v i).1.re
  | 1 => (v i).1.im + (v i).2.im
  | 2 => (v i).2.re
  | x => (v i).2.im - (v i).1.im
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRing.psi

/--
info: def Cryptix.CertiAkita.QuadRing.decode : {n : ℕ} →
  Cryptix.CertiAkita.QuadRing.Packed n → Cryptix.CertiAkita.QuadRing.Slots n :=
fun {n} P i =>
  ({ re := P 0 i, im := (P 1 i - P 3 i) * Cryptix.CertiAkita.QuadField.half },
    { re := P 2 i, im := (P 1 i + P 3 i) * Cryptix.CertiAkita.QuadField.half })
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRing.decode

/--
info: def Cryptix.CertiAkita.QuadRing.dot : {n : ℕ} →
  Cryptix.CertiAkita.QuadRing.Slots n → Cryptix.CertiAkita.QuadRing.Slots n → Cryptix.CertiAkita.QuadField.E :=
fun {n} V W => List.foldl (fun z i => z + ((V i).1 * (W i).1 + (V i).2 * (W i).2)) 0 (List.finRange n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRing.dot

/--
info: def Cryptix.CertiAkita.QuadRing.recover : {n : ℕ} →
  Cryptix.CertiAkita.QuadRing.Packed n → Cryptix.CertiAkita.QuadRing.Packed n → Cryptix.CertiAkita.QuadField.E :=
fun {n} P Q =>
  Cryptix.CertiAkita.QuadRing.dot (Cryptix.CertiAkita.QuadRing.decode P) (Cryptix.CertiAkita.QuadRing.decode Q)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRing.recover

/--
info: @[reducible] def Cryptix.CertiAkita.QuadField.L : Type :=
QuadraticAlgebra Cryptix.CertiAkita.QuadField.K 2 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.L

/--
info: def Cryptix.CertiAkita.QuadField.scalar : Cryptix.CertiAkita.QuadField.F → Cryptix.CertiAkita.QuadField.K :=
fun x => x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.scalar

/--
info: def Cryptix.CertiAkita.QuadField.model : Cryptix.CertiAkita.QuadField.E → Cryptix.CertiAkita.QuadField.L :=
fun x => { re := Cryptix.CertiAkita.QuadField.scalar x.re, im := Cryptix.CertiAkita.QuadField.scalar x.im }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.model

/--
info: def Cryptix.CertiAkita.QuadField.equiv : Cryptix.CertiAkita.QuadField.E ≃ Cryptix.CertiAkita.QuadField.L :=
{ toFun := Cryptix.CertiAkita.QuadField.model, invFun := fun z => { re := z.re, im := z.im },
  left_inv := Cryptix.CertiAkita.QuadField.equiv._proof_1, right_inv := Cryptix.CertiAkita.QuadField.equiv._proof_2 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.equiv

/--
info: @[reducible] def Cryptix.CertiAkita.QuadField.K : Type :=
ZMod Cryptix.CertiAkita.QuadField.p
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadField.K

/--
info: Cryptix.CertiAkita.QuadField.encode_size : ∀ (x : Cryptix.CertiAkita.QuadField.E),
  (Cryptix.CertiAkita.QuadField.encode x).size = 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.encode_size

/--
info: Cryptix.CertiAkita.QuadField.limb_iff : ∀ (b : ByteArray) (off : ℕ) (x : Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.Fp128.readBounded? Cryptix.CertiAkita.QuadField.p b off = some x ↔
    b.extract off (off + 16) = Cryptix.CertiAkita.Fp128.le 16 ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.limb_iff

/--
info: Cryptix.CertiAkita.QuadField.read_iff : ∀ (b : ByteArray) (off : ℕ) (x : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadField.read? b off = some x ↔ b.extract off (off + 32) = Cryptix.CertiAkita.QuadField.encode x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.read_iff

/--
info: Cryptix.CertiAkita.QuadField.roundtrip : ∀ (x : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadField.read? (Cryptix.CertiAkita.QuadField.encode x) 0 = some x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.roundtrip

/--
info: @Cryptix.CertiAkita.QuadField.encode_injective : ∀ {x y : Cryptix.CertiAkita.QuadField.E},
  Cryptix.CertiAkita.QuadField.encode x = Cryptix.CertiAkita.QuadField.encode y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.encode_injective

/--
info: Cryptix.CertiAkita.QuadField.offset : Cryptix.CertiAkita.QuadField.p = 2 ^ 128 - 275
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.offset

/--
info: Cryptix.CertiAkita.QuadField.mod_eight : Cryptix.CertiAkita.QuadField.p % 8 = 5
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.mod_eight

/--
info: Cryptix.CertiAkita.QuadField.distinct : Cryptix.CertiAkita.QuadField.p ≠ Cryptix.CertiAkita.Fp128.q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.distinct

/--
info: Cryptix.CertiAkita.QuadField.twice_half : 2 * Cryptix.CertiAkita.QuadField.half = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.twice_half

/--
info: Cryptix.CertiAkita.QuadField.u_square : Cryptix.CertiAkita.QuadField.u * Cryptix.CertiAkita.QuadField.u =
  Cryptix.CertiAkita.QuadField.embed 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.u_square

/--
info: Cryptix.CertiAkita.QuadField.u_square_ne_seven : Cryptix.CertiAkita.QuadField.u * Cryptix.CertiAkita.QuadField.u ≠
  Cryptix.CertiAkita.QuadField.embed 7
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.u_square_ne_seven

/--
info: Cryptix.CertiAkita.QuadField.field : IsField Cryptix.CertiAkita.QuadField.L
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.field

/--
info: Cryptix.CertiAkita.QuadField.rank : Module.finrank Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L = 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.rank

/--
info: Cryptix.CertiAkita.QuadField.model_injective : Function.Injective Cryptix.CertiAkita.QuadField.model
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_injective

/--
info: Cryptix.CertiAkita.QuadField.model_surjective : Function.Surjective Cryptix.CertiAkita.QuadField.model
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_surjective

/--
info: Cryptix.CertiAkita.QuadField.scalar_injective : Function.Injective Cryptix.CertiAkita.QuadField.scalar
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.scalar_injective

/--
info: Cryptix.CertiAkita.QuadField.card : Fintype.card Cryptix.CertiAkita.QuadField.L = Cryptix.CertiAkita.QuadField.p ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.card

/--
info: Cryptix.CertiAkita.QuadField.scalar_zero : Cryptix.CertiAkita.QuadField.scalar 0 = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.scalar_zero

/--
info: Cryptix.CertiAkita.QuadField.scalar_one : Cryptix.CertiAkita.QuadField.scalar 1 = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.scalar_one

/--
info: Cryptix.CertiAkita.QuadField.scalar_two : Cryptix.CertiAkita.QuadField.scalar 2 = 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.scalar_two

/--
info: Cryptix.CertiAkita.QuadField.scalar_add : ∀ (x y : Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadField.scalar (x + y) =
    Cryptix.CertiAkita.QuadField.scalar x + Cryptix.CertiAkita.QuadField.scalar y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.scalar_add

/--
info: Cryptix.CertiAkita.QuadField.scalar_mul : ∀ (x y : Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadField.scalar (x * y) =
    Cryptix.CertiAkita.QuadField.scalar x * Cryptix.CertiAkita.QuadField.scalar y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.scalar_mul

/--
info: Cryptix.CertiAkita.QuadField.scalar_sub : ∀ (x y : Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadField.scalar (x - y) =
    Cryptix.CertiAkita.QuadField.scalar x - Cryptix.CertiAkita.QuadField.scalar y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.scalar_sub

/--
info: Cryptix.CertiAkita.QuadField.scalar_neg : ∀ (x : Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadField.scalar (-x) = -Cryptix.CertiAkita.QuadField.scalar x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.scalar_neg

/--
info: Cryptix.CertiAkita.QuadField.scalar_nat : ∀ (n : ℕ),
  Cryptix.CertiAkita.QuadField.scalar (Fin.ofNat Cryptix.CertiAkita.QuadField.p n) = ↑n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.scalar_nat

/--
info: Cryptix.CertiAkita.QuadField.scalar_half : Cryptix.CertiAkita.QuadField.scalar Cryptix.CertiAkita.QuadField.half = 2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.scalar_half

/--
info: Cryptix.CertiAkita.QuadField.model_zero : Cryptix.CertiAkita.QuadField.model 0 = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_zero

/--
info: Cryptix.CertiAkita.QuadField.model_one : Cryptix.CertiAkita.QuadField.model 1 = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_one

/--
info: Cryptix.CertiAkita.QuadField.model_u : Cryptix.CertiAkita.QuadField.model Cryptix.CertiAkita.QuadField.u =
  QuadraticAlgebra.omega
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_u

/--
info: Cryptix.CertiAkita.QuadField.model_embed : ∀ (x : Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadField.embed x) =
    (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (Cryptix.CertiAkita.QuadField.scalar x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_embed

/--
info: Cryptix.CertiAkita.QuadField.model_add : ∀ (x y : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadField.model (x + y) =
    Cryptix.CertiAkita.QuadField.model x + Cryptix.CertiAkita.QuadField.model y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_add

/--
info: Cryptix.CertiAkita.QuadField.model_neg : ∀ (x : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadField.model (-x) = -Cryptix.CertiAkita.QuadField.model x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_neg

/--
info: Cryptix.CertiAkita.QuadField.model_sub : ∀ (x y : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadField.model (x - y) =
    Cryptix.CertiAkita.QuadField.model x - Cryptix.CertiAkita.QuadField.model y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_sub

/--
info: Cryptix.CertiAkita.QuadField.model_mul : ∀ (x y : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadField.model (x * y) =
    Cryptix.CertiAkita.QuadField.model x * Cryptix.CertiAkita.QuadField.model y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_mul

/--
info: Cryptix.CertiAkita.QuadField.model_conj : ∀ (x : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadField.model x.conj = star (Cryptix.CertiAkita.QuadField.model x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_conj

/--
info: Cryptix.CertiAkita.QuadField.model_norm : ∀ (x : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadField.scalar x.norm = QuadraticAlgebra.norm (Cryptix.CertiAkita.QuadField.model x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_norm

/--
info: Cryptix.CertiAkita.QuadField.model_inv : ∀ (x : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadField.model x⁻¹ = (Cryptix.CertiAkita.QuadField.model x)⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.model_inv

/--
info: Cryptix.CertiAkita.QuadField.nonzero_inv : ∀ (x : Cryptix.CertiAkita.QuadField.E), x ≠ 0 → x * x⁻¹ = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.nonzero_inv

/--
info: Cryptix.CertiAkita.QuadField.p_prime : Nat.Prime Cryptix.CertiAkita.QuadField.p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.p_prime

/--
info: Cryptix.CertiAkita.QuadField.two_ne : 2 ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.two_ne

/--
info: Cryptix.CertiAkita.QuadField.two_not_square : ¬IsSquare 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadField.two_not_square

/--
info: 'Cryptix.CertiAkita.QuadField.encode_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.encode_size

/--
info: 'Cryptix.CertiAkita.QuadField.limb_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.limb_iff

/--
info: 'Cryptix.CertiAkita.QuadField.read_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.read_iff

/--
info: 'Cryptix.CertiAkita.QuadField.roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.roundtrip

/--
info: 'Cryptix.CertiAkita.QuadField.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.encode_injective

/--
info: 'Cryptix.CertiAkita.QuadField.offset' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.offset

/--
info: 'Cryptix.CertiAkita.QuadField.mod_eight' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.mod_eight

/--
info: 'Cryptix.CertiAkita.QuadField.distinct' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.distinct

/--
info: 'Cryptix.CertiAkita.QuadField.twice_half' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.twice_half

/--
info: 'Cryptix.CertiAkita.QuadField.u_square' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.u_square

/--
info: 'Cryptix.CertiAkita.QuadField.u_square_ne_seven' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.u_square_ne_seven

/--
info: 'Cryptix.CertiAkita.QuadField.field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.field

/--
info: 'Cryptix.CertiAkita.QuadField.rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.rank

/--
info: 'Cryptix.CertiAkita.QuadField.model_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_injective

/--
info: 'Cryptix.CertiAkita.QuadField.model_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_surjective

/--
info: 'Cryptix.CertiAkita.QuadField.scalar_injective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.scalar_injective

/--
info: 'Cryptix.CertiAkita.QuadField.card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.card

/--
info: 'Cryptix.CertiAkita.QuadField.scalar_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.scalar_zero

/--
info: 'Cryptix.CertiAkita.QuadField.scalar_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.scalar_one

/--
info: 'Cryptix.CertiAkita.QuadField.scalar_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.scalar_two

/--
info: 'Cryptix.CertiAkita.QuadField.scalar_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.scalar_add

/--
info: 'Cryptix.CertiAkita.QuadField.scalar_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.scalar_mul

/--
info: 'Cryptix.CertiAkita.QuadField.scalar_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.scalar_sub

/--
info: 'Cryptix.CertiAkita.QuadField.scalar_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.scalar_neg

/--
info: 'Cryptix.CertiAkita.QuadField.scalar_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.scalar_nat

/--
info: 'Cryptix.CertiAkita.QuadField.scalar_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.scalar_half

/--
info: 'Cryptix.CertiAkita.QuadField.model_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_zero

/--
info: 'Cryptix.CertiAkita.QuadField.model_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_one

/--
info: 'Cryptix.CertiAkita.QuadField.model_u' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_u

/--
info: 'Cryptix.CertiAkita.QuadField.model_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_embed

/--
info: 'Cryptix.CertiAkita.QuadField.model_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_add

/--
info: 'Cryptix.CertiAkita.QuadField.model_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_neg

/--
info: 'Cryptix.CertiAkita.QuadField.model_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_sub

/--
info: 'Cryptix.CertiAkita.QuadField.model_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_mul

/--
info: 'Cryptix.CertiAkita.QuadField.model_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_conj

/--
info: 'Cryptix.CertiAkita.QuadField.model_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_norm

/--
info: 'Cryptix.CertiAkita.QuadField.model_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.model_inv

/--
info: 'Cryptix.CertiAkita.QuadField.nonzero_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.nonzero_inv

/--
info: 'Cryptix.CertiAkita.QuadField.p_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.p_prime

/--
info: 'Cryptix.CertiAkita.QuadField.two_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.two_ne

/--
info: 'Cryptix.CertiAkita.QuadField.two_not_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadField.two_not_square
