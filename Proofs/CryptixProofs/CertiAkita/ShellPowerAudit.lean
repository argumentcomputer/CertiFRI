import CryptixProofs.CertiAkita.ShellPowerInverse

/-!
# Signed shell powering and inverse

These locks cover the executable packed loop, exact operation counts,
profile-dependent Frobenius period and inversion at distinct digest
slots. They do not assert general invertibility of the quotient.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.Fp128.UnitShell
  Cryptix.CertiAkita.Separation Cryptix.CertiBlake2b

/--
info: structure Cryptix.CertiAkita.Fp128.UnitShell.Power.Result (n : ℕ) : Type
number of parameters: 1
fields:
  Cryptix.CertiAkita.Fp128.UnitShell.Power.Result.value : Vector F n
  Cryptix.CertiAkita.Fp128.UnitShell.Power.Result.squares : ℕ
  Cryptix.CertiAkita.Fp128.UnitShell.Power.Result.multiplies : ℕ
constructor:
  Cryptix.CertiAkita.Fp128.UnitShell.Power.Result.mk {n : ℕ} (value : Vector F n) (squares multiplies : ℕ) :
    Power.Result n
-/
#guard_msgs (whitespace := lax) in
#print Power.Result

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Power.step : {n : ℕ} → Vector F n → Bool → Power.Result n → Power.Result n :=
fun {n} x bit r =>
  have z := Coordinate.product r.value r.value;
  if bit = true then { value := Coordinate.product z x, squares := r.squares + 1, multiplies := r.multiplies + 1 }
  else { value := z, squares := r.squares + 1, multiplies := r.multiplies }
-/
#guard_msgs (whitespace := lax) in
#print Power.step

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Power.loop : {n : ℕ} → Vector F n → ℕ → ℕ → Power.Result n → Power.Result n :=
fun {n} x e x_1 x_2 => Nat.brecOn (motive := fun x => Power.Result n → Power.Result n) x_1 (Power.loop._f x e) x_2
-/
#guard_msgs (whitespace := lax) in
#print Power.loop

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Power.execute : {n : ℕ} → Vector F n → ℕ → Power.Result n :=
fun {n} x e =>
  if e = 0 then { value := Vector.ofFn Poly.one, squares := 0, multiplies := 0 }
  else Power.loop x e e.log2 { value := x, squares := 0, multiplies := 0 }
-/
#guard_msgs (whitespace := lax) in
#print Power.execute

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Power.power : {n : ℕ} → Vector F n → ℕ → Vector F n :=
fun {n} x e => (Power.execute x e).value
-/
#guard_msgs (whitespace := lax) in
#print Power.power

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Power.exponent : Profile → ℕ :=
fun p => q ^ (p.d / 16) - 2
-/
#guard_msgs (whitespace := lax) in
#print Power.exponent

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Power.bits : Profile → ℕ :=
fun p => (Power.exponent p).log2 + 1
-/
#guard_msgs (whitespace := lax) in
#print Power.bits

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Power.inverse : (p : Profile) → Vector F p.d → Vector F p.d :=
fun p x => Power.power x (Power.exponent p)
-/
#guard_msgs (whitespace := lax) in
#print Power.inverse

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Power.delta : (p : Profile) → Digest64 → Digest64 → Vector F p.d :=
fun p d e => Coordinate.sub (draw p d) (draw p e)
-/
#guard_msgs (whitespace := lax) in
#print Power.delta

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Power.tally : ℕ → ℕ → ℕ :=
fun e x => Nat.brecOn x (Power.tally._f e)
-/
#guard_msgs (whitespace := lax) in
#print Power.tally

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Power.budget : Profile → ℕ × ℕ :=
fun p =>
  have e := Power.exponent p;
  (e.log2, Power.tally e e.log2)
-/
#guard_msgs (whitespace := lax) in
#print Power.budget

/--
info: @[reducible] def Cryptix.CertiAkita.Separation.Shell.Carrier : Profile → Type :=
fun p => AdjoinRoot (modulus p.d K)
-/
#guard_msgs (whitespace := lax) in
#print Shell.Carrier

/--
info: def Cryptix.CertiAkita.Separation.Shell.represent : (p : Profile) → Poly q p.d → Shell.Carrier p :=
fun p x => (AdjoinRoot.mk (modulus p.d K)) (Separation.encode (Shell.vec x))
-/
#guard_msgs (whitespace := lax) in
#print Shell.represent

/--
info: @Power.loop.eq_1 : ∀ {n : ℕ} (x : Vector F n) (e : ℕ) (x_1 : Power.Result n), Power.loop x e 0 x_1 = x_1
-/
#guard_msgs (whitespace := lax) in
#check @Power.loop.eq_1

/--
info: @Power.loop.eq_2 : ∀ {n : ℕ} (x : Vector F n) (e : ℕ) (x_1 : Power.Result n) (k : ℕ),
  Power.loop x e k.succ x_1 = Power.loop x e k (Power.step x (e.testBit k) x_1)
-/
#guard_msgs (whitespace := lax) in
#check @Power.loop.eq_2

/--
info: Power.tally.eq_1 : ∀ (e : ℕ), Power.tally e 0 = 0
-/
#guard_msgs (whitespace := lax) in
#check @Power.tally.eq_1

/--
info: Power.tally.eq_2 : ∀ (e k : ℕ), Power.tally e k.succ = Power.tally e k + (e.testBit k).toNat
-/
#guard_msgs (whitespace := lax) in
#check @Power.tally.eq_2

/--
info: @Power.loop_cost : ∀ {n : ℕ} (x : Vector F n) (e k : ℕ) (r : Power.Result n),
  (Power.loop x e k r).squares = r.squares + k ∧ (Power.loop x e k r).multiplies = r.multiplies + Power.tally e k
-/
#guard_msgs (whitespace := lax) in
#check @Power.loop_cost

/--
info: @Power.execute_cost : ∀ {n : ℕ} (x : Vector F n) (e : ℕ),
  (Power.execute x e).squares = e.log2 ∧ (Power.execute x e).multiplies = Power.tally e e.log2
-/
#guard_msgs (whitespace := lax) in
#check @Power.execute_cost

/--
info: Power.inverse_cost : ∀ (p : Profile) (x : Vector F p.d),
  have r := Power.execute x (Power.exponent p);
  r.value = Power.inverse p x ∧ (r.squares, r.multiplies) = Power.budget p
-/
#guard_msgs (whitespace := lax) in
#check @Power.inverse_cost

/--
info: Power.bit_length : ∀ (p : Profile), Power.bits p = 128 * (p.d / 16)
-/
#guard_msgs (whitespace := lax) in
#check @Power.bit_length

/--
info: Power.profile_budget : ∀ (p : Profile),
  Power.budget p =
    match p with
    | Profile.d256 => (2047, 1087)
    | Profile.d512 => (4095, 2077)
    | Profile.d1024 => (8191, 4151)
    | Profile.d2048 => (16383, 8288)
-/
#guard_msgs (whitespace := lax) in
#check @Power.profile_budget

/--
info: Shell.faithful : ∀ (p : Profile), Function.Injective (Shell.represent p)
-/
#guard_msgs (whitespace := lax) in
#check @Shell.faithful

/--
info: Shell.represent_mul : ∀ (p : Profile) (x y : Poly q p.d),
  Shell.represent p (x.mul y) = Shell.represent p x * Shell.represent p y
-/
#guard_msgs (whitespace := lax) in
#check @Shell.represent_mul

/--
info: Shell.unit_value : ∀ (p : Profile), Shell.represent p Poly.one = 1
-/
#guard_msgs (whitespace := lax) in
#check @Shell.unit_value

/--
info: Shell.period : ∀ (p : Profile), AdjoinRoot.root (modulus p.d K) ^ (2 * p.d) = 1
-/
#guard_msgs (whitespace := lax) in
#check @Shell.period

/--
info: Shell.exponent_mod : ∀ (p : Profile), q ^ Shell.factorSize p % (2 * p.d) = 1
-/
#guard_msgs (whitespace := lax) in
#check @Shell.exponent_mod

/--
info: Shell.root_fixed : ∀ (p : Profile),
  AdjoinRoot.root (modulus p.d K) ^ q ^ Shell.factorSize p = AdjoinRoot.root (modulus p.d K)
-/
#guard_msgs (whitespace := lax) in
#check @Shell.root_fixed

/--
info: Shell.fixed : ∀ (p : Profile) (x : Poly q p.d), Shell.represent p x ^ q ^ Shell.factorSize p = Shell.represent p x
-/
#guard_msgs (whitespace := lax) in
#check @Shell.fixed

/--
info: Shell.bit_step : ∀ (e k : ℕ), e / 2 ^ (k + 1) + e / 2 ^ (k + 1) + (e.testBit k).toNat = e / 2 ^ k
-/
#guard_msgs (whitespace := lax) in
#check @Shell.bit_step

/--
info: @Shell.leading : ∀ {e : ℕ}, e ≠ 0 → e / 2 ^ e.log2 = 1
-/
#guard_msgs (whitespace := lax) in
#check @Shell.leading

/--
info: Shell.step_value : ∀ (p : Profile) (x : Vector F p.d) (bit : Bool) (r : Power.Result p.d),
  Shell.represent p (Power.step x bit r).value.get =
    Shell.represent p r.value.get * Shell.represent p r.value.get * Shell.represent p x.get ^ bit.toNat
-/
#guard_msgs (whitespace := lax) in
#check @Shell.step_value

/--
info: Shell.loop_value : ∀ (p : Profile) (x : Vector F p.d) (e k : ℕ) (r : Power.Result p.d),
  Shell.represent p r.value.get = Shell.represent p x.get ^ (e / 2 ^ k) →
    Shell.represent p (Power.loop x e k r).value.get = Shell.represent p x.get ^ e
-/
#guard_msgs (whitespace := lax) in
#check @Shell.loop_value

/--
info: Shell.power_value : ∀ (p : Profile) (x : Vector F p.d) (e : ℕ),
  Shell.represent p (Power.power x e).get = Shell.represent p x.get ^ e
-/
#guard_msgs (whitespace := lax) in
#check @Shell.power_value

/--
info: Shell.degree_eq : ∀ (p : Profile), p.d / 16 = Shell.factorSize p
-/
#guard_msgs (whitespace := lax) in
#check @Shell.degree_eq

/--
info: Shell.exponent_eq : ∀ (p : Profile), Power.exponent p + 1 + 1 = q ^ Shell.factorSize p
-/
#guard_msgs (whitespace := lax) in
#check @Shell.exponent_eq

/--
info: Shell.extra : ∀ (p : Profile) (x : Vector F p.d), Poly.mul x.get (Poly.mul (Power.inverse p x).get x.get) = x.get
-/
#guard_msgs (whitespace := lax) in
#check @Shell.extra

/--
info: Shell.invert : ∀ (p : Profile) (d e : Digest64),
  slot p d ≠ slot p e → Poly.mul (Power.inverse p (Power.delta p d e)).get (Power.delta p d e).get = Poly.one
-/
#guard_msgs (whitespace := lax) in
#check @Shell.invert

/--
info: Shell.invert_embedded : ∀ (p : Profile) (d e : Digest64),
  slot p d ≠ slot p e →
    ∀ (h : ℕ),
      0 < h →
        (Poly.embed h (Power.inverse p (Power.delta p d e)).get).mul (Poly.embed h (Power.delta p d e).get) = Poly.one
-/
#guard_msgs (whitespace := lax) in
#check @Shell.invert_embedded

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Power.loop.eq_1' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Power.loop.eq_1

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Power.loop.eq_2' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Power.loop.eq_2

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Power.tally.eq_1' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Power.tally.eq_1

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Power.tally.eq_2' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Power.tally.eq_2

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Power.loop_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Power.loop_cost

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Power.execute_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Power.execute_cost

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Power.inverse_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Power.inverse_cost

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Power.bit_length' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Power.bit_length

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Power.profile_budget' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Power.profile_budget

/--
info: 'Cryptix.CertiAkita.Separation.Shell.faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.faithful

/--
info: 'Cryptix.CertiAkita.Separation.Shell.represent_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.represent_mul

/--
info: 'Cryptix.CertiAkita.Separation.Shell.unit_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.unit_value

/--
info: 'Cryptix.CertiAkita.Separation.Shell.period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.period

/--
info: 'Cryptix.CertiAkita.Separation.Shell.exponent_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.exponent_mod

/--
info: 'Cryptix.CertiAkita.Separation.Shell.root_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.root_fixed

/--
info: 'Cryptix.CertiAkita.Separation.Shell.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.fixed

/--
info: 'Cryptix.CertiAkita.Separation.Shell.bit_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.bit_step

/--
info: 'Cryptix.CertiAkita.Separation.Shell.leading' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.leading

/--
info: 'Cryptix.CertiAkita.Separation.Shell.step_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.step_value

/--
info: 'Cryptix.CertiAkita.Separation.Shell.loop_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.loop_value

/--
info: 'Cryptix.CertiAkita.Separation.Shell.power_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.power_value

/--
info: 'Cryptix.CertiAkita.Separation.Shell.degree_eq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.degree_eq

/--
info: 'Cryptix.CertiAkita.Separation.Shell.exponent_eq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.exponent_eq

/--
info: 'Cryptix.CertiAkita.Separation.Shell.extra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.extra

/--
info: 'Cryptix.CertiAkita.Separation.Shell.invert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.invert

/--
info: 'Cryptix.CertiAkita.Separation.Shell.invert_embedded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shell.invert_embedded
