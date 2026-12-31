import CryptixProofs.CertiAkita.ShellSound

/-!
# Locked finite-oracle estimates for the shallow shell schedules

The marks refer to an assignment of rows to transcript addresses
fixed before sampling the oracle. Arbitrary adaptive address selection
and the verifier's actual query trace are included in the bound.
-/

open Cryptix.CertiAkita

/--
info: def Cryptix.CertiAkita.Separation.Shell.height : Fp128.UnitShell.Profile → ℕ :=
fun x =>
  match x with
  | Fp128.UnitShell.Profile.d256 => 3
  | Fp128.UnitShell.Profile.d512 => 4
  | Fp128.UnitShell.Profile.d1024 => 5
  | Fp128.UnitShell.Profile.d2048 => 6
-/
#guard_msgs (whitespace := lax) in
#print Separation.Shell.height

/--
info: def Cryptix.CertiAkita.Separation.Shell.factorSize : Fp128.UnitShell.Profile → ℕ :=
fun p => 2 ^ (Separation.Shell.height p + 1)
-/
#guard_msgs (whitespace := lax) in
#print Separation.Shell.factorSize

/--
info: def Cryptix.CertiAkita.Separation.Shell.root : (p : Fp128.UnitShell.Profile) → (ZMod (2 * p.d))ˣ :=
fun p => ZMod.unitOfCoprime (Fp128.q ^ 1) ⋯
-/
#guard_msgs (whitespace := lax) in
#print Separation.Shell.root

/--
info: def Cryptix.CertiAkita.Separation.Shell.row : {d : ℕ} → Polynomial Separation.K → Fin d → Fin d → Separation.K :=
fun {d} g i j => (Polynomial.X ^ ↑j %ₘ g).coeff ↑i
-/
#guard_msgs (whitespace := lax) in
#print Separation.Shell.row

/--
info: def Cryptix.CertiAkita.Separation.Shell.changeRows : {d : ℕ} → Polynomial Separation.K → Matrix (Fin d) (Fin d) ℤ :=
fun {d} g =>
  Matrix.of fun i j =>
    if ↑i < g.natDegree ∧ g.natDegree ≤ ↑j then ↑(ZMod.val (Separation.Shell.row g i j)) else if i = j then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Separation.Shell.changeRows

/--
info: def Cryptix.CertiAkita.Separation.Shell.vec : {d : ℕ} → Cryptix.CertiAkita.Poly Fp128.q d → Fin d → Separation.K :=
fun {d} x i => Fp128.Ext.scalar (x i)
-/
#guard_msgs (whitespace := lax) in
#print Separation.Shell.vec

/--
info: @[reducible] def Cryptix.CertiAkita.Separation.Shell.Blocks : Fp128.UnitShell.Profile → ℕ → Type :=
fun p n => Fin n → Cryptix.CertiAkita.Poly Fp128.q p.d
-/
#guard_msgs (whitespace := lax) in
#print Separation.Shell.Blocks

/--
info: def Cryptix.CertiAkita.Separation.Shell.fold : (p : Fp128.UnitShell.Profile) →
  {n : ℕ} → Separation.Shell.Blocks p n → (Fin n → Cryptix.CertiBlake2b.Digest64) → Fin p.d → Separation.K :=
fun p {n} a ds => ∑ i, Separation.Shell.vec (Poly.mul (Fp128.UnitShell.draw p (ds i)).get (a i))
-/
#guard_msgs (whitespace := lax) in
#print Separation.Shell.fold

/--
info: def Cryptix.CertiAkita.Separation.Shell.equation : (p : Fp128.UnitShell.Profile) →
  {n : ℕ} →
    Separation.Shell.Blocks p n →
      Cryptix.CertiAkita.Poly Fp128.q p.d → (Fin n → Cryptix.CertiBlake2b.Digest64) → Prop :=
fun p {n} a y ds => (∃ i, a i ≠ fun x => 0) ∧ Separation.Shell.fold p a ds = Separation.Shell.vec y
-/
#guard_msgs (whitespace := lax) in
#print Separation.Shell.equation

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.Site : Shallow.Plan → Type :=
fun p => Fin p.levels.length × Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Shallow.Site

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.Lane : Shallow.Plan → Type :=
fun p => Shallow.Site p × Fin (2 ^ 64)
-/
#guard_msgs (whitespace := lax) in
#print Shallow.Lane

/--
info: def Cryptix.CertiAkita.Shallow.address : (p : Shallow.Plan) → Shallow.Lane p ≃ Shallow.Key p :=
fun p =>
  { toFun := fun k => (k.1.1, k.2, k.1.2), invFun := fun k => ((k.1, k.2.2), k.2.1), left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Shallow.address

/--
info: def Cryptix.CertiAkita.Shallow.atSite : (p : Shallow.Plan) → Shallow.Site p → Fp128.UnitShell.Profile :=
fun p x => p.levels.get x.1
-/
#guard_msgs (whitespace := lax) in
#print Shallow.atSite

/--
info: structure Cryptix.CertiAkita.Shallow.Test (p : Fp128.UnitShell.Profile) : Type
number of parameters: 1
fields:
  Cryptix.CertiAkita.Shallow.Test.size : ℕ
  Cryptix.CertiAkita.Shallow.Test.fits : self.size ≤ 2 ^ 64
  Cryptix.CertiAkita.Shallow.Test.coefficients : Separation.Shell.Blocks p self.size
  Cryptix.CertiAkita.Shallow.Test.target : Cryptix.CertiAkita.Poly Fp128.q p.d
constructor:
  Cryptix.CertiAkita.Shallow.Test.mk {p : Fp128.UnitShell.Profile} (size : ℕ) (fits : size ≤ 2 ^ 64)
    (coefficients : Separation.Shell.Blocks p size) (target : Cryptix.CertiAkita.Poly Fp128.q p.d) : Shallow.Test p
-/
#guard_msgs (whitespace := lax) in
#print Shallow.Test

/--
info: def Cryptix.CertiAkita.Shallow.Test.holds : {p : Fp128.UnitShell.Profile} →
  Shallow.Test p → (Fin (2 ^ 64) → Cryptix.CertiBlake2b.Digest64) → Prop :=
fun {p} t ds => Separation.Shell.equation p t.coefficients t.target (ds ∘ Fin.castLE ⋯)
-/
#guard_msgs (whitespace := lax) in
#print Shallow.Test.holds

/--
info: def Cryptix.CertiAkita.Shallow.collision : {W : Type} →
  (p : Shallow.Plan) →
    ((x : Shallow.Site p) → Shallow.Test (Shallow.atSite p x)) →
      (W → Shallow.Site p) → W → (Shallow.Lane p → Cryptix.CertiBlake2b.Digest64) → Prop :=
fun {W} p tests output w H => (tests (output w)).holds fun i => H (output w, i)
-/
#guard_msgs (whitespace := lax) in
#print Shallow.collision

/--
info: def Cryptix.CertiAkita.Shallow.reroute : {α : Type} →
  (p : Shallow.Plan) → Shallow.ScalarProgram p α → Shallow.StreamProgram p α :=
fun {α} p x => Cryptix.CertiFRI.Oracle.OracleComp.brecOn x (Shallow.reroute._f p)
-/
#guard_msgs (whitespace := lax) in
#print Shallow.reroute

/--
info: def Cryptix.CertiAkita.Shallow.scalar : (p : Shallow.Plan) →
  (Shallow.Site p → Shallow.Stream) → Shallow.Key p → Cryptix.CertiBlake2b.Digest64 :=
fun p H k =>
  have t := (Shallow.address p).symm k;
  H t.1 t.2
-/
#guard_msgs (whitespace := lax) in
#print Shallow.scalar

/--
info: def Cryptix.CertiAkita.Shallow.site : (p : Shallow.Plan) → Shallow.Key p → Shallow.Site p :=
fun p k => ((Shallow.address p).symm k).1
-/
#guard_msgs (whitespace := lax) in
#print Shallow.site

/--
info: def Cryptix.CertiAkita.Shallow.badTrace : {α : Type} →
  (p : Shallow.Plan) →
    {W : Type} →
      ((x : Shallow.Site p) → Shallow.Test (Shallow.atSite p x)) →
        (W → Shallow.ScalarProgram p α) → W → (Shallow.Lane p → Cryptix.CertiBlake2b.Digest64) → Prop :=
fun {α} p {W} tests verifier w H =>
  ∃ k d,
    (k, d) ∈ OracleReplay.trace (H ∘ ⇑(Shallow.address p).symm) (verifier w) ∧
      (tests (Shallow.site p k)).holds fun i => H (Shallow.site p k, i)
-/
#guard_msgs (whitespace := lax) in
#print Shallow.badTrace

/--
info: structure Cryptix.CertiAkita.Shallow.Comparison (p : Fp128.UnitShell.Profile) : Type
number of parameters: 1
fields:
  Cryptix.CertiAkita.Shallow.Comparison.width : ℕ
  Cryptix.CertiAkita.Shallow.Comparison.fits : self.width ≤ 2 ^ 64
  Cryptix.CertiAkita.Shallow.Comparison.lhs : Separation.Shell.Blocks p self.width
  Cryptix.CertiAkita.Shallow.Comparison.rhs : Separation.Shell.Blocks p self.width
constructor:
  Cryptix.CertiAkita.Shallow.Comparison.mk {p : Fp128.UnitShell.Profile} (width : ℕ) (fits : width ≤ 2 ^ 64)
    (lhs rhs : Separation.Shell.Blocks p width) : Shallow.Comparison p
-/
#guard_msgs (whitespace := lax) in
#print Shallow.Comparison

/--
info: def Cryptix.CertiAkita.Shallow.claim : (p : Shallow.Plan) →
  ((x : Shallow.Site p) → Shallow.Comparison (Shallow.atSite p x)) →
    (x : Shallow.Site p) → Shallow.Test (Shallow.atSite p x) :=
fun p cmp x => ShellRow.test (Shallow.atSite p x) ⋯ (cmp x).lhs (cmp x).rhs
-/
#guard_msgs (whitespace := lax) in
#print Shallow.claim

/--
info: def Cryptix.CertiAkita.Shallow.sameRow : (p : Shallow.Plan) →
  ((x : Shallow.Site p) → Shallow.Comparison (Shallow.atSite p x)) →
    Shallow.Site p → (Shallow.Lane p → Cryptix.CertiBlake2b.Digest64) → Prop :=
fun p cmp x H =>
  let a := cmp x;
  have ds := fun i => H (x, Fin.castLE ⋯ i);
  ShellRow.fold (Shallow.atSite p x) ds a.lhs = ShellRow.fold (Shallow.atSite p x) ds a.rhs ∧ a.lhs ≠ a.rhs
-/
#guard_msgs (whitespace := lax) in
#print Shallow.sameRow

/--
info: def Cryptix.CertiAkita.Shallow.hitRow : {α W : Type} →
  (p : Shallow.Plan) →
    ((x : Shallow.Site p) → Shallow.Comparison (Shallow.atSite p x)) →
      (W → Shallow.ScalarProgram p α) → W → (Shallow.Lane p → Cryptix.CertiBlake2b.Digest64) → Prop :=
fun {α W} p cmp verifier w H =>
  ∃ k d,
    (k, d) ∈ OracleReplay.trace (H ∘ ⇑(Shallow.address p).symm) (verifier w) ∧
      Shallow.sameRow p cmp (Shallow.site p k) H
-/
#guard_msgs (whitespace := lax) in
#print Shallow.hitRow

/--
info: Separation.Shell.dimension : ∀ (p : Fp128.UnitShell.Profile), p.d = 16 * Separation.Shell.factorSize p
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.dimension

/--
info: Separation.Shell.cyclotomic_eq : ∀ (p : Fp128.UnitShell.Profile) (R : Type) [inst : CommRing R],
  Separation.modulus p.d R = Polynomial.cyclotomic (2 * p.d) R
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.cyclotomic_eq

/--
info: Separation.Shell.coprime : ∀ (p : Fp128.UnitShell.Profile), Fp128.q.Coprime (2 * p.d)
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.coprime

/--
info: Separation.Shell.order_root : ∀ (p : Fp128.UnitShell.Profile),
  orderOf (Separation.Shell.root p) = Separation.Shell.factorSize p
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.order_root

/--
info: Separation.Shell.factor_degree : ∀ (p : Fp128.UnitShell.Profile) {g : Polynomial Separation.K},
  g ∣ Separation.modulus p.d Separation.K → Irreducible g → g.natDegree = Separation.Shell.factorSize p
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.factor_degree

/--
info: Separation.Shell.nonsingular : ∀ (p : Fp128.UnitShell.Profile) {a : Fin p.d → ℤ}, a ≠ 0 → (Separation.shift a).det ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.nonsingular

/--
info: Separation.Shell.factor : ∀ (p : Fp128.UnitShell.Profile) {a v : Fin p.d → Separation.K},
  v ≠ 0 →
    (Separation.shift a).mulVec v = 0 →
      ∃ g,
        g.Monic ∧
          g.natDegree = Separation.Shell.factorSize p ∧
            ∀ (j : Fin p.d), g ∣ Separation.encode fun i => Separation.shift a i j
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.factor

/--
info: @Separation.Shell.det_change : ∀ {d : ℕ} (g : Polynomial Separation.K), (Separation.Shell.changeRows g).det = 1
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.det_change

/--
info: @Separation.Shell.cast_row : ∀ {d : ℕ} {g : Polynomial Separation.K},
  g.Monic →
    ∀ {i : Fin d}, ↑i < g.natDegree → ∀ (j : Fin d), ↑(Separation.Shell.changeRows g i j) = Separation.Shell.row g i j
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.cast_row

/--
info: @Separation.Shell.remainder : ∀ {d : ℕ} {g : Polynomial Separation.K},
  g.Monic →
    ∀ {a : Fin d → Separation.K}, g ∣ Separation.encode a → ∀ (i : Fin d), ∑ j, Separation.Shell.row g i j * a j = 0
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.remainder

/--
info: @Separation.Shell.row_dvd : ∀ {d : ℕ} {g : Polynomial Separation.K},
  g.Monic →
    ∀ {B : Matrix (Fin d) (Fin d) ℤ},
      (∀ (j : Fin d), g ∣ Separation.encode fun i => ↑(B i j)) →
        ∀ (i j : Fin d), ↑i < g.natDegree → ↑Fp128.q ∣ (Separation.Shell.changeRows g * B) i j
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.row_dvd

/--
info: @Separation.Shell.divides : ∀ {d : ℕ} {g : Polynomial Separation.K},
  g.Monic →
    ∀ {B : Matrix (Fin d) (Fin d) ℤ},
      g.natDegree < d → (∀ (j : Fin d), g ∣ Separation.encode fun i => ↑(B i j)) → ↑Fp128.q ^ g.natDegree ∣ B.det
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.divides

/--
info: Separation.Shell.cap : ∀ (p : Fp128.UnitShell.Profile), 128 ^ p.d < ↑Fp128.q ^ Separation.Shell.factorSize p
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.cap

/--
info: Separation.Shell.lower : ∀ (p : Fp128.UnitShell.Profile) {a : Fin p.d → ℤ} {v : Fin p.d → Separation.K},
  v ≠ 0 →
    (Separation.shift fun i => ↑(a i)).mulVec v = 0 →
      ↑Fp128.q ^ Separation.Shell.factorSize p ∣ (Separation.shift a).det
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.lower

/--
info: Separation.Shell.cancel : ∀ (p : Fp128.UnitShell.Profile) {a : Fin p.d → ℤ},
  a ≠ 0 → ∑ i, |a i| ≤ 128 → ∀ {v : Fin p.d → Separation.K}, (Separation.shift fun i => ↑(a i)).mulVec v = 0 → v = 0
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.cancel

/--
info: @Separation.Shell.mul : ∀ {d : ℕ} (x y : Cryptix.CertiAkita.Poly Fp128.q d),
  Separation.Shell.vec (x.mul y) = (Separation.shift (Separation.Shell.vec x)).mulVec (Separation.Shell.vec y)
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.mul

/--
info: @Separation.Shell.shift_sub : ∀ {d : ℕ} (a b : Fin d → Separation.K),
  Separation.shift (a - b) = Separation.shift a - Separation.shift b
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.shift_sub

/--
info: Separation.Shell.unique : ∀ (p : Fp128.UnitShell.Profile) {x y z : Cryptix.CertiAkita.Poly Fp128.q p.d}
  {a : Fin p.d → ℤ},
  a ≠ 0 →
    ∑ i, |a i| ≤ 128 →
      (∀ (i : Fin p.d), ↑(a i) = Fp128.Ext.scalar (x i) - Fp128.Ext.scalar (y i)) → x.mul z = y.mul z → z = fun x => 0
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.unique

/--
info: Separation.Shell.separate : ∀ (p : Fp128.UnitShell.Profile) {z : Cryptix.CertiAkita.Poly Fp128.q p.d},
  (z ≠ fun x => 0) →
    ∀ {d e : Cryptix.CertiBlake2b.Digest64},
      Poly.mul (Fp128.UnitShell.draw p d).get z = Poly.mul (Fp128.UnitShell.draw p e).get z →
        Fp128.UnitShell.slot p d = Fp128.UnitShell.slot p e
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.separate

/--
info: Separation.Shell.one_slot : ∀ (p : Fp128.UnitShell.Profile) {P : Cryptix.CertiBlake2b.Digest64 → Prop},
  (∀ (d e : Cryptix.CertiBlake2b.Digest64), P d → P e → Fp128.UnitShell.slot p d = Fp128.UnitShell.slot p e) →
    Cryptix.CertiFRI.Oracle.FractionLE P (1 / 2 ^ p.k)
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.one_slot

/--
info: Separation.Shell.isolate : ∀ (p : Fp128.UnitShell.Profile) {n : ℕ} (a : Separation.Shell.Blocks p n)
  {ds es : Fin n → Cryptix.CertiBlake2b.Digest64} (i : Fin n),
  (a i ≠ fun x => 0) →
    Separation.Shell.fold p a ds = Separation.Shell.fold p a es →
      (∀ (j : Fin n), j ≠ i → ds j = es j) → Fp128.UnitShell.slot p (ds i) = Fp128.UnitShell.slot p (es i)
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.isolate

/--
info: Separation.Shell.rate : ∀ (p : Fp128.UnitShell.Profile) {n : ℕ} (a : Separation.Shell.Blocks p n)
  (y : Cryptix.CertiAkita.Poly Fp128.q p.d),
  Cryptix.CertiFRI.Oracle.FractionLE (Separation.Shell.equation p a y) (1 / 2 ^ p.k)
-/
#guard_msgs (whitespace := lax) in
#check @Separation.Shell.rate

/--
info: Shallow.lane_injective : ∀ (p : Shallow.Plan), Function.Injective (Shallow.input p ∘ ⇑(Shallow.address p))
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.lane_injective

/--
info: Shallow.deployed : ∀ (p : Shallow.Plan) (k : Shallow.Lane p),
  Fp128.UnitShell.draw (Shallow.atSite p k.1) (Shallow.blake p ((Shallow.address p) k)) =
    Shallow.challenge p ((Shallow.address p) k)
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.deployed

/--
info: @Shallow.Test.rate : ∀ {p : Fp128.UnitShell.Profile} (t : Shallow.Test p),
  Cryptix.CertiFRI.Oracle.FractionLE t.holds (1 / 2 ^ 265)
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.Test.rate

/--
info: @Shallow.fold_bound : ∀ {W : Type} [inst : Fintype W] (p : Shallow.Plan)
  (tests : (x : Shallow.Site p) → Shallow.Test (Shallow.atSite p x)) (output : W → Shallow.Site p)
  (A : Qrom.Prover (Shallow.Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Qrom.probability A Qrom.xor Q (Shallow.collision p tests output) ≤ 33 / 256 * (↑(Q + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.fold_bound

/--
info: @Shallow.fold_at_64 : ∀ {W : Type} [inst : Fintype W] (p : Shallow.Plan)
  (tests : (x : Shallow.Site p) → Shallow.Test (Shallow.atSite p x)) (output : W → Shallow.Site p)
  (A : Qrom.Prover (Shallow.Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Q + 1 ≤ 2 ^ 64 → Qrom.probability A Qrom.xor Q (Shallow.collision p tests output) ≤ 1 / 2 ^ 130
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.fold_at_64

/--
info: @Shallow.run_eq : ∀ {α : Type} (p : Shallow.Plan) (c : Shallow.ScalarProgram p α) (H : Shallow.Site p → Shallow.Stream),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (Shallow.reroute p c) =
    Cryptix.CertiFRI.Oracle.OracleComp.run (Shallow.scalar p H) c
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.run_eq

/--
info: @Shallow.blake_eq : ∀ {α : Type} (p : Shallow.Plan) (c : Shallow.ScalarProgram p α),
  Cryptix.CertiFRI.Oracle.OracleComp.run (Function.curry (Shallow.blake p ∘ ⇑(Shallow.address p)))
      (Shallow.reroute p c) =
    Cryptix.CertiFRI.Oracle.OracleComp.run (Shallow.blake p) c
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.blake_eq

/--
info: @Shallow.reroute_cost : ∀ {α : Type} (p : Shallow.Plan) (c : Shallow.ScalarProgram p α) {n : ℕ},
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound c n →
    Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Shallow.reroute p c) n
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.reroute_cost

/--
info: @Shallow.reroute_trace : ∀ {α : Type} (p : Shallow.Plan) (c : Shallow.ScalarProgram p α)
  (H : Shallow.Site p → Shallow.Stream),
  OracleReplay.trace H (Shallow.reroute p c) =
    List.map (fun t => (Shallow.site p t.1, H (Shallow.site p t.1))) (OracleReplay.trace (Shallow.scalar p H) c)
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.reroute_trace

/--
info: @Shallow.trace_bound : ∀ {α : Type} (p : Shallow.Plan) {W : Type} [inst : Fintype W]
  (tests : (x : Shallow.Site p) → Shallow.Test (Shallow.atSite p x)) (verifier : W → Shallow.ScalarProgram p α)
  (A : Qrom.Prover (Shallow.Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ),
  (∀ (w : W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (verifier w) Nv) →
    Qrom.probability A Qrom.xor Q (Shallow.badTrace p tests verifier) ≤ 33 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.trace_bound

/--
info: Shallow.row_iff : ∀ (p : Shallow.Plan) (cmp : (x : Shallow.Site p) → Shallow.Comparison (Shallow.atSite p x))
  (x : Shallow.Site p) (H : Shallow.Lane p → Cryptix.CertiBlake2b.Digest64),
  Shallow.sameRow p cmp x H ↔ (Shallow.claim p cmp x).holds fun i => H (x, i)
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.row_iff

/--
info: Shallow.native_row : ∀ (p : Shallow.Plan) (cmp : (x : Shallow.Site p) → Shallow.Comparison (Shallow.atSite p x))
  (x : Shallow.Site p),
  Shallow.sameRow p cmp x (Shallow.blake p ∘ ⇑(Shallow.address p)) ↔
    ShellRow.collision p x.1 x.2 ⋯ (cmp x).lhs (cmp x).rhs = true
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.native_row

/--
info: @Shallow.hit_iff : ∀ {α W : Type} (p : Shallow.Plan)
  (cmp : (x : Shallow.Site p) → Shallow.Comparison (Shallow.atSite p x)) (verifier : W → Shallow.ScalarProgram p α)
  (w : W) (H : Shallow.Lane p → Cryptix.CertiBlake2b.Digest64),
  Shallow.hitRow p cmp verifier w H ↔ Shallow.badTrace p (Shallow.claim p cmp) verifier w H
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.hit_iff

/--
info: @Shallow.native_hit : ∀ {α W : Type} (p : Shallow.Plan)
  (cmp : (x : Shallow.Site p) → Shallow.Comparison (Shallow.atSite p x)) (verifier : W → Shallow.ScalarProgram p α)
  (w : W),
  Shallow.hitRow p cmp verifier w (Shallow.blake p ∘ ⇑(Shallow.address p)) ↔
    ∃ k d,
      (k, d) ∈ OracleReplay.trace (Shallow.blake p) (verifier w) ∧
        have a := cmp (Shallow.site p k);
        ShellRow.collision p (Shallow.site p k).1 (Shallow.site p k).2 ⋯ a.lhs a.rhs = true
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.native_hit

/--
info: @Shallow.row_bound : ∀ {α W : Type} (p : Shallow.Plan)
  (cmp : (x : Shallow.Site p) → Shallow.Comparison (Shallow.atSite p x)) (verifier : W → Shallow.ScalarProgram p α)
  [inst : Fintype W] (A : Qrom.Prover (Shallow.Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ),
  (∀ (w : W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (verifier w) Nv) →
    Qrom.probability A Qrom.xor Q (Shallow.hitRow p cmp verifier) ≤ 33 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.row_bound

/--
info: @Shallow.row_at_64 : ∀ {α W : Type} (p : Shallow.Plan)
  (cmp : (x : Shallow.Site p) → Shallow.Comparison (Shallow.atSite p x)) (verifier : W → Shallow.ScalarProgram p α)
  [inst : Fintype W] (A : Qrom.Prover (Shallow.Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ),
  (∀ (w : W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (verifier w) Nv) →
    Q + Nv + 1 ≤ 2 ^ 64 → Qrom.probability A Qrom.xor Q (Shallow.hitRow p cmp verifier) ≤ 1 / 2 ^ 130
-/
#guard_msgs (whitespace := lax) in
#check @Shallow.row_at_64

/--
info: 'Cryptix.CertiAkita.Separation.Shell.dimension' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.dimension

/--
info: 'Cryptix.CertiAkita.Separation.Shell.cyclotomic_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.cyclotomic_eq

/--
info: 'Cryptix.CertiAkita.Separation.Shell.coprime' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.coprime

/--
info: 'Cryptix.CertiAkita.Separation.Shell.order_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.order_root

/--
info: 'Cryptix.CertiAkita.Separation.Shell.factor_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.factor_degree

/--
info: 'Cryptix.CertiAkita.Separation.Shell.nonsingular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.nonsingular

/--
info: 'Cryptix.CertiAkita.Separation.Shell.factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.factor

/--
info: 'Cryptix.CertiAkita.Separation.Shell.det_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.det_change

/--
info: 'Cryptix.CertiAkita.Separation.Shell.cast_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.cast_row

/--
info: 'Cryptix.CertiAkita.Separation.Shell.remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.remainder

/--
info: 'Cryptix.CertiAkita.Separation.Shell.row_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.row_dvd

/--
info: 'Cryptix.CertiAkita.Separation.Shell.divides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.divides

/--
info: 'Cryptix.CertiAkita.Separation.Shell.cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.cap

/--
info: 'Cryptix.CertiAkita.Separation.Shell.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.lower

/--
info: 'Cryptix.CertiAkita.Separation.Shell.cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.cancel

/--
info: 'Cryptix.CertiAkita.Separation.Shell.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.mul

/--
info: 'Cryptix.CertiAkita.Separation.Shell.shift_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.shift_sub

/--
info: 'Cryptix.CertiAkita.Separation.Shell.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.unique

/--
info: 'Cryptix.CertiAkita.Separation.Shell.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.separate

/--
info: 'Cryptix.CertiAkita.Separation.Shell.one_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.one_slot

/--
info: 'Cryptix.CertiAkita.Separation.Shell.isolate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.isolate

/--
info: 'Cryptix.CertiAkita.Separation.Shell.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.Shell.rate

/--
info: 'Cryptix.CertiAkita.Shallow.lane_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.lane_injective

/--
info: 'Cryptix.CertiAkita.Shallow.deployed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.deployed

/--
info: 'Cryptix.CertiAkita.Shallow.Test.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.Test.rate

/--
info: 'Cryptix.CertiAkita.Shallow.fold_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.fold_bound

/--
info: 'Cryptix.CertiAkita.Shallow.fold_at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.fold_at_64

/--
info: 'Cryptix.CertiAkita.Shallow.run_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.run_eq

/--
info: 'Cryptix.CertiAkita.Shallow.blake_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.blake_eq

/--
info: 'Cryptix.CertiAkita.Shallow.reroute_cost' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.reroute_cost

/--
info: 'Cryptix.CertiAkita.Shallow.reroute_trace' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.reroute_trace

/--
info: 'Cryptix.CertiAkita.Shallow.trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.trace_bound

/--
info: 'Cryptix.CertiAkita.Shallow.row_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.row_iff

/--
info: 'Cryptix.CertiAkita.Shallow.native_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.native_row

/--
info: 'Cryptix.CertiAkita.Shallow.hit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.hit_iff

/--
info: 'Cryptix.CertiAkita.Shallow.native_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.native_hit

/--
info: 'Cryptix.CertiAkita.Shallow.row_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.row_bound

/--
info: 'Cryptix.CertiAkita.Shallow.row_at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Shallow.row_at_64
