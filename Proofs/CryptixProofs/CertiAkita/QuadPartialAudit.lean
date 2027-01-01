import CryptixProofs.CertiAkita.QuadFoldHonest

/-! Direct coefficient packing, response and scalar opening. -/

set_option pp.proofs true
set_option pp.proofs.threshold 4096

/--
info: def Cryptix.CertiAkita.QuadPartial.dInput : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Cryptix.CertiAkita.QuadPartial.Partial a →
    Fin (8 * (2 * a.width)) → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p 256 :=
fun a T => Cryptix.CertiAkita.QuadMatrixCommit.digits (Cryptix.CertiAkita.QuadPartial.planes a T) 256 (2 * a.width) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.dInput

/--
info: def Cryptix.CertiAkita.QuadPartial.dRow : Array Cryptix.CertiAkita.QuadField.F →
  (a : Cryptix.CertiAkita.QuadRoot.Profile) →
    Cryptix.CertiAkita.QuadPartial.Partial a → Vector Cryptix.CertiAkita.QuadField.F 256 :=
fun setup a T =>
  Cryptix.CertiAkita.QuadMatrixCommit.row setup (Cryptix.CertiAkita.QuadPartial.planes a T) 256 (2 * a.width) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.dRow

/--
info: def Cryptix.CertiAkita.QuadPartial.opening : Array Cryptix.CertiAkita.QuadField.F →
  (a : Cryptix.CertiAkita.QuadRoot.Profile) →
    Cryptix.CertiAkita.QuadPartial.Partial a → Vector Cryptix.CertiAkita.QuadField.F 16 :=
fun setup a T => Cryptix.CertiAkita.QuadCompress.compress setup (Cryptix.CertiAkita.QuadPartial.dRow setup a T)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.opening

/--
info: def Cryptix.CertiAkita.QuadPartial.DDisagreement : Array Cryptix.CertiAkita.QuadField.F →
  (a : Cryptix.CertiAkita.QuadRoot.Profile) →
    Cryptix.CertiAkita.QuadPartial.Partial a → Cryptix.CertiAkita.QuadPartial.Partial a → Prop :=
fun setup a T U =>
  (∃ b t i j, Cryptix.CertiAkita.QuadPartial.dDigit a T b t i j ≠ Cryptix.CertiAkita.QuadPartial.dDigit a U b t i j) ∧
    Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.QuadMatrixCommit.matrix setup 256 (2 * a.width))
        (Cryptix.CertiAkita.QuadPartial.dInput a T) 0 =
      Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.QuadMatrixCommit.matrix setup 256 (2 * a.width))
        (Cryptix.CertiAkita.QuadPartial.dInput a U) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.DDisagreement

/--
info: def Cryptix.CertiAkita.QuadPartial.Collision : Array Cryptix.CertiAkita.QuadField.F →
  (a : Cryptix.CertiAkita.QuadRoot.Profile) →
    Cryptix.CertiAkita.QuadPartial.Partial a → Cryptix.CertiAkita.QuadPartial.Partial a → Prop :=
fun setup a T U =>
  Cryptix.CertiAkita.QuadPartial.DDisagreement setup a T U ∨
    Cryptix.CertiAkita.QuadCompress.Collision setup (Cryptix.CertiAkita.QuadPartial.dRow setup a T)
      (Cryptix.CertiAkita.QuadPartial.dRow setup a U)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.Collision

/--
info: def Cryptix.CertiAkita.QuadPartial.ValidChallenges : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Cryptix.CertiAkita.QuadPartial.Challenges a → Prop :=
fun a c =>
  ∀ (b : Fin a.width),
    ∃ v, Cryptix.CertiAkita.QuadShell.Valid v ∧ c b = Cryptix.CertiAkita.QuadProduct.lift (Vector.get v)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.ValidChallenges

/--
info: def Cryptix.CertiAkita.QuadPartial.draws : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  (Fin a.width → Cryptix.CertiBlake2b.Digest64) → Cryptix.CertiAkita.QuadPartial.Challenges a :=
fun a d b => Cryptix.CertiAkita.QuadProduct.lift (Vector.get (Cryptix.CertiAkita.QuadShell.draw (d b)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.draws

/--
info: def Cryptix.CertiAkita.QuadPartial.shortDigit : Cryptix.CertiAkita.QuadField.K →
  Fin 3 → Cryptix.CertiAkita.QuadField.F :=
fun x i =>
  Cryptix.CertiAkita.Gadget.balanced 32768 3
    (have this := x;
    this)
    ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.shortDigit

/--
info: def Cryptix.CertiAkita.QuadPartial.shortInt : Cryptix.CertiAkita.QuadField.K → Fin 3 → ℤ :=
fun x i => ↑(Cryptix.CertiAkita.QuadPartial.shift3✝ x / 65536 ^ ↑i % 65536) - 32768
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.shortInt

/--
info: def Cryptix.CertiAkita.QuadPartial.coefficient : Fin 256 → Fin 4 → Fin 1024 :=
fun j low => ⟨4 * ↑j + ↑low, Cryptix.CertiAkita.QuadPartial.coefficient._proof_2 j low⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.coefficient

/--
info: def Cryptix.CertiAkita.QuadPartial.coefficients : Fin 256 × Fin 4 ≃ Fin 1024 :=
{ toFun := fun x => Cryptix.CertiAkita.QuadPartial.coefficient x.1 x.2,
  invFun := fun r =>
    (⟨↑r / 4, Cryptix.CertiAkita.QuadPartial.coefficients._proof_6 r⟩,
      ⟨↑r % 4, Cryptix.CertiAkita.QuadPartial.coefficients._proof_7 r⟩),
  left_inv := Cryptix.CertiAkita.QuadPartial.coefficients._proof_10,
  right_inv := Cryptix.CertiAkita.QuadPartial.coefficients._proof_11 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.coefficients

/--
info: def Cryptix.CertiAkita.QuadPartial.iota : (Fin 256 → Cryptix.CertiAkita.QuadField.K) →
  Fin 1024 → Cryptix.CertiAkita.QuadField.K :=
fun c r => if ↑r % 4 = 0 then c ⟨↑r / 4, Cryptix.CertiAkita.QuadPartial.coefficients._proof_6 r⟩ else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.iota

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPartial.Partial : Cryptix.CertiAkita.QuadRoot.Profile → Type :=
fun a => Fin a.width → Fin 256 → Cryptix.CertiAkita.QuadField.L
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.Partial

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPartial.Axes : Cryptix.CertiAkita.QuadRoot.Profile → Type :=
fun a => Fin a.width × Fin 256 × Fin a.width × Fin 4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.Axes

/--
info: def Cryptix.CertiAkita.QuadPartial.grid : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Array Cryptix.CertiAkita.QuadField.F → Cryptix.CertiAkita.QuadDot.Base a.nv :=
fun a cells i j => Cryptix.CertiAkita.QuadField.scalar (cells.getD (Cryptix.CertiAkita.QuadCube.address a.nv i j) 0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.grid

/--
info: def Cryptix.CertiAkita.QuadPartial.address : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Fin a.width → Fin 256 → Fin a.width → Fin 4 → ℕ :=
fun a b j pos low => (↑b * a.width + ↑pos) * 1024 + (4 * ↑j + ↑low)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.address

/--
info: def Cryptix.CertiAkita.QuadPartial.e : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Array Cryptix.CertiAkita.QuadField.F →
    List Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadPartial.Partial a :=
fun a cells point b j =>
  ∑ pos,
    ∑ low,
      Cryptix.CertiAkita.QuadCube.basis (List.take 2 point) ↑low *
          Cryptix.CertiAkita.QuadCube.basis (List.take a.width.log2 (List.drop 10 point)) ↑pos *
        (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L)
          (Cryptix.CertiAkita.QuadField.scalar (cells.getD (Cryptix.CertiAkita.QuadPartial.address a b j pos low) 0))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.e

/--
info: def Cryptix.CertiAkita.QuadPartial.recover : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  List Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadPartial.Partial a → Cryptix.CertiAkita.QuadField.L :=
fun a point T =>
  ∑ b,
    ∑ j,
      Cryptix.CertiAkita.QuadCube.basis (List.drop (10 + a.width.log2) point) ↑b *
          Cryptix.CertiAkita.QuadCube.basis (List.take 8 (List.drop 2 point)) ↑j *
        T b j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.recover

/--
info: def Cryptix.CertiAkita.QuadPartial.square : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Cryptix.CertiAkita.QuadCube.Index a.nv × Cryptix.CertiAkita.QuadCube.Index a.nv ≃ Fin (a.width * a.width * 1024) :=
fun a =>
  ((Equiv.prodComm (Fin (2 ^ (a.nv / 2))) (Fin (2 ^ (a.nv / 2)))).trans finProdFinEquiv).trans
    (finCongr (Cryptix.CertiAkita.QuadPartial.capacity a))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.square

/--
info: def Cryptix.CertiAkita.QuadPartial.layout : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Cryptix.CertiAkita.QuadPartial.Axes a ≃ Fin (a.width * a.width * 1024) :=
fun a =>
  ((Cryptix.CertiAkita.QuadPartial.order✝ a).trans (finProdFinEquiv.prodCongr finProdFinEquiv)).trans finProdFinEquiv
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.layout

/--
info: def Cryptix.CertiAkita.QuadPartial.dWeight : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  List Cryptix.CertiAkita.QuadField.L → Fin a.width → Fin 2 → Fin 8 → Fin 256 → Cryptix.CertiAkita.QuadField.L :=
fun a point b t i j =>
  Cryptix.CertiAkita.QuadCube.basis (List.drop (10 + a.width.log2) point) ↑b * 65536 ^ ↑i *
      Cryptix.CertiAkita.QuadPartial.beta t *
    Cryptix.CertiAkita.QuadCube.basis (List.take 8 (List.drop 2 point)) ↑j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.dWeight

/--
info: def Cryptix.CertiAkita.QuadPartial.dEval : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  List Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadPartial.Partial a → Cryptix.CertiAkita.QuadField.L :=
fun a point T =>
  ∑ b,
    ∑ t,
      ∑ i,
        ∑ j,
          Cryptix.CertiAkita.QuadPartial.dWeight a point b t i j *
            (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L)
              (Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadPartial.dDigit a T b t i j))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.dEval

/--
info: def Cryptix.CertiAkita.QuadPartial.planeSlots : (w : ℕ) → Fin w × Fin 2 ≃ Fin (2 * w) :=
fun w =>
  { toFun := fun x => Cryptix.CertiAkita.QuadPartial.planeSlot x.1 x.2,
    invFun := fun j =>
      (⟨↑j / 2, Cryptix.CertiAkita.QuadPartial.planeSlots._proof_6 w j⟩,
        ⟨↑j % 2, Cryptix.CertiAkita.QuadPartial.planeSlots._proof_7 w j⟩),
    left_inv := Cryptix.CertiAkita.QuadPartial.planeSlots._proof_10 w,
    right_inv := Cryptix.CertiAkita.QuadPartial.planeSlots._proof_11 w }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.planeSlots

/--
info: def Cryptix.CertiAkita.QuadPartial.dColumns : (w : ℕ) → (Fin w × Fin 2) × Fin 8 ≃ Fin (8 * (2 * w)) :=
fun w =>
  ((Cryptix.CertiAkita.QuadPartial.planeSlots w).prodCongr (Equiv.refl (Fin 8))).trans
    (Cryptix.CertiAkita.QuadMatrixCommit.slots (2 * w))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.dColumns

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPartial.Source : Cryptix.CertiAkita.QuadRoot.Profile → Type :=
fun a => Fin a.width → Fin 1024 → Cryptix.CertiAkita.QuadField.K
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.Source

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPartial.Challenges : Cryptix.CertiAkita.QuadRoot.Profile → Type :=
fun a => Fin a.width → Fin 256 → Cryptix.CertiAkita.QuadField.K
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.Challenges

/--
info: def Cryptix.CertiAkita.QuadPartial.block : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Array Cryptix.CertiAkita.QuadField.F → Fin a.width → Cryptix.CertiAkita.QuadPartial.Source a :=
fun a cells b pos k => Cryptix.CertiAkita.QuadField.scalar (cells.getD ((↑b * a.width + ↑pos) * 1024 + ↑k) 0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.block

/--
info: def Cryptix.CertiAkita.QuadPartial.weight : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  List Cryptix.CertiAkita.QuadField.L → Fin a.width × Fin 4 → Cryptix.CertiAkita.QuadField.L :=
fun a point x =>
  Cryptix.CertiAkita.QuadCube.basis (List.take 2 point) ↑x.2 *
    Cryptix.CertiAkita.QuadCube.basis (List.take a.width.log2 (List.drop 10 point)) ↑x.1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.weight

/--
info: def Cryptix.CertiAkita.QuadPartial.contract : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  List Cryptix.CertiAkita.QuadField.L →
    Cryptix.CertiAkita.QuadPartial.Source a → Fin 256 → Cryptix.CertiAkita.QuadField.L :=
fun a point f j =>
  ∑ x,
    Cryptix.CertiAkita.QuadPartial.weight a point x *
      (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L)
        (f x.1 (Cryptix.CertiAkita.QuadPartial.coefficient j x.2))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.contract

/--
info: def Cryptix.CertiAkita.QuadPartial.liftCarrier : (Fin 256 → Cryptix.CertiAkita.QuadField.K) →
  Fin 256 → Cryptix.CertiAkita.QuadField.L :=
fun c j => (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (c j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.liftCarrier

/--
info: def Cryptix.CertiAkita.QuadPartial.mulSource : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  (Fin 256 → Cryptix.CertiAkita.QuadField.K) →
    Cryptix.CertiAkita.QuadPartial.Source a → Cryptix.CertiAkita.QuadPartial.Source a :=
fun a c f pos => Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.iota c) (f pos)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.mulSource

/--
info: def Cryptix.CertiAkita.QuadPartial.folded : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Array Cryptix.CertiAkita.QuadField.F →
    Cryptix.CertiAkita.QuadPartial.Challenges a → Cryptix.CertiAkita.QuadPartial.Source a :=
fun a cells c pos k =>
  ∑ b, Cryptix.CertiAkita.QuadPartial.mulSource a (c b) (Cryptix.CertiAkita.QuadPartial.block a cells b) pos k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.folded

/--
info: def Cryptix.CertiAkita.QuadPartial.plane : Cryptix.CertiAkita.QuadField.L → Fin 2 → Cryptix.CertiAkita.QuadField.F :=
fun z t => if ↑t = 0 then z.re else z.im
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.plane

/--
info: def Cryptix.CertiAkita.QuadPartial.beta : Fin 2 → Cryptix.CertiAkita.QuadField.L :=
fun t => if ↑t = 0 then 1 else QuadraticAlgebra.omega
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.beta

/--
info: def Cryptix.CertiAkita.QuadPartial.storage : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  (Fin a.width × Fin 2) × Fin 256 ≃ Fin (a.width * 2 * 256) :=
fun a => (finProdFinEquiv.prodCongr (Equiv.refl (Fin 256))).trans finProdFinEquiv
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.storage

/--
info: def Cryptix.CertiAkita.QuadPartial.planes : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Cryptix.CertiAkita.QuadPartial.Partial a → Array Cryptix.CertiAkita.QuadField.F :=
fun a T =>
  Array.ofFn fun k =>
    have x := (Cryptix.CertiAkita.QuadPartial.storage a).symm k;
    Cryptix.CertiAkita.QuadPartial.plane (T x.1.1 x.2) x.1.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.planes

/--
info: def Cryptix.CertiAkita.QuadPartial.planeSlot : {w : ℕ} → Fin w → Fin 2 → Fin (2 * w) :=
fun {w} b t => ⟨2 * ↑b + ↑t, Cryptix.CertiAkita.QuadPartial.planeSlot._proof_2 b t⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.planeSlot

/--
info: def Cryptix.CertiAkita.QuadPartial.dColumn : {w : ℕ} → Fin w → Fin 2 → Fin 8 → Fin (8 * (2 * w)) :=
fun {w} b t i => Cryptix.CertiAkita.QuadMatrixCommit.slot (Cryptix.CertiAkita.QuadPartial.planeSlot b t) i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.dColumn

/--
info: def Cryptix.CertiAkita.QuadPartial.dAddress : {w : ℕ} → Fin w → Fin 2 → Fin 8 → Fin 256 → ℕ :=
fun {w} b t i j => ↑(Cryptix.CertiAkita.QuadPartial.dColumn b t i) * 256 + ↑j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.dAddress

/--
info: def Cryptix.CertiAkita.QuadPartial.dDigit : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Cryptix.CertiAkita.QuadPartial.Partial a → Fin a.width → Fin 2 → Fin 8 → Fin 256 → Cryptix.CertiAkita.QuadField.F :=
fun a T b t i j =>
  Cryptix.CertiAkita.QuadMatrixCommit.digits (Cryptix.CertiAkita.QuadPartial.planes a T) 256 (2 * a.width) 0
    (Cryptix.CertiAkita.QuadPartial.dColumn b t i) j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.dDigit

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPartial.Response : Cryptix.CertiAkita.QuadRoot.Profile → Type :=
fun a => Fin (8 * a.width) → Fin 1024 → Cryptix.CertiAkita.QuadField.K
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.Response

/--
info: def Cryptix.CertiAkita.QuadPartial.blockDigits : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Array Cryptix.CertiAkita.QuadField.F → Fin a.width → Cryptix.CertiAkita.QuadPartial.Response a :=
fun a cells b j =>
  Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadMatrixCommit.digits cells 1024 a.width (↑b * a.width) j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.blockDigits

/--
info: def Cryptix.CertiAkita.QuadPartial.Z : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Array Cryptix.CertiAkita.QuadField.F →
    Cryptix.CertiAkita.QuadPartial.Challenges a → Cryptix.CertiAkita.QuadPartial.Response a :=
fun a cells c j k =>
  ∑ b,
    Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.iota (c b))
      (Cryptix.CertiAkita.QuadPartial.blockDigits a cells b j) k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.Z

/--
info: def Cryptix.CertiAkita.QuadPartial.G : (a : Cryptix.CertiAkita.QuadRoot.Profile) →
  Cryptix.CertiAkita.QuadPartial.Response a → Cryptix.CertiAkita.QuadPartial.Source a :=
fun a z pos k => ∑ i, 65536 ^ ↑i * z (Cryptix.CertiAkita.QuadMatrixCommit.slot pos i) k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.G

/--
info: def Cryptix.CertiAkita.QuadPartial.A : Array Cryptix.CertiAkita.QuadField.F →
  (a : Cryptix.CertiAkita.QuadRoot.Profile) →
    Cryptix.CertiAkita.QuadPartial.Response a → Fin 1024 → Cryptix.CertiAkita.QuadField.K :=
fun setup a z k =>
  ∑ j,
    Cryptix.CertiAkita.QuadTrace.convolution (z j)
      (Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadMatrixCommit.matrix setup 1024 a.width 0 j)) k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.A

/--
info: def Cryptix.CertiAkita.QuadPartial.T : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F →
    (a : Cryptix.CertiAkita.QuadRoot.Profile) → Fin a.width → Fin 1024 → Cryptix.CertiAkita.QuadField.K :=
fun setup cells a b k =>
  Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadMatrixCommit.inner setup cells a.width ↑b)[↑k]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.T

/--
info: structure Cryptix.CertiAkita.QuadPartial.FirstFold (setup cells : Array Cryptix.CertiAkita.QuadField.F)
  (a : Cryptix.CertiAkita.QuadRoot.Profile) (point : List Cryptix.CertiAkita.QuadField.L)
  (c : Cryptix.CertiAkita.QuadPartial.Challenges a) (z : Cryptix.CertiAkita.QuadPartial.Response a) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.QuadPartial.FirstFold.image : Cryptix.CertiAkita.QuadPartial.A setup a z = fun k =>
      ∑ b,
        Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.iota (c b))
          (Cryptix.CertiAkita.QuadPartial.T setup cells a b) k
  Cryptix.CertiAkita.QuadPartial.FirstFold.partials : Cryptix.CertiAkita.QuadPartial.contract a point
        (Cryptix.CertiAkita.QuadPartial.G a z) =
      fun j =>
      ∑ b,
        Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.liftCarrier (c b))
          (Cryptix.CertiAkita.QuadPartial.e a cells point b) j
constructor:
  Cryptix.CertiAkita.QuadPartial.FirstFold.mk {setup cells : Array Cryptix.CertiAkita.QuadField.F}
    {a : Cryptix.CertiAkita.QuadRoot.Profile} {point : List Cryptix.CertiAkita.QuadField.L}
    {c : Cryptix.CertiAkita.QuadPartial.Challenges a} {z : Cryptix.CertiAkita.QuadPartial.Response a}
    (image :
      Cryptix.CertiAkita.QuadPartial.A setup a z = fun k =>
        ∑ b,
          Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.iota (c b))
            (Cryptix.CertiAkita.QuadPartial.T setup cells a b) k)
    (partials :
      Cryptix.CertiAkita.QuadPartial.contract a point (Cryptix.CertiAkita.QuadPartial.G a z) = fun j =>
        ∑ b,
          Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.liftCarrier (c b))
            (Cryptix.CertiAkita.QuadPartial.e a cells point b) j) :
    Cryptix.CertiAkita.QuadPartial.FirstFold setup cells a point c z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.FirstFold

/--
info: def Cryptix.CertiAkita.QuadPartial.dAddresses : (w : ℕ) →
  ((Fin w × Fin 2) × Fin 8) × Fin 256 ≃ Fin (8 * (2 * w) * 256) :=
fun w => ((Cryptix.CertiAkita.QuadPartial.dColumns w).prodCongr (Equiv.refl (Fin 256))).trans finProdFinEquiv
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.dAddresses

/--
info: def Cryptix.CertiAkita.QuadPartial.dTensor : Cryptix.CertiAkita.QuadRoot.Profile →
  List Cryptix.CertiAkita.QuadField.L → List Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L :=
fun a point rx =>
  ∑ b,
    ∑ t,
      ∑ i,
        ∑ j,
          Cryptix.CertiAkita.QuadPartial.dWeight a point b t i j *
            Cryptix.CertiAkita.QuadCube.basis rx (Cryptix.CertiAkita.QuadPartial.dAddress b t i j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPartial.dTensor

/--
info: Cryptix.CertiAkita.QuadPartial.basis_cut : ∀ (point : List Cryptix.CertiAkita.QuadField.L),
  ∀ k ≤ point.length,
    ∀ (i : ℕ),
      Cryptix.CertiAkita.QuadCube.basis point i =
        Cryptix.CertiAkita.QuadCube.basis (List.take k point) (i % 2 ^ k) *
          Cryptix.CertiAkita.QuadCube.basis (List.drop k point) (i / 2 ^ k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.basis_cut

/--
info: Cryptix.CertiAkita.QuadPartial.basis_address : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (point : List Cryptix.CertiAkita.QuadField.L),
  point.length = a.nv →
    ∀ (b : Fin a.width) (j : Fin 256) (pos : Fin a.width) (low : Fin 4),
      Cryptix.CertiAkita.QuadCube.basis point (Cryptix.CertiAkita.QuadPartial.address a b j pos low) =
        Cryptix.CertiAkita.QuadCube.basis (List.take 2 point) ↑low *
          (Cryptix.CertiAkita.QuadCube.basis (List.take 8 (List.drop 2 point)) ↑j *
            (Cryptix.CertiAkita.QuadCube.basis (List.take a.width.log2 (List.drop 10 point)) ↑pos *
              Cryptix.CertiAkita.QuadCube.basis (List.drop (10 + a.width.log2) point) ↑b))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.basis_address

/--
info: Cryptix.CertiAkita.QuadPartial.recover_eq : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (point : List Cryptix.CertiAkita.QuadField.L),
  point.length = a.nv →
    Cryptix.CertiAkita.QuadPartial.recover a point (Cryptix.CertiAkita.QuadPartial.e a cells point) =
      Cryptix.CertiAkita.QuadCube.evaluate a.nv
        (Cryptix.CertiAkita.QuadDot.embedded (Cryptix.CertiAkita.QuadPartial.grid a cells)) point
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.recover_eq

/--
info: Cryptix.CertiAkita.QuadPartial.evaluate : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (point : List Cryptix.CertiAkita.QuadField.L),
  point.length = a.nv →
    ∑ b,
        ∑ j,
          Cryptix.CertiAkita.QuadCube.basis (List.drop (10 + a.width.log2) point) ↑b *
              Cryptix.CertiAkita.QuadCube.basis (List.take 8 (List.drop 2 point)) ↑j *
            Cryptix.CertiAkita.QuadPartial.e a cells point b j =
      Cryptix.CertiAkita.QuadCube.evaluate a.nv
        (Cryptix.CertiAkita.QuadDot.embedded (Cryptix.CertiAkita.QuadPartial.grid a cells)) point
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.evaluate

/--
info: Cryptix.CertiAkita.QuadPartial.dInput_injective : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile),
  Function.Injective (Cryptix.CertiAkita.QuadPartial.dInput a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.dInput_injective

/--
info: Cryptix.CertiAkita.QuadPartial.dRow_action : ∀ (setup : Array Cryptix.CertiAkita.QuadField.F)
  (a : Cryptix.CertiAkita.QuadRoot.Profile) (T : Cryptix.CertiAkita.QuadPartial.Partial a) (k : Fin 256),
  (Cryptix.CertiAkita.QuadPartial.dRow setup a T)[↑k] =
    Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.QuadMatrixCommit.matrix setup 256 (2 * a.width))
      (Cryptix.CertiAkita.QuadPartial.dInput a T) 0 k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.dRow_action

/--
info: Cryptix.CertiAkita.QuadPartial.dInput_at : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (T : Cryptix.CertiAkita.QuadPartial.Partial a) (b : Fin a.width) (t : Fin 2) (i : Fin 8) (j : Fin 256),
  Cryptix.CertiAkita.QuadPartial.dInput a T ((Cryptix.CertiAkita.QuadPartial.dColumns a.width) ((b, t), i)) j =
    Cryptix.CertiAkita.QuadPartial.dDigit a T b t i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.dInput_at

/--
info: @Cryptix.CertiAkita.QuadPartial.d_disagreement : ∀ {a : Cryptix.CertiAkita.QuadRoot.Profile}
  {T U : Cryptix.CertiAkita.QuadPartial.Partial a} {setup : Array Cryptix.CertiAkita.QuadField.F},
  T ≠ U →
    Cryptix.CertiAkita.QuadPartial.dRow setup a T = Cryptix.CertiAkita.QuadPartial.dRow setup a U →
      Cryptix.CertiAkita.QuadPartial.DDisagreement setup a T U
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.d_disagreement

/--
info: @Cryptix.CertiAkita.QuadPartial.binding : ∀ {a : Cryptix.CertiAkita.QuadRoot.Profile}
  {T U : Cryptix.CertiAkita.QuadPartial.Partial a} {setup : Array Cryptix.CertiAkita.QuadField.F},
  T ≠ U →
    Cryptix.CertiAkita.QuadPartial.opening setup a T = Cryptix.CertiAkita.QuadPartial.opening setup a U →
      Cryptix.CertiAkita.QuadPartial.Collision setup a T U
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.binding

/--
info: @Cryptix.CertiAkita.QuadPartial.identical_or_collision : ∀ {a : Cryptix.CertiAkita.QuadRoot.Profile}
  {T U : Cryptix.CertiAkita.QuadPartial.Partial a} {setup : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadPartial.opening setup a T = Cryptix.CertiAkita.QuadPartial.opening setup a U →
    T = U ∨ Cryptix.CertiAkita.QuadPartial.Collision setup a T U
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.identical_or_collision

/--
info: @Cryptix.CertiAkita.QuadPartial.binding_bytes : ∀ {a : Cryptix.CertiAkita.QuadRoot.Profile}
  {T U : Cryptix.CertiAkita.QuadPartial.Partial a} {setup : Array Cryptix.CertiAkita.QuadField.F},
  T ≠ U →
    Cryptix.CertiAkita.QuadProduct.encodeRow (Cryptix.CertiAkita.QuadPartial.opening setup a T) =
        Cryptix.CertiAkita.QuadProduct.encodeRow (Cryptix.CertiAkita.QuadPartial.opening setup a U) →
      Cryptix.CertiAkita.QuadPartial.Collision setup a T U
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.binding_bytes

/--
info: @Cryptix.CertiAkita.QuadPartial.direct_or_collision : ∀ {a : Cryptix.CertiAkita.QuadRoot.Profile}
  {T : Cryptix.CertiAkita.QuadPartial.Partial a} {setup cells : Array Cryptix.CertiAkita.QuadField.F}
  {point : List Cryptix.CertiAkita.QuadField.L},
  point.length = a.nv →
    Cryptix.CertiAkita.QuadPartial.opening setup a T =
        Cryptix.CertiAkita.QuadPartial.opening setup a (Cryptix.CertiAkita.QuadPartial.e a cells point) →
      Cryptix.CertiAkita.QuadPartial.dEval a point T =
          Cryptix.CertiAkita.QuadCube.evaluate a.nv
            (Cryptix.CertiAkita.QuadDot.embedded (Cryptix.CertiAkita.QuadPartial.grid a cells)) point ∨
        Cryptix.CertiAkita.QuadPartial.Collision setup a T (Cryptix.CertiAkita.QuadPartial.e a cells point)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.direct_or_collision

/--
info: @Cryptix.CertiAkita.QuadPartial.direct_or_collision_bytes : ∀ {a : Cryptix.CertiAkita.QuadRoot.Profile}
  {T : Cryptix.CertiAkita.QuadPartial.Partial a} {setup cells : Array Cryptix.CertiAkita.QuadField.F}
  {point : List Cryptix.CertiAkita.QuadField.L},
  point.length = a.nv →
    Cryptix.CertiAkita.QuadProduct.encodeRow (Cryptix.CertiAkita.QuadPartial.opening setup a T) =
        Cryptix.CertiAkita.QuadProduct.encodeRow
          (Cryptix.CertiAkita.QuadPartial.opening setup a (Cryptix.CertiAkita.QuadPartial.e a cells point)) →
      Cryptix.CertiAkita.QuadPartial.dEval a point T =
          Cryptix.CertiAkita.QuadCube.evaluate a.nv
            (Cryptix.CertiAkita.QuadDot.embedded (Cryptix.CertiAkita.QuadPartial.grid a cells)) point ∨
        Cryptix.CertiAkita.QuadPartial.Collision setup a T (Cryptix.CertiAkita.QuadPartial.e a cells point)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.direct_or_collision_bytes

/--
info: Cryptix.CertiAkita.QuadPartial.draws_valid : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (d : Fin a.width → Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.QuadPartial.ValidChallenges a (Cryptix.CertiAkita.QuadPartial.draws a d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.draws_valid

/--
info: Cryptix.CertiAkita.QuadPartial.block_height : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (b : Fin a.width) (j : Fin (8 * a.width)) (k : Fin 1024),
  (ZMod.valMinAbs (Cryptix.CertiAkita.QuadPartial.blockDigits a cells b j k)).natAbs ≤ 32768
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.block_height

/--
info: Cryptix.CertiAkita.QuadPartial.Z_bound : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (c : Cryptix.CertiAkita.QuadPartial.Challenges a),
  Cryptix.CertiAkita.QuadPartial.ValidChallenges a c →
    ∀ (j : Fin (8 * a.width)) (k : Fin 1024),
      (ZMod.valMinAbs (Cryptix.CertiAkita.QuadPartial.Z a cells c j k)).natAbs ≤ a.width * 64 * 32768
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.Z_bound

/--
info: Cryptix.CertiAkita.QuadPartial.width_bound : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile), a.width * 64 * 32768 ≤ 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.width_bound

/--
info: Cryptix.CertiAkita.QuadPartial.Z_small : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (c : Cryptix.CertiAkita.QuadPartial.Challenges a),
  Cryptix.CertiAkita.QuadPartial.ValidChallenges a c →
    ∀ (j : Fin (8 * a.width)) (k : Fin 1024),
      (ZMod.valMinAbs (Cryptix.CertiAkita.QuadPartial.Z a cells c j k)).natAbs ≤ 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.Z_small

/--
info: Cryptix.CertiAkita.QuadPartial.draw_bound : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (d : Fin a.width → Cryptix.CertiBlake2b.Digest64)
  (j : Fin (8 * a.width)) (k : Fin 1024),
  (ZMod.valMinAbs (Cryptix.CertiAkita.QuadPartial.Z a cells (Cryptix.CertiAkita.QuadPartial.draws a d) j k)).natAbs ≤
      a.width * 64 * 32768 ∧
    a.width * 64 * 32768 ≤ 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.draw_bound

/--
info: Cryptix.CertiAkita.QuadPartial.short_cast : ∀ (x : Cryptix.CertiAkita.QuadField.K) (i : Fin 3),
  ↑(Cryptix.CertiAkita.QuadPartial.shortInt x i) =
    Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadPartial.shortDigit x i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.short_cast

/--
info: Cryptix.CertiAkita.QuadPartial.short_bound : ∀ (x : Cryptix.CertiAkita.QuadField.K) (i : Fin 3),
  -32768 ≤ Cryptix.CertiAkita.QuadPartial.shortInt x i ∧ Cryptix.CertiAkita.QuadPartial.shortInt x i ≤ 32767
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.short_bound

/--
info: Cryptix.CertiAkita.QuadPartial.short_centered : ∀ (x : Cryptix.CertiAkita.QuadField.K) (i : Fin 3),
  ZMod.valMinAbs (Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadPartial.shortDigit x i)) =
    Cryptix.CertiAkita.QuadPartial.shortInt x i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.short_centered

/--
info: Cryptix.CertiAkita.QuadPartial.short_integer : ∀ (x : Cryptix.CertiAkita.QuadField.K),
  (ZMod.valMinAbs x).natAbs ≤ 2 ^ 32 → ∑ i, 65536 ^ ↑i * Cryptix.CertiAkita.QuadPartial.shortInt x i = ZMod.valMinAbs x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.short_integer

/--
info: Cryptix.CertiAkita.QuadPartial.short_recompose : ∀ (x : Cryptix.CertiAkita.QuadField.K),
  (ZMod.valMinAbs x).natAbs ≤ 2 ^ 32 →
    ∑ i, 65536 ^ ↑i * Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadPartial.shortDigit x i) = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.short_recompose

/--
info: Cryptix.CertiAkita.QuadPartial.draw_recompose : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (d : Fin a.width → Cryptix.CertiBlake2b.Digest64)
  (j : Fin (8 * a.width)) (k : Fin 1024),
  ∑ i,
      65536 ^ ↑i *
        Cryptix.CertiAkita.QuadField.scalar
          (Cryptix.CertiAkita.QuadPartial.shortDigit
            (Cryptix.CertiAkita.QuadPartial.Z a cells (Cryptix.CertiAkita.QuadPartial.draws a d) j k) i) =
    Cryptix.CertiAkita.QuadPartial.Z a cells (Cryptix.CertiAkita.QuadPartial.draws a d) j k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.draw_recompose

/--
info: @Cryptix.CertiAkita.QuadPartial.center_sum : ∀ {I : Type} [inst : Fintype I] (f : I → Cryptix.CertiAkita.QuadField.K),
  (ZMod.valMinAbs (∑ i, f i)).natAbs ≤ ∑ i, (ZMod.valMinAbs (f i)).natAbs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.center_sum

/--
info: @Cryptix.CertiAkita.QuadPartial.convolution_comm : ∀ {d : ℕ} (x y : Fin d → Cryptix.CertiAkita.QuadField.K),
  Cryptix.CertiAkita.QuadTrace.convolution x y = Cryptix.CertiAkita.QuadTrace.convolution y x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.convolution_comm

/--
info: @Cryptix.CertiAkita.QuadPartial.shell_height : ∀ {v : Cryptix.CertiAkita.QuadShell.Challenge},
  Cryptix.CertiAkita.QuadShell.Valid v →
    ∀ (x : Fin 256 → Cryptix.CertiAkita.QuadField.K) {r : ℕ},
      (∀ (j : Fin 256), (ZMod.valMinAbs (x j)).natAbs ≤ r) →
        ∀ (k : Fin 256),
          (ZMod.valMinAbs
                (Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadProduct.lift (Vector.get v)) x
                  k)).natAbs ≤
            64 * r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.shell_height

/--
info: @Cryptix.CertiAkita.QuadPartial.stride_height : ∀ {v : Cryptix.CertiAkita.QuadShell.Challenge},
  Cryptix.CertiAkita.QuadShell.Valid v →
    ∀ (x : Fin 1024 → Cryptix.CertiAkita.QuadField.K) {r : ℕ},
      (∀ (j : Fin 1024), (ZMod.valMinAbs (x j)).natAbs ≤ r) →
        ∀ (k : Fin 1024),
          (ZMod.valMinAbs
                (Cryptix.CertiAkita.QuadTrace.convolution
                  (Cryptix.CertiAkita.QuadPartial.iota (Cryptix.CertiAkita.QuadProduct.lift (Vector.get v))) x
                  k)).natAbs ≤
            64 * r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.stride_height

/--
info: Cryptix.CertiAkita.QuadPartial.iota_at : ∀ (c : Fin 256 → Cryptix.CertiAkita.QuadField.K) (j : Fin 256) (low : Fin 4),
  Cryptix.CertiAkita.QuadPartial.iota c (Cryptix.CertiAkita.QuadPartial.coefficient j low) = if ↑low = 0 then c j else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.iota_at

/--
info: Cryptix.CertiAkita.QuadPartial.iota_zero : ∀ (c : Fin 256 → Cryptix.CertiAkita.QuadField.K) (j : Fin 256),
  Cryptix.CertiAkita.QuadPartial.iota c (Cryptix.CertiAkita.QuadPartial.coefficient j 0) = c j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.iota_zero

/--
info: Cryptix.CertiAkita.QuadPartial.iota_injective : Function.Injective Cryptix.CertiAkita.QuadPartial.iota
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.iota_injective

/--
info: Cryptix.CertiAkita.QuadPartial.carrier_mul : ∀ (c : Fin 256 → Cryptix.CertiAkita.QuadField.K)
  (f : Fin 1024 → Cryptix.CertiAkita.QuadField.K) (j : Fin 256) (u : Fin 4),
  Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.iota c) f
      (Cryptix.CertiAkita.QuadPartial.coefficient j u) =
    Cryptix.CertiAkita.QuadTrace.convolution c (fun r => f (Cryptix.CertiAkita.QuadPartial.coefficient r u)) j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.carrier_mul

/--
info: Cryptix.CertiAkita.QuadPartial.iota_mul : ∀ (c d : Fin 256 → Cryptix.CertiAkita.QuadField.K),
  Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.iota c)
      (Cryptix.CertiAkita.QuadPartial.iota d) =
    Cryptix.CertiAkita.QuadPartial.iota (Cryptix.CertiAkita.QuadTrace.convolution c d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.iota_mul

/--
info: Cryptix.CertiAkita.QuadPartial.dimensions : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile),
  a.nv = 10 + a.width.log2 + a.width.log2 ∧ 2 ^ a.width.log2 = a.width
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.dimensions

/--
info: Cryptix.CertiAkita.QuadPartial.capacity : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile),
  2 ^ (a.nv / 2) * 2 ^ (a.nv / 2) = a.width * a.width * 1024
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.capacity

/--
info: Cryptix.CertiAkita.QuadPartial.square_val : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (i j : Cryptix.CertiAkita.QuadCube.Index a.nv),
  ↑((Cryptix.CertiAkita.QuadPartial.square a) (i, j)) = Cryptix.CertiAkita.QuadCube.address a.nv i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.square_val

/--
info: Cryptix.CertiAkita.QuadPartial.layout_val : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile) (b : Fin a.width) (j : Fin 256)
  (pos : Fin a.width) (low : Fin 4),
  ↑((Cryptix.CertiAkita.QuadPartial.layout a) (b, j, pos, low)) = Cryptix.CertiAkita.QuadPartial.address a b j pos low
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.layout_val

/--
info: Cryptix.CertiAkita.QuadPartial.sum_layout : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (f : ℕ → Cryptix.CertiAkita.QuadField.L),
  ∑ i, ∑ j, f (Cryptix.CertiAkita.QuadCube.address a.nv i j) =
    ∑ b, ∑ j, ∑ pos, ∑ low, f (Cryptix.CertiAkita.QuadPartial.address a b j pos low)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.sum_layout

/--
info: Cryptix.CertiAkita.QuadPartial.dEval_eq : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (point : List Cryptix.CertiAkita.QuadField.L) (T : Cryptix.CertiAkita.QuadPartial.Partial a),
  Cryptix.CertiAkita.QuadPartial.dEval a point T = Cryptix.CertiAkita.QuadPartial.recover a point T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.dEval_eq

/--
info: Cryptix.CertiAkita.QuadPartial.direct : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (point : List Cryptix.CertiAkita.QuadField.L),
  point.length = a.nv →
    Cryptix.CertiAkita.QuadPartial.dEval a point (Cryptix.CertiAkita.QuadPartial.e a cells point) =
      Cryptix.CertiAkita.QuadCube.evaluate a.nv
        (Cryptix.CertiAkita.QuadDot.embedded (Cryptix.CertiAkita.QuadPartial.grid a cells)) point
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.direct

/--
info: @Cryptix.CertiAkita.QuadPartial.dColumns_eq : ∀ {w : ℕ} (b : Fin w) (t : Fin 2) (i : Fin 8),
  (Cryptix.CertiAkita.QuadPartial.dColumns w) ((b, t), i) = Cryptix.CertiAkita.QuadPartial.dColumn b t i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.dColumns_eq

/--
info: Cryptix.CertiAkita.QuadPartial.dProduct : ∀ (setup : Array Cryptix.CertiAkita.QuadField.F)
  (a : Cryptix.CertiAkita.QuadRoot.Profile) (T : Cryptix.CertiAkita.QuadPartial.Partial a) (k : Fin 256),
  Cryptix.CertiAkita.QuadField.scalar
      (Cryptix.CertiAkita.QuadMatrixCommit.row setup (Cryptix.CertiAkita.QuadPartial.planes a T) 256 (2 * a.width)
          0)[↑k] =
    ∑ b,
      ∑ t,
        ∑ i,
          Cryptix.CertiAkita.QuadMatrixCommit.term setup (2 * ↑b + ↑t) i
            (fun j => Cryptix.CertiAkita.QuadPartial.plane (T b j) t) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.dProduct

/--
info: Cryptix.CertiAkita.QuadPartial.contract_block : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (point : List Cryptix.CertiAkita.QuadField.L) (b : Fin a.width),
  Cryptix.CertiAkita.QuadPartial.contract a point (Cryptix.CertiAkita.QuadPartial.block a cells b) =
    Cryptix.CertiAkita.QuadPartial.e a cells point b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.contract_block

/--
info: @Cryptix.CertiAkita.QuadPartial.contract_sum : ∀ {I : Type} [inst : Fintype I] (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (point : List Cryptix.CertiAkita.QuadField.L) (f : I → Cryptix.CertiAkita.QuadPartial.Source a) (j : Fin 256),
  Cryptix.CertiAkita.QuadPartial.contract a point (fun pos k => ∑ i, f i pos k) j =
    ∑ i, Cryptix.CertiAkita.QuadPartial.contract a point (f i) j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.contract_sum

/--
info: @Cryptix.CertiAkita.QuadPartial.convolution_sum : ∀ {I : Type} [inst : Fintype I]
  (c : Fin 256 → Cryptix.CertiAkita.QuadField.L) (f : I → Fin 256 → Cryptix.CertiAkita.QuadField.L) (j : Fin 256),
  Cryptix.CertiAkita.QuadTrace.convolution c (fun k => ∑ i, f i k) j =
    ∑ i, Cryptix.CertiAkita.QuadTrace.convolution c (f i) j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.convolution_sum

/--
info: Cryptix.CertiAkita.QuadPartial.weighted_convolution : ∀ (c f : Fin 256 → Cryptix.CertiAkita.QuadField.K)
  (w : Cryptix.CertiAkita.QuadField.L) (j : Fin 256),
  w *
      (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L)
        (Cryptix.CertiAkita.QuadTrace.convolution c f j) =
    Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.liftCarrier c)
      (fun r => w * (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (f r)) j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.weighted_convolution

/--
info: Cryptix.CertiAkita.QuadPartial.contract_mul : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (point : List Cryptix.CertiAkita.QuadField.L) (c : Fin 256 → Cryptix.CertiAkita.QuadField.K)
  (f : Cryptix.CertiAkita.QuadPartial.Source a),
  Cryptix.CertiAkita.QuadPartial.contract a point (Cryptix.CertiAkita.QuadPartial.mulSource a c f) =
    Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.liftCarrier c)
      (Cryptix.CertiAkita.QuadPartial.contract a point f)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.contract_mul

/--
info: Cryptix.CertiAkita.QuadPartial.fold_eq : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (point : List Cryptix.CertiAkita.QuadField.L)
  (c : Cryptix.CertiAkita.QuadPartial.Challenges a),
  Cryptix.CertiAkita.QuadPartial.contract a point (Cryptix.CertiAkita.QuadPartial.folded a cells c) = fun j =>
    ∑ b,
      Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.liftCarrier (c b))
        (Cryptix.CertiAkita.QuadPartial.e a cells point b) j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.fold_eq

/--
info: Cryptix.CertiAkita.QuadPartial.coordinates : ∀ (z : Cryptix.CertiAkita.QuadField.L),
  ∑ t,
      Cryptix.CertiAkita.QuadPartial.beta t *
        (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L)
          (Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadPartial.plane z t)) =
    z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.coordinates

/--
info: Cryptix.CertiAkita.QuadPartial.radix : ∀ (x : Cryptix.CertiAkita.QuadField.F),
  ∑ i,
      65536 ^ ↑i *
        (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L)
          (Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadMatrixCommit.digit x ↑i)) =
    (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (Cryptix.CertiAkita.QuadField.scalar x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.radix

/--
info: Cryptix.CertiAkita.QuadPartial.storage_val : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile) (b : Fin a.width) (t : Fin 2)
  (j : Fin 256), ↑((Cryptix.CertiAkita.QuadPartial.storage a) ((b, t), j)) = (2 * ↑b + ↑t) * 256 + ↑j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.storage_val

/--
info: Cryptix.CertiAkita.QuadPartial.planes_size : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (T : Cryptix.CertiAkita.QuadPartial.Partial a), (Cryptix.CertiAkita.QuadPartial.planes a T).size = a.width * 2 * 256
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.planes_size

/--
info: Cryptix.CertiAkita.QuadPartial.planes_at : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (T : Cryptix.CertiAkita.QuadPartial.Partial a) (b : Fin a.width) (t : Fin 2) (j : Fin 256),
  (Cryptix.CertiAkita.QuadPartial.planes a T).getD ((2 * ↑b + ↑t) * 256 + ↑j) 0 =
    Cryptix.CertiAkita.QuadPartial.plane (T b j) t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.planes_at

/--
info: @Cryptix.CertiAkita.QuadPartial.dColumn_val : ∀ {w : ℕ} (b : Fin w) (t : Fin 2) (i : Fin 8),
  ↑(Cryptix.CertiAkita.QuadPartial.dColumn b t i) = (2 * ↑b + ↑t) * 8 + ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.dColumn_val

/--
info: Cryptix.CertiAkita.QuadPartial.dDigit_at : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (T : Cryptix.CertiAkita.QuadPartial.Partial a) (b : Fin a.width) (t : Fin 2) (i : Fin 8) (j : Fin 256),
  Cryptix.CertiAkita.QuadPartial.dDigit a T b t i j =
    Cryptix.CertiAkita.QuadMatrixCommit.digit (Cryptix.CertiAkita.QuadPartial.plane (T b j) t) ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.dDigit_at

/--
info: Cryptix.CertiAkita.QuadPartial.G_block : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (b : Fin a.width),
  Cryptix.CertiAkita.QuadPartial.G a (Cryptix.CertiAkita.QuadPartial.blockDigits a cells b) =
    Cryptix.CertiAkita.QuadPartial.block a cells b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.G_block

/--
info: Cryptix.CertiAkita.QuadPartial.A_block : ∀ (setup cells : Array Cryptix.CertiAkita.QuadField.F)
  (a : Cryptix.CertiAkita.QuadRoot.Profile) (b : Fin a.width),
  Cryptix.CertiAkita.QuadPartial.A setup a (Cryptix.CertiAkita.QuadPartial.blockDigits a cells b) =
    Cryptix.CertiAkita.QuadPartial.T setup cells a b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.A_block

/--
info: Cryptix.CertiAkita.QuadPartial.G_Z : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (c : Cryptix.CertiAkita.QuadPartial.Challenges a),
  Cryptix.CertiAkita.QuadPartial.G a (Cryptix.CertiAkita.QuadPartial.Z a cells c) =
    Cryptix.CertiAkita.QuadPartial.folded a cells c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.G_Z

/--
info: Cryptix.CertiAkita.QuadPartial.A_Z : ∀ (setup cells : Array Cryptix.CertiAkita.QuadField.F)
  (a : Cryptix.CertiAkita.QuadRoot.Profile) (c : Cryptix.CertiAkita.QuadPartial.Challenges a),
  Cryptix.CertiAkita.QuadPartial.A setup a (Cryptix.CertiAkita.QuadPartial.Z a cells c) = fun k =>
    ∑ b,
      Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.iota (c b))
        (Cryptix.CertiAkita.QuadPartial.T setup cells a b) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.A_Z

/--
info: Cryptix.CertiAkita.QuadPartial.contract_Z : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (cells : Array Cryptix.CertiAkita.QuadField.F) (point : List Cryptix.CertiAkita.QuadField.L)
  (c : Cryptix.CertiAkita.QuadPartial.Challenges a),
  Cryptix.CertiAkita.QuadPartial.contract a point
      (Cryptix.CertiAkita.QuadPartial.G a (Cryptix.CertiAkita.QuadPartial.Z a cells c)) =
    fun j =>
    ∑ b,
      Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadPartial.liftCarrier (c b))
        (Cryptix.CertiAkita.QuadPartial.e a cells point b) j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.contract_Z

/--
info: Cryptix.CertiAkita.QuadPartial.first_fold : ∀ (setup cells : Array Cryptix.CertiAkita.QuadField.F)
  (a : Cryptix.CertiAkita.QuadRoot.Profile) (point : List Cryptix.CertiAkita.QuadField.L)
  (c : Cryptix.CertiAkita.QuadPartial.Challenges a),
  Cryptix.CertiAkita.QuadPartial.FirstFold setup cells a point c (Cryptix.CertiAkita.QuadPartial.Z a cells c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.first_fold

/--
info: @Cryptix.CertiAkita.QuadPartial.convolution_assoc : ∀ {d : ℕ} (x y z : Fin d → Cryptix.CertiAkita.QuadField.K),
  Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadTrace.convolution x y) z =
    Cryptix.CertiAkita.QuadTrace.convolution x (Cryptix.CertiAkita.QuadTrace.convolution y z)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.convolution_assoc

/--
info: @Cryptix.CertiAkita.QuadPartial.sum_left : ∀ {d : ℕ} {I : Type} [inst : Fintype I]
  (f : I → Fin d → Cryptix.CertiAkita.QuadField.K) (z : Fin d → Cryptix.CertiAkita.QuadField.K) (k : Fin d),
  Cryptix.CertiAkita.QuadTrace.convolution (fun r => ∑ i, f i r) z k =
    ∑ i, Cryptix.CertiAkita.QuadTrace.convolution (f i) z k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.sum_left

/--
info: @Cryptix.CertiAkita.QuadPartial.sum_scaled_right : ∀ {d : ℕ} {I : Type} [inst : Fintype I]
  (c : Fin d → Cryptix.CertiAkita.QuadField.K) (f : I → Fin d → Cryptix.CertiAkita.QuadField.K)
  (w : I → Cryptix.CertiAkita.QuadField.K) (k : Fin d),
  Cryptix.CertiAkita.QuadTrace.convolution c (fun r => ∑ i, w i * f i r) k =
    ∑ i, w i * Cryptix.CertiAkita.QuadTrace.convolution c (f i) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.sum_scaled_right

/--
info: @Cryptix.CertiAkita.QuadPartial.sum_right : ∀ {d : ℕ} {I : Type} [inst : Fintype I]
  (c : Fin d → Cryptix.CertiAkita.QuadField.K) (f : I → Fin d → Cryptix.CertiAkita.QuadField.K) (k : Fin d),
  Cryptix.CertiAkita.QuadTrace.convolution c (fun r => ∑ i, f i r) k =
    ∑ i, Cryptix.CertiAkita.QuadTrace.convolution c (f i) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.sum_right

/--
info: Cryptix.CertiAkita.QuadPartial.d_capacity : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile),
  8 * (2 * a.width) * 256 ≤ a.capacity
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.d_capacity

/--
info: @Cryptix.CertiAkita.QuadPartial.dAddresses_val : ∀ {w : ℕ} (b : Fin w) (t : Fin 2) (i : Fin 8) (j : Fin 256),
  ↑((Cryptix.CertiAkita.QuadPartial.dAddresses w) (((b, t), i), j)) = Cryptix.CertiAkita.QuadPartial.dAddress b t i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.dAddresses_val

/--
info: @Cryptix.CertiAkita.QuadPartial.dBasis : ∀ {w : ℕ} (rx : List Cryptix.CertiAkita.QuadField.L),
  12 ≤ rx.length →
    ∀ (b : Fin w) (t : Fin 2) (i : Fin 8) (j : Fin 256),
      Cryptix.CertiAkita.QuadCube.basis rx (Cryptix.CertiAkita.QuadPartial.dAddress b t i j) =
        Cryptix.CertiAkita.QuadCube.basis (List.take 8 rx) ↑j *
          (Cryptix.CertiAkita.QuadCube.basis (List.take 3 (List.drop 8 rx)) ↑i *
            (Cryptix.CertiAkita.QuadCube.basis (List.take 1 (List.drop 11 rx)) ↑t *
              Cryptix.CertiAkita.QuadCube.basis (List.drop 12 rx) ↑b))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.dBasis

/--
info: Cryptix.CertiAkita.QuadPartial.tensor : ∀ (a : Cryptix.CertiAkita.QuadRoot.Profile)
  (point rx : List Cryptix.CertiAkita.QuadField.L),
  12 ≤ rx.length →
    Cryptix.CertiAkita.QuadPartial.dTensor a point rx =
      (∑ b,
          Cryptix.CertiAkita.QuadCube.basis (List.drop (10 + a.width.log2) point) ↑b *
            Cryptix.CertiAkita.QuadCube.basis (List.drop 12 rx) ↑b) *
        ((∑ t,
            Cryptix.CertiAkita.QuadPartial.beta t *
              Cryptix.CertiAkita.QuadCube.basis (List.take 1 (List.drop 11 rx)) ↑t) *
          ((∑ i, 65536 ^ ↑i * Cryptix.CertiAkita.QuadCube.basis (List.take 3 (List.drop 8 rx)) ↑i) *
            ∑ j,
              Cryptix.CertiAkita.QuadCube.basis (List.take 8 (List.drop 2 point)) ↑j *
                Cryptix.CertiAkita.QuadCube.basis (List.take 8 rx) ↑j))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPartial.tensor

/--
info: 'Cryptix.CertiAkita.QuadPartial.basis_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.basis_cut

/--
info: 'Cryptix.CertiAkita.QuadPartial.basis_address' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.basis_address

/--
info: 'Cryptix.CertiAkita.QuadPartial.recover_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.recover_eq

/--
info: 'Cryptix.CertiAkita.QuadPartial.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.evaluate

/--
info: 'Cryptix.CertiAkita.QuadPartial.dInput_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.dInput_injective

/--
info: 'Cryptix.CertiAkita.QuadPartial.dRow_action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.dRow_action

/--
info: 'Cryptix.CertiAkita.QuadPartial.dInput_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.dInput_at

/--
info: 'Cryptix.CertiAkita.QuadPartial.d_disagreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.d_disagreement

/--
info: 'Cryptix.CertiAkita.QuadPartial.binding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.binding

/--
info: 'Cryptix.CertiAkita.QuadPartial.identical_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.identical_or_collision

/--
info: 'Cryptix.CertiAkita.QuadPartial.binding_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.binding_bytes

/--
info: 'Cryptix.CertiAkita.QuadPartial.direct_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.direct_or_collision

/--
info: 'Cryptix.CertiAkita.QuadPartial.direct_or_collision_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.direct_or_collision_bytes

/--
info: 'Cryptix.CertiAkita.QuadPartial.draws_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.draws_valid

/--
info: 'Cryptix.CertiAkita.QuadPartial.block_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.block_height

/--
info: 'Cryptix.CertiAkita.QuadPartial.Z_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.Z_bound

/--
info: 'Cryptix.CertiAkita.QuadPartial.width_bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.width_bound

/--
info: 'Cryptix.CertiAkita.QuadPartial.Z_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.Z_small

/--
info: 'Cryptix.CertiAkita.QuadPartial.draw_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.draw_bound

/--
info: 'Cryptix.CertiAkita.QuadPartial.short_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.short_cast

/--
info: 'Cryptix.CertiAkita.QuadPartial.short_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.short_bound

/--
info: 'Cryptix.CertiAkita.QuadPartial.short_centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.short_centered

/--
info: 'Cryptix.CertiAkita.QuadPartial.short_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.short_integer

/--
info: 'Cryptix.CertiAkita.QuadPartial.short_recompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.short_recompose

/--
info: 'Cryptix.CertiAkita.QuadPartial.draw_recompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.draw_recompose

/--
info: 'Cryptix.CertiAkita.QuadPartial.center_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.center_sum

/--
info: 'Cryptix.CertiAkita.QuadPartial.convolution_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.convolution_comm

/--
info: 'Cryptix.CertiAkita.QuadPartial.shell_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.shell_height

/--
info: 'Cryptix.CertiAkita.QuadPartial.stride_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.stride_height

/--
info: 'Cryptix.CertiAkita.QuadPartial.iota_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.iota_at

/--
info: 'Cryptix.CertiAkita.QuadPartial.iota_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.iota_zero

/--
info: 'Cryptix.CertiAkita.QuadPartial.iota_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.iota_injective

/--
info: 'Cryptix.CertiAkita.QuadPartial.carrier_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.carrier_mul

/--
info: 'Cryptix.CertiAkita.QuadPartial.iota_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.iota_mul

/--
info: 'Cryptix.CertiAkita.QuadPartial.dimensions' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.dimensions

/--
info: 'Cryptix.CertiAkita.QuadPartial.capacity' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.capacity

/--
info: 'Cryptix.CertiAkita.QuadPartial.square_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.square_val

/--
info: 'Cryptix.CertiAkita.QuadPartial.layout_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.layout_val

/--
info: 'Cryptix.CertiAkita.QuadPartial.sum_layout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.sum_layout

/--
info: 'Cryptix.CertiAkita.QuadPartial.dEval_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.dEval_eq

/--
info: 'Cryptix.CertiAkita.QuadPartial.direct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.direct

/--
info: 'Cryptix.CertiAkita.QuadPartial.dColumns_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.dColumns_eq

/--
info: 'Cryptix.CertiAkita.QuadPartial.dProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.dProduct

/--
info: 'Cryptix.CertiAkita.QuadPartial.contract_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.contract_block

/--
info: 'Cryptix.CertiAkita.QuadPartial.contract_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.contract_sum

/--
info: 'Cryptix.CertiAkita.QuadPartial.convolution_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.convolution_sum

/--
info: 'Cryptix.CertiAkita.QuadPartial.weighted_convolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.weighted_convolution

/--
info: 'Cryptix.CertiAkita.QuadPartial.contract_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.contract_mul

/--
info: 'Cryptix.CertiAkita.QuadPartial.fold_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.fold_eq

/--
info: 'Cryptix.CertiAkita.QuadPartial.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.coordinates

/--
info: 'Cryptix.CertiAkita.QuadPartial.radix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.radix

/--
info: 'Cryptix.CertiAkita.QuadPartial.storage_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.storage_val

/--
info: 'Cryptix.CertiAkita.QuadPartial.planes_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.planes_size

/--
info: 'Cryptix.CertiAkita.QuadPartial.planes_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.planes_at

/--
info: 'Cryptix.CertiAkita.QuadPartial.dColumn_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.dColumn_val

/--
info: 'Cryptix.CertiAkita.QuadPartial.dDigit_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.dDigit_at

/--
info: 'Cryptix.CertiAkita.QuadPartial.G_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.G_block

/--
info: 'Cryptix.CertiAkita.QuadPartial.A_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.A_block

/--
info: 'Cryptix.CertiAkita.QuadPartial.G_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.G_Z

/--
info: 'Cryptix.CertiAkita.QuadPartial.A_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.A_Z

/--
info: 'Cryptix.CertiAkita.QuadPartial.contract_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.contract_Z

/--
info: 'Cryptix.CertiAkita.QuadPartial.first_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.first_fold

/--
info: 'Cryptix.CertiAkita.QuadPartial.convolution_assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.convolution_assoc

/--
info: 'Cryptix.CertiAkita.QuadPartial.sum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.sum_left

/--
info: 'Cryptix.CertiAkita.QuadPartial.sum_scaled_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.sum_scaled_right

/--
info: 'Cryptix.CertiAkita.QuadPartial.sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.sum_right

/--
info: 'Cryptix.CertiAkita.QuadPartial.d_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.d_capacity

/--
info: 'Cryptix.CertiAkita.QuadPartial.dAddresses_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.dAddresses_val

/--
info: 'Cryptix.CertiAkita.QuadPartial.dBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.dBasis

/--
info: 'Cryptix.CertiAkita.QuadPartial.tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPartial.tensor
