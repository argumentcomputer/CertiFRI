import CryptixProofs.CertiAkita.QuadSecurity
import CryptixProofs.CertiAkita.QuadWidths

/-! Exact public weight, cube and signed matrix evaluation. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.QuadCube.L : Type :=
Cryptix.CertiAkita.QuadField.L
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.L

/--
info: @[reducible] def Cryptix.CertiAkita.QuadCube.Index : ℕ → Type :=
fun n => Fin (2 ^ (n / 2))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.Index

/--
info: @[reducible] def Cryptix.CertiAkita.QuadCube.Matrix : ℕ → Type :=
fun n => Cryptix.CertiAkita.QuadCube.Index n → Cryptix.CertiAkita.QuadCube.Index n → Cryptix.CertiAkita.QuadCube.L
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.Matrix

/--
info: def Cryptix.CertiAkita.QuadCube.cube : (List Cryptix.CertiAkita.QuadCube.L → Cryptix.CertiAkita.QuadCube.L) →
  ℕ → List Cryptix.CertiAkita.QuadCube.L → Cryptix.CertiAkita.QuadCube.L :=
fun f x x_1 =>
  Nat.brecOn (motive := fun x => List Cryptix.CertiAkita.QuadCube.L → Cryptix.CertiAkita.QuadCube.L) x
    (Cryptix.CertiAkita.QuadCube.cube._f f) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.cube

/--
info: def Cryptix.CertiAkita.QuadCube.LowDegree : ℕ →
  (List Cryptix.CertiAkita.QuadCube.L → Cryptix.CertiAkita.QuadCube.L) → Prop :=
fun n f =>
  ∀ (xs : List Cryptix.CertiAkita.QuadCube.L) (j : ℕ),
    xs.length + (j + 1) = n →
      ∃ p,
        p.natDegree ≤ 2 ∧
          ∀ (r : Cryptix.CertiAkita.QuadCube.L), Polynomial.eval r p = Cryptix.CertiAkita.QuadCube.cube f j (xs ++ [r])
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.LowDegree

/--
info: def Cryptix.CertiAkita.QuadCube.basis : List Cryptix.CertiAkita.QuadCube.L → ℕ → Cryptix.CertiAkita.QuadCube.L :=
fun xs i => (List.map (fun x => if i.testBit x.2 = true then x.1 else 1 - x.1) xs.zipIdx).prod
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.basis

/--
info: def Cryptix.CertiAkita.QuadCube.evaluate : (n : ℕ) →
  Cryptix.CertiAkita.QuadCube.Matrix n → List Cryptix.CertiAkita.QuadCube.L → Cryptix.CertiAkita.QuadCube.L :=
fun n X xs =>
  ∑ i,
    ∑ j,
      Cryptix.CertiAkita.QuadCube.basis (List.take (n / 2) xs) ↑i *
          Cryptix.CertiAkita.QuadCube.basis (List.drop (n / 2) xs) ↑j *
        X i j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.evaluate

/--
info: def Cryptix.CertiAkita.QuadCube.dot : (n : ℕ) →
  Cryptix.CertiAkita.QuadCube.Matrix n → Cryptix.CertiAkita.QuadCube.Matrix n → Cryptix.CertiAkita.QuadCube.L :=
fun n X Y => ∑ i, ∑ j, X i j * Y i j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.dot

/--
info: def Cryptix.CertiAkita.QuadCube.product : (n : ℕ) →
  Cryptix.CertiAkita.QuadCube.Matrix n →
    Cryptix.CertiAkita.QuadCube.Matrix n → List Cryptix.CertiAkita.QuadCube.L → Cryptix.CertiAkita.QuadCube.L :=
fun n X Y xs => Cryptix.CertiAkita.QuadCube.evaluate n X xs * Cryptix.CertiAkita.QuadCube.evaluate n Y xs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.product

/--
info: def Cryptix.CertiAkita.QuadCube.address : (n : ℕ) →
  Cryptix.CertiAkita.QuadCube.Index n → Cryptix.CertiAkita.QuadCube.Index n → ℕ :=
fun n i j => ↑i + 2 ^ (n / 2) * ↑j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.address

/--
info: def Cryptix.CertiAkita.QuadCube.basisPoly : List Cryptix.CertiAkita.QuadCube.L →
  List Cryptix.CertiAkita.QuadCube.L → ℕ → Polynomial Cryptix.CertiAkita.QuadCube.L :=
fun xs ys i =>
  have j := i / 2 ^ xs.length;
  Polynomial.C (Cryptix.CertiAkita.QuadCube.basis xs i) *
    ((if j.testBit 0 = true then Polynomial.X else 1 - Polynomial.X) *
      Polynomial.C (Cryptix.CertiAkita.QuadCube.basis ys (j / 2)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.basisPoly

/--
info: def Cryptix.CertiAkita.QuadCube.evaluatePoly : {n : ℕ} →
  Cryptix.CertiAkita.QuadCube.Matrix n →
    List Cryptix.CertiAkita.QuadCube.L →
      List Cryptix.CertiAkita.QuadCube.L → Polynomial Cryptix.CertiAkita.QuadCube.L :=
fun {n} X xs ys =>
  ∑ i,
    ∑ j, Cryptix.CertiAkita.QuadCube.basisPoly xs ys (Cryptix.CertiAkita.QuadCube.address n i j) * Polynomial.C (X i j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.evaluatePoly

/--
info: def Cryptix.CertiAkita.QuadCube.honest : {n : ℕ} →
  Cryptix.CertiAkita.QuadCube.Matrix n →
    Cryptix.CertiAkita.QuadCube.Matrix n →
      List Cryptix.CertiAkita.QuadCube.L →
        ℕ → List Cryptix.CertiAkita.QuadCube.L → Polynomial Cryptix.CertiAkita.QuadCube.L :=
fun {n} X Y xs x x_1 =>
  Nat.brecOn (motive := fun x => List Cryptix.CertiAkita.QuadCube.L → Polynomial Cryptix.CertiAkita.QuadCube.L) x
    (Cryptix.CertiAkita.QuadCube.honest._f X Y xs) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCube.honest

/--
info: def Cryptix.CertiAkita.QuadDot.reports : Cryptix.CertiAkita.QuadWire.Channel →
  (h : Cryptix.CertiAkita.QuadWire.Header) →
    Cryptix.CertiAkita.QuadDot.Base h.nv → Fin 704 → Cryptix.CertiAkita.QuadField.K :=
fun H h X => Cryptix.CertiAkita.QuadSign.actual X (Cryptix.CertiAkita.QuadSign.flags H h.seed h.nv)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDot.reports

/--
info: @[reducible] def Cryptix.CertiAkita.QuadDot.Base : ℕ → Type :=
fun n => Cryptix.CertiAkita.QuadCube.Index n → Cryptix.CertiAkita.QuadCube.Index n → Cryptix.CertiAkita.QuadField.K
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDot.Base

/--
info: def Cryptix.CertiAkita.QuadDot.embedded : {n : ℕ} →
  Cryptix.CertiAkita.QuadDot.Base n → Cryptix.CertiAkita.QuadCube.Matrix n :=
fun {n} X i j => (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (X i j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDot.embedded

/--
info: def Cryptix.CertiAkita.QuadDot.unscaled : {n : ℕ} →
  Cryptix.CertiAkita.QuadDot.Base n → Cryptix.CertiAkita.LinkAxis.Axes → Cryptix.CertiAkita.LinkLift.Diagonals :=
fun {n} X a =>
  Cryptix.CertiAkita.LinkLift.D (fun i j => ZMod.valMinAbs (X i j)) (Cryptix.CertiAkita.QuadWeight.view n a.a)
    (Cryptix.CertiAkita.QuadWeight.view n a.b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDot.unscaled

/--
info: def Cryptix.CertiAkita.QuadDot.moments : {n : ℕ} →
  Cryptix.CertiAkita.QuadDot.Base n → Cryptix.CertiAkita.LinkAxis.Axes → Cryptix.CertiAkita.LinkLift.Diagonals :=
fun {n} X a =>
  Cryptix.CertiAkita.LinkLift.D (fun i j => ZMod.valMinAbs (4 * X i j)) (Cryptix.CertiAkita.QuadWeight.view n a.a)
    (Cryptix.CertiAkita.QuadWeight.view n a.b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDot.moments

/--
info: def Cryptix.CertiAkita.QuadDot.weighted : {n : ℕ} →
  Cryptix.CertiAkita.QuadDot.Base n →
    Cryptix.CertiAkita.LinkAxis.Axes →
      Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L :=
fun {n} X a r s =>
  ∑ i,
    ∑ j,
      Cryptix.CertiAkita.QuadDot.embedded X i j *
        (4 *
          Cryptix.CertiAkita.LinkLift.evalAt
            (Cryptix.CertiAkita.LinkLift.kernel (Cryptix.CertiAkita.QuadWeight.view n a.a i)
              (Cryptix.CertiAkita.QuadWeight.view n a.b j))
            r s)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDot.weighted

/--
info: def Cryptix.CertiAkita.QuadWeight.bytePoly : Cryptix.CertiAkita.QuadField.L → ℕ → ℕ → Cryptix.CertiAkita.QuadField.L :=
fun r j b => ∑ i, if b.testBit ↑i = true then r ^ (8 * j + ↑i) else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.bytePoly

/--
info: def Cryptix.CertiAkita.QuadWeight.wordPoly : Cryptix.CertiAkita.QuadField.L → ℕ → Cryptix.CertiAkita.QuadField.L :=
fun r v => ∑ i, if v.testBit ↑i = true then r ^ ↑i else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.wordPoly

/--
info: def Cryptix.CertiAkita.QuadWeight.scatter : (ℕ → ℕ) →
  (ℕ → Cryptix.CertiAkita.QuadField.E) →
    Array Cryptix.CertiAkita.QuadField.E → ℕ → Array Cryptix.CertiAkita.QuadField.E :=
fun addr val a i => a.modify (addr i) fun x => x + val i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.scatter

/--
info: def Cryptix.CertiAkita.QuadWeight.sweep : ℕ →
  (ℕ → ℕ) →
    (ℕ → Cryptix.CertiAkita.QuadField.E) →
      Array Cryptix.CertiAkita.QuadField.E → Array Cryptix.CertiAkita.QuadField.E :=
fun m addr val a => List.foldl (Cryptix.CertiAkita.QuadWeight.scatter addr val) a (List.range m)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.sweep

/--
info: def Cryptix.CertiAkita.QuadWeight.gather : ℕ →
  ℕ → ℕ → (ℕ → ℕ → ℕ) → (ℕ → ℕ → Cryptix.CertiAkita.QuadField.E) → Array Cryptix.CertiAkita.QuadField.E :=
fun size n m addr val =>
  List.foldl (fun a i => Cryptix.CertiAkita.QuadWeight.sweep m (addr i) (val i) a) (Array.replicate size 0)
    (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.gather

/--
info: def Cryptix.CertiAkita.QuadWeight.octet : Cryptix.CertiAkita.QuadWire.Channel →
  Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → ℕ → ℕ :=
fun H seed side i j => ((H.signs seed side i)[j]?.getD 0).toNat
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.octet

/--
info: def Cryptix.CertiAkita.QuadWeight.histogram : Cryptix.CertiAkita.QuadWire.Channel →
  Cryptix.CertiFRI.P3.Digest64 → ℕ → Array Cryptix.CertiAkita.QuadField.E → ℕ → Array Cryptix.CertiAkita.QuadField.E :=
fun H seed side ws n =>
  Cryptix.CertiAkita.QuadWeight.gather (256 * 88) n 88
    (fun i j => 256 * j + Cryptix.CertiAkita.QuadWeight.octet H seed side i j) fun i x => ws.getD i 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.histogram

/--
info: def Cryptix.CertiAkita.QuadWeight.limbs : Array Cryptix.CertiAkita.QuadField.E →
  Array Cryptix.CertiAkita.QuadField.E →
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 → ℕ → Array Cryptix.CertiAkita.QuadField.E :=
fun tab ws axis n =>
  Cryptix.CertiAkita.QuadWeight.gather 5 n 5 (fun x j => j) fun i j =>
    have row := (axis.getD i Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toBasis;
    ws.getD i 0 * Cryptix.CertiAkita.QuadKernel.bits tab (row.getD j Cryptix.CertiFRI.P3.Goldilocks.zero).toNat
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.limbs

/--
info: def Cryptix.CertiAkita.QuadWeight.total : Array Cryptix.CertiAkita.QuadField.E → ℕ → Cryptix.CertiAkita.QuadField.E :=
fun ws n => List.foldl (fun x i => x + ws.getD i 0) 0 (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.total

/--
info: def Cryptix.CertiAkita.QuadWeight.readSigns : Array Cryptix.CertiAkita.QuadField.E →
  Cryptix.CertiAkita.QuadField.E → Array Cryptix.CertiAkita.QuadField.E :=
fun counts sum =>
  Array.ofFn fun k =>
    have v := Cryptix.CertiAkita.QuadKernel.selected counts ↑k;
    v + v - sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.readSigns

/--
info: def Cryptix.CertiAkita.QuadWeight.term : Cryptix.CertiAkita.QuadField.E →
  Cryptix.CertiAkita.QuadKernel.Marginal →
    Cryptix.CertiAkita.QuadKernel.Marginal → ℕ → ℕ → Cryptix.CertiAkita.QuadField.E :=
fun s l h i j =>
  have c := if 5 ≤ i + j then Cryptix.CertiAkita.QuadField.embed 3 else Cryptix.CertiAkita.QuadField.embed 1;
  c * (l.limbs.getD i 0 * h.limbs.getD j 0) * (Cryptix.CertiAkita.QuadKernel.powers s 4).getD ((i + j) % 5) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.term

/--
info: def Cryptix.CertiAkita.QuadWeight.moment : Cryptix.CertiAkita.QuadField.E →
  Cryptix.CertiAkita.QuadKernel.Marginal → Cryptix.CertiAkita.QuadKernel.Marginal → Cryptix.CertiAkita.QuadField.E :=
fun s l h =>
  List.foldl (fun x i => List.foldl (fun y j => y + Cryptix.CertiAkita.QuadWeight.term s l h i j) x (List.range 5)) 0
    (List.range 5)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.moment

/--
info: def Cryptix.CertiAkita.QuadWeight.ordered : ℕ →
  Cryptix.CertiAkita.QuadField.E → (ℕ → Cryptix.CertiAkita.QuadField.E) → Cryptix.CertiAkita.QuadField.E :=
fun n w f => List.foldr (fun j y => (f j + y) * w) 0 (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.ordered

/--
info: def Cryptix.CertiAkita.QuadWeight.flag : Cryptix.CertiAkita.QuadWire.Channel →
  Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Fin 704 → Bool :=
fun H seed side i k => ((H.signs seed side i)[↑k / 8]?.getD 0).toNat.testBit (↑k % 8)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.flag

/--
info: def Cryptix.CertiAkita.QuadWeight.sign : Bool → Cryptix.CertiAkita.QuadField.L :=
fun b => if b = true then 1 else -1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.sign

/--
info: def Cryptix.CertiAkita.QuadWeight.view : (n : ℕ) →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiAkita.QuadCube.Index n → Cryptix.CertiFRI.P3.Fp5Model :=
fun n xs i => (xs.getD (↑i) Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.view

/--
info: def Cryptix.CertiAkita.QuadWeight.kernel : Cryptix.CertiAkita.QuadWire.Channel →
  (h : Cryptix.CertiAkita.QuadWire.Header) →
    Cryptix.CertiAkita.LinkAxis.Axes → Cryptix.CertiAkita.QuadCube.Matrix h.nv :=
fun H h a i j =>
  4 *
      Cryptix.CertiAkita.LinkLift.evalAt
        (Cryptix.CertiAkita.LinkLift.kernel (Cryptix.CertiAkita.QuadWeight.view h.nv a.a i)
          (Cryptix.CertiAkita.QuadWeight.view h.nv a.b j))
        (Cryptix.CertiAkita.QuadField.model h.r) (Cryptix.CertiAkita.QuadField.model h.s) +
    ∑ k,
      Cryptix.CertiAkita.QuadField.model h.w ^ (↑k + 1) *
        (Cryptix.CertiAkita.QuadWeight.sign (Cryptix.CertiAkita.QuadWeight.flag H h.seed 0 (↑i) k) *
          Cryptix.CertiAkita.QuadWeight.sign (Cryptix.CertiAkita.QuadWeight.flag H h.seed 1 (↑j) k))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.kernel

/--
info: def Cryptix.CertiAkita.QuadWeight.linear : {I : Type} →
  [Fintype I] →
    (I → Cryptix.CertiAkita.QuadField.L) →
      (I → Cryptix.CertiFRI.P3.Fp5Model) → Cryptix.CertiAkita.QuadField.L → Fin 5 → Cryptix.CertiAkita.QuadField.L :=
fun {I} [Fintype I] u A r a => ∑ i, u i * Cryptix.CertiAkita.LinkLift.left (A i) r a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.linear

/--
info: def Cryptix.CertiAkita.QuadWeight.signAxis : {I : Type} →
  [Fintype I] →
    (I → Cryptix.CertiAkita.QuadField.L) → (I → Fin 704 → Bool) → Fin 704 → Cryptix.CertiAkita.QuadField.L :=
fun {I} [Fintype I] u d k => ∑ i, u i * Cryptix.CertiAkita.QuadWeight.sign (d i k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.signAxis

/--
info: def Cryptix.CertiAkita.QuadWeight.contract : {I J : Type} →
  [Fintype I] →
    [Fintype J] →
      (I → Cryptix.CertiAkita.QuadField.L) →
        (J → Cryptix.CertiAkita.QuadField.L) →
          (I → Cryptix.CertiFRI.P3.Fp5Model) →
            (J → Cryptix.CertiFRI.P3.Fp5Model) →
              (I → Fin 704 → Bool) →
                (J → Fin 704 → Bool) →
                  Cryptix.CertiAkita.QuadField.L →
                    Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L :=
fun {I J} [Fintype I] [Fintype J] u v A B d e r s w =>
  4 *
      ∑ a,
        ∑ b,
          ↑(Cryptix.CertiAkita.LinkLift.factor a b) *
              (Cryptix.CertiAkita.QuadWeight.linear u A r a * Cryptix.CertiAkita.QuadWeight.linear v B r b) *
            s ^ ↑(Cryptix.CertiAkita.LinkLift.slot a b) +
    ∑ k, w ^ (↑k + 1) * (Cryptix.CertiAkita.QuadWeight.signAxis u d k * Cryptix.CertiAkita.QuadWeight.signAxis v e k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.contract

/--
info: structure Cryptix.CertiAkita.QuadWeight.Marginal {I : Type} [Fintype I] (m : Cryptix.CertiAkita.QuadKernel.Marginal)
  (u : I → Cryptix.CertiAkita.QuadField.L) (A : I → Cryptix.CertiFRI.P3.Fp5Model) (d : I → Fin 704 → Bool)
  (r : Cryptix.CertiAkita.QuadField.L) : Prop
number of parameters: 7
fields:
  Cryptix.CertiAkita.QuadWeight.Marginal.limbs : ∀ (j : Fin 5),
      Cryptix.CertiAkita.QuadField.model (m.limbs.getD (↑j) 0) = Cryptix.CertiAkita.QuadWeight.linear u A r j
  Cryptix.CertiAkita.QuadWeight.Marginal.signs : ∀ (k : Fin 704),
      Cryptix.CertiAkita.QuadField.model (m.signs.getD (↑k) 0) = Cryptix.CertiAkita.QuadWeight.signAxis u d k
constructor:
  Cryptix.CertiAkita.QuadWeight.Marginal.mk {I : Type} [Fintype I] {m : Cryptix.CertiAkita.QuadKernel.Marginal}
    {u : I → Cryptix.CertiAkita.QuadField.L} {A : I → Cryptix.CertiFRI.P3.Fp5Model} {d : I → Fin 704 → Bool}
    {r : Cryptix.CertiAkita.QuadField.L}
    (limbs :
      ∀ (j : Fin 5),
        Cryptix.CertiAkita.QuadField.model (m.limbs.getD (↑j) 0) = Cryptix.CertiAkita.QuadWeight.linear u A r j)
    (signs :
      ∀ (k : Fin 704),
        Cryptix.CertiAkita.QuadField.model (m.signs.getD (↑k) 0) = Cryptix.CertiAkita.QuadWeight.signAxis u d k) :
    Cryptix.CertiAkita.QuadWeight.Marginal m u A d r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWeight.Marginal

/--
info: Cryptix.CertiAkita.QuadCube.address_lt : ∀ (n : ℕ),
  n = 30 ∨ n = 32 → ∀ (i j : Cryptix.CertiAkita.QuadCube.Index n), Cryptix.CertiAkita.QuadCube.address n i j < 2 ^ n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.address_lt

/--
info: Cryptix.CertiAkita.QuadCube.address_iff : ∀ (n : ℕ) (i j a b : Cryptix.CertiAkita.QuadCube.Index n),
  Cryptix.CertiAkita.QuadCube.address n i j = Cryptix.CertiAkita.QuadCube.address n a b ↔ i = a ∧ j = b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.address_iff

/--
info: Cryptix.CertiAkita.QuadCube.basis_mod : ∀ (xs : List Cryptix.CertiAkita.QuadCube.L) (i : ℕ),
  Cryptix.CertiAkita.QuadCube.basis xs (i % 2 ^ xs.length) = Cryptix.CertiAkita.QuadCube.basis xs i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.basis_mod

/--
info: Cryptix.CertiAkita.QuadCube.basis_append : ∀ (xs ys : List Cryptix.CertiAkita.QuadCube.L) (i : ℕ),
  Cryptix.CertiAkita.QuadCube.basis (xs ++ ys) i =
    Cryptix.CertiAkita.QuadCube.basis xs i * Cryptix.CertiAkita.QuadCube.basis ys (i / 2 ^ xs.length)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.basis_append

/--
info: Cryptix.CertiAkita.QuadCube.basis_cons : ∀ (r : Cryptix.CertiAkita.QuadCube.L) (xs : List Cryptix.CertiAkita.QuadCube.L)
  (i : ℕ),
  Cryptix.CertiAkita.QuadCube.basis (r :: xs) i =
    (if i.testBit 0 = true then r else 1 - r) * Cryptix.CertiAkita.QuadCube.basis xs (i / 2)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.basis_cons

/--
info: Cryptix.CertiAkita.QuadCube.basis_split : ∀ (n : ℕ) (xs : List Cryptix.CertiAkita.QuadCube.L)
  (i j : Cryptix.CertiAkita.QuadCube.Index n),
  Cryptix.CertiAkita.QuadCube.basis xs (Cryptix.CertiAkita.QuadCube.address n i j) =
    Cryptix.CertiAkita.QuadCube.basis (List.take (n / 2) xs) ↑i *
      Cryptix.CertiAkita.QuadCube.basis (List.drop (n / 2) xs) ↑j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.basis_split

/--
info: Cryptix.CertiAkita.QuadCube.evaluate_flat : ∀ (n : ℕ) (X : Cryptix.CertiAkita.QuadCube.Matrix n)
  (xs : List Cryptix.CertiAkita.QuadCube.L),
  Cryptix.CertiAkita.QuadCube.evaluate n X xs =
    ∑ i, ∑ j, Cryptix.CertiAkita.QuadCube.basis xs (Cryptix.CertiAkita.QuadCube.address n i j) * X i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.evaluate_flat

/--
info: Cryptix.CertiAkita.QuadCube.basisPoly_eval : ∀ (xs ys : List Cryptix.CertiAkita.QuadCube.L) (i : ℕ)
  (r : Cryptix.CertiAkita.QuadCube.L),
  Polynomial.eval r (Cryptix.CertiAkita.QuadCube.basisPoly xs ys i) =
    Cryptix.CertiAkita.QuadCube.basis (xs ++ [r] ++ ys) i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.basisPoly_eval

/--
info: Cryptix.CertiAkita.QuadCube.basisPoly_degree : ∀ (xs ys : List Cryptix.CertiAkita.QuadCube.L) (i : ℕ),
  (Cryptix.CertiAkita.QuadCube.basisPoly xs ys i).natDegree ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.basisPoly_degree

/--
info: @Cryptix.CertiAkita.QuadCube.evaluatePoly_eval : ∀ {n : ℕ} (X : Cryptix.CertiAkita.QuadCube.Matrix n)
  (xs ys : List Cryptix.CertiAkita.QuadCube.L) (r : Cryptix.CertiAkita.QuadCube.L),
  Polynomial.eval r (Cryptix.CertiAkita.QuadCube.evaluatePoly X xs ys) =
    Cryptix.CertiAkita.QuadCube.evaluate n X (xs ++ [r] ++ ys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.evaluatePoly_eval

/--
info: @Cryptix.CertiAkita.QuadCube.evaluatePoly_degree : ∀ {n : ℕ} (X : Cryptix.CertiAkita.QuadCube.Matrix n)
  (xs ys : List Cryptix.CertiAkita.QuadCube.L), (Cryptix.CertiAkita.QuadCube.evaluatePoly X xs ys).natDegree ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.evaluatePoly_degree

/--
info: @Cryptix.CertiAkita.QuadCube.honest_eval : ∀ {n : ℕ} (X Y : Cryptix.CertiAkita.QuadCube.Matrix n)
  (xs : List Cryptix.CertiAkita.QuadCube.L) (j : ℕ) (ys : List Cryptix.CertiAkita.QuadCube.L)
  (r : Cryptix.CertiAkita.QuadCube.L),
  Polynomial.eval r (Cryptix.CertiAkita.QuadCube.honest X Y xs j ys) =
    Cryptix.CertiAkita.QuadCube.cube (Cryptix.CertiAkita.QuadCube.product n X Y) j (xs ++ [r] ++ ys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.honest_eval

/--
info: @Cryptix.CertiAkita.QuadCube.honest_degree : ∀ {n : ℕ} (X Y : Cryptix.CertiAkita.QuadCube.Matrix n)
  (xs : List Cryptix.CertiAkita.QuadCube.L) (j : ℕ) (ys : List Cryptix.CertiAkita.QuadCube.L),
  (Cryptix.CertiAkita.QuadCube.honest X Y xs j ys).natDegree ≤ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.honest_degree

/--
info: Cryptix.CertiAkita.QuadCube.degree : ∀ (n : ℕ),
  n = 30 ∨ n = 32 →
    ∀ (X Y : Cryptix.CertiAkita.QuadCube.Matrix n),
      Cryptix.CertiAkita.QuadCube.LowDegree n (Cryptix.CertiAkita.QuadCube.product n X Y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.degree

/--
info: Cryptix.CertiAkita.QuadCube.cube_append : ∀ (f : List Cryptix.CertiAkita.QuadCube.L → Cryptix.CertiAkita.QuadCube.L)
  (left : List Cryptix.CertiAkita.QuadCube.L) (n : ℕ) (xs : List Cryptix.CertiAkita.QuadCube.L),
  Cryptix.CertiAkita.QuadCube.cube (fun ys => f (left ++ ys)) n xs = Cryptix.CertiAkita.QuadCube.cube f n (left ++ xs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.cube_append

/--
info: Cryptix.CertiAkita.QuadCube.cube_scale : ∀ (c : Cryptix.CertiAkita.QuadCube.L)
  (f : List Cryptix.CertiAkita.QuadCube.L → Cryptix.CertiAkita.QuadCube.L) (n : ℕ)
  (xs : List Cryptix.CertiAkita.QuadCube.L),
  Cryptix.CertiAkita.QuadCube.cube (fun ys => c * f ys) n xs = c * Cryptix.CertiAkita.QuadCube.cube f n xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.cube_scale

/--
info: @Cryptix.CertiAkita.QuadCube.cube_sum : ∀ {I : Type} [inst : Fintype I]
  (f : I → List Cryptix.CertiAkita.QuadCube.L → Cryptix.CertiAkita.QuadCube.L) (n : ℕ)
  (xs : List Cryptix.CertiAkita.QuadCube.L),
  Cryptix.CertiAkita.QuadCube.cube (fun ys => ∑ i, f i ys) n xs = ∑ i, Cryptix.CertiAkita.QuadCube.cube (f i) n xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.cube_sum

/--
info: Cryptix.CertiAkita.QuadCube.orthogonal : ∀ (n i j : ℕ),
  i < 2 ^ n →
    j < 2 ^ n →
      Cryptix.CertiAkita.QuadCube.cube
          (fun xs => Cryptix.CertiAkita.QuadCube.basis xs i * Cryptix.CertiAkita.QuadCube.basis xs j) n [] =
        if i = j then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.orthogonal

/--
info: Cryptix.CertiAkita.QuadCube.projection : ∀ (n : ℕ),
  n = 30 ∨ n = 32 →
    ∀ (X : Cryptix.CertiAkita.QuadCube.Matrix n) (i j : Cryptix.CertiAkita.QuadCube.Index n),
      Cryptix.CertiAkita.QuadCube.cube
          (fun xs =>
            Cryptix.CertiAkita.QuadCube.basis xs (Cryptix.CertiAkita.QuadCube.address n i j) *
              Cryptix.CertiAkita.QuadCube.evaluate n X xs)
          n [] =
        X i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.projection

/--
info: Cryptix.CertiAkita.QuadCube.total : ∀ (n : ℕ),
  n = 30 ∨ n = 32 →
    ∀ (X Y : Cryptix.CertiAkita.QuadCube.Matrix n),
      Cryptix.CertiAkita.QuadCube.cube (Cryptix.CertiAkita.QuadCube.product n X Y) n [] =
        Cryptix.CertiAkita.QuadCube.dot n X Y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCube.total

/--
info: Cryptix.CertiAkita.QuadDot.probe_sum : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel)
  (h : Cryptix.CertiAkita.QuadWire.Header) (X : Cryptix.CertiAkita.QuadDot.Base h.nv)
  (w : Cryptix.CertiAkita.QuadField.L),
  ∑ i,
      ∑ j,
        Cryptix.CertiAkita.QuadDot.embedded X i j *
          ∑ k,
            w ^ (↑k + 1) *
              (Cryptix.CertiAkita.QuadWeight.sign (Cryptix.CertiAkita.QuadWeight.flag H h.seed 0 (↑i) k) *
                Cryptix.CertiAkita.QuadWeight.sign (Cryptix.CertiAkita.QuadWeight.flag H h.seed 1 (↑j) k)) =
    ∑ k,
      w ^ (↑k + 1) *
        (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L)
          (Cryptix.CertiAkita.QuadDot.reports H h X k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDot.probe_sum

/--
info: Cryptix.CertiAkita.QuadDot.dot_scaled : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel)
  (h : Cryptix.CertiAkita.QuadWire.Header) (a : Cryptix.CertiAkita.LinkAxis.Axes)
  (X : Cryptix.CertiAkita.QuadDot.Base h.nv),
  Cryptix.CertiAkita.QuadCube.dot h.nv (Cryptix.CertiAkita.QuadDot.embedded X)
      (Cryptix.CertiAkita.QuadWeight.kernel H h a) =
    Cryptix.CertiAkita.LinkSign.mix
      (Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.QuadDot.moments X a)
        (Cryptix.CertiAkita.QuadField.model h.r) (Cryptix.CertiAkita.QuadField.model h.s))
      (fun k =>
        (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L)
          (Cryptix.CertiAkita.QuadDot.reports H h X k))
      (Cryptix.CertiAkita.QuadField.model h.w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDot.dot_scaled

/--
info: Cryptix.CertiAkita.QuadDot.dot_eq : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel) (h : Cryptix.CertiAkita.QuadWire.Header)
  (a : Cryptix.CertiAkita.LinkAxis.Axes) (X : Cryptix.CertiAkita.QuadDot.Base h.nv),
  Cryptix.CertiAkita.QuadCube.dot h.nv (Cryptix.CertiAkita.QuadDot.embedded X)
      (Cryptix.CertiAkita.QuadWeight.kernel H h a) =
    Cryptix.CertiAkita.LinkSign.mix
      (4 *
        Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.QuadDot.unscaled X a)
          (Cryptix.CertiAkita.QuadField.model h.r) (Cryptix.CertiAkita.QuadField.model h.s))
      (fun k =>
        (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L)
          (Cryptix.CertiAkita.QuadDot.reports H h X k))
      (Cryptix.CertiAkita.QuadField.model h.w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDot.dot_eq

/--
info: Cryptix.CertiAkita.QuadDot.dot_centered : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel)
  (h : Cryptix.CertiAkita.QuadWire.Header) (a : Cryptix.CertiAkita.LinkAxis.Axes)
  (X : Cryptix.CertiAkita.QuadDot.Base h.nv),
  Cryptix.CertiAkita.QuadCube.dot h.nv (Cryptix.CertiAkita.QuadDot.embedded X)
      (Cryptix.CertiAkita.QuadWeight.kernel H h a) =
    Cryptix.CertiAkita.QuadBatch.eval (Cryptix.CertiAkita.QuadDot.moments X a)
      (Cryptix.CertiAkita.QuadBatch.centered (Cryptix.CertiAkita.QuadDot.reports H h X))
      (Cryptix.CertiAkita.QuadField.model h.r) (Cryptix.CertiAkita.QuadField.model h.s)
      (Cryptix.CertiAkita.QuadField.model h.w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDot.dot_centered

/--
info: Cryptix.CertiAkita.QuadDot.cast_center : ∀ (x : Cryptix.CertiAkita.QuadField.K),
  ↑(ZMod.valMinAbs x) = (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDot.cast_center

/--
info: @Cryptix.CertiAkita.QuadDot.weighted_unscaled : ∀ {n : ℕ} (X : Cryptix.CertiAkita.QuadDot.Base n)
  (a : Cryptix.CertiAkita.LinkAxis.Axes) (r s : Cryptix.CertiAkita.QuadField.L),
  Cryptix.CertiAkita.QuadDot.weighted X a r s =
    4 * Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.QuadDot.unscaled X a) r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDot.weighted_unscaled

/--
info: @Cryptix.CertiAkita.QuadDot.weighted_scaled : ∀ {n : ℕ} (X : Cryptix.CertiAkita.QuadDot.Base n)
  (a : Cryptix.CertiAkita.LinkAxis.Axes) (r s : Cryptix.CertiAkita.QuadField.L),
  Cryptix.CertiAkita.QuadDot.weighted X a r s =
    Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.QuadDot.moments X a) r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDot.weighted_scaled

/--
info: @Cryptix.CertiAkita.QuadDot.moments_eq : ∀ {n : ℕ} (X : Cryptix.CertiAkita.QuadDot.Base n)
  (a : Cryptix.CertiAkita.LinkAxis.Axes) (r s : Cryptix.CertiAkita.QuadField.L),
  Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.QuadDot.moments X a) r s =
    4 * Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.QuadDot.unscaled X a) r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDot.moments_eq

/--
info: Cryptix.CertiAkita.QuadWeight.low_eqs : ∀ (point : Array Cryptix.CertiAkita.QuadField.E) (n : ℕ),
  point.size = n →
    ∀ (i : Cryptix.CertiAkita.QuadCube.Index n),
      Cryptix.CertiAkita.QuadField.model ((Cryptix.CertiAkita.QuadKernel.eqs (point.extract 0 (n / 2))).getD (↑i) 0) =
        Cryptix.CertiAkita.QuadCube.basis (List.take (n / 2) (List.map Cryptix.CertiAkita.QuadField.model point.toList))
          ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.low_eqs

/--
info: Cryptix.CertiAkita.QuadWeight.high_eqs : ∀ (point : Array Cryptix.CertiAkita.QuadField.E) (n : ℕ),
  point.size = n →
    n = 30 ∨ n = 32 →
      ∀ (i : Cryptix.CertiAkita.QuadCube.Index n),
        Cryptix.CertiAkita.QuadField.model ((Cryptix.CertiAkita.QuadKernel.eqs (point.extract (n / 2) n)).getD (↑i) 0) =
          Cryptix.CertiAkita.QuadCube.basis
            (List.drop (n / 2) (List.map Cryptix.CertiAkita.QuadField.model point.toList)) ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.high_eqs

/--
info: Cryptix.CertiAkita.QuadWeight.weight_exact : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel)
  (h : Cryptix.CertiAkita.QuadWire.Header) (a : Cryptix.CertiAkita.LinkAxis.Axes)
  (point : Array Cryptix.CertiAkita.QuadField.E) (w : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadKernel.factor? H h a point = some w →
    Cryptix.CertiAkita.QuadField.model w =
      Cryptix.CertiAkita.QuadCube.evaluate h.nv (Cryptix.CertiAkita.QuadWeight.kernel H h a)
        (List.map Cryptix.CertiAkita.QuadField.model point.toList)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.weight_exact

/--
info: Cryptix.CertiAkita.QuadWeight.byte_model : ∀ (r : Cryptix.CertiAkita.QuadField.E) (j b : ℕ),
  j < 8 →
    Cryptix.CertiAkita.QuadField.model
        (Cryptix.CertiAkita.QuadKernel.byteValue (Cryptix.CertiAkita.QuadKernel.powers r 63) j b) =
      Cryptix.CertiAkita.QuadWeight.bytePoly (Cryptix.CertiAkita.QuadField.model r) j b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.byte_model

/--
info: Cryptix.CertiAkita.QuadWeight.table_at : ∀ (r : Cryptix.CertiAkita.QuadField.E) (j b : ℕ),
  j < 8 →
    b < 256 →
      Cryptix.CertiAkita.QuadField.model ((Cryptix.CertiAkita.QuadKernel.table r).getD (j * 256 + b) 0) =
        Cryptix.CertiAkita.QuadWeight.bytePoly (Cryptix.CertiAkita.QuadField.model r) j b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.table_at

/--
info: Cryptix.CertiAkita.QuadWeight.split_word : ∀ (r : Cryptix.CertiAkita.QuadField.L) (v : ℕ),
  ∑ j, Cryptix.CertiAkita.QuadWeight.bytePoly r (↑j) (v >>> (8 * ↑j) % 256) = Cryptix.CertiAkita.QuadWeight.wordPoly r v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.split_word

/--
info: Cryptix.CertiAkita.QuadWeight.model_bits : ∀ (r : Cryptix.CertiAkita.QuadField.E) (v : ℕ),
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadKernel.bits (Cryptix.CertiAkita.QuadKernel.table r) v) =
    Cryptix.CertiAkita.QuadWeight.wordPoly (Cryptix.CertiAkita.QuadField.model r) v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.model_bits

/--
info: Cryptix.CertiAkita.QuadWeight.model_limb : ∀ (r : Cryptix.CertiAkita.QuadField.E)
  (x : Cryptix.CertiFRI.P3.GoldilocksExt5) (a : Fin 5),
  Cryptix.CertiAkita.QuadField.model
      (Cryptix.CertiAkita.QuadKernel.bits (Cryptix.CertiAkita.QuadKernel.table r)
        (x.toBasis.getD (↑a) Cryptix.CertiFRI.P3.Goldilocks.zero).toNat) =
    Cryptix.CertiAkita.LinkLift.left x.toModel (Cryptix.CertiAkita.QuadField.model r) a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.model_limb

/--
info: @Cryptix.CertiAkita.QuadWeight.moments : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (u : I → Cryptix.CertiAkita.QuadField.L) (v : J → Cryptix.CertiAkita.QuadField.L)
  (A : I → Cryptix.CertiFRI.P3.Fp5Model) (B : J → Cryptix.CertiFRI.P3.Fp5Model) (r s : Cryptix.CertiAkita.QuadField.L),
  ∑ i, ∑ j, u i * v j * Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.kernel (A i) (B j)) r s =
    ∑ a,
      ∑ b,
        ↑(Cryptix.CertiAkita.LinkLift.factor a b) *
            (Cryptix.CertiAkita.QuadWeight.linear u A r a * Cryptix.CertiAkita.QuadWeight.linear v B r b) *
          s ^ ↑(Cryptix.CertiAkita.LinkLift.slot a b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.moments

/--
info: @Cryptix.CertiAkita.QuadWeight.probes : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (u : I → Cryptix.CertiAkita.QuadField.L) (v : J → Cryptix.CertiAkita.QuadField.L) (d : I → Fin 704 → Bool)
  (e : J → Fin 704 → Bool) (w : Cryptix.CertiAkita.QuadField.L),
  ∑ i,
      ∑ j,
        u i * v j *
          ∑ k,
            w ^ (↑k + 1) * (Cryptix.CertiAkita.QuadWeight.sign (d i k) * Cryptix.CertiAkita.QuadWeight.sign (e j k)) =
    ∑ k, w ^ (↑k + 1) * (Cryptix.CertiAkita.QuadWeight.signAxis u d k * Cryptix.CertiAkita.QuadWeight.signAxis v e k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.probes

/--
info: Cryptix.CertiAkita.QuadWeight.contract_eq : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel)
  (h : Cryptix.CertiAkita.QuadWire.Header) (a : Cryptix.CertiAkita.LinkAxis.Axes)
  (u v : Cryptix.CertiAkita.QuadCube.Index h.nv → Cryptix.CertiAkita.QuadField.L),
  Cryptix.CertiAkita.QuadWeight.contract u v (Cryptix.CertiAkita.QuadWeight.view h.nv a.a)
      (Cryptix.CertiAkita.QuadWeight.view h.nv a.b) (fun i => Cryptix.CertiAkita.QuadWeight.flag H h.seed 0 ↑i)
      (fun j => Cryptix.CertiAkita.QuadWeight.flag H h.seed 1 ↑j) (Cryptix.CertiAkita.QuadField.model h.r)
      (Cryptix.CertiAkita.QuadField.model h.s) (Cryptix.CertiAkita.QuadField.model h.w) =
    ∑ i, ∑ j, u i * v j * Cryptix.CertiAkita.QuadWeight.kernel H h a i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.contract_eq

/--
info: Cryptix.CertiAkita.QuadWeight.sweep_spec : ∀ (m : ℕ) (addr : ℕ → ℕ) (val : ℕ → Cryptix.CertiAkita.QuadField.E)
  (a : Array Cryptix.CertiAkita.QuadField.E),
  (Cryptix.CertiAkita.QuadWeight.sweep m addr val a).size = a.size ∧
    ∀ k < a.size,
      Cryptix.CertiAkita.QuadField.model ((Cryptix.CertiAkita.QuadWeight.sweep m addr val a).getD k 0) =
        Cryptix.CertiAkita.QuadField.model (a.getD k 0) +
          ∑ i, if addr ↑i = k then Cryptix.CertiAkita.QuadField.model (val ↑i) else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.sweep_spec

/--
info: Cryptix.CertiAkita.QuadWeight.gather_spec : ∀ (size n m : ℕ) (addr : ℕ → ℕ → ℕ)
  (val : ℕ → ℕ → Cryptix.CertiAkita.QuadField.E),
  (Cryptix.CertiAkita.QuadWeight.gather size n m addr val).size = size ∧
    ∀ k < size,
      Cryptix.CertiAkita.QuadField.model ((Cryptix.CertiAkita.QuadWeight.gather size n m addr val).getD k 0) =
        ∑ i, ∑ j, if addr ↑i ↑j = k then Cryptix.CertiAkita.QuadField.model (val ↑i ↑j) else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.gather_spec

/--
info: Cryptix.CertiAkita.QuadWeight.marginal_eq : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel)
  (seed : Cryptix.CertiFRI.P3.Digest64) (side : ℕ) (tab ws : Array Cryptix.CertiAkita.QuadField.E)
  (axis : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  Cryptix.CertiAkita.QuadKernel.marginal H seed side tab ws axis =
    { limbs := Cryptix.CertiAkita.QuadWeight.limbs tab ws axis axis.size,
      signs :=
        Cryptix.CertiAkita.QuadWeight.readSigns (Cryptix.CertiAkita.QuadWeight.histogram H seed side ws axis.size)
          (Cryptix.CertiAkita.QuadWeight.total ws axis.size) }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.marginal_eq

/--
info: Cryptix.CertiAkita.QuadWeight.octet_lt : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel)
  (seed : Cryptix.CertiFRI.P3.Digest64) (side i j : ℕ), Cryptix.CertiAkita.QuadWeight.octet H seed side i j < 256
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.octet_lt

/--
info: Cryptix.CertiAkita.QuadWeight.bucket : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel) (seed : Cryptix.CertiFRI.P3.Digest64)
  (side : ℕ) (ws : Array Cryptix.CertiAkita.QuadField.E) (n : ℕ) (k : Fin 704) (b : Fin 256),
  Cryptix.CertiAkita.QuadField.model
      ((Cryptix.CertiAkita.QuadWeight.histogram H seed side ws n).getD (256 * (↑k / 8) + ↑b) 0) =
    ∑ i,
      if Cryptix.CertiAkita.QuadWeight.octet H seed side (↑i) (↑k / 8) = ↑b then
        Cryptix.CertiAkita.QuadField.model (ws.getD (↑i) 0)
      else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.bucket

/--
info: Cryptix.CertiAkita.QuadWeight.selected_model : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel)
  (seed : Cryptix.CertiFRI.P3.Digest64) (side : ℕ) (ws : Array Cryptix.CertiAkita.QuadField.E) (n : ℕ) (k : Fin 704),
  Cryptix.CertiAkita.QuadField.model
      (Cryptix.CertiAkita.QuadKernel.selected (Cryptix.CertiAkita.QuadWeight.histogram H seed side ws n) ↑k) =
    ∑ i,
      if Cryptix.CertiAkita.QuadWeight.flag H seed side (↑i) k = true then
        Cryptix.CertiAkita.QuadField.model (ws.getD (↑i) 0)
      else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.selected_model

/--
info: Cryptix.CertiAkita.QuadWeight.total_model : ∀ (ws : Array Cryptix.CertiAkita.QuadField.E) (n : ℕ),
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadWeight.total ws n) =
    ∑ i, Cryptix.CertiAkita.QuadField.model (ws.getD (↑i) 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.total_model

/--
info: Cryptix.CertiAkita.QuadWeight.read_sign : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel)
  (seed : Cryptix.CertiFRI.P3.Digest64) (side : ℕ) (ws : Array Cryptix.CertiAkita.QuadField.E) (n : ℕ) (k : Fin 704),
  Cryptix.CertiAkita.QuadField.model
      ((Cryptix.CertiAkita.QuadWeight.readSigns (Cryptix.CertiAkita.QuadWeight.histogram H seed side ws n)
            (Cryptix.CertiAkita.QuadWeight.total ws n)).getD
        (↑k) 0) =
    ∑ i,
      Cryptix.CertiAkita.QuadField.model (ws.getD (↑i) 0) *
        Cryptix.CertiAkita.QuadWeight.sign (Cryptix.CertiAkita.QuadWeight.flag H seed side (↑i) k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.read_sign

/--
info: Cryptix.CertiAkita.QuadWeight.limb_model : ∀ (r : Cryptix.CertiAkita.QuadField.E)
  (ws : Array Cryptix.CertiAkita.QuadField.E) (axis : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (n : ℕ) (k : Fin 5),
  Cryptix.CertiAkita.QuadField.model
      ((Cryptix.CertiAkita.QuadWeight.limbs (Cryptix.CertiAkita.QuadKernel.table r) ws axis n).getD (↑k) 0) =
    ∑ i,
      Cryptix.CertiAkita.QuadField.model (ws.getD (↑i) 0) *
        Cryptix.CertiAkita.LinkLift.left (axis.getD (↑i) Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toModel
          (Cryptix.CertiAkita.QuadField.model r) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.limb_model

/--
info: Cryptix.CertiAkita.QuadWeight.marginal_model : ∀ (H : Cryptix.CertiAkita.QuadWire.Channel)
  (seed : Cryptix.CertiFRI.P3.Digest64) (side : ℕ) (r : Cryptix.CertiAkita.QuadField.E)
  (ws : Array Cryptix.CertiAkita.QuadField.E) (axis : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (n : ℕ)
  (u : Cryptix.CertiAkita.QuadCube.Index n → Cryptix.CertiAkita.QuadField.L),
  axis.size = 2 ^ (n / 2) →
    (∀ (i : Cryptix.CertiAkita.QuadCube.Index n), Cryptix.CertiAkita.QuadField.model (ws.getD (↑i) 0) = u i) →
      Cryptix.CertiAkita.QuadWeight.Marginal
        (Cryptix.CertiAkita.QuadKernel.marginal H seed side (Cryptix.CertiAkita.QuadKernel.table r) ws axis) u
        (Cryptix.CertiAkita.QuadWeight.view n axis) (fun i => Cryptix.CertiAkita.QuadWeight.flag H seed side ↑i)
        (Cryptix.CertiAkita.QuadField.model r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.marginal_model

/--
info: Cryptix.CertiAkita.QuadWeight.term_model : ∀ (s : Cryptix.CertiAkita.QuadField.E)
  (l h : Cryptix.CertiAkita.QuadKernel.Marginal) (i j : Fin 5),
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadWeight.term s l h ↑i ↑j) =
    ↑(Cryptix.CertiAkita.LinkLift.factor i j) *
        (Cryptix.CertiAkita.QuadField.model (l.limbs.getD (↑i) 0) *
          Cryptix.CertiAkita.QuadField.model (h.limbs.getD (↑j) 0)) *
      Cryptix.CertiAkita.QuadField.model s ^ ↑(Cryptix.CertiAkita.LinkLift.slot i j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.term_model

/--
info: Cryptix.CertiAkita.QuadWeight.moment_model : ∀ (s : Cryptix.CertiAkita.QuadField.E)
  (l h : Cryptix.CertiAkita.QuadKernel.Marginal),
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadWeight.moment s l h) =
    ∑ i,
      ∑ j,
        ↑(Cryptix.CertiAkita.LinkLift.factor i j) *
            (Cryptix.CertiAkita.QuadField.model (l.limbs.getD (↑i) 0) *
              Cryptix.CertiAkita.QuadField.model (h.limbs.getD (↑j) 0)) *
          Cryptix.CertiAkita.QuadField.model s ^ ↑(Cryptix.CertiAkita.LinkLift.slot i j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.moment_model

/--
info: Cryptix.CertiAkita.QuadWeight.ordered_model : ∀ (n : ℕ) (w : Cryptix.CertiAkita.QuadField.E)
  (f : ℕ → Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadWeight.ordered n w f) =
    ∑ j, Cryptix.CertiAkita.QuadField.model w ^ (↑j + 1) * Cryptix.CertiAkita.QuadField.model (f ↑j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.ordered_model

/--
info: @Cryptix.CertiAkita.QuadWeight.weight_model : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (s w : Cryptix.CertiAkita.QuadField.E) {r : Cryptix.CertiAkita.QuadField.L}
  {l h : Cryptix.CertiAkita.QuadKernel.Marginal} {u : I → Cryptix.CertiAkita.QuadField.L}
  {v : J → Cryptix.CertiAkita.QuadField.L} {A : I → Cryptix.CertiFRI.P3.Fp5Model} {B : J → Cryptix.CertiFRI.P3.Fp5Model}
  {d : I → Fin 704 → Bool} {e : J → Fin 704 → Bool},
  Cryptix.CertiAkita.QuadWeight.Marginal l u A d r →
    Cryptix.CertiAkita.QuadWeight.Marginal h v B e r →
      Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadKernel.weight s w l h) =
        Cryptix.CertiAkita.QuadWeight.contract u v A B d e r (Cryptix.CertiAkita.QuadField.model s)
          (Cryptix.CertiAkita.QuadField.model w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.weight_model

/--
info: Cryptix.CertiAkita.QuadWeight.fold_sum : ∀ (n : ℕ)
  (step : Cryptix.CertiAkita.QuadField.E → ℕ → Cryptix.CertiAkita.QuadField.E)
  (term : ℕ → Cryptix.CertiAkita.QuadField.L) (init : Cryptix.CertiAkita.QuadField.E),
  (∀ (a : Cryptix.CertiAkita.QuadField.E),
      ∀ i < n, Cryptix.CertiAkita.QuadField.model (step a i) = Cryptix.CertiAkita.QuadField.model a + term i) →
    Cryptix.CertiAkita.QuadField.model (List.foldl step init (List.range n)) =
      Cryptix.CertiAkita.QuadField.model init + ∑ i, term ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.fold_sum

/--
info: Cryptix.CertiAkita.QuadWeight.powers_spec : ∀ (x : Cryptix.CertiAkita.QuadField.E) (n : ℕ),
  (Cryptix.CertiAkita.QuadKernel.powers x n).size = n + 1 ∧
    ∀ i ≤ n,
      Cryptix.CertiAkita.QuadField.model ((Cryptix.CertiAkita.QuadKernel.powers x n).getD i 0) =
        Cryptix.CertiAkita.QuadField.model x ^ i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.powers_spec

/--
info: Cryptix.CertiAkita.QuadWeight.eqs_size : ∀ (xs : Array Cryptix.CertiAkita.QuadField.E),
  (Cryptix.CertiAkita.QuadKernel.eqs xs).size = 2 ^ xs.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.eqs_size

/--
info: Cryptix.CertiAkita.QuadWeight.model_eqs : ∀ (xs : Array Cryptix.CertiAkita.QuadField.E),
  ∀ i < 2 ^ xs.size,
    Cryptix.CertiAkita.QuadField.model ((Cryptix.CertiAkita.QuadKernel.eqs xs).getD i 0) =
      Cryptix.CertiAkita.QuadCube.basis (List.map Cryptix.CertiAkita.QuadField.model xs.toList) i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadWeight.model_eqs

/--
info: 'Cryptix.CertiAkita.QuadCube.address_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.address_lt

/--
info: 'Cryptix.CertiAkita.QuadCube.address_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.address_iff

/--
info: 'Cryptix.CertiAkita.QuadCube.basis_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.basis_mod

/--
info: 'Cryptix.CertiAkita.QuadCube.basis_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.basis_append

/--
info: 'Cryptix.CertiAkita.QuadCube.basis_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.basis_cons

/--
info: 'Cryptix.CertiAkita.QuadCube.basis_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.basis_split

/--
info: 'Cryptix.CertiAkita.QuadCube.evaluate_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.evaluate_flat

/--
info: 'Cryptix.CertiAkita.QuadCube.basisPoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.basisPoly_eval

/--
info: 'Cryptix.CertiAkita.QuadCube.basisPoly_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.basisPoly_degree

/--
info: 'Cryptix.CertiAkita.QuadCube.evaluatePoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.evaluatePoly_eval

/--
info: 'Cryptix.CertiAkita.QuadCube.evaluatePoly_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.evaluatePoly_degree

/--
info: 'Cryptix.CertiAkita.QuadCube.honest_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.honest_eval

/--
info: 'Cryptix.CertiAkita.QuadCube.honest_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.honest_degree

/--
info: 'Cryptix.CertiAkita.QuadCube.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.degree

/--
info: 'Cryptix.CertiAkita.QuadCube.cube_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.cube_append

/--
info: 'Cryptix.CertiAkita.QuadCube.cube_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.cube_scale

/--
info: 'Cryptix.CertiAkita.QuadCube.cube_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.cube_sum

/--
info: 'Cryptix.CertiAkita.QuadCube.orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.orthogonal

/--
info: 'Cryptix.CertiAkita.QuadCube.projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.projection

/--
info: 'Cryptix.CertiAkita.QuadCube.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCube.total

/--
info: 'Cryptix.CertiAkita.QuadDot.probe_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDot.probe_sum

/--
info: 'Cryptix.CertiAkita.QuadDot.dot_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDot.dot_scaled

/--
info: 'Cryptix.CertiAkita.QuadDot.dot_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDot.dot_eq

/--
info: 'Cryptix.CertiAkita.QuadDot.dot_centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDot.dot_centered

/--
info: 'Cryptix.CertiAkita.QuadDot.cast_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDot.cast_center

/--
info: 'Cryptix.CertiAkita.QuadDot.weighted_unscaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDot.weighted_unscaled

/--
info: 'Cryptix.CertiAkita.QuadDot.weighted_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDot.weighted_scaled

/--
info: 'Cryptix.CertiAkita.QuadDot.moments_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDot.moments_eq

/--
info: 'Cryptix.CertiAkita.QuadWeight.low_eqs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.low_eqs

/--
info: 'Cryptix.CertiAkita.QuadWeight.high_eqs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.high_eqs

/--
info: 'Cryptix.CertiAkita.QuadWeight.weight_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.weight_exact

/--
info: 'Cryptix.CertiAkita.QuadWeight.byte_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.byte_model

/--
info: 'Cryptix.CertiAkita.QuadWeight.table_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.table_at

/--
info: 'Cryptix.CertiAkita.QuadWeight.split_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.split_word

/--
info: 'Cryptix.CertiAkita.QuadWeight.model_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.model_bits

/--
info: 'Cryptix.CertiAkita.QuadWeight.model_limb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.model_limb

/--
info: 'Cryptix.CertiAkita.QuadWeight.moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.moments

/--
info: 'Cryptix.CertiAkita.QuadWeight.probes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.probes

/--
info: 'Cryptix.CertiAkita.QuadWeight.contract_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.contract_eq

/--
info: 'Cryptix.CertiAkita.QuadWeight.sweep_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.sweep_spec

/--
info: 'Cryptix.CertiAkita.QuadWeight.gather_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.gather_spec

/--
info: 'Cryptix.CertiAkita.QuadWeight.marginal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.marginal_eq

/--
info: 'Cryptix.CertiAkita.QuadWeight.octet_lt' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.octet_lt

/--
info: 'Cryptix.CertiAkita.QuadWeight.bucket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.bucket

/--
info: 'Cryptix.CertiAkita.QuadWeight.selected_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.selected_model

/--
info: 'Cryptix.CertiAkita.QuadWeight.total_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.total_model

/--
info: 'Cryptix.CertiAkita.QuadWeight.read_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.read_sign

/--
info: 'Cryptix.CertiAkita.QuadWeight.limb_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.limb_model

/--
info: 'Cryptix.CertiAkita.QuadWeight.marginal_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.marginal_model

/--
info: 'Cryptix.CertiAkita.QuadWeight.term_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.term_model

/--
info: 'Cryptix.CertiAkita.QuadWeight.moment_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.moment_model

/--
info: 'Cryptix.CertiAkita.QuadWeight.ordered_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.ordered_model

/--
info: 'Cryptix.CertiAkita.QuadWeight.weight_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.weight_model

/--
info: 'Cryptix.CertiAkita.QuadWeight.fold_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.fold_sum

/--
info: 'Cryptix.CertiAkita.QuadWeight.powers_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.powers_spec

/--
info: 'Cryptix.CertiAkita.QuadWeight.eqs_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.eqs_size

/--
info: 'Cryptix.CertiAkita.QuadWeight.model_eqs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadWeight.model_eqs
