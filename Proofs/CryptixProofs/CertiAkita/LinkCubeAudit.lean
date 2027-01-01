import CryptixProofs.CertiAkita.LinkResult
import CryptixProofs.CertiAkita.LinkPathSecurity

/-! Polynomial interpretation and product-sum reduction. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.LinkCube.cube : (List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K) →
  ℕ → List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K :=
fun f x x_1 =>
  Nat.brecOn (motive := fun x => List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K) x
    (Cryptix.CertiAkita.LinkCube.cube._f f) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCube.cube

/--
info: def Cryptix.CertiAkita.LinkCube.LowDegree : ℕ →
  (List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K) → Prop :=
fun n f =>
  ∀ (xs : List Cryptix.CertiAkita.BookSum.K) (j : ℕ),
    xs.length + (j + 1) = n →
      ∃ p,
        p.natDegree ≤ 2 ∧
          ∀ (r : Cryptix.CertiAkita.BookSum.K), Polynomial.eval r p = Cryptix.CertiAkita.LinkCube.cube f j (xs ++ [r])
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCube.LowDegree

/--
info: def Cryptix.CertiAkita.LinkCube.basis : List Cryptix.CertiAkita.BookSum.K → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun xs i => (List.map (fun x => if i.testBit x.2 = true then x.1 else 1 - x.1) xs.zipIdx).prod
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCube.basis

/--
info: def Cryptix.CertiAkita.LinkCube.address : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → ℕ :=
fun t i j => ↑i + 2 ^ (t.nv / 2) * ↑j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCube.address

/--
info: def Cryptix.CertiAkita.LinkCube.evaluate : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  Cryptix.CertiAkita.LinkCombined.Matrix t → List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K :=
fun {t} X xs => ∑ i, ∑ j, Cryptix.CertiAkita.LinkCube.basis xs (Cryptix.CertiAkita.LinkCube.address t i j) * X i j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCube.evaluate

/--
info: def Cryptix.CertiAkita.LinkCube.product : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  Cryptix.CertiAkita.LinkCombined.Matrix t →
    Cryptix.CertiAkita.LinkCombined.Matrix t → List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K :=
fun {t} X Y xs => Cryptix.CertiAkita.LinkCube.evaluate X xs * Cryptix.CertiAkita.LinkCube.evaluate Y xs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCube.product

/--
info: def Cryptix.CertiAkita.LinkCube.basisPoly : List Cryptix.CertiAkita.BookSum.K →
  List Cryptix.CertiAkita.BookSum.K → ℕ → Polynomial Cryptix.CertiAkita.BookSum.K :=
fun xs ys i =>
  have j := i / 2 ^ xs.length;
  Polynomial.C (Cryptix.CertiAkita.LinkCube.basis xs i) *
    ((if j.testBit 0 = true then Polynomial.X else 1 - Polynomial.X) *
      Polynomial.C (Cryptix.CertiAkita.LinkCube.basis ys (j / 2)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCube.basisPoly

/--
info: def Cryptix.CertiAkita.LinkCube.evaluatePoly : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  Cryptix.CertiAkita.LinkCombined.Matrix t →
    List Cryptix.CertiAkita.BookSum.K → List Cryptix.CertiAkita.BookSum.K → Polynomial Cryptix.CertiAkita.BookSum.K :=
fun {t} X xs ys =>
  ∑ i,
    ∑ j, Cryptix.CertiAkita.LinkCube.basisPoly xs ys (Cryptix.CertiAkita.LinkCube.address t i j) * Polynomial.C (X i j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCube.evaluatePoly

/--
info: def Cryptix.CertiAkita.LinkCube.honest : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  Cryptix.CertiAkita.LinkCombined.Matrix t →
    Cryptix.CertiAkita.LinkCombined.Matrix t →
      List Cryptix.CertiAkita.BookSum.K →
        ℕ → List Cryptix.CertiAkita.BookSum.K → Polynomial Cryptix.CertiAkita.BookSum.K :=
fun {t} X Y xs x x_1 =>
  Nat.brecOn (motive := fun x => List Cryptix.CertiAkita.BookSum.K → Polynomial Cryptix.CertiAkita.BookSum.K) x
    (Cryptix.CertiAkita.LinkCube.honest._f X Y xs) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCube.honest

/--
info: @Cryptix.CertiAkita.LinkCube.miss_iff : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (X Y : Cryptix.CertiAkita.LinkCombined.Matrix t),
      Cryptix.CertiAkita.LinkCombined.SumcheckMiss t X Y ↔
        Cryptix.CertiAkita.LinkKernel.claim t ≠
            Cryptix.CertiAkita.LinkCube.cube (Cryptix.CertiAkita.LinkCube.product X Y) t.nv [] ∧
          ∃ last,
            Cryptix.CertiAkita.LinkKernel.Replay t.nv t last ∧
              Cryptix.CertiAkita.Fp128.Ext.scalar last =
                Cryptix.CertiAkita.LinkCube.product X Y (List.map Cryptix.CertiAkita.Fp128.Ext.scalar t.point.toList)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.miss_iff

/--
info: Cryptix.CertiAkita.LinkCube.basis_cast : ∀ (xs : Array Cryptix.CertiAkita.Fp128.F) (i : ℕ),
  Cryptix.CertiAkita.LinkCube.basis (List.map Cryptix.CertiAkita.Fp128.Ext.scalar xs.toList) i =
    Cryptix.CertiAkita.BookRhs.basis xs i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.basis_cast

/--
info: Cryptix.CertiAkita.LinkCube.basis_mod : ∀ (xs : List Cryptix.CertiAkita.BookSum.K) (i : ℕ),
  Cryptix.CertiAkita.LinkCube.basis xs (i % 2 ^ xs.length) = Cryptix.CertiAkita.LinkCube.basis xs i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.basis_mod

/--
info: Cryptix.CertiAkita.LinkCube.basis_append : ∀ (xs ys : List Cryptix.CertiAkita.BookSum.K) (i : ℕ),
  Cryptix.CertiAkita.LinkCube.basis (xs ++ ys) i =
    Cryptix.CertiAkita.LinkCube.basis xs i * Cryptix.CertiAkita.LinkCube.basis ys (i / 2 ^ xs.length)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.basis_append

/--
info: Cryptix.CertiAkita.LinkCube.basis_singleton : ∀ (r : Cryptix.CertiAkita.BookSum.K) (i : ℕ),
  Cryptix.CertiAkita.LinkCube.basis [r] i = if i.testBit 0 = true then r else 1 - r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.basis_singleton

/--
info: Cryptix.CertiAkita.LinkCube.basis_cons : ∀ (r : Cryptix.CertiAkita.BookSum.K) (xs : List Cryptix.CertiAkita.BookSum.K)
  (i : ℕ),
  Cryptix.CertiAkita.LinkCube.basis (r :: xs) i =
    (if i.testBit 0 = true then r else 1 - r) * Cryptix.CertiAkita.LinkCube.basis xs (i / 2)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.basis_cons

/--
info: Cryptix.CertiAkita.LinkCube.basisPoly_eval : ∀ (xs ys : List Cryptix.CertiAkita.BookSum.K) (i : ℕ)
  (r : Cryptix.CertiAkita.BookSum.K),
  Polynomial.eval r (Cryptix.CertiAkita.LinkCube.basisPoly xs ys i) =
    Cryptix.CertiAkita.LinkCube.basis (xs ++ [r] ++ ys) i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.basisPoly_eval

/--
info: Cryptix.CertiAkita.LinkCube.basisPoly_degree : ∀ (xs ys : List Cryptix.CertiAkita.BookSum.K) (i : ℕ),
  (Cryptix.CertiAkita.LinkCube.basisPoly xs ys i).natDegree ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.basisPoly_degree

/--
info: @Cryptix.CertiAkita.LinkCube.evaluatePoly_eval : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (xs ys : List Cryptix.CertiAkita.BookSum.K)
  (r : Cryptix.CertiAkita.BookSum.K),
  Polynomial.eval r (Cryptix.CertiAkita.LinkCube.evaluatePoly X xs ys) =
    Cryptix.CertiAkita.LinkCube.evaluate X (xs ++ [r] ++ ys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.evaluatePoly_eval

/--
info: @Cryptix.CertiAkita.LinkCube.evaluatePoly_degree : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (xs ys : List Cryptix.CertiAkita.BookSum.K),
  (Cryptix.CertiAkita.LinkCube.evaluatePoly X xs ys).natDegree ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.evaluatePoly_degree

/--
info: @Cryptix.CertiAkita.LinkCube.honest_eval : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (X Y : Cryptix.CertiAkita.LinkCombined.Matrix t) (xs : List Cryptix.CertiAkita.BookSum.K) (j : ℕ)
  (ys : List Cryptix.CertiAkita.BookSum.K) (r : Cryptix.CertiAkita.BookSum.K),
  Polynomial.eval r (Cryptix.CertiAkita.LinkCube.honest X Y xs j ys) =
    Cryptix.CertiAkita.LinkCube.cube (Cryptix.CertiAkita.LinkCube.product X Y) j (xs ++ [r] ++ ys)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.honest_eval

/--
info: @Cryptix.CertiAkita.LinkCube.honest_degree : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (X Y : Cryptix.CertiAkita.LinkCombined.Matrix t) (xs : List Cryptix.CertiAkita.BookSum.K) (j : ℕ)
  (ys : List Cryptix.CertiAkita.BookSum.K), (Cryptix.CertiAkita.LinkCube.honest X Y xs j ys).natDegree ≤ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.honest_degree

/--
info: Cryptix.CertiAkita.LinkCube.degree_shape : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    t.point.size = t.nv →
      ∀ (X Y : Cryptix.CertiAkita.LinkCombined.Matrix t),
        Cryptix.CertiAkita.LinkCube.LowDegree t.nv (Cryptix.CertiAkita.LinkCube.product X Y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.degree_shape

/--
info: @Cryptix.CertiAkita.LinkCube.low_degree : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript} {nv : ℕ}
  {ctx root air wire : ByteArray},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (X Y : Cryptix.CertiAkita.LinkCombined.Matrix t),
      Cryptix.CertiAkita.LinkCube.LowDegree t.nv (Cryptix.CertiAkita.LinkCube.product X Y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.low_degree

/--
info: Cryptix.CertiAkita.LinkCube.address_shape : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    ∀ (i j : Cryptix.CertiAkita.LinkAxis.Index t), Cryptix.CertiAkita.LinkCube.address t i j < 2 ^ t.nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.address_shape

/--
info: @Cryptix.CertiAkita.LinkCube.address_lt : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (i j : Cryptix.CertiAkita.LinkAxis.Index t), Cryptix.CertiAkita.LinkCube.address t i j < 2 ^ t.nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.address_lt

/--
info: @Cryptix.CertiAkita.LinkCube.address_iff : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (i j a b : Cryptix.CertiAkita.LinkAxis.Index t),
  Cryptix.CertiAkita.LinkCube.address t i j = Cryptix.CertiAkita.LinkCube.address t a b ↔ i = a ∧ j = b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.address_iff

/--
info: Cryptix.CertiAkita.LinkCube.basis_shape : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    t.point.size = t.nv →
      ∀ (i j : Cryptix.CertiAkita.LinkAxis.Index t),
        Cryptix.CertiAkita.LinkCube.basis (List.map Cryptix.CertiAkita.Fp128.Ext.scalar t.point.toList)
            (Cryptix.CertiAkita.LinkCube.address t i j) =
          Cryptix.CertiAkita.LinkCombined.lowBasis t i * Cryptix.CertiAkita.LinkCombined.highBasis t j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.basis_shape

/--
info: @Cryptix.CertiAkita.LinkCube.basis_point : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (i j : Cryptix.CertiAkita.LinkAxis.Index t),
      Cryptix.CertiAkita.LinkCube.basis (List.map Cryptix.CertiAkita.Fp128.Ext.scalar t.point.toList)
          (Cryptix.CertiAkita.LinkCube.address t i j) =
        Cryptix.CertiAkita.LinkCombined.lowBasis t i * Cryptix.CertiAkita.LinkCombined.highBasis t j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.basis_point

/--
info: Cryptix.CertiAkita.LinkCube.evaluate_shape : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    t.point.size = t.nv →
      ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t),
        Cryptix.CertiAkita.LinkCube.evaluate X (List.map Cryptix.CertiAkita.Fp128.Ext.scalar t.point.toList) =
          Cryptix.CertiAkita.LinkCombined.mle t X
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.evaluate_shape

/--
info: @Cryptix.CertiAkita.LinkCube.evaluate_point : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t),
      Cryptix.CertiAkita.LinkCube.evaluate X (List.map Cryptix.CertiAkita.Fp128.Ext.scalar t.point.toList) =
        Cryptix.CertiAkita.LinkCombined.mle t X
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.evaluate_point

/--
info: Cryptix.CertiAkita.LinkCube.point_shape : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    t.point.size = t.nv →
      ∀ (X Y : Cryptix.CertiAkita.LinkCombined.Matrix t),
        Cryptix.CertiAkita.LinkCube.product X Y (List.map Cryptix.CertiAkita.Fp128.Ext.scalar t.point.toList) =
          Cryptix.CertiAkita.LinkCombined.mle t X * Cryptix.CertiAkita.LinkCombined.mle t Y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.point_shape

/--
info: @Cryptix.CertiAkita.LinkCube.at_point : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (X Y : Cryptix.CertiAkita.LinkCombined.Matrix t),
      Cryptix.CertiAkita.LinkCube.product X Y (List.map Cryptix.CertiAkita.Fp128.Ext.scalar t.point.toList) =
        Cryptix.CertiAkita.LinkCombined.mle t X * Cryptix.CertiAkita.LinkCombined.mle t Y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.at_point

/--
info: Cryptix.CertiAkita.LinkCube.miss_shape : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    t.point.size = t.nv →
      ∀ (X Y : Cryptix.CertiAkita.LinkCombined.Matrix t),
        Cryptix.CertiAkita.LinkCombined.SumcheckMiss t X Y ↔
          Cryptix.CertiAkita.LinkKernel.claim t ≠
              Cryptix.CertiAkita.LinkCube.cube (Cryptix.CertiAkita.LinkCube.product X Y) t.nv [] ∧
            ∃ last,
              Cryptix.CertiAkita.LinkKernel.Replay t.nv t last ∧
                Cryptix.CertiAkita.Fp128.Ext.scalar last =
                  Cryptix.CertiAkita.LinkCube.product X Y (List.map Cryptix.CertiAkita.Fp128.Ext.scalar t.point.toList)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.miss_shape

/--
info: Cryptix.CertiAkita.LinkCube.point_sizes_shape : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    t.point.size = t.nv →
      (Cryptix.CertiAkita.LinkCombined.lowPoint t).size = t.nv / 2 ∧
        (Cryptix.CertiAkita.LinkCombined.highPoint t).size = t.nv / 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.point_sizes_shape

/--
info: @Cryptix.CertiAkita.LinkCube.selected : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t → t.nv = 30 ∨ t.nv = 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.selected

/--
info: @Cryptix.CertiAkita.LinkCube.point_length : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t → t.point.size = t.nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.point_length

/--
info: Cryptix.CertiAkita.LinkCube.cube_append : ∀ (f : List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K)
  (left : List Cryptix.CertiAkita.BookSum.K) (n : ℕ) (xs : List Cryptix.CertiAkita.BookSum.K),
  Cryptix.CertiAkita.LinkCube.cube (fun ys => f (left ++ ys)) n xs = Cryptix.CertiAkita.LinkCube.cube f n (left ++ xs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.cube_append

/--
info: Cryptix.CertiAkita.LinkCube.cube_scale : ∀ (c : Cryptix.CertiAkita.BookSum.K)
  (f : List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K) (n : ℕ)
  (xs : List Cryptix.CertiAkita.BookSum.K),
  Cryptix.CertiAkita.LinkCube.cube (fun ys => c * f ys) n xs = c * Cryptix.CertiAkita.LinkCube.cube f n xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.cube_scale

/--
info: @Cryptix.CertiAkita.LinkCube.cube_sum : ∀ {I : Type} [inst : Fintype I]
  (f : I → List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K) (n : ℕ)
  (xs : List Cryptix.CertiAkita.BookSum.K),
  Cryptix.CertiAkita.LinkCube.cube (fun ys => ∑ i, f i ys) n xs = ∑ i, Cryptix.CertiAkita.LinkCube.cube (f i) n xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.cube_sum

/--
info: Cryptix.CertiAkita.LinkCube.orthogonal : ∀ (n i j : ℕ),
  i < 2 ^ n →
    j < 2 ^ n →
      Cryptix.CertiAkita.LinkCube.cube
          (fun xs => Cryptix.CertiAkita.LinkCube.basis xs i * Cryptix.CertiAkita.LinkCube.basis xs j) n [] =
        if i = j then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.orthogonal

/--
info: Cryptix.CertiAkita.LinkCube.projection_shape : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (i j : Cryptix.CertiAkita.LinkAxis.Index t),
      Cryptix.CertiAkita.LinkCube.cube
          (fun xs =>
            Cryptix.CertiAkita.LinkCube.basis xs (Cryptix.CertiAkita.LinkCube.address t i j) *
              Cryptix.CertiAkita.LinkCube.evaluate X xs)
          t.nv [] =
        X i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.projection_shape

/--
info: @Cryptix.CertiAkita.LinkCube.projection : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (i j : Cryptix.CertiAkita.LinkAxis.Index t),
      Cryptix.CertiAkita.LinkCube.cube
          (fun xs =>
            Cryptix.CertiAkita.LinkCube.basis xs (Cryptix.CertiAkita.LinkCube.address t i j) *
              Cryptix.CertiAkita.LinkCube.evaluate X xs)
          t.nv [] =
        X i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.projection

/--
info: Cryptix.CertiAkita.LinkCube.total_shape : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    ∀ (X Y : Cryptix.CertiAkita.LinkCombined.Matrix t),
      Cryptix.CertiAkita.LinkCube.cube (Cryptix.CertiAkita.LinkCube.product X Y) t.nv [] =
        Cryptix.CertiAkita.LinkCombined.dot X Y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.total_shape

/--
info: @Cryptix.CertiAkita.LinkCube.total : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (X Y : Cryptix.CertiAkita.LinkCombined.Matrix t),
      Cryptix.CertiAkita.LinkCube.cube (Cryptix.CertiAkita.LinkCube.product X Y) t.nv [] =
        Cryptix.CertiAkita.LinkCombined.dot X Y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCube.total

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.opened_outcome : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {value : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t →
    ∀ (axes : Cryptix.CertiAkita.LinkAxis.Receipt t o a),
      Cryptix.CertiAkita.LinkKernel.check t a value = true →
        ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (c : Cryptix.CertiAkita.LinkCombined.Strategy t),
          Cryptix.CertiAkita.LinkCombined.Matches t a (c (Cryptix.CertiAkita.LinkAxis.mixer t)) →
            Cryptix.CertiAkita.Fp128.Ext.scalar value = Cryptix.CertiAkita.LinkCombined.mle t X →
              Cryptix.CertiAkita.LinkCombined.SumcheckMiss t X
                  (Cryptix.CertiAkita.LinkCombined.atWeight t a (Cryptix.CertiAkita.LinkCombined.sampleSigns t)) ∨
                Cryptix.CertiAkita.LinkCombined.Fault axes.domain X c
                    (Cryptix.CertiAkita.LinkAxis.mixer t, Cryptix.CertiAkita.LinkCombined.sample t) ∨
                  (∀ (i j : Cryptix.CertiAkita.LinkAxis.Index t), Cryptix.CertiAkita.LinkSign.Small (4 * X i j)) ∧
                    ∀ (k : Fin 20),
                      Cryptix.CertiAkita.LinkAxis.targets o k = Cryptix.CertiAkita.LinkAxis.columnValue axes.domain X k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.opened_outcome

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.outcome : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {value : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t →
    ∀ (axes : Cryptix.CertiAkita.LinkAxis.Receipt t o a),
      Cryptix.CertiAkita.LinkKernel.check t a value = true →
        ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (c : Cryptix.CertiAkita.LinkCombined.Strategy t),
          Cryptix.CertiAkita.LinkCombined.Matches t a (c (Cryptix.CertiAkita.LinkAxis.mixer t)) →
            Cryptix.CertiAkita.LinkCombined.Outcome axes value X c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.outcome

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.replay_outcome : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {value : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkGame.replay? H nv ctx root air wire = some t →
    ∀ (read : Cryptix.CertiAkita.LinkAxis.axes? t o = some a),
      Cryptix.CertiAkita.LinkKernel.check t a value = true →
        ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (c : Cryptix.CertiAkita.LinkCombined.Strategy t),
          Cryptix.CertiAkita.LinkCombined.Matches t a (c (Cryptix.CertiAkita.LinkAxis.mixer t)) →
            Cryptix.CertiAkita.LinkCombined.Outcome (Cryptix.CertiAkita.LinkAxis.axes_receipt read) value X c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.replay_outcome

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.selected : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins → t.nv = 30 ∨ t.nv = 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.selected

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.point_size : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins → t.point.size = t.nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.point_size

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.moments_bounded : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.LinkLift.unflatten t.moments)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.moments_bounded

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.report_bound : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    ∀ (i : Fin 704), (Cryptix.CertiAkita.LinkKernel.reports t i).natAbs ≤ 2 ^ 83
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.report_bound

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.initial_receipt : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.initial t) =
      Cryptix.CertiAkita.LinkKernel.claim t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.initial_receipt

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.final_iff : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {last : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    (Cryptix.CertiAkita.LinkKernel.final? t = some last ↔ Cryptix.CertiAkita.LinkKernel.Replay nv t last)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.final_iff

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.check_model : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    ∀ (a : Cryptix.CertiAkita.LinkAxis.Axes) (v : Cryptix.CertiAkita.Fp128.F),
      Cryptix.CertiAkita.LinkKernel.check t a v = true ↔
        ∃ y weight,
          Cryptix.CertiAkita.LinkKernel.Replay nv t y ∧
            Cryptix.CertiAkita.LinkKernel.weight? t a = some weight ∧
              Cryptix.CertiAkita.Fp128.Ext.scalar y =
                Cryptix.CertiAkita.Fp128.Ext.scalar v * Cryptix.CertiAkita.Fp128.Ext.scalar weight
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.check_model

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.endpoint : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {value : Cryptix.CertiAkita.Fp128.F}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    Cryptix.CertiAkita.LinkAxis.Receipt t o a →
      Cryptix.CertiAkita.LinkKernel.check t a value = true →
        ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t),
          Cryptix.CertiAkita.Fp128.Ext.scalar value = Cryptix.CertiAkita.LinkCombined.mle t X →
            ∃ y,
              Cryptix.CertiAkita.LinkKernel.Replay t.nv t y ∧
                Cryptix.CertiAkita.Fp128.Ext.scalar y =
                  Cryptix.CertiAkita.LinkCombined.mle t X *
                    Cryptix.CertiAkita.LinkCombined.mle t
                      (Cryptix.CertiAkita.LinkCombined.atWeight t a (Cryptix.CertiAkita.LinkCombined.sampleSigns t))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.endpoint

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.fixed : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t →
    ∀
      {c :
        Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t)
          (Cryptix.CertiAkita.LinkAxis.Index t) Cryptix.CertiAkita.BookSum.K},
      Cryptix.CertiAkita.LinkCombined.Matches t a c →
        Cryptix.CertiAkita.LinkCombined.Fixed t a c (Cryptix.CertiAkita.LinkCombined.sample t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.fixed

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.test_iff_sum : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t →
    ∀
      {c :
        Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t)
          (Cryptix.CertiAkita.LinkAxis.Index t) Cryptix.CertiAkita.BookSum.K}
      {x :
        Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t)
          (Cryptix.CertiAkita.LinkAxis.Index t) Cryptix.CertiAkita.BookSum.K},
      Cryptix.CertiAkita.LinkCombined.Fixed t a c x →
        ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t),
          Cryptix.CertiAkita.LinkCombined.Test X c x ↔
            Cryptix.CertiAkita.LinkKernel.claim t =
              Cryptix.CertiAkita.LinkCombined.dot X (Cryptix.CertiAkita.LinkCombined.atWeight t a x.1.1)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.test_iff_sum

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.test_iff_strategy : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t →
    ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (c : Cryptix.CertiAkita.LinkCombined.Strategy t),
      Cryptix.CertiAkita.LinkCombined.Matches t a (c (Cryptix.CertiAkita.LinkAxis.mixer t)) →
        (Cryptix.CertiAkita.LinkCombined.Test X (c (Cryptix.CertiAkita.LinkAxis.mixer t))
            (Cryptix.CertiAkita.LinkCombined.sample t) ↔
          Cryptix.CertiAkita.LinkKernel.claim t =
            Cryptix.CertiAkita.LinkCombined.dot X
              (Cryptix.CertiAkita.LinkCombined.atWeight t a (Cryptix.CertiAkita.LinkCombined.sampleSigns t)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.test_iff_strategy

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.miss_or_test : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {value : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t →
    Cryptix.CertiAkita.LinkAxis.Receipt t o a →
      Cryptix.CertiAkita.LinkKernel.check t a value = true →
        ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (c : Cryptix.CertiAkita.LinkCombined.Strategy t),
          Cryptix.CertiAkita.LinkCombined.Matches t a (c (Cryptix.CertiAkita.LinkAxis.mixer t)) →
            Cryptix.CertiAkita.Fp128.Ext.scalar value = Cryptix.CertiAkita.LinkCombined.mle t X →
              Cryptix.CertiAkita.LinkCombined.SumcheckMiss t X
                  (Cryptix.CertiAkita.LinkCombined.atWeight t a (Cryptix.CertiAkita.LinkCombined.sampleSigns t)) ∨
                Cryptix.CertiAkita.LinkCombined.Test X (c (Cryptix.CertiAkita.LinkAxis.mixer t))
                  (Cryptix.CertiAkita.LinkCombined.sample t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.miss_or_test

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.miss_or_correct : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {value : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t →
    Cryptix.CertiAkita.LinkAxis.axes? t o = some a →
      Cryptix.CertiAkita.LinkKernel.check t a value = true →
        ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (c : Cryptix.CertiAkita.LinkCombined.Strategy t),
          Cryptix.CertiAkita.LinkCombined.Matches t a (c (Cryptix.CertiAkita.LinkAxis.mixer t)) →
            Cryptix.CertiAkita.Fp128.Ext.scalar value = Cryptix.CertiAkita.LinkCombined.mle t X →
              Cryptix.CertiAkita.LinkCombined.SumcheckMiss t X
                  (Cryptix.CertiAkita.LinkCombined.atWeight t a (Cryptix.CertiAkita.LinkCombined.sampleSigns t)) ∨
                Cryptix.CertiAkita.LinkCombined.Test X (c (Cryptix.CertiAkita.LinkAxis.mixer t))
                  (Cryptix.CertiAkita.LinkCombined.sample t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.miss_or_correct

/--
info: @Cryptix.CertiAkita.LinkShapeCheck.failed_test : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {value : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t →
    Cryptix.CertiAkita.LinkAxis.axes? t o = some a →
      Cryptix.CertiAkita.LinkKernel.check t a value = true →
        ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (c : Cryptix.CertiAkita.LinkCombined.Strategy t),
          Cryptix.CertiAkita.LinkCombined.Matches t a (c (Cryptix.CertiAkita.LinkAxis.mixer t)) →
            Cryptix.CertiAkita.Fp128.Ext.scalar value = Cryptix.CertiAkita.LinkCombined.mle t X →
              ¬Cryptix.CertiAkita.LinkCombined.Test X (c (Cryptix.CertiAkita.LinkAxis.mixer t))
                    (Cryptix.CertiAkita.LinkCombined.sample t) →
                have f :=
                  Cryptix.CertiAkita.LinkCube.product X
                    (Cryptix.CertiAkita.LinkCombined.atWeight t a (Cryptix.CertiAkita.LinkCombined.sampleSigns t));
                Cryptix.CertiAkita.LinkCube.LowDegree t.nv f ∧
                  Cryptix.CertiAkita.LinkKernel.claim t ≠ Cryptix.CertiAkita.LinkCube.cube f t.nv [] ∧
                    ∃ last,
                      Cryptix.CertiAkita.LinkKernel.Replay t.nv t last ∧
                        Cryptix.CertiAkita.Fp128.Ext.scalar last =
                          f (List.map Cryptix.CertiAkita.Fp128.Ext.scalar t.point.toList)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkShapeCheck.failed_test

/--
info: 'Cryptix.CertiAkita.LinkCube.miss_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.miss_iff

/--
info: 'Cryptix.CertiAkita.LinkCube.basis_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.basis_cast

/--
info: 'Cryptix.CertiAkita.LinkCube.basis_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.basis_mod

/--
info: 'Cryptix.CertiAkita.LinkCube.basis_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.basis_append

/--
info: 'Cryptix.CertiAkita.LinkCube.basis_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.basis_singleton

/--
info: 'Cryptix.CertiAkita.LinkCube.basis_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.basis_cons

/--
info: 'Cryptix.CertiAkita.LinkCube.basisPoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.basisPoly_eval

/--
info: 'Cryptix.CertiAkita.LinkCube.basisPoly_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.basisPoly_degree

/--
info: 'Cryptix.CertiAkita.LinkCube.evaluatePoly_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.evaluatePoly_eval

/--
info: 'Cryptix.CertiAkita.LinkCube.evaluatePoly_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.evaluatePoly_degree

/--
info: 'Cryptix.CertiAkita.LinkCube.honest_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.honest_eval

/--
info: 'Cryptix.CertiAkita.LinkCube.honest_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.honest_degree

/--
info: 'Cryptix.CertiAkita.LinkCube.degree_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.degree_shape

/--
info: 'Cryptix.CertiAkita.LinkCube.low_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.low_degree

/--
info: 'Cryptix.CertiAkita.LinkCube.address_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.address_shape

/--
info: 'Cryptix.CertiAkita.LinkCube.address_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.address_lt

/--
info: 'Cryptix.CertiAkita.LinkCube.address_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.address_iff

/--
info: 'Cryptix.CertiAkita.LinkCube.basis_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.basis_shape

/--
info: 'Cryptix.CertiAkita.LinkCube.basis_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.basis_point

/--
info: 'Cryptix.CertiAkita.LinkCube.evaluate_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.evaluate_shape

/--
info: 'Cryptix.CertiAkita.LinkCube.evaluate_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.evaluate_point

/--
info: 'Cryptix.CertiAkita.LinkCube.point_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.point_shape

/--
info: 'Cryptix.CertiAkita.LinkCube.at_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.at_point

/--
info: 'Cryptix.CertiAkita.LinkCube.miss_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.miss_shape

/--
info: 'Cryptix.CertiAkita.LinkCube.point_sizes_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.point_sizes_shape

/--
info: 'Cryptix.CertiAkita.LinkCube.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.selected

/--
info: 'Cryptix.CertiAkita.LinkCube.point_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.point_length

/--
info: 'Cryptix.CertiAkita.LinkCube.cube_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.cube_append

/--
info: 'Cryptix.CertiAkita.LinkCube.cube_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.cube_scale

/--
info: 'Cryptix.CertiAkita.LinkCube.cube_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.cube_sum

/--
info: 'Cryptix.CertiAkita.LinkCube.orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.orthogonal

/--
info: 'Cryptix.CertiAkita.LinkCube.projection_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.projection_shape

/--
info: 'Cryptix.CertiAkita.LinkCube.projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.projection

/--
info: 'Cryptix.CertiAkita.LinkCube.total_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.total_shape

/--
info: 'Cryptix.CertiAkita.LinkCube.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCube.total

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.opened_outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.opened_outcome

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.outcome

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.replay_outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.replay_outcome

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.selected

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.point_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.point_size

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.moments_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.moments_bounded

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.report_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.report_bound

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.initial_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.initial_receipt

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.final_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.final_iff

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.check_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.check_model

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.endpoint

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.fixed

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.test_iff_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.test_iff_sum

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.test_iff_strategy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.test_iff_strategy

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.miss_or_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.miss_or_test

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.miss_or_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.miss_or_correct

/--
info: 'Cryptix.CertiAkita.LinkShapeCheck.failed_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkShapeCheck.failed_test
