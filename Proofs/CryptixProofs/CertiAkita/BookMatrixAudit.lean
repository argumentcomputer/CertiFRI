import CryptixProofs.CertiAkita.BookComplete

/-! Public SHAKE256 setup, terminal ring equations and digests. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.BookMatrix.centered : ℤ → Cryptix.CertiAkita.Fp128.F :=
fun x =>
  match x with
  | Int.ofNat n => Fin.ofNat Cryptix.CertiAkita.Fp128.q n
  | Int.negSucc n => -Fin.ofNat Cryptix.CertiAkita.Fp128.q (n + 1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookMatrix.centered

/--
info: def Cryptix.CertiAkita.BookMatrix.matrix : Vector Cryptix.CertiAkita.Fp128.F 65536 →
  Cryptix.CertiAkita.RingMatrix Cryptix.CertiAkita.Fp128.q 64 4 256 :=
fun s i j k => s.get ⟨(↑i * 256 + ↑j) * 64 + ↑k, Cryptix.CertiAkita.BookMatrix.matrix._proof_1 i j k⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookMatrix.matrix

/--
info: def Cryptix.CertiAkita.BookMatrix.columns : Vector ℤ 16384 →
  Fin 256 → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q 64 :=
fun z j k =>
  Cryptix.CertiAkita.BookMatrix.centered (z.get ⟨↑j * 64 + ↑k, Cryptix.CertiAkita.BookMatrix.columns._proof_2 j k⟩)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookMatrix.columns

/--
info: def Cryptix.CertiAkita.BookMatrix.product : Vector Cryptix.CertiAkita.Fp128.F 65536 →
  Vector ℤ 16384 → Array Cryptix.CertiAkita.Fp128.F :=
fun s z =>
  have rows :=
    Vector.ofFn fun i =>
      Cryptix.CertiAkita.Poly.Packed.row (Cryptix.CertiAkita.BookMatrix.matrix s i)
        (Cryptix.CertiAkita.BookMatrix.columns z);
  rows.flatten.toArray
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookMatrix.product

/--
info: def Cryptix.CertiAkita.BookMatrix.mul? : Array ℤ → Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun z =>
  if size : z.size = 16384 then
    if (z.all fun x => decide (-32768 ≤ x ∧ x ≤ 32767)) = true then
      Option.map (fun s => Cryptix.CertiAkita.BookMatrix.product s (Vector.mk z size))
        (Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed)
    else none
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookMatrix.mul?

/--
info: def Cryptix.CertiAkita.BookRing.poly : (d : ℕ) →
  Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q d :=
fun d x i => x.getD (↑i) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRing.poly

/--
info: def Cryptix.CertiAkita.BookRing.table : (d : ℕ) →
  (Fin d → Cryptix.CertiAkita.Fp128.F) → Array Cryptix.CertiAkita.Fp128.F :=
fun d f => Array.ofFn f
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRing.table

/--
info: def Cryptix.CertiAkita.BookRing.mul : ℕ →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F :=
fun d a b =>
  have z :=
    Cryptix.CertiAkita.Poly.Packed.encode (Cryptix.CertiAkita.BookRing.poly d a) *
      Cryptix.CertiAkita.Poly.Packed.encode (Cryptix.CertiAkita.BookRing.poly d b);
  Cryptix.CertiAkita.BookRing.table d (Cryptix.CertiAkita.Poly.Packed.residue Cryptix.CertiAkita.Fp128.q d z)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRing.mul

/--
info: def Cryptix.CertiAkita.BookRing.inv : ℕ → Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F :=
fun x x_1 =>
  Nat.brecOn (motive := fun x => Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F) x
    Cryptix.CertiAkita.BookRing.inv._f x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRing.inv

/--
info: def Cryptix.CertiAkita.BookRing.one : Array Cryptix.CertiAkita.Fp128.F :=
Cryptix.CertiAkita.BookRing.table 64 fun i => if ↑i = 0 then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRing.one

/--
info: def Cryptix.CertiAkita.BookRing.add : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F :=
fun x y => Cryptix.CertiAkita.BookRing.table 64 fun i => x.getD (↑i) 0 + y.getD (↑i) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRing.add

/--
info: def Cryptix.CertiAkita.BookRing.sub : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F :=
fun x y => Cryptix.CertiAkita.BookRing.table 64 fun i => x.getD (↑i) 0 - y.getD (↑i) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRing.sub

/--
info: def Cryptix.CertiAkita.BookRing.unit : Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Bool :=
fun c v => decide (c.size = 64 ∧ v.size = 64 ∧ Cryptix.CertiAkita.BookRing.mul 64 c v = Cryptix.CertiAkita.BookRing.one)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRing.unit

/--
info: def Cryptix.CertiAkita.BookRing.inverse? : Array Cryptix.CertiAkita.Fp128.F →
  Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun c => Option.filter (Cryptix.CertiAkita.BookRing.unit c) (some (Cryptix.CertiAkita.BookRing.inv 6 c))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRing.inverse?

/--
info: def Cryptix.CertiAkita.BookRing.solves : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Bool :=
fun c before target last =>
  decide (last.size = 64 ∧ Cryptix.CertiAkita.BookRing.add before (Cryptix.CertiAkita.BookRing.mul 64 c last) = target)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRing.solves

/--
info: def Cryptix.CertiAkita.BookRing.recover? : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun c inverse before target =>
  Option.filter (Cryptix.CertiAkita.BookRing.solves c before target)
    (some (Cryptix.CertiAkita.BookRing.mul 64 inverse (Cryptix.CertiAkita.BookRing.sub target before)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRing.recover?

/--
info: def Cryptix.CertiAkita.BookSetup.nSlices : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => max 1 p.slices
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.nSlices

/--
info: def Cryptix.CertiAkita.BookSetup.maxBlocks : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => (p.shape.blocks + Cryptix.CertiAkita.BookSetup.nSlices p - 1) / Cryptix.CertiAkita.BookSetup.nSlices p
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.maxBlocks

/--
info: def Cryptix.CertiAkita.BookSetup.ratio : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => p.shape.dimension / p.width
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.ratio

/--
info: def Cryptix.CertiAkita.BookSetup.aColumns : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => 2 ^ p.shape.positionBits * p.shape.innerDigits
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.aColumns

/--
info: def Cryptix.CertiAkita.BookSetup.bStride : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => p.innerRows * Cryptix.CertiAkita.BookSetup.ratio p * p.shape.openDigits
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.bStride

/--
info: def Cryptix.CertiAkita.BookSetup.bColumns : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => Cryptix.CertiAkita.BookSetup.maxBlocks p * Cryptix.CertiAkita.BookSetup.bStride p
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.bColumns

/--
info: def Cryptix.CertiAkita.BookSetup.dColumns : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => p.shape.blocks * p.shape.openDigits
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.dColumns

/--
info: def Cryptix.CertiAkita.BookSetup.aCount : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => p.innerRows * Cryptix.CertiAkita.BookSetup.aColumns p * p.shape.dimension
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.aCount

/--
info: def Cryptix.CertiAkita.BookSetup.bCount : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => p.rhs.cmRows * Cryptix.CertiAkita.BookSetup.bColumns p * p.width
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.bCount

/--
info: def Cryptix.CertiAkita.BookSetup.dCount : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => Cryptix.CertiAkita.BookSetup.dColumns p * p.width
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.dCount

/--
info: def Cryptix.CertiAkita.BookSetup.need : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p =>
  max (Cryptix.CertiAkita.BookSetup.aCount p)
    (max (Cryptix.CertiAkita.BookSetup.bCount p) (Cryptix.CertiAkita.BookSetup.dCount p))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.need

/--
info: def Cryptix.CertiAkita.BookSetup.size : Cryptix.CertiAkita.BookWire.Profile → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 => 22544384
  | Cryptix.CertiAkita.BookWire.Profile.nv30 => 11272192
  | Cryptix.CertiAkita.BookWire.Profile.nv28 => 4194304
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.size

/--
info: def Cryptix.CertiAkita.BookSetup.sizes : Cryptix.CertiAkita.BookWire.Profile → List ℕ :=
fun p =>
  List.map (fun i => (Option.map Cryptix.CertiAkita.BookSetup.need (Cryptix.CertiAkita.BookOracle.plan? p i)).getD 0)
    (List.range (Cryptix.CertiAkita.BookOracle.shapes p).size)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.sizes

/--
info: def Cryptix.CertiAkita.BookSetup.pageFrom? : ByteArray → ℕ → ℕ → Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun stream limit count =>
  have out := Array.mkEmpty limit;
  do
  let __s ←
    forIn [:count] out fun j __s =>
        have out := __s;
        match Cryptix.CertiAkita.Fp128.readScalar? stream (16 * j) with
        | some x =>
          have out := out.push x;
          if (out.size == limit) = true then pure (ForInStep.done out) else pure (ForInStep.yield out)
        | x => pure (ForInStep.yield out)
  have out : Array Cryptix.CertiAkita.Fp128.F := __s
  guard ((out.size == limit) = true)
  pure out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.pageFrom?

/--
info: def Cryptix.CertiAkita.BookSetup.page? : ℕ → Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun i =>
  Cryptix.CertiAkita.BookSetup.pageFrom?
    (Cryptix.Sha3.shake256 (Cryptix.CertiAkita.Fp128.pageInput Cryptix.CertiAkita.Fp128.seed i) (16 * (4096 + 64))) 4096
    (4096 + 64)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.page?

/--
info: def Cryptix.CertiAkita.BookSetup.derive? : Cryptix.CertiAkita.BookWire.Profile →
  Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun p =>
  have out := Array.mkEmpty (Cryptix.CertiAkita.BookSetup.size p);
  do
  let __s ←
    forIn [:Cryptix.CertiAkita.BookSetup.size p / 4096] out fun i __s =>
        have out := __s;
        do
        let xs ← Cryptix.CertiAkita.BookSetup.page? i
        have out : Array Cryptix.CertiAkita.Fp128.F := out ++ xs
        pure (ForInStep.yield out)
  have out : Array Cryptix.CertiAkita.Fp128.F := __s
  guard ((out.size == Cryptix.CertiAkita.BookSetup.size p) = true)
  pure out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.derive?

/--
info: def Cryptix.CertiAkita.BookSetup.small? : Array Cryptix.CertiAkita.Fp128.F →
  Option (Vector Cryptix.CertiAkita.Fp128.F 65536) :=
fun setup =>
  have prefixBytes := setup.extract 0 65536;
  if h : prefixBytes.size = 65536 then some (Vector.mk prefixBytes h) else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.small?

/--
info: def Cryptix.CertiAkita.BookTerminal.ring : Array Cryptix.CertiAkita.Fp128.F → ℕ → Array Cryptix.CertiAkita.Fp128.F :=
fun v i => v.extract (i * 64) (i * 64 + 64)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.ring

/--
info: def Cryptix.CertiAkita.BookTerminal.position : Array Cryptix.CertiAkita.Fp128.F →
  Array ℤ → Array Cryptix.CertiAkita.Fp128.F :=
fun point z =>
  have p := point.extract 6 14;
  have weights := Cryptix.CertiAkita.BookRing.table 256 fun i => Cryptix.CertiAkita.BookRhs.weight p ↑i;
  Cryptix.CertiAkita.BookRing.table 64 fun k =>
    Cryptix.CertiAkita.Poly.sum 256 fun i =>
      weights.getD i 0 * Cryptix.CertiAkita.BookMatrix.centered (z.getD (i * 64 + ↑k) 0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.position

/--
info: def Cryptix.CertiAkita.BookTerminal.trace : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun point es =>
  have low := point.extract 0 6;
  have high := point.extract 14 17;
  have inner := Cryptix.CertiAkita.BookRing.table 64 fun i => Cryptix.CertiAkita.BookRhs.weight low ↑i;
  Cryptix.CertiAkita.Poly.sum 6 fun i =>
    Cryptix.CertiAkita.BookRhs.weight high i *
      Cryptix.CertiAkita.Poly.sum 64 fun j => es.getD (i * 64 + j) 0 * inner.getD j 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.trace

/--
info: def Cryptix.CertiAkita.BookTerminal.digest : Array Cryptix.CertiAkita.Fp128.F → ByteArray :=
fun xs =>
  have tag := "akita-pcs/field-digest/v8".toUTF8;
  Cryptix.Sha3.sha3_256 (tag ++ Cryptix.CertiAkita.Fp128.le (32 - tag.size) 0 ++ Cryptix.CertiAkita.Book.encode xs)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.digest

/--
info: def Cryptix.CertiAkita.BookTerminal.partialSum : Array Cryptix.CertiAkita.BookSparse.Challenge →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → Array Cryptix.CertiAkita.Fp128.F :=
fun cs v width row =>
  List.foldl
    (fun acc i =>
      have c := (Option.map Cryptix.CertiAkita.BookSparse.Challenge.row cs[i]?).getD #[];
      Cryptix.CertiAkita.BookRing.add acc
        (Cryptix.CertiAkita.BookRing.mul 64 c (Cryptix.CertiAkita.BookTerminal.ring v (i * width + row))))
    (Array.replicate 64 0) (List.range 5)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.partialSum

/--
info: def Cryptix.CertiAkita.BookTerminal.solveRows? : Array Cryptix.CertiAkita.BookSparse.Challenge →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun cs t c inv az =>
  have out := #[];
  do
  let __s ←
    forIn [:4] out fun i __s =>
        have out := __s;
        do
        let row ←
          Cryptix.CertiAkita.BookRing.recover? c inv (Cryptix.CertiAkita.BookTerminal.partialSum cs t 4 i)
              (Cryptix.CertiAkita.BookTerminal.ring az i)
        have out : Array Cryptix.CertiAkita.Fp128.F := out ++ row
        pure (ForInStep.yield out)
  have out : Array Cryptix.CertiAkita.Fp128.F := __s
  pure out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.solveRows?

/--
info: structure Cryptix.CertiAkita.BookTerminal.Last : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookTerminal.Last.matrix : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookTerminal.Last.inverse : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookTerminal.Last.e : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookTerminal.Last.t : Array Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookTerminal.Last.mk (matrix inverse e t : Array Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.BookTerminal.Last
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.Last

/--
info: def Cryptix.CertiAkita.BookTerminal.shape : Cryptix.CertiAkita.Book.Terminal →
  Array Cryptix.CertiAkita.BookSparse.Challenge → Bool :=
fun v cs =>
  v.input.point.size == 17 && v.data.e.size == 320 && v.data.t.size == 1280 && v.data.z.size == 16384 && cs.size == 6 &&
    cs.all fun c => c.row.size == 64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.shape

/--
info: def Cryptix.CertiAkita.BookTerminal.reconstruct? : Cryptix.CertiAkita.Book.Terminal →
  Array Cryptix.CertiAkita.BookSparse.Challenge → Option Cryptix.CertiAkita.BookTerminal.Last :=
fun v cs => do
  guard (Cryptix.CertiAkita.BookTerminal.shape v cs = true)
  let c ← cs[5]?
  let inv ← Cryptix.CertiAkita.BookRing.inverse? c.row
  let e ←
    Cryptix.CertiAkita.BookRing.recover? c.row inv (Cryptix.CertiAkita.BookTerminal.partialSum cs v.data.e 1 0)
        (Cryptix.CertiAkita.BookTerminal.position v.input.point v.data.z)
  let matrix ← Cryptix.CertiAkita.BookMatrix.mul? v.data.z
  let t ← Cryptix.CertiAkita.BookTerminal.solveRows? cs v.data.t c.row inv matrix
  pure { matrix := matrix, inverse := inv, e := e, t := t }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.reconstruct?

/--
info: def Cryptix.CertiAkita.BookTerminal.authentic : Cryptix.CertiAkita.Book.Terminal →
  Cryptix.CertiAkita.BookTerminal.Last → Bool :=
fun v last =>
  decide
    (Cryptix.CertiAkita.BookTerminal.digest last.e = v.data.eDigest ∧
      Cryptix.CertiAkita.BookTerminal.digest last.t = v.data.tDigest ∧
        Cryptix.CertiAkita.BookTerminal.trace v.input.point (v.data.e ++ last.e) = v.input.value)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.authentic

/--
info: def Cryptix.CertiAkita.BookTerminal.checked? : Cryptix.CertiAkita.Book.Terminal →
  Array Cryptix.CertiAkita.BookSparse.Challenge → Option Cryptix.CertiAkita.BookTerminal.Last :=
fun v cs =>
  Option.filter (Cryptix.CertiAkita.BookTerminal.authentic v) (Cryptix.CertiAkita.BookTerminal.reconstruct? v cs)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.checked?

/--
info: def Cryptix.CertiAkita.BookTerminal.challenges? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Terminal → Option (Array Cryptix.CertiAkita.BookSparse.Challenge) :=
fun p t => Cryptix.CertiAkita.BookSparse.decodeLevel? p.nv (Cryptix.CertiAkita.Book.formats p).size t.tape
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.challenges?

/--
info: def Cryptix.CertiAkita.BookTerminal.verify? : Cryptix.CertiAkita.Book.Obligations →
  Option Cryptix.CertiAkita.BookTerminal.Last :=
fun o => do
  let cs ← Cryptix.CertiAkita.BookTerminal.challenges? o.profile o.terminal
  Cryptix.CertiAkita.BookTerminal.checked? o.terminal cs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.verify?

/--
info: def Cryptix.CertiAkita.BookMatrix.IsProduct : Vector Cryptix.CertiAkita.Fp128.F 65536 →
  Vector ℤ 16384 → Array Cryptix.CertiAkita.Fp128.F → Prop :=
fun s z out =>
  out.size = 256 ∧
    ∀ (i : Fin 4) (k : Fin 64),
      out[↑i * 64 + ↑k]? =
        some
          (Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.BookMatrix.matrix s)
            (Cryptix.CertiAkita.BookMatrix.columns z) i k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookMatrix.IsProduct

/--
info: def Cryptix.CertiAkita.BookMatrix.coefficient : Vector Cryptix.CertiAkita.Fp128.F 65536 →
  Vector ℤ 16384 → Fin 4 → Fin 64 → Cryptix.CertiAkita.BookSum.K :=
fun s z i k =>
  ∑ j,
    ∑ t,
      Cryptix.CertiAkita.Fp128.Ext.scalar
          (s.get ⟨(↑i * 256 + ↑j) * 64 + ↑t, Cryptix.CertiAkita.BookMatrix.coefficient._proof_3 i j t⟩) *
        if h : ↑t ≤ ↑k then ↑(z.get ⟨↑j * 64 + (↑k - ↑t), Cryptix.CertiAkita.BookMatrix.coefficient._proof_4 k j t h⟩)
        else -↑(z.get ⟨↑j * 64 + (64 + ↑k - ↑t), Cryptix.CertiAkita.BookMatrix.coefficient._proof_5 k j t h⟩)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookMatrix.coefficient

/--
info: structure Cryptix.CertiAkita.BookSetup.Receipt (p : Cryptix.CertiAkita.BookWire.Profile)
  (out : Array Cryptix.CertiAkita.Fp128.F) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.BookSetup.Receipt.length : out.size = Cryptix.CertiAkita.BookSetup.size p
  Cryptix.CertiAkita.BookSetup.Receipt.bounds : ∀ i < Cryptix.CertiAkita.BookSetup.pages p,
      Cryptix.CertiAkita.BookSetup.rejections i ≤ 64
  Cryptix.CertiAkita.BookSetup.Receipt.ordered : out.toList =
      List.flatMap Cryptix.CertiAkita.BookSetup.words (List.range (Cryptix.CertiAkita.BookSetup.pages p))
  Cryptix.CertiAkita.BookSetup.Receipt.page : ∀ i < Cryptix.CertiAkita.BookSetup.pages p,
      (out.extract (i * 4096) (i * 4096 + 4096)).toList = Cryptix.CertiAkita.BookSetup.words i
  Cryptix.CertiAkita.BookSetup.Receipt.fits : ∀ (i : ℕ) (plan : Cryptix.CertiAkita.BookOracle.Plan),
      Cryptix.CertiAkita.BookOracle.plan? p i = some plan →
        Cryptix.CertiAkita.BookSetup.need plan ≤ out.size ∧ Cryptix.CertiAkita.BookSetup.need plan % plan.width = 0
  Cryptix.CertiAkita.BookSetup.Receipt.terminal : ∃ s,
      Cryptix.CertiAkita.BookSetup.small? out = some s ∧
        out.extract 0 65536 = s.toArray ∧ s.toArray.toList = Cryptix.CertiAkita.BookSetup.fields 16
constructor:
  Cryptix.CertiAkita.BookSetup.Receipt.mk {p : Cryptix.CertiAkita.BookWire.Profile}
    {out : Array Cryptix.CertiAkita.Fp128.F} (length : out.size = Cryptix.CertiAkita.BookSetup.size p)
    (bounds : ∀ i < Cryptix.CertiAkita.BookSetup.pages p, Cryptix.CertiAkita.BookSetup.rejections i ≤ 64)
    (ordered :
      out.toList = List.flatMap Cryptix.CertiAkita.BookSetup.words (List.range (Cryptix.CertiAkita.BookSetup.pages p)))
    (page :
      ∀ i < Cryptix.CertiAkita.BookSetup.pages p,
        (out.extract (i * 4096) (i * 4096 + 4096)).toList = Cryptix.CertiAkita.BookSetup.words i)
    (fits :
      ∀ (i : ℕ) (plan : Cryptix.CertiAkita.BookOracle.Plan),
        Cryptix.CertiAkita.BookOracle.plan? p i = some plan →
          Cryptix.CertiAkita.BookSetup.need plan ≤ out.size ∧ Cryptix.CertiAkita.BookSetup.need plan % plan.width = 0)
    (terminal :
      ∃ s,
        Cryptix.CertiAkita.BookSetup.small? out = some s ∧
          out.extract 0 65536 = s.toArray ∧ s.toArray.toList = Cryptix.CertiAkita.BookSetup.fields 16) :
    Cryptix.CertiAkita.BookSetup.Receipt p out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.Receipt

/--
info: def Cryptix.CertiAkita.BookSetup.rejections : ℕ → ℕ :=
fun i =>
  List.countP (fun j => decide ¬(Cryptix.CertiAkita.BookSetup.candidate i j).isSome = true) (List.range (4096 + 64))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.rejections

/--
info: def Cryptix.CertiAkita.BookSetup.pages : Cryptix.CertiAkita.BookWire.Profile → ℕ :=
fun p => Cryptix.CertiAkita.BookSetup.size p / 4096
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.pages

/--
info: def Cryptix.CertiAkita.BookSetup.Ready : ℕ → Prop :=
fun n => ∀ i < n, Cryptix.CertiAkita.BookSetup.Full i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.Ready

/--
info: def Cryptix.CertiAkita.BookSetup.fields : ℕ → List Cryptix.CertiAkita.Fp128.F :=
fun n => List.flatMap Cryptix.CertiAkita.BookSetup.words (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.fields

/--
info: def Cryptix.CertiAkita.BookSetup.stream : ℕ → ByteArray :=
fun i => Cryptix.Sha3.shake256 (Cryptix.CertiAkita.Fp128.pageInput Cryptix.CertiAkita.Fp128.seed i) (16 * (4096 + 64))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.stream

/--
info: def Cryptix.CertiAkita.BookSetup.candidate : ℕ → ℕ → Option Cryptix.CertiAkita.Fp128.F :=
fun i j => Cryptix.CertiAkita.Fp128.readScalar? (Cryptix.CertiAkita.BookSetup.stream i) (16 * j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.candidate

/--
info: def Cryptix.CertiAkita.BookSetup.accepted : ℕ → List Cryptix.CertiAkita.Fp128.F :=
fun i => List.filterMap (Cryptix.CertiAkita.BookSetup.candidate i) (List.range (4096 + 64))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.accepted

/--
info: def Cryptix.CertiAkita.BookSetup.words : ℕ → List Cryptix.CertiAkita.Fp128.F :=
fun i => List.take 4096 (Cryptix.CertiAkita.BookSetup.accepted i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.words

/--
info: def Cryptix.CertiAkita.BookSetup.Full : ℕ → Prop :=
fun i => 4096 ≤ (Cryptix.CertiAkita.BookSetup.accepted i).length
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.Full

/--
info: def Cryptix.CertiAkita.BookSetup.finish? : ℕ →
  Option (Array Cryptix.CertiAkita.Fp128.F) → Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun n c => do
  let out ← c
  guard ((out.size == n) = true)
  pure out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.finish?

/--
info: def Cryptix.CertiAkita.BookSetup.fresh : (ℕ → Option Cryptix.CertiAkita.Fp128.F) →
  ℕ → ℕ → Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun read limit count => forIn [:count] (Array.mkEmpty limit) (Cryptix.CertiAkita.BookSetup.freshStep✝ read limit)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.fresh

/--
info: def Cryptix.CertiAkita.BookSetup.counted : (ℕ → Option Cryptix.CertiAkita.Fp128.F) →
  ℕ → ℕ → Array Cryptix.CertiAkita.Fp128.F → Option (Array Cryptix.CertiAkita.Fp128.F × ℕ) :=
fun read limit count out => forIn [:count] (out, 0) (Cryptix.CertiAkita.BookSetup.countedStep✝ read limit)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSetup.counted

/--
info: structure Cryptix.CertiAkita.BookTerminal.Draw (t : Cryptix.CertiAkita.Book.Terminal)
  (cs : Array Cryptix.CertiAkita.BookSparse.Challenge) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.BookTerminal.Draw.tape : t.tape.size = 5360
  Cryptix.CertiAkita.BookTerminal.Draw.count : cs.size = 6
  Cryptix.CertiAkita.BookTerminal.Draw.ordered : cs =
      (List.take 6
          (Cryptix.CertiAkita.BookSparse.survivors
            (fun i => Cryptix.CertiAkita.BookSparse.accept131? (Cryptix.CertiAkita.BookSparse.slot131 t.tape i)) 327
            0)).toArray
  Cryptix.CertiAkita.BookTerminal.Draw.valid : ∀ c ∈ cs,
      c.Valid Cryptix.CertiAkita.BookSparse.selective ∧
        (∀ k < 32,
            Cryptix.CertiAkita.BookSparse.Norm.upper (Array.map Cryptix.CertiAkita.BookSparse.Challenge.signed c.row)
                k ≤
              Cryptix.CertiAkita.BookSparse.Norm.limit) ∧
          ∃ i < 327,
            Cryptix.CertiAkita.BookSparse.slot131 t.tape i / 2 ^ 42 < Cryptix.CertiAkita.BookSparse.Mixed.rankSpace 11 ∧
              Cryptix.CertiAkita.BookSparse.candidate131 (Cryptix.CertiAkita.BookSparse.slot131 t.tape i) = c
constructor:
  Cryptix.CertiAkita.BookTerminal.Draw.mk {t : Cryptix.CertiAkita.Book.Terminal}
    {cs : Array Cryptix.CertiAkita.BookSparse.Challenge} (tape : t.tape.size = 5360) (count : cs.size = 6)
    (ordered :
      cs =
        (List.take 6
            (Cryptix.CertiAkita.BookSparse.survivors
              (fun i => Cryptix.CertiAkita.BookSparse.accept131? (Cryptix.CertiAkita.BookSparse.slot131 t.tape i)) 327
              0)).toArray)
    (valid :
      ∀ c ∈ cs,
        c.Valid Cryptix.CertiAkita.BookSparse.selective ∧
          (∀ k < 32,
              Cryptix.CertiAkita.BookSparse.Norm.upper (Array.map Cryptix.CertiAkita.BookSparse.Challenge.signed c.row)
                  k ≤
                Cryptix.CertiAkita.BookSparse.Norm.limit) ∧
            ∃ i < 327,
              Cryptix.CertiAkita.BookSparse.slot131 t.tape i / 2 ^ 42 <
                  Cryptix.CertiAkita.BookSparse.Mixed.rankSpace 11 ∧
                Cryptix.CertiAkita.BookSparse.candidate131 (Cryptix.CertiAkita.BookSparse.slot131 t.tape i) = c) :
    Cryptix.CertiAkita.BookTerminal.Draw t cs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.Draw

/--
info: structure Cryptix.CertiAkita.BookTerminal.Wire (f : Cryptix.CertiAkita.WideAir.Frame)
  (o : Cryptix.CertiAkita.Book.Obligations) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.BookTerminal.Wire.profile : f.nv = o.profile.nv
  Cryptix.CertiAkita.BookTerminal.Wire.parsed : Cryptix.CertiAkita.BookWire.Valid
      (Cryptix.CertiAkita.BookWire.sites o.profile) f.proof o.frame
  Cryptix.CertiAkita.BookTerminal.Wire.terminal : Cryptix.CertiAkita.BookWire.TerminalSpec o.frame o.terminal.data
  Cryptix.CertiAkita.BookTerminal.Wire.carry : o.terminal.input.cm = o.terminal.data.t
  Cryptix.CertiAkita.BookTerminal.Wire.previous : ∃ e,
      o.equations.getLast? = some e ∧ e.stage.digest = some o.terminal.data.tDigest
  Cryptix.CertiAkita.BookTerminal.Wire.norm : Cryptix.CertiAkita.Rice.normSq o.terminal.data.z ≤ 1668080247
constructor:
  Cryptix.CertiAkita.BookTerminal.Wire.mk {f : Cryptix.CertiAkita.WideAir.Frame}
    {o : Cryptix.CertiAkita.Book.Obligations} (profile : f.nv = o.profile.nv)
    (parsed : Cryptix.CertiAkita.BookWire.Valid (Cryptix.CertiAkita.BookWire.sites o.profile) f.proof o.frame)
    (terminal : Cryptix.CertiAkita.BookWire.TerminalSpec o.frame o.terminal.data)
    (carry : o.terminal.input.cm = o.terminal.data.t)
    (previous : ∃ e, o.equations.getLast? = some e ∧ e.stage.digest = some o.terminal.data.tDigest)
    (norm : Cryptix.CertiAkita.Rice.normSq o.terminal.data.z ≤ 1668080247) : Cryptix.CertiAkita.BookTerminal.Wire f o
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.Wire

/--
info: def Cryptix.CertiAkita.BookTerminal.ringSum : Array Cryptix.CertiAkita.BookSparse.Challenge →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → Fin 64 → Cryptix.CertiAkita.BookSum.K :=
fun cs v width row k =>
  ∑ i, Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookTerminal.term cs v width row (↑i) k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.ringSum

/--
info: def Cryptix.CertiAkita.BookTerminal.positionValue : Array Cryptix.CertiAkita.Fp128.F →
  Vector ℤ 16384 → Fin 64 → Cryptix.CertiAkita.BookSum.K :=
fun point z k =>
  ∑ i,
    Cryptix.CertiAkita.BookRhs.basis (point.extract 6 14) ↑i *
      ↑(z.get ⟨↑i * 64 + ↑k, Cryptix.CertiAkita.BookTerminal.positionValue._proof_2 k i⟩)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.positionValue

/--
info: def Cryptix.CertiAkita.BookTerminal.traceValue : Array Cryptix.CertiAkita.Fp128.F →
  Vector Cryptix.CertiAkita.Fp128.F 384 → Cryptix.CertiAkita.BookSum.K :=
fun point es =>
  ∑ i,
    Cryptix.CertiAkita.BookRhs.basis (point.extract 14 17) ↑i *
      ∑ j,
        Cryptix.CertiAkita.Fp128.Ext.scalar
            (es.get ⟨↑i * 64 + ↑j, Cryptix.CertiAkita.BookTerminal.traceValue._proof_2 i j⟩) *
          Cryptix.CertiAkita.BookRhs.basis (point.extract 0 6) ↑j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.traceValue

/--
info: def Cryptix.CertiAkita.BookTerminal.challenge : Array Cryptix.CertiAkita.BookSparse.Challenge →
  ℕ → Array Cryptix.CertiAkita.Fp128.F :=
fun cs i => (Option.map Cryptix.CertiAkita.BookSparse.Challenge.row cs[i]?).getD #[]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.challenge

/--
info: def Cryptix.CertiAkita.BookTerminal.term : Array Cryptix.CertiAkita.BookSparse.Challenge →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → ℕ → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q 64 :=
fun cs v width row i =>
  (Cryptix.CertiAkita.BookRing.poly 64 (Cryptix.CertiAkita.BookTerminal.challenge cs i)).mul
    (Cryptix.CertiAkita.BookRing.poly 64 (Cryptix.CertiAkita.BookTerminal.ring v (i * width + row)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.term

/--
info: def Cryptix.CertiAkita.BookTerminal.folded : Array Cryptix.CertiAkita.BookSparse.Challenge →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q 64 :=
fun cs v width row k => Cryptix.CertiAkita.Poly.sum 6 fun i => Cryptix.CertiAkita.BookTerminal.term cs v width row i k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.folded

/--
info: structure Cryptix.CertiAkita.BookTerminal.Receipt (v : Cryptix.CertiAkita.Book.Terminal)
  (cs : Array Cryptix.CertiAkita.BookSparse.Challenge) (last : Cryptix.CertiAkita.BookTerminal.Last) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.BookTerminal.Receipt.point : v.input.point.size = 17
  Cryptix.CertiAkita.BookTerminal.Receipt.sentE : v.data.e.size = 320
  Cryptix.CertiAkita.BookTerminal.Receipt.sentT : v.data.t.size = 1280
  Cryptix.CertiAkita.BookTerminal.Receipt.zSize : v.data.z.size = 16384
  Cryptix.CertiAkita.BookTerminal.Receipt.signed : ∀ x ∈ v.data.z, -32768 ≤ x ∧ x ≤ 32767
  Cryptix.CertiAkita.BookTerminal.Receipt.count : cs.size = 6
  Cryptix.CertiAkita.BookTerminal.Receipt.rows : ∀ c ∈ cs, c.row.size = 64
  Cryptix.CertiAkita.BookTerminal.Receipt.eSize : last.e.size = 64
  Cryptix.CertiAkita.BookTerminal.Receipt.tSize : last.t.size = 256
  Cryptix.CertiAkita.BookTerminal.Receipt.inverse : last.inverse.size = 64 ∧
      (Cryptix.CertiAkita.BookRing.poly 64 (Cryptix.CertiAkita.BookTerminal.challenge cs 5)).mul
          (Cryptix.CertiAkita.BookRing.poly 64 last.inverse) =
        Cryptix.CertiAkita.Poly.one
  Cryptix.CertiAkita.BookTerminal.Receipt.image : Cryptix.CertiAkita.BookMatrix.mul? v.data.z = some last.matrix
  Cryptix.CertiAkita.BookTerminal.Receipt.evaluation : Cryptix.CertiAkita.BookTerminal.folded cs (v.data.e ++ last.e) 1
        0 =
      Cryptix.CertiAkita.BookRing.poly 64 (Cryptix.CertiAkita.BookTerminal.position v.input.point v.data.z)
  Cryptix.CertiAkita.BookTerminal.Receipt.matrix : ∀ (i : Fin 4),
      Cryptix.CertiAkita.BookTerminal.folded cs (v.data.t ++ last.t) 4 ↑i =
        Cryptix.CertiAkita.BookRing.poly 64 (Cryptix.CertiAkita.BookTerminal.ring last.matrix ↑i)
  Cryptix.CertiAkita.BookTerminal.Receipt.eDigest : Cryptix.CertiAkita.BookTerminal.digest last.e = v.data.eDigest
  Cryptix.CertiAkita.BookTerminal.Receipt.tDigest : Cryptix.CertiAkita.BookTerminal.digest last.t = v.data.tDigest
  Cryptix.CertiAkita.BookTerminal.Receipt.opening : Cryptix.CertiAkita.BookTerminal.trace v.input.point
        (v.data.e ++ last.e) =
      v.input.value
constructor:
  Cryptix.CertiAkita.BookTerminal.Receipt.mk {v : Cryptix.CertiAkita.Book.Terminal}
    {cs : Array Cryptix.CertiAkita.BookSparse.Challenge} {last : Cryptix.CertiAkita.BookTerminal.Last}
    (point : v.input.point.size = 17) (sentE : v.data.e.size = 320) (sentT : v.data.t.size = 1280)
    (zSize : v.data.z.size = 16384) (signed : ∀ x ∈ v.data.z, -32768 ≤ x ∧ x ≤ 32767) (count : cs.size = 6)
    (rows : ∀ c ∈ cs, c.row.size = 64) (eSize : last.e.size = 64) (tSize : last.t.size = 256)
    (inverse :
      last.inverse.size = 64 ∧
        (Cryptix.CertiAkita.BookRing.poly 64 (Cryptix.CertiAkita.BookTerminal.challenge cs 5)).mul
            (Cryptix.CertiAkita.BookRing.poly 64 last.inverse) =
          Cryptix.CertiAkita.Poly.one)
    (image : Cryptix.CertiAkita.BookMatrix.mul? v.data.z = some last.matrix)
    (evaluation :
      Cryptix.CertiAkita.BookTerminal.folded cs (v.data.e ++ last.e) 1 0 =
        Cryptix.CertiAkita.BookRing.poly 64 (Cryptix.CertiAkita.BookTerminal.position v.input.point v.data.z))
    (matrix :
      ∀ (i : Fin 4),
        Cryptix.CertiAkita.BookTerminal.folded cs (v.data.t ++ last.t) 4 ↑i =
          Cryptix.CertiAkita.BookRing.poly 64 (Cryptix.CertiAkita.BookTerminal.ring last.matrix ↑i))
    (eDigest : Cryptix.CertiAkita.BookTerminal.digest last.e = v.data.eDigest)
    (tDigest : Cryptix.CertiAkita.BookTerminal.digest last.t = v.data.tDigest)
    (opening : Cryptix.CertiAkita.BookTerminal.trace v.input.point (v.data.e ++ last.e) = v.input.value) :
    Cryptix.CertiAkita.BookTerminal.Receipt v cs last
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookTerminal.Receipt

/--
info: Cryptix.CertiAkita.BookRing.mul_eq : ∀ (d : ℕ) (a b : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookRing.mul d a b =
    Array.ofFn ((Cryptix.CertiAkita.BookRing.poly d a).mul (Cryptix.CertiAkita.BookRing.poly d b))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRing.mul_eq

/--
info: @Cryptix.CertiAkita.BookRing.inverse_spec : ∀ {c v : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookRing.inverse? c = some v →
    c.size = 64 ∧
      v.size = 64 ∧
        Array.ofFn ((Cryptix.CertiAkita.BookRing.poly 64 c).mul (Cryptix.CertiAkita.BookRing.poly 64 v)) =
          Cryptix.CertiAkita.BookRing.one
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRing.inverse_spec

/--
info: @Cryptix.CertiAkita.BookRing.recover_spec : ∀ {c v before target last : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookRing.recover? c v before target = some last →
    last.size = 64 ∧
      Cryptix.CertiAkita.BookRing.add before
          (Array.ofFn ((Cryptix.CertiAkita.BookRing.poly 64 c).mul (Cryptix.CertiAkita.BookRing.poly 64 last))) =
        target
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRing.recover_spec

/--
info: @Cryptix.CertiAkita.BookSetup.page_ok : ∀ {i : ℕ} {xs : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSetup.page? i = some xs → xs.size = 4096
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.page_ok

/--
info: Cryptix.CertiAkita.BookTerminal.checked_iff : ∀ (v : Cryptix.CertiAkita.Book.Terminal)
  (cs : Array Cryptix.CertiAkita.BookSparse.Challenge) (last : Cryptix.CertiAkita.BookTerminal.Last),
  Cryptix.CertiAkita.BookTerminal.checked? v cs = some last ↔
    Cryptix.CertiAkita.BookTerminal.reconstruct? v cs = some last ∧
      Cryptix.CertiAkita.BookTerminal.digest last.e = v.data.eDigest ∧
        Cryptix.CertiAkita.BookTerminal.digest last.t = v.data.tDigest ∧
          Cryptix.CertiAkita.BookTerminal.trace v.input.point (v.data.e ++ last.e) = v.input.value
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.checked_iff

/--
info: Cryptix.CertiAkita.BookMatrix.matrix_eq : ∀ (s : Vector Cryptix.CertiAkita.Fp128.F 65536),
  Cryptix.CertiAkita.BookMatrix.matrix s =
    Cryptix.CertiAkita.Poly.setupMatrix (Cryptix.CertiAkita.Poly.read s.get) 64 4 256
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookMatrix.matrix_eq

/--
info: Cryptix.CertiAkita.BookMatrix.product_size : ∀ (s : Vector Cryptix.CertiAkita.Fp128.F 65536) (z : Vector ℤ 16384),
  (Cryptix.CertiAkita.BookMatrix.product s z).size = 256
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookMatrix.product_size

/--
info: Cryptix.CertiAkita.BookMatrix.product_at : ∀ (s : Vector Cryptix.CertiAkita.Fp128.F 65536) (z : Vector ℤ 16384)
  (i : Fin 4) (k : Fin 64),
  (Cryptix.CertiAkita.BookMatrix.product s z)[↑i * 64 + ↑k]? =
    some
      (Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.BookMatrix.matrix s) (Cryptix.CertiAkita.BookMatrix.columns z)
        i k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookMatrix.product_at

/--
info: Cryptix.CertiAkita.BookMatrix.product_iff : ∀ (s : Vector Cryptix.CertiAkita.Fp128.F 65536) (z : Vector ℤ 16384)
  (out : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookMatrix.product s z = out ↔ Cryptix.CertiAkita.BookMatrix.IsProduct s z out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookMatrix.product_iff

/--
info: @Cryptix.CertiAkita.BookMatrix.IsProduct.row : ∀ {s : Vector Cryptix.CertiAkita.Fp128.F 65536} {z : Vector ℤ 16384}
  {out : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookMatrix.IsProduct s z out →
    ∀ (i : Fin 4),
      out.extract (↑i * 64) (↑i * 64 + 64) =
        Array.ofFn
          (Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.BookMatrix.matrix s)
            (Cryptix.CertiAkita.BookMatrix.columns z) i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookMatrix.IsProduct.row

/--
info: Cryptix.CertiAkita.BookMatrix.mul?_iff : ∀ (z : Array ℤ) (out : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookMatrix.mul? z = some out ↔
    ∃ (size : z.size = 16384),
      (∀ x ∈ z, -32768 ≤ x ∧ x ≤ 32767) ∧
        ∃ s,
          Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
            Cryptix.CertiAkita.BookMatrix.IsProduct s (Vector.mk z size) out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookMatrix.mul?_iff

/--
info: @Cryptix.CertiAkita.BookMatrix.terminal_product : ∀ {f : Cryptix.CertiAkita.Fp128.Wire.Framed}
  {v : Cryptix.CertiAkita.BookWire.Terminal} (h : Cryptix.CertiAkita.BookWire.TerminalSpec f v)
  (s : Vector Cryptix.CertiAkita.Fp128.F 65536),
  Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s →
    Cryptix.CertiAkita.BookMatrix.mul? v.z =
      some
        (Cryptix.CertiAkita.BookMatrix.product s
          (Vector.mk v.z (Cryptix.CertiAkita.BookWire.TerminalSpec.dimensions h).left))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookMatrix.terminal_product

/--
info: Cryptix.CertiAkita.BookMatrix.centered_eq : ∀ (x : ℤ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookMatrix.centered x) = ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookMatrix.centered_eq

/--
info: Cryptix.CertiAkita.BookMatrix.negacyclic : ∀ (x y : Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q 64) (k : Fin 64),
  Cryptix.CertiAkita.Fp128.Ext.scalar (x.mul y k) =
    ∑ t,
      Cryptix.CertiAkita.Fp128.Ext.scalar (x t) *
        if h : ↑t ≤ ↑k then
          Cryptix.CertiAkita.Fp128.Ext.scalar
            (y ⟨↑k - ↑t, Decidable.byContradiction fun a => Cryptix.CertiAkita.BookMatrix.negacyclic._proof_1 k t h a⟩)
        else
          -Cryptix.CertiAkita.Fp128.Ext.scalar
              (y
                ⟨64 + ↑k - ↑t,
                  Decidable.byContradiction fun a => Cryptix.CertiAkita.BookMatrix.negacyclic._proof_2 k t h a⟩)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookMatrix.negacyclic

/--
info: Cryptix.CertiAkita.BookMatrix.action_eq : ∀ (s : Vector Cryptix.CertiAkita.Fp128.F 65536) (z : Vector ℤ 16384)
  (i : Fin 4) (k : Fin 64),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.BookMatrix.matrix s) (Cryptix.CertiAkita.BookMatrix.columns z)
        i k) =
    Cryptix.CertiAkita.BookMatrix.coefficient s z i k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookMatrix.action_eq

/--
info: @Cryptix.CertiAkita.BookMatrix.mul?_correct : ∀ {z : Array ℤ} {out : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookMatrix.mul? z = some out →
    ∃ (size : z.size = 16384),
      ∃ s,
        Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
          out.size = 256 ∧
            ∀ (i : Fin 4) (k : Fin 64),
              Option.map Cryptix.CertiAkita.Fp128.Ext.scalar out[↑i * 64 + ↑k]? =
                some (Cryptix.CertiAkita.BookMatrix.coefficient s (Vector.mk z size) i k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookMatrix.mul?_correct

/--
info: @Cryptix.CertiAkita.BookSetup.capacity : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {plan : Cryptix.CertiAkita.BookOracle.Plan},
  Cryptix.CertiAkita.BookOracle.plan? p i = some plan →
    Cryptix.CertiAkita.BookSetup.need plan ≤ Cryptix.CertiAkita.BookSetup.size p ∧
      Cryptix.CertiAkita.BookSetup.need plan % plan.width = 0 ∧
        (i = 0 → Cryptix.CertiAkita.BookSetup.need plan = Cryptix.CertiAkita.BookSetup.size p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.capacity

/--
info: Cryptix.CertiAkita.BookSetup.derive_exhausted : ∀ (p : Cryptix.CertiAkita.BookWire.Profile),
  Cryptix.CertiAkita.BookSetup.derive? p = none ↔
    ∃ i < Cryptix.CertiAkita.BookSetup.pages p, 64 < Cryptix.CertiAkita.BookSetup.rejections i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.derive_exhausted

/--
info: @Cryptix.CertiAkita.BookSetup.derive_receipt : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {out : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSetup.derive? p = some out → Cryptix.CertiAkita.BookSetup.Receipt p out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.derive_receipt

/--
info: Cryptix.CertiAkita.BookSetup.receipt_iff : ∀ (p : Cryptix.CertiAkita.BookWire.Profile)
  (out : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSetup.derive? p = some out ↔ Cryptix.CertiAkita.BookSetup.Receipt p out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.receipt_iff

/--
info: @Cryptix.CertiAkita.BookSetup.profile_prefix : ∀ {short long : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSetup.derive? Cryptix.CertiAkita.BookWire.Profile.nv28 = some short →
    Cryptix.CertiAkita.BookSetup.derive? Cryptix.CertiAkita.BookWire.Profile.nv30 = some long →
      long.extract 0 short.size = short
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.profile_prefix

/--
info: Cryptix.CertiAkita.BookSetup.shake_length : ∀ (bs : ByteArray) (n : ℕ), (Cryptix.Sha3.shake256 bs n).size = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.shake_length

/--
info: Cryptix.CertiAkita.BookSetup.stream_size : ∀ (i : ℕ), (Cryptix.CertiAkita.BookSetup.stream i).size = 16 * (4096 + 64)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.stream_size

/--
info: Cryptix.CertiAkita.BookSetup.window_size : ∀ (i j : ℕ),
  j < 4096 + 64 → ((Cryptix.CertiAkita.BookSetup.stream i).extract (16 * j) (16 * j + 16)).size = 16
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.window_size

/--
info: Cryptix.CertiAkita.BookSetup.full_iff : ∀ (i : ℕ),
  Cryptix.CertiAkita.BookSetup.Full i ↔ Cryptix.CertiAkita.BookSetup.rejections i ≤ 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.full_iff

/--
info: Cryptix.CertiAkita.BookSetup.page_exhausted : ∀ (i : ℕ),
  Cryptix.CertiAkita.BookSetup.page? i = none ↔ 64 < Cryptix.CertiAkita.BookSetup.rejections i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.page_exhausted

/--
info: Cryptix.CertiAkita.BookSetup.aligned : ∀ (p : Cryptix.CertiAkita.BookWire.Profile),
  Cryptix.CertiAkita.BookSetup.pages p * 4096 = Cryptix.CertiAkita.BookSetup.size p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.aligned

/--
info: Cryptix.CertiAkita.BookSetup.enough : ∀ (p : Cryptix.CertiAkita.BookWire.Profile),
  16 ≤ Cryptix.CertiAkita.BookSetup.pages p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.enough

/--
info: @Cryptix.CertiAkita.BookSetup.Ready.mono : ∀ {n m : ℕ},
  Cryptix.CertiAkita.BookSetup.Ready n → m ≤ n → Cryptix.CertiAkita.BookSetup.Ready m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.Ready.mono

/--
info: @Cryptix.CertiAkita.BookSetup.fields_length : ∀ {n : ℕ},
  Cryptix.CertiAkita.BookSetup.Ready n → (Cryptix.CertiAkita.BookSetup.fields n).length = n * 4096
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.fields_length

/--
info: @Cryptix.CertiAkita.BookSetup.fields_take : ∀ {n m : ℕ},
  Cryptix.CertiAkita.BookSetup.Ready n →
    m ≤ n → List.take (m * 4096) (Cryptix.CertiAkita.BookSetup.fields n) = Cryptix.CertiAkita.BookSetup.fields m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.fields_take

/--
info: @Cryptix.CertiAkita.BookSetup.fields_page : ∀ {n i : ℕ},
  Cryptix.CertiAkita.BookSetup.Ready n →
    i < n →
      List.take 4096 (List.drop (i * 4096) (Cryptix.CertiAkita.BookSetup.fields n)) =
        Cryptix.CertiAkita.BookSetup.words i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.fields_page

/--
info: Cryptix.CertiAkita.BookSetup.derive_iff : ∀ (p : Cryptix.CertiAkita.BookWire.Profile)
  (out : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSetup.derive? p = some out ↔
    Cryptix.CertiAkita.BookSetup.Ready (Cryptix.CertiAkita.BookSetup.pages p) ∧
      out.toList = Cryptix.CertiAkita.BookSetup.fields (Cryptix.CertiAkita.BookSetup.pages p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.derive_iff

/--
info: @Cryptix.CertiAkita.BookSetup.derive_size : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {out : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSetup.derive? p = some out → out.size = Cryptix.CertiAkita.BookSetup.size p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.derive_size

/--
info: @Cryptix.CertiAkita.BookSetup.derive_page : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {out : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSetup.derive? p = some out →
    ∀ {i : ℕ},
      i < Cryptix.CertiAkita.BookSetup.pages p →
        Cryptix.CertiAkita.BookSetup.page? i = some (out.extract (i * 4096) (i * 4096 + 4096))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.derive_page

/--
info: Cryptix.CertiAkita.BookSetup.candidate_iff : ∀ (i j : ℕ) (x : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSetup.candidate i j = some x ↔
    (Cryptix.CertiAkita.BookSetup.stream i).extract (16 * j) (16 * j + 16) = Cryptix.CertiAkita.Fp128.le 16 ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.candidate_iff

/--
info: Cryptix.CertiAkita.BookSetup.reject_iff : ∀ (i j : ℕ),
  Cryptix.CertiAkita.BookSetup.candidate i j = none ↔
    ∀ (x : Cryptix.CertiAkita.Fp128.F),
      (Cryptix.CertiAkita.BookSetup.stream i).extract (16 * j) (16 * j + 16) ≠ Cryptix.CertiAkita.Fp128.le 16 ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.reject_iff

/--
info: Cryptix.CertiAkita.BookSetup.words_length_iff : ∀ (i : ℕ),
  (Cryptix.CertiAkita.BookSetup.words i).length = 4096 ↔ Cryptix.CertiAkita.BookSetup.Full i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.words_length_iff

/--
info: Cryptix.CertiAkita.BookSetup.finish_iff : ∀ (n : ℕ) (c : Option (Array Cryptix.CertiAkita.Fp128.F))
  (xs : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSetup.finish? n c = some xs ↔ c = some xs ∧ xs.size = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.finish_iff

/--
info: Cryptix.CertiAkita.BookSetup.counted_page : ∀ (i : ℕ) (out : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSetup.counted (Cryptix.CertiAkita.BookSetup.candidate i) 4096 (4096 + 64) out =
    some (out ++ (Cryptix.CertiAkita.BookSetup.words i).toArray, (Cryptix.CertiAkita.BookSetup.words i).length)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.counted_page

/--
info: Cryptix.CertiAkita.BookSetup.page_iff : ∀ (i : ℕ) (xs : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSetup.page? i = some xs ↔
    Cryptix.CertiAkita.BookSetup.Full i ∧ xs.toList = Cryptix.CertiAkita.BookSetup.words i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.page_iff

/--
info: Cryptix.CertiAkita.BookSetup.page_none_iff : ∀ (i : ℕ),
  Cryptix.CertiAkita.BookSetup.page? i = none ↔ (Cryptix.CertiAkita.BookSetup.accepted i).length < 4096
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.page_none_iff

/--
info: @Cryptix.CertiAkita.BookSetup.range_loop : ∀ {A : Type} (n : ℕ) (init : A) (step : ℕ → A → Option (ForInStep A)),
  forIn [:n] init step = forIn (List.range n) init step
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.range_loop

/--
info: Cryptix.CertiAkita.BookSetup.fresh_loop : ∀ (f : ℕ → Option Cryptix.CertiAkita.Fp128.F) (limit n : ℕ),
  Cryptix.CertiAkita.BookSetup.fresh f limit n =
    forIn [:n] (Array.mkEmpty limit) fun j out =>
      match f j with
      | some x =>
        have out := out.push x;
        if (out.size == limit) = true then pure (ForInStep.done out) else pure (ForInStep.yield out)
      | x => pure (ForInStep.yield out)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.fresh_loop

/--
info: Cryptix.CertiAkita.BookSetup.counted_loop : ∀ (f : ℕ → Option Cryptix.CertiAkita.Fp128.F) (limit n : ℕ)
  (out : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSetup.counted f limit n out =
    forIn [:n] (out, 0) fun j s =>
      match f j with
      | some x =>
        have a := s.1.push x;
        have k := s.2 + 1;
        if (k == limit) = true then pure (ForInStep.done (a, k)) else pure (ForInStep.yield (a, k))
      | x => pure (ForInStep.yield (s.1, s.2))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.counted_loop

/--
info: Cryptix.CertiAkita.BookSetup.sample : ∀ (read : ℕ → Option Cryptix.CertiAkita.Fp128.F) (limit count : ℕ)
  (out : Array Cryptix.CertiAkita.Fp128.F),
  0 < limit →
    have xs := List.take limit (List.filterMap read (List.range count));
    Cryptix.CertiAkita.BookSetup.fresh read limit count = some xs.toArray ∧
      Cryptix.CertiAkita.BookSetup.counted read limit count out = some (out ++ xs.toArray, xs.length)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.sample

/--
info: Cryptix.CertiAkita.BookSetup.small_iff : ∀ (out : Array Cryptix.CertiAkita.Fp128.F)
  (s : Vector Cryptix.CertiAkita.Fp128.F 65536),
  Cryptix.CertiAkita.BookSetup.small? out = some s ↔ out.extract 0 65536 = s.toArray
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.small_iff

/--
info: @Cryptix.CertiAkita.BookSetup.small_eq : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {out : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSetup.derive? p = some out →
    ∃ s,
      Cryptix.CertiAkita.BookSetup.small? out = some s ∧
        out.extract 0 65536 = s.toArray ∧ s.toArray.toList = Cryptix.CertiAkita.BookSetup.fields 16
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.small_eq

/--
info: @Cryptix.CertiAkita.BookSetup.small_setup : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {out : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSetup.derive? p = some out →
    Cryptix.CertiAkita.BookSetup.small? out = Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed →
      ∃ s,
        Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
          out.extract 0 65536 = s.toArray ∧ s.toArray.toList = Cryptix.CertiAkita.BookSetup.fields 16
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSetup.small_setup

/--
info: Cryptix.CertiAkita.BookTerminal.challenges_eq : ∀ (p : Cryptix.CertiAkita.BookWire.Profile)
  (t : Cryptix.CertiAkita.Book.Terminal),
  Cryptix.CertiAkita.BookTerminal.challenges? p t = Cryptix.CertiAkita.BookSparse.filtered? t.tape 327 6
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.challenges_eq

/--
info: @Cryptix.CertiAkita.BookTerminal.draw_receipt : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {t : Cryptix.CertiAkita.Book.Terminal} {cs : Array Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookTerminal.challenges? p t = some cs → Cryptix.CertiAkita.BookTerminal.Draw t cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.draw_receipt

/--
info: @Cryptix.CertiAkita.BookTerminal.verify_receipt : ∀ {o : Cryptix.CertiAkita.Book.Obligations}
  {last : Cryptix.CertiAkita.BookTerminal.Last},
  Cryptix.CertiAkita.BookTerminal.verify? o = some last →
    ∃ cs,
      Cryptix.CertiAkita.BookTerminal.challenges? o.profile o.terminal = some cs ∧
        Cryptix.CertiAkita.BookTerminal.Draw o.terminal cs ∧ Cryptix.CertiAkita.BookTerminal.Receipt o.terminal cs last
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.verify_receipt

/--
info: @Cryptix.CertiAkita.BookTerminal.terminal_data : ∀ {f : Cryptix.CertiAkita.Fp128.Wire.Framed}
  {e : Cryptix.CertiAkita.Book.Equation} {x : Cryptix.CertiAkita.Book.Carry} {v : Cryptix.CertiAkita.Book.Terminal},
  Cryptix.CertiAkita.Book.terminal? f e x = some v →
    Cryptix.CertiAkita.BookWire.terminal? f = some v.data ∧
      v.input = x.input ∧ e.stage.digest = some v.data.tDigest ∧ v.input.cm = v.data.t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.terminal_data

/--
info: @Cryptix.CertiAkita.BookTerminal.replay_wire : ∀ {f : Cryptix.CertiAkita.WideAir.Frame}
  {o : Cryptix.CertiAkita.Book.Obligations},
  Cryptix.CertiAkita.Book.replay? f = some o → Cryptix.CertiAkita.BookTerminal.Wire f o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.replay_wire

/--
info: @Cryptix.CertiAkita.BookTerminal.replay_receipt : ∀ {f : Cryptix.CertiAkita.WideAir.Frame}
  {o : Cryptix.CertiAkita.Book.Obligations} {last : Cryptix.CertiAkita.BookTerminal.Last},
  Cryptix.CertiAkita.Book.replay? f = some o →
    Cryptix.CertiAkita.BookTerminal.verify? o = some last →
      Cryptix.CertiAkita.BookTerminal.Wire f o ∧
        ∃ cs,
          Cryptix.CertiAkita.BookTerminal.challenges? o.profile o.terminal = some cs ∧
            Cryptix.CertiAkita.BookTerminal.Draw o.terminal cs ∧
              Cryptix.CertiAkita.BookTerminal.Receipt o.terminal cs last
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.replay_receipt

/--
info: Cryptix.CertiAkita.BookTerminal.folded_eq : ∀ (cs : Array Cryptix.CertiAkita.BookSparse.Challenge)
  (v : Array Cryptix.CertiAkita.Fp128.F) (width row : ℕ) (k : Fin 64),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookTerminal.folded cs v width row k) =
    Cryptix.CertiAkita.BookTerminal.ringSum cs v width row k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.folded_eq

/--
info: Cryptix.CertiAkita.BookTerminal.position_field : ∀ (point : Array Cryptix.CertiAkita.Fp128.F) (z : Array ℤ)
  (len : z.size = 16384) (k : Fin 64),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookRing.poly 64 (Cryptix.CertiAkita.BookTerminal.position point z) k) =
    Cryptix.CertiAkita.BookTerminal.positionValue point (Vector.mk z len) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.position_field

/--
info: Cryptix.CertiAkita.BookTerminal.trace_field : ∀ (point es : Array Cryptix.CertiAkita.Fp128.F) (len : es.size = 384),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookTerminal.trace point es) =
    Cryptix.CertiAkita.BookTerminal.traceValue point (Vector.mk es len)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.trace_field

/--
info: @Cryptix.CertiAkita.BookTerminal.Receipt.dimensions : ∀ {v : Cryptix.CertiAkita.Book.Terminal}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge} {last : Cryptix.CertiAkita.BookTerminal.Last},
  Cryptix.CertiAkita.BookTerminal.Receipt v cs last →
    (v.data.e ++ last.e).size = 384 ∧
      (v.data.t ++ last.t).size = 1536 ∧
        (v.input.point.extract 0 6).size = 6 ∧
          (v.input.point.extract 6 14).size = 8 ∧ (v.input.point.extract 14 17).size = 3
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.Receipt.dimensions

/--
info: @Cryptix.CertiAkita.BookTerminal.Receipt.position_eq : ∀ {v : Cryptix.CertiAkita.Book.Terminal}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge} {last : Cryptix.CertiAkita.BookTerminal.Last}
  (h : Cryptix.CertiAkita.BookTerminal.Receipt v cs last) (k : Fin 64),
  Cryptix.CertiAkita.BookTerminal.ringSum cs (v.data.e ++ last.e) 1 0 k =
    Cryptix.CertiAkita.BookTerminal.positionValue v.input.point (Vector.mk v.data.z h.zSize) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.Receipt.position_eq

/--
info: @Cryptix.CertiAkita.BookTerminal.Receipt.trace_eq : ∀ {v : Cryptix.CertiAkita.Book.Terminal}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge} {last : Cryptix.CertiAkita.BookTerminal.Last}
  (h : Cryptix.CertiAkita.BookTerminal.Receipt v cs last),
  Cryptix.CertiAkita.BookTerminal.traceValue v.input.point
      (Vector.mk (v.data.e ++ last.e) (Cryptix.CertiAkita.BookTerminal.Receipt.dimensions h).left) =
    Cryptix.CertiAkita.Fp128.Ext.scalar v.input.value
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.Receipt.trace_eq

/--
info: @Cryptix.CertiAkita.BookTerminal.Receipt.matrix_eq : ∀ {v : Cryptix.CertiAkita.Book.Terminal}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge} {last : Cryptix.CertiAkita.BookTerminal.Last}
  (h : Cryptix.CertiAkita.BookTerminal.Receipt v cs last),
  ∃ s,
    Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
      last.matrix.size = 256 ∧
        ∀ (i : Fin 4) (k : Fin 64),
          Cryptix.CertiAkita.BookTerminal.ringSum cs (v.data.t ++ last.t) 4 (↑i) k =
            Cryptix.CertiAkita.BookMatrix.coefficient s (Vector.mk v.data.z h.zSize) i k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.Receipt.matrix_eq

/--
info: Cryptix.CertiAkita.BookTerminal.poly_ofFn : ∀ (x : Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q 64),
  Cryptix.CertiAkita.BookRing.poly 64 (Array.ofFn x) = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.poly_ofFn

/--
info: Cryptix.CertiAkita.BookTerminal.poly_add : ∀ (x y : Array Cryptix.CertiAkita.Fp128.F) (k : Fin 64),
  Cryptix.CertiAkita.BookRing.poly 64 (Cryptix.CertiAkita.BookRing.add x y) k =
    Cryptix.CertiAkita.BookRing.poly 64 x k + Cryptix.CertiAkita.BookRing.poly 64 y k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.poly_add

/--
info: @Cryptix.CertiAkita.BookTerminal.poly_inverse : ∀ {c inv : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookRing.inverse? c = some inv →
    inv.size = 64 ∧
      (Cryptix.CertiAkita.BookRing.poly 64 c).mul (Cryptix.CertiAkita.BookRing.poly 64 inv) =
        Cryptix.CertiAkita.Poly.one
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.poly_inverse

/--
info: Cryptix.CertiAkita.BookTerminal.partial_eq : ∀ (cs : Array Cryptix.CertiAkita.BookSparse.Challenge)
  (v : Array Cryptix.CertiAkita.Fp128.F) (width row : ℕ) (k : Fin 64),
  Cryptix.CertiAkita.BookRing.poly 64 (Cryptix.CertiAkita.BookTerminal.partialSum cs v width row) k =
    Cryptix.CertiAkita.Poly.sum 5 fun i => Cryptix.CertiAkita.BookTerminal.term cs v width row i k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.partial_eq

/--
info: @Cryptix.CertiAkita.BookTerminal.complete : ∀ {cs : Array Cryptix.CertiAkita.BookSparse.Challenge}
  {v tail cInv target x : Array Cryptix.CertiAkita.Fp128.F} {width row : ℕ}
  {c : Cryptix.CertiAkita.BookSparse.Challenge},
  v.size = 5 * width * 64 →
    row < width →
      cs[5]? = some c →
        Cryptix.CertiAkita.BookRing.recover? c.row cInv (Cryptix.CertiAkita.BookTerminal.partialSum cs v width row)
              target =
            some x →
          Cryptix.CertiAkita.BookTerminal.ring tail row = x →
            Cryptix.CertiAkita.BookTerminal.folded cs (v ++ tail) width row = Cryptix.CertiAkita.BookRing.poly 64 target
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.complete

/--
info: @Cryptix.CertiAkita.BookTerminal.checked_receipt : ∀ {v : Cryptix.CertiAkita.Book.Terminal}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge} {last : Cryptix.CertiAkita.BookTerminal.Last},
  Cryptix.CertiAkita.BookTerminal.checked? v cs = some last → Cryptix.CertiAkita.BookTerminal.Receipt v cs last
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.checked_receipt

/--
info: @Cryptix.CertiAkita.BookTerminal.Receipt.action : ∀ {v : Cryptix.CertiAkita.Book.Terminal}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge} {last : Cryptix.CertiAkita.BookTerminal.Last}
  (h : Cryptix.CertiAkita.BookTerminal.Receipt v cs last),
  ∃ s,
    Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
      Cryptix.CertiAkita.BookMatrix.IsProduct s (Vector.mk v.data.z h.zSize) last.matrix ∧
        ∀ (i : Fin 4),
          Cryptix.CertiAkita.BookTerminal.folded cs (v.data.t ++ last.t) 4 ↑i =
            Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.BookMatrix.matrix s)
              (Cryptix.CertiAkita.BookMatrix.columns (Vector.mk v.data.z h.zSize)) i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.Receipt.action

/--
info: @Cryptix.CertiAkita.BookTerminal.Receipt.live : ∀ {v : Cryptix.CertiAkita.Book.Terminal}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge} {last : Cryptix.CertiAkita.BookTerminal.Last},
  Cryptix.CertiAkita.BookTerminal.Receipt v cs last →
    ∀ (i : Fin 6) (row : Fin 4),
      (∃ c, cs[↑i]? = some c ∧ Cryptix.CertiAkita.BookTerminal.challenge cs ↑i = c.row ∧ c.row.size = 64) ∧
        (Cryptix.CertiAkita.BookTerminal.ring (v.data.e ++ last.e) ↑i).size = 64 ∧
          (Cryptix.CertiAkita.BookTerminal.ring (v.data.t ++ last.t) (↑i * 4 + ↑row)).size = 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.Receipt.live

/--
info: Cryptix.CertiAkita.BookTerminal.ring_left : ∀ (a b : Array Cryptix.CertiAkita.Fp128.F) (i : ℕ),
  i * 64 + 64 ≤ a.size → Cryptix.CertiAkita.BookTerminal.ring (a ++ b) i = Cryptix.CertiAkita.BookTerminal.ring a i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.ring_left

/--
info: Cryptix.CertiAkita.BookTerminal.ring_right : ∀ (a b : Array Cryptix.CertiAkita.Fp128.F) (n i : ℕ),
  a.size = n * 64 → Cryptix.CertiAkita.BookTerminal.ring (a ++ b) (n + i) = Cryptix.CertiAkita.BookTerminal.ring b i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.ring_right

/--
info: Cryptix.CertiAkita.BookTerminal.ring_size : ∀ (a : Array Cryptix.CertiAkita.Fp128.F) (i : ℕ),
  i * 64 + 64 ≤ a.size → (Cryptix.CertiAkita.BookTerminal.ring a i).size = 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.ring_size

/--
info: @Cryptix.CertiAkita.BookTerminal.solveRows_spec : ∀ {cs : Array Cryptix.CertiAkita.BookSparse.Challenge}
  {t c inv az out : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookTerminal.solveRows? cs t c inv az = some out →
    out.size = 256 ∧
      ∀ (i : Fin 4),
        Cryptix.CertiAkita.BookRing.recover? c inv (Cryptix.CertiAkita.BookTerminal.partialSum cs t 4 ↑i)
            (Cryptix.CertiAkita.BookTerminal.ring az ↑i) =
          some (Cryptix.CertiAkita.BookTerminal.ring out ↑i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookTerminal.solveRows_spec

/--
info: 'Cryptix.CertiAkita.BookRing.mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRing.mul_eq

/--
info: 'Cryptix.CertiAkita.BookRing.inverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRing.inverse_spec

/--
info: 'Cryptix.CertiAkita.BookRing.recover_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRing.recover_spec

/--
info: 'Cryptix.CertiAkita.BookSetup.page_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.page_ok

/--
info: 'Cryptix.CertiAkita.BookTerminal.checked_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.checked_iff

/--
info: 'Cryptix.CertiAkita.BookMatrix.matrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookMatrix.matrix_eq

/--
info: 'Cryptix.CertiAkita.BookMatrix.product_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookMatrix.product_size

/--
info: 'Cryptix.CertiAkita.BookMatrix.product_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookMatrix.product_at

/--
info: 'Cryptix.CertiAkita.BookMatrix.product_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookMatrix.product_iff

/--
info: 'Cryptix.CertiAkita.BookMatrix.IsProduct.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookMatrix.IsProduct.row

/--
info: 'Cryptix.CertiAkita.BookMatrix.mul?_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookMatrix.mul?_iff

/--
info: 'Cryptix.CertiAkita.BookMatrix.terminal_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookMatrix.terminal_product

/--
info: 'Cryptix.CertiAkita.BookMatrix.centered_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookMatrix.centered_eq

/--
info: 'Cryptix.CertiAkita.BookMatrix.negacyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookMatrix.negacyclic

/--
info: 'Cryptix.CertiAkita.BookMatrix.action_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookMatrix.action_eq

/--
info: 'Cryptix.CertiAkita.BookMatrix.mul?_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookMatrix.mul?_correct

/--
info: 'Cryptix.CertiAkita.BookSetup.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.capacity

/--
info: 'Cryptix.CertiAkita.BookSetup.derive_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.derive_exhausted

/--
info: 'Cryptix.CertiAkita.BookSetup.derive_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.derive_receipt

/--
info: 'Cryptix.CertiAkita.BookSetup.receipt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.receipt_iff

/--
info: 'Cryptix.CertiAkita.BookSetup.profile_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.profile_prefix

/--
info: 'Cryptix.CertiAkita.BookSetup.shake_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.shake_length

/--
info: 'Cryptix.CertiAkita.BookSetup.stream_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.stream_size

/--
info: 'Cryptix.CertiAkita.BookSetup.window_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.window_size

/--
info: 'Cryptix.CertiAkita.BookSetup.full_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.full_iff

/--
info: 'Cryptix.CertiAkita.BookSetup.page_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.page_exhausted

/--
info: 'Cryptix.CertiAkita.BookSetup.aligned' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.aligned

/--
info: 'Cryptix.CertiAkita.BookSetup.enough' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.enough

/--
info: 'Cryptix.CertiAkita.BookSetup.Ready.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.Ready.mono

/--
info: 'Cryptix.CertiAkita.BookSetup.fields_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.fields_length

/--
info: 'Cryptix.CertiAkita.BookSetup.fields_take' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.fields_take

/--
info: 'Cryptix.CertiAkita.BookSetup.fields_page' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.fields_page

/--
info: 'Cryptix.CertiAkita.BookSetup.derive_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.derive_iff

/--
info: 'Cryptix.CertiAkita.BookSetup.derive_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.derive_size

/--
info: 'Cryptix.CertiAkita.BookSetup.derive_page' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.derive_page

/--
info: 'Cryptix.CertiAkita.BookSetup.candidate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.candidate_iff

/--
info: 'Cryptix.CertiAkita.BookSetup.reject_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.reject_iff

/--
info: 'Cryptix.CertiAkita.BookSetup.words_length_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.words_length_iff

/--
info: 'Cryptix.CertiAkita.BookSetup.finish_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.finish_iff

/--
info: 'Cryptix.CertiAkita.BookSetup.counted_page' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.counted_page

/--
info: 'Cryptix.CertiAkita.BookSetup.page_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.page_iff

/--
info: 'Cryptix.CertiAkita.BookSetup.page_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.page_none_iff

/--
info: 'Cryptix.CertiAkita.BookSetup.range_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.range_loop

/--
info: 'Cryptix.CertiAkita.BookSetup.fresh_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.fresh_loop

/--
info: 'Cryptix.CertiAkita.BookSetup.counted_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.counted_loop

/--
info: 'Cryptix.CertiAkita.BookSetup.sample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.sample

/--
info: 'Cryptix.CertiAkita.BookSetup.small_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.small_iff

/--
info: 'Cryptix.CertiAkita.BookSetup.small_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.small_eq

/--
info: 'Cryptix.CertiAkita.BookSetup.small_setup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSetup.small_setup

/--
info: 'Cryptix.CertiAkita.BookTerminal.challenges_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.challenges_eq

/--
info: 'Cryptix.CertiAkita.BookTerminal.draw_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.draw_receipt

/--
info: 'Cryptix.CertiAkita.BookTerminal.verify_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.verify_receipt

/--
info: 'Cryptix.CertiAkita.BookTerminal.terminal_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.terminal_data

/--
info: 'Cryptix.CertiAkita.BookTerminal.replay_wire' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.replay_wire

/--
info: 'Cryptix.CertiAkita.BookTerminal.replay_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.replay_receipt

/--
info: 'Cryptix.CertiAkita.BookTerminal.folded_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.folded_eq

/--
info: 'Cryptix.CertiAkita.BookTerminal.position_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.position_field

/--
info: 'Cryptix.CertiAkita.BookTerminal.trace_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.trace_field

/--
info: 'Cryptix.CertiAkita.BookTerminal.Receipt.dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.Receipt.dimensions

/--
info: 'Cryptix.CertiAkita.BookTerminal.Receipt.position_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.Receipt.position_eq

/--
info: 'Cryptix.CertiAkita.BookTerminal.Receipt.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.Receipt.trace_eq

/--
info: 'Cryptix.CertiAkita.BookTerminal.Receipt.matrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.Receipt.matrix_eq

/--
info: 'Cryptix.CertiAkita.BookTerminal.poly_ofFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.poly_ofFn

/--
info: 'Cryptix.CertiAkita.BookTerminal.poly_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.poly_add

/--
info: 'Cryptix.CertiAkita.BookTerminal.poly_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.poly_inverse

/--
info: 'Cryptix.CertiAkita.BookTerminal.partial_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.partial_eq

/--
info: 'Cryptix.CertiAkita.BookTerminal.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.complete

/--
info: 'Cryptix.CertiAkita.BookTerminal.checked_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.checked_receipt

/--
info: 'Cryptix.CertiAkita.BookTerminal.Receipt.action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.Receipt.action

/--
info: 'Cryptix.CertiAkita.BookTerminal.Receipt.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.Receipt.live

/--
info: 'Cryptix.CertiAkita.BookTerminal.ring_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.ring_left

/--
info: 'Cryptix.CertiAkita.BookTerminal.ring_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.ring_right

/--
info: 'Cryptix.CertiAkita.BookTerminal.ring_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.ring_size

/--
info: 'Cryptix.CertiAkita.BookTerminal.solveRows_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookTerminal.solveRows_spec
