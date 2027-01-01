import CryptixProofs.CertiAkita.BookComplete

/-! Packing, compressed RHS and structured relation weights. -/

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.BookLift.Volumes : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookLift.Volumes.ratio : ℕ
  Cryptix.CertiAkita.BookLift.Volumes.z : ℕ
  Cryptix.CertiAkita.BookLift.Volumes.e : ℕ
  Cryptix.CertiAkita.BookLift.Volumes.t : ℕ
  Cryptix.CertiAkita.BookLift.Volumes.aStart : ℕ
  Cryptix.CertiAkita.BookLift.Volumes.bStart : ℕ
  Cryptix.CertiAkita.BookLift.Volumes.dStart : ℕ
constructor:
  Cryptix.CertiAkita.BookLift.Volumes.mk (ratio z e t aStart bStart dStart : ℕ) : Cryptix.CertiAkita.BookLift.Volumes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Volumes

/--
info: def Cryptix.CertiAkita.BookLift.volumes : Cryptix.CertiAkita.BookOracle.Plan → Cryptix.CertiAkita.BookLift.Volumes :=
fun l =>
  have ratio := l.shape.dimension / l.width;
  have z := l.zLen / l.width;
  have e := l.eLen / l.width;
  have t := l.tLen / l.width;
  have a := z + e + t + l.quotientDepth;
  have b := a + l.innerRows * l.quotientDepth * ratio;
  have d := b + l.slices * l.quotientDepth;
  { ratio := ratio, z := z, e := e, t := t, aStart := a, bStart := b, dStart := d }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.volumes

/--
info: def Cryptix.CertiAkita.BookLift.tRow : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun l v point stride b row =>
  have first := (b * l.innerRows + row) * v.ratio;
  Cryptix.CertiAkita.BookOracle.sum v.ratio fun j =>
    stride ^ j *
      Cryptix.CertiAkita.BookOracle.digits point (v.z + v.e + (first + j) * l.shape.openDigits) l.shape.openDigits
        l.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.tRow

/--
info: def Cryptix.CertiAkita.BookLift.structured : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F →
        Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.Fp128.F :=
fun l v alpha point tau cs =>
  have ambient := alpha ^ v.ratio;
  have stride := alpha ^ l.width;
  Cryptix.CertiAkita.BookOracle.sum l.shape.blocks fun b =>
    Cryptix.CertiAkita.BookPacking.challengeAt ambient cs b *
      Cryptix.CertiAkita.BookOracle.sum l.innerRows fun i =>
        Cryptix.CertiAkita.BookRhs.weight tau (1 + i) * Cryptix.CertiAkita.BookLift.tRow l v point stride b i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.structured

/--
info: def Cryptix.CertiAkita.BookLift.aRow : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun l v point stride row =>
  Cryptix.CertiAkita.BookOracle.sum l.quotientDepth fun digit =>
    have start := v.aStart + (row * l.quotientDepth + digit) * v.ratio;
    Fin.ofNat Cryptix.CertiAkita.Fp128.q l.level.basis ^ digit *
      Cryptix.CertiAkita.BookOracle.sum v.ratio fun j =>
        stride ^ j * Cryptix.CertiAkita.BookRhs.weight point (start + j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.aRow

/--
info: def Cryptix.CertiAkita.BookLift.inner : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun l v alpha point tau =>
  -((alpha ^ l.shape.dimension + 1) *
      Cryptix.CertiAkita.BookOracle.sum l.innerRows fun i =>
        Cryptix.CertiAkita.BookRhs.weight tau (1 + i) * Cryptix.CertiAkita.BookLift.aRow l v point (alpha ^ l.width) i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.inner

/--
info: def Cryptix.CertiAkita.BookLift.outer : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun l v alpha point tau =>
  -((alpha ^ l.width + 1) *
      Cryptix.CertiAkita.BookOracle.sum l.slices fun i =>
        Cryptix.CertiAkita.BookRhs.weight tau (1 + l.innerRows + i) *
          Cryptix.CertiAkita.BookOracle.digits point (v.bStart + i * l.quotientDepth) l.quotientDepth l.level.basis)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.outer

/--
info: def Cryptix.CertiAkita.BookLift.opening : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun l v alpha point tau =>
  -((alpha ^ l.width + 1) * Cryptix.CertiAkita.BookRhs.weight tau (1 + l.innerRows + l.slices) *
      Cryptix.CertiAkita.BookOracle.digits point v.dStart l.quotientDepth l.level.basis)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.opening

/--
info: structure Cryptix.CertiAkita.BookLift.Components : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookLift.Components.commonAlpha : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookLift.Components.structured : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookLift.Components.inner : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookLift.Components.outer : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookLift.Components.opening : Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookLift.Components.mk (commonAlpha structured inner outer opening : Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.BookLift.Components
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Components

/--
info: def Cryptix.CertiAkita.BookLift.Components.quotient : Cryptix.CertiAkita.BookLift.Components →
  Cryptix.CertiAkita.Fp128.F :=
fun v => v.inner + v.outer + v.opening
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Components.quotient

/--
info: def Cryptix.CertiAkita.BookLift.Components.total : Cryptix.CertiAkita.BookLift.Components →
  Cryptix.CertiAkita.Fp128.F :=
fun v => v.commonAlpha * v.structured + v.commonAlpha * v.quotient
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Components.total

/--
info: def Cryptix.CertiAkita.BookLift.components : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F →
      Cryptix.CertiAkita.Fp128.F →
        Array Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.BookLift.Components :=
fun l r tau alpha cs =>
  have v := Cryptix.CertiAkita.BookLift.volumes l;
  have point := Cryptix.CertiAkita.BookOracle.high r l.level.lowBits;
  { commonAlpha := Cryptix.CertiAkita.BookOracle.alphaWindow alpha r l.level.lowBits,
    structured := Cryptix.CertiAkita.BookLift.structured l v alpha point tau cs,
    inner := Cryptix.CertiAkita.BookLift.inner l v alpha point tau,
    outer := Cryptix.CertiAkita.BookLift.outer l v alpha point tau,
    opening := Cryptix.CertiAkita.BookLift.opening l v alpha point tau }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.components

/--
info: def Cryptix.CertiAkita.BookLift.components? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation →
    Array Cryptix.CertiAkita.BookSparse.Challenge → Option Cryptix.CertiAkita.BookLift.Components :=
fun p e cs => do
  let l ← Cryptix.CertiAkita.BookOracle.plan? p e.index
  have r : Array Cryptix.CertiAkita.Fp128.F := e.body.challenges
  have tau : Array Cryptix.CertiAkita.Fp128.F := e.stage.prepared.tau1
  if Cryptix.CertiAkita.BookPacking.fits l e.input.point r tau cs = true then
      some (Cryptix.CertiAkita.BookLift.components l r tau e.stage.prepared.alpha cs)
    else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.components?

/--
info: def Cryptix.CertiAkita.BookLift.weight? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation →
    Array Cryptix.CertiAkita.BookSparse.Challenge → Option Cryptix.CertiAkita.Fp128.F :=
fun p e cs => Option.map Cryptix.CertiAkita.BookLift.Components.total (Cryptix.CertiAkita.BookLift.components? p e cs)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.weight?

/--
info: structure Cryptix.CertiAkita.BookPacking.Components : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookPacking.Components.affine : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookPacking.Components.quotient : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookPacking.Components.direct : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookPacking.Components.z : Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookPacking.Components.mk (affine quotient direct z : Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.BookPacking.Components
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Components

/--
info: def Cryptix.CertiAkita.BookPacking.Components.total : Cryptix.CertiAkita.BookPacking.Components →
  Cryptix.CertiAkita.Fp128.F :=
fun v => v.affine + v.quotient + (v.direct + v.z)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Components.total

/--
info: def Cryptix.CertiAkita.BookPacking.ringBits : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun l => l.shape.dimension.log2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.ringBits

/--
info: def Cryptix.CertiAkita.BookPacking.packingBits : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun l => Cryptix.CertiAkita.BookPacking.ringBits l - l.level.lowBits
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.packingBits

/--
info: def Cryptix.CertiAkita.BookPacking.innerBase : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun l => if l.shape.innerDigits = 8 then 65536 else 8
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.innerBase

/--
info: def Cryptix.CertiAkita.BookPacking.eRows : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F :=
fun l r =>
  have point := Cryptix.CertiAkita.BookOracle.high r l.level.lowBits;
  have start := l.zLen / l.width;
  Array.ofFn fun b =>
    Cryptix.CertiAkita.BookOracle.digits point (start + ↑b * l.shape.openDigits) l.shape.openDigits l.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.eRows

/--
info: def Cryptix.CertiAkita.BookPacking.challengeAt : Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.BookSparse.Challenge → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun alpha cs i =>
  match cs[i]? with
  | none => 0
  | some c => Cryptix.CertiAkita.BookSum.eval alpha c.row.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.challengeAt

/--
info: def Cryptix.CertiAkita.BookPacking.affine : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Fp128.F →
    Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F →
        Array Cryptix.CertiAkita.BookSparse.Challenge → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun l alpha consistency r cs rows =>
  consistency * Cryptix.CertiAkita.BookOracle.alphaWindow alpha r l.level.lowBits *
    Cryptix.CertiAkita.BookOracle.sum l.shape.blocks fun i =>
      Cryptix.CertiAkita.BookPacking.challengeAt alpha cs i * rows.getD i 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.affine

/--
info: def Cryptix.CertiAkita.BookPacking.quotient : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Fp128.F →
    Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun l alpha consistency r =>
  -(consistency * (alpha ^ l.width + 1) * Cryptix.CertiAkita.BookOracle.alphaWindow alpha r l.level.lowBits *
      Cryptix.CertiAkita.BookOracle.digits (Cryptix.CertiAkita.BookOracle.high r l.level.lowBits) (l.body / l.width)
        l.quotientDepth l.level.basis)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.quotient

/--
info: def Cryptix.CertiAkita.BookPacking.direct : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun l scalarRow input r rows =>
  have tail := input.extract (Cryptix.CertiAkita.BookPacking.packingBits l) (Cryptix.CertiAkita.BookPacking.ringBits l);
  have blocks :=
    Cryptix.CertiAkita.BookOracle.high input (Cryptix.CertiAkita.BookPacking.ringBits l + l.shape.positionBits);
  scalarRow * Cryptix.CertiAkita.BookOracle.eq tail (Cryptix.CertiAkita.BookOracle.low r l.level.lowBits) *
    Cryptix.CertiAkita.BookOracle.sum l.shape.blocks fun i => Cryptix.CertiAkita.BookRhs.weight blocks i * rows.getD i 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.direct

/--
info: def Cryptix.CertiAkita.BookPacking.zRows : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun l input r =>
  have positions :=
    input.extract (Cryptix.CertiAkita.BookPacking.ringBits l)
      (Cryptix.CertiAkita.BookPacking.ringBits l + l.shape.positionBits);
  have point := Cryptix.CertiAkita.BookOracle.high r (Cryptix.CertiAkita.BookPacking.ringBits l);
  Cryptix.CertiAkita.BookOracle.sum (2 ^ l.shape.positionBits) fun i =>
    Cryptix.CertiAkita.BookRhs.weight positions i *
      Cryptix.CertiAkita.BookOracle.sum l.shape.innerDigits fun j =>
        Fin.ofNat Cryptix.CertiAkita.Fp128.q (Cryptix.CertiAkita.BookPacking.innerBase l) ^ j *
          Cryptix.CertiAkita.BookOracle.digits point ((i * l.shape.innerDigits + j) * l.shape.depth) l.shape.depth
            l.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.zRows

/--
info: def Cryptix.CertiAkita.BookPacking.packingZ : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Fp128.F →
    Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun l alpha consistency input r =>
  have k := Cryptix.CertiAkita.BookPacking.packingBits l;
  -(consistency *
          Cryptix.CertiAkita.BookOracle.eq (Cryptix.CertiAkita.BookOracle.low input k)
            (Cryptix.CertiAkita.BookOracle.low r k) *
        Cryptix.CertiAkita.BookOracle.alphaWindow alpha (Cryptix.CertiAkita.BookOracle.high r k) l.level.lowBits *
      Cryptix.CertiAkita.BookPacking.zRows l input r)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.packingZ

/--
info: def Cryptix.CertiAkita.BookPacking.components : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F →
        Cryptix.CertiAkita.Fp128.F →
          Array Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.BookPacking.Components :=
fun l input r tau alpha cs =>
  have rows := Cryptix.CertiAkita.BookPacking.eRows l r;
  have consistency := Cryptix.CertiAkita.BookRhs.weight tau 0;
  have opening := Cryptix.CertiAkita.BookRhs.weight tau l.rhs.scalarRow;
  { affine := Cryptix.CertiAkita.BookPacking.affine l alpha consistency r cs rows,
    quotient := Cryptix.CertiAkita.BookPacking.quotient l alpha consistency r,
    direct := Cryptix.CertiAkita.BookPacking.direct l opening input r rows,
    z := Cryptix.CertiAkita.BookPacking.packingZ l alpha consistency input r }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.components

/--
info: def Cryptix.CertiAkita.BookPacking.fits : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.BookSparse.Challenge → Bool :=
fun l input r tau cs =>
  l.level.packing && input.size == l.shape.inputBits && r.size == l.level.rounds && tau.size == l.rhs.rowBits &&
      cs.size == l.shape.blocks &&
    cs.all fun c => c.row.size == l.width
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.fits

/--
info: def Cryptix.CertiAkita.BookPacking.components? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation →
    Array Cryptix.CertiAkita.BookSparse.Challenge → Option Cryptix.CertiAkita.BookPacking.Components :=
fun p e cs => do
  let l ← Cryptix.CertiAkita.BookOracle.plan? p e.index
  have input : Array Cryptix.CertiAkita.Fp128.F := e.input.point
  have r : Array Cryptix.CertiAkita.Fp128.F := e.body.challenges
  have tau : Array Cryptix.CertiAkita.Fp128.F := e.stage.prepared.tau1
  if Cryptix.CertiAkita.BookPacking.fits l input r tau cs = true then
      some (Cryptix.CertiAkita.BookPacking.components l input r tau e.stage.prepared.alpha cs)
    else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.components?

/--
info: def Cryptix.CertiAkita.BookPacking.weight? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation →
    Array Cryptix.CertiAkita.BookSparse.Challenge → Option Cryptix.CertiAkita.Fp128.F :=
fun p e cs =>
  Option.map Cryptix.CertiAkita.BookPacking.Components.total (Cryptix.CertiAkita.BookPacking.components? p e cs)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.weight?

/--
info: def Cryptix.CertiAkita.BookReduced.functional : Cryptix.CertiAkita.Book.Equation → Array Cryptix.CertiAkita.Fp128.F :=
fun e => Cryptix.CertiAkita.BookOracle.kernel false e.stage.prepared.alpha 6 e.body.challenges
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookReduced.functional

/--
info: def Cryptix.CertiAkita.BookReduced.multiplier : Array Cryptix.CertiAkita.Fp128.F →
  Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.Fp128.F :=
fun ks c => Cryptix.CertiAkita.BookOracle.sum 64 fun i => ks.getD i 0 * c.row.getD i 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookReduced.multiplier

/--
info: def Cryptix.CertiAkita.BookReduced.cell : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun p tau lanes block =>
  have depth := p.shape.openDigits;
  have basis := p.level.basis;
  have eStart := p.zLen / 64;
  have tStart := (p.zLen + p.eLen) / 64;
  Cryptix.CertiAkita.BookRhs.weight tau 0 *
      Cryptix.CertiAkita.BookOracle.digits lanes (eStart + block * depth) depth basis +
    Cryptix.CertiAkita.BookOracle.sum p.innerRows fun row =>
      Cryptix.CertiAkita.BookRhs.weight tau (1 + row) *
        Cryptix.CertiAkita.BookOracle.digits lanes (tStart + (block * p.innerRows + row) * depth) depth basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookReduced.cell

/--
info: def Cryptix.CertiAkita.BookReduced.response : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun p input lanes =>
  have point := input.extract 6 (6 + p.shape.positionBits);
  Cryptix.CertiAkita.BookOracle.sum (2 ^ p.shape.positionBits) fun i =>
    Cryptix.CertiAkita.BookRhs.weight point i *
      Cryptix.CertiAkita.BookOracle.digits lanes (i * p.shape.depth) p.shape.depth p.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookReduced.response

/--
info: def Cryptix.CertiAkita.BookReduced.evaluate : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → Array Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.Fp128.F :=
fun p e cs =>
  have ks := Cryptix.CertiAkita.BookReduced.functional e;
  have tau := e.stage.prepared.tau1;
  have lanes := Cryptix.CertiAkita.BookOracle.high e.body.challenges 6;
  have et :=
    (List.map
        (fun pair =>
          Cryptix.CertiAkita.BookReduced.multiplier ks pair.1 * Cryptix.CertiAkita.BookReduced.cell p tau lanes pair.2)
        cs.toList.zipIdx).sum;
  et -
    Cryptix.CertiAkita.BookRhs.weight tau 0 * ks.getD 0 0 *
      Cryptix.CertiAkita.BookReduced.response p e.input.point lanes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookReduced.evaluate

/--
info: def Cryptix.CertiAkita.BookReduced.weight? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation →
    Array Cryptix.CertiAkita.BookSparse.Challenge → Option Cryptix.CertiAkita.Fp128.F :=
fun profile e cs => do
  let __x ← Cryptix.CertiAkita.BookOracle.context? profile e
  match __x with
    | (p, rows) => do
      guard ((!p.level.packing && rows == cs) = true)
      pure (Cryptix.CertiAkita.BookReduced.evaluate p e rows)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookReduced.weight?

/--
info: inductive Cryptix.CertiAkita.BookRhs.Layout : Type
number of parameters: 0
constructors:
Cryptix.CertiAkita.BookRhs.Layout.compressed : ℕ → ℕ → Cryptix.CertiAkita.BookRhs.Layout
Cryptix.CertiAkita.BookRhs.Layout.rawOne : Cryptix.CertiAkita.BookRhs.Layout
Cryptix.CertiAkita.BookRhs.Layout.rawTwo : Cryptix.CertiAkita.BookRhs.Layout
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.Layout

/--
info: def Cryptix.CertiAkita.BookRhs.layouts : Cryptix.CertiAkita.BookWire.Profile →
  Array Cryptix.CertiAkita.BookRhs.Layout :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 =>
    #[Cryptix.CertiAkita.BookRhs.Layout.compressed 1 4, Cryptix.CertiAkita.BookRhs.Layout.compressed 1 8,
      Cryptix.CertiAkita.BookRhs.Layout.compressed 6 1, Cryptix.CertiAkita.BookRhs.Layout.compressed 5 1,
      Cryptix.CertiAkita.BookRhs.Layout.compressed 5 1, Cryptix.CertiAkita.BookRhs.Layout.rawTwo,
      Cryptix.CertiAkita.BookRhs.Layout.rawOne]
  | Cryptix.CertiAkita.BookWire.Profile.nv30 =>
    #[Cryptix.CertiAkita.BookRhs.Layout.compressed 1 4, Cryptix.CertiAkita.BookRhs.Layout.compressed 3 4,
      Cryptix.CertiAkita.BookRhs.Layout.compressed 6 1, Cryptix.CertiAkita.BookRhs.Layout.compressed 5 1,
      Cryptix.CertiAkita.BookRhs.Layout.compressed 5 1, Cryptix.CertiAkita.BookRhs.Layout.rawTwo,
      Cryptix.CertiAkita.BookRhs.Layout.rawOne]
  | Cryptix.CertiAkita.BookWire.Profile.nv28 =>
    #[Cryptix.CertiAkita.BookRhs.Layout.compressed 1 8, Cryptix.CertiAkita.BookRhs.Layout.compressed 3 2,
      Cryptix.CertiAkita.BookRhs.Layout.compressed 6 1, Cryptix.CertiAkita.BookRhs.Layout.rawOne,
      Cryptix.CertiAkita.BookRhs.Layout.rawTwo, Cryptix.CertiAkita.BookRhs.Layout.rawOne]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.layouts

/--
info: def Cryptix.CertiAkita.BookRhs.Layout.first : Cryptix.CertiAkita.BookRhs.Layout → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookRhs.Layout.compressed a slices => 1 + a + slices + 1 + 2
  | Cryptix.CertiAkita.BookRhs.Layout.rawOne => 1 + 4
  | Cryptix.CertiAkita.BookRhs.Layout.rawTwo => 1 + 4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.Layout.first

/--
info: def Cryptix.CertiAkita.BookRhs.Layout.width : Cryptix.CertiAkita.BookRhs.Layout → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookRhs.Layout.compressed innerRank slices => 16
  | Cryptix.CertiAkita.BookRhs.Layout.rawOne => 64
  | Cryptix.CertiAkita.BookRhs.Layout.rawTwo => 64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.Layout.width

/--
info: def Cryptix.CertiAkita.BookRhs.Layout.cmRows : Cryptix.CertiAkita.BookRhs.Layout → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookRhs.Layout.rawTwo => 2
  | x => 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.Layout.cmRows

/--
info: def Cryptix.CertiAkita.BookRhs.Layout.scalarRow : Cryptix.CertiAkita.BookRhs.Layout → ℕ :=
fun l => l.first + l.cmRows + 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.Layout.scalarRow

/--
info: def Cryptix.CertiAkita.BookRhs.Layout.rowBits : Cryptix.CertiAkita.BookRhs.Layout → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookRhs.Layout.rawOne => 3
  | x => 4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.Layout.rowBits

/--
info: def Cryptix.CertiAkita.BookRhs.weight : Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun tau1 row => List.foldl (fun w x => w * if row.testBit x.2 = true then x.1 else 1 - x.1) 1 tau1.toList.zipIdx
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.weight

/--
info: def Cryptix.CertiAkita.BookRhs.Layout.rows : Cryptix.CertiAkita.BookRhs.Layout →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → List (List Cryptix.CertiAkita.Fp128.F) :=
fun l cm h₂ =>
  match l with
  | Cryptix.CertiAkita.BookRhs.Layout.rawTwo => [List.take 64 cm.toList, List.drop 64 cm.toList, h₂.toList]
  | x => [cm.toList, h₂.toList]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.Layout.rows

/--
info: def Cryptix.CertiAkita.BookRhs.relation : Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → List (List Cryptix.CertiAkita.Fp128.F) → Cryptix.CertiAkita.Fp128.F :=
fun alpha tau1 x x_1 =>
  List.brecOn (motive := fun x => ℕ → Cryptix.CertiAkita.Fp128.F) x_1
    (Cryptix.CertiAkita.BookRhs.relation._f alpha tau1) x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.relation

/--
info: structure Cryptix.CertiAkita.BookRhs.Claims : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookRhs.Claims.relation : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookRhs.Claims.opening : Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookRhs.Claims.mk (relation opening : Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.BookRhs.Claims
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.Claims

/--
info: def Cryptix.CertiAkita.BookRhs.compute : Cryptix.CertiAkita.BookRhs.Layout →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F →
      Cryptix.CertiAkita.Fp128.F →
        Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookRhs.Claims :=
fun l cm h₂ opening alpha tau1 =>
  { relation := Cryptix.CertiAkita.BookRhs.relation alpha tau1 l.first (l.rows cm h₂),
    opening := Cryptix.CertiAkita.BookRhs.weight tau1 l.scalarRow * opening }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.compute

/--
info: def Cryptix.CertiAkita.BookRhs.level? : Cryptix.CertiAkita.BookWire.Profile →
  ℕ →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F →
        Cryptix.CertiAkita.Fp128.F →
          Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Option Cryptix.CertiAkita.BookRhs.Claims :=
fun p level cm h₂ opening alpha tau1 => do
  let l ← (Cryptix.CertiAkita.BookRhs.layouts p)[level]?
  if cm.size = l.cmRows * l.width ∧ h₂.size = l.width ∧ tau1.size = l.rowBits then
      some (Cryptix.CertiAkita.BookRhs.compute l cm h₂ opening alpha tau1)
    else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.level?

/--
info: def Cryptix.CertiAkita.BookRhs.root? : Cryptix.CertiAkita.BookWire.Profile →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F →
      Cryptix.CertiAkita.Fp128.F →
        Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Option Cryptix.CertiAkita.BookRhs.Claims :=
fun p cm h₂ opening alpha tau1 => Cryptix.CertiAkita.BookRhs.level? p 0 cm h₂ opening alpha tau1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.root?

/--
info: def Cryptix.CertiAkita.BookLift.Model.ambient : ℕ →
  Cryptix.CertiAkita.BookSum.K → Array Cryptix.CertiAkita.BookSparse.Challenge → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun ratio a cs b =>
  match cs[b]? with
  | none => 0
  | some c => Polynomial.eval a ((Cryptix.CertiAkita.BookSum.polynomial c.row.toList).comp (Polynomial.X ^ ratio))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Model.ambient

/--
info: def Cryptix.CertiAkita.BookLift.Model.tLane : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K → ℕ → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun l v point a b row =>
  Cryptix.CertiAkita.BookOracle.Model.series v.ratio fun j =>
    a ^ (l.width * j) *
      Cryptix.CertiAkita.BookOracle.Model.powers point
        (v.z + v.e + ((b * l.innerRows + row) * v.ratio + j) * l.shape.openDigits) l.shape.openDigits l.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Model.tLane

/--
info: def Cryptix.CertiAkita.BookLift.Model.tTerm : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Cryptix.CertiAkita.BookSum.K →
      Array Cryptix.CertiAkita.Fp128.F →
        Array Cryptix.CertiAkita.Fp128.F →
          Array Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.BookSum.K :=
fun l v a point tau cs =>
  Cryptix.CertiAkita.BookOracle.Model.series l.shape.blocks fun b =>
    Cryptix.CertiAkita.BookLift.Model.ambient v.ratio a cs b *
      Cryptix.CertiAkita.BookOracle.Model.series l.innerRows fun i =>
        Cryptix.CertiAkita.BookRhs.basis tau (1 + i) * Cryptix.CertiAkita.BookLift.Model.tLane l v point a b i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Model.tTerm

/--
info: def Cryptix.CertiAkita.BookLift.Model.aLane : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun l v point a row =>
  Cryptix.CertiAkita.BookOracle.Model.series l.quotientDepth fun digit =>
    ↑l.level.basis ^ digit *
      Cryptix.CertiAkita.BookOracle.Model.series v.ratio fun j =>
        a ^ (l.width * j) *
          Cryptix.CertiAkita.BookRhs.basis point (v.aStart + (row * l.quotientDepth + digit) * v.ratio + j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Model.aLane

/--
info: def Cryptix.CertiAkita.BookLift.Model.aTerm : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Cryptix.CertiAkita.BookSum.K →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K :=
fun l v a point tau =>
  -((a ^ l.shape.dimension + 1) *
      Cryptix.CertiAkita.BookOracle.Model.series l.innerRows fun i =>
        Cryptix.CertiAkita.BookRhs.basis tau (1 + i) * Cryptix.CertiAkita.BookLift.Model.aLane l v point a i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Model.aTerm

/--
info: def Cryptix.CertiAkita.BookLift.Model.bTerm : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Cryptix.CertiAkita.BookSum.K →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K :=
fun l v a point tau =>
  -((a ^ l.width + 1) *
      Cryptix.CertiAkita.BookOracle.Model.series l.slices fun i =>
        Cryptix.CertiAkita.BookRhs.basis tau (1 + l.innerRows + i) *
          Cryptix.CertiAkita.BookOracle.Model.powers point (v.bStart + i * l.quotientDepth) l.quotientDepth
            l.level.basis)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Model.bTerm

/--
info: def Cryptix.CertiAkita.BookLift.Model.dTerm : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookLift.Volumes →
    Cryptix.CertiAkita.BookSum.K →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K :=
fun l v a point tau =>
  -((a ^ l.width + 1) * Cryptix.CertiAkita.BookRhs.basis tau (1 + l.innerRows + l.slices) *
      Cryptix.CertiAkita.BookOracle.Model.powers point v.dStart l.quotientDepth l.level.basis)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Model.dTerm

/--
info: def Cryptix.CertiAkita.BookLift.Model.total : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F →
      Cryptix.CertiAkita.BookSum.K → Array Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.BookSum.K :=
fun l r tau a cs =>
  have v := Cryptix.CertiAkita.BookLift.volumes l;
  have point := Cryptix.CertiAkita.BookOracle.high r l.level.lowBits;
  Cryptix.CertiAkita.BookOracle.Model.window a r l.level.lowBits *
    (Cryptix.CertiAkita.BookLift.Model.tTerm l v a point tau cs +
      (Cryptix.CertiAkita.BookLift.Model.aTerm l v a point tau +
          Cryptix.CertiAkita.BookLift.Model.bTerm l v a point tau +
        Cryptix.CertiAkita.BookLift.Model.dTerm l v a point tau))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Model.total

/--
info: def Cryptix.CertiAkita.BookLift.Aligned : Cryptix.CertiAkita.BookOracle.Plan → Prop :=
fun l =>
  have v := Cryptix.CertiAkita.BookLift.volumes l;
  0 < v.ratio ∧
    v.ratio * l.width = l.shape.dimension ∧
      v.ratio = 2 ^ Cryptix.CertiAkita.BookPacking.packingBits l ∧
        v.z * l.width = l.zLen ∧
          v.e * l.width = l.eLen ∧
            v.t * l.width = l.tLen ∧
              v.t = l.shape.blocks * l.innerRows * v.ratio * l.shape.openDigits ∧
                v.aStart * l.width = l.body + l.quotientDepth * l.width ∧
                  v.bStart = v.aStart + l.innerRows * l.quotientDepth * v.ratio ∧
                    v.dStart = v.bStart + l.slices * l.quotientDepth ∧
                      (v.dStart + l.quotientDepth) * l.width = l.firstStart ∧
                        v.dStart + l.quotientDepth ≤ 2 ^ (l.level.rounds - l.level.lowBits) ∧
                          1 + l.innerRows + l.slices + 1 + 2 = l.rhs.first ∧
                            1 + l.innerRows + l.slices < 2 ^ l.rhs.rowBits
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookLift.Aligned

/--
info: def Cryptix.CertiAkita.BookPacking.Model.challenge : Cryptix.CertiAkita.BookSum.K →
  Array Cryptix.CertiAkita.BookSparse.Challenge → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun a cs i =>
  match cs[i]? with
  | none => 0
  | some c => Polynomial.eval a (Cryptix.CertiAkita.BookSum.polynomial c.row.toList)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Model.challenge

/--
info: def Cryptix.CertiAkita.BookPacking.Model.row : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun l r i =>
  Cryptix.CertiAkita.BookOracle.Model.powers (Cryptix.CertiAkita.BookOracle.high r l.level.lowBits)
    (l.zLen / l.width + i * l.shape.openDigits) l.shape.openDigits l.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Model.row

/--
info: def Cryptix.CertiAkita.BookPacking.Model.eTerm : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookSum.K →
    Cryptix.CertiAkita.BookSum.K →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.BookSum.K :=
fun l a consistency r cs =>
  consistency * Cryptix.CertiAkita.BookOracle.Model.window a r l.level.lowBits *
    Cryptix.CertiAkita.BookOracle.Model.series l.shape.blocks fun i =>
      Cryptix.CertiAkita.BookPacking.Model.challenge a cs i * Cryptix.CertiAkita.BookPacking.Model.row l r i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Model.eTerm

/--
info: def Cryptix.CertiAkita.BookPacking.Model.qTerm : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookSum.K →
    Cryptix.CertiAkita.BookSum.K → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K :=
fun l a consistency r =>
  -(consistency * (a ^ l.width + 1) * Cryptix.CertiAkita.BookOracle.Model.window a r l.level.lowBits *
      Cryptix.CertiAkita.BookOracle.Model.powers (Cryptix.CertiAkita.BookOracle.high r l.level.lowBits)
        (l.body / l.width) l.quotientDepth l.level.basis)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Model.qTerm

/--
info: def Cryptix.CertiAkita.BookPacking.Model.openingTerm : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookSum.K →
    Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K :=
fun l opening input r =>
  opening *
      Cryptix.CertiAkita.BookOracle.Model.overlap
        (input.extract (Cryptix.CertiAkita.BookPacking.packingBits l) (Cryptix.CertiAkita.BookPacking.ringBits l))
        (Cryptix.CertiAkita.BookOracle.low r l.level.lowBits) *
    Cryptix.CertiAkita.BookOracle.Model.series l.shape.blocks fun i =>
      Cryptix.CertiAkita.BookRhs.basis
          (Cryptix.CertiAkita.BookOracle.high input (Cryptix.CertiAkita.BookPacking.ringBits l + l.shape.positionBits))
          i *
        Cryptix.CertiAkita.BookPacking.Model.row l r i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Model.openingTerm

/--
info: def Cryptix.CertiAkita.BookPacking.Model.zBlock : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K :=
fun l input r =>
  Cryptix.CertiAkita.BookOracle.Model.series (2 ^ l.shape.positionBits) fun i =>
    Cryptix.CertiAkita.BookRhs.basis
        (input.extract (Cryptix.CertiAkita.BookPacking.ringBits l)
          (Cryptix.CertiAkita.BookPacking.ringBits l + l.shape.positionBits))
        i *
      Cryptix.CertiAkita.BookOracle.Model.series l.shape.innerDigits fun j =>
        ↑(Cryptix.CertiAkita.BookPacking.innerBase l) ^ j *
          Cryptix.CertiAkita.BookOracle.Model.powers
            (Cryptix.CertiAkita.BookOracle.high r (Cryptix.CertiAkita.BookPacking.ringBits l))
            ((i * l.shape.innerDigits + j) * l.shape.depth) l.shape.depth l.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Model.zBlock

/--
info: def Cryptix.CertiAkita.BookPacking.Model.zTerm : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookSum.K →
    Cryptix.CertiAkita.BookSum.K →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K :=
fun l a consistency input r =>
  -(consistency *
          Cryptix.CertiAkita.BookOracle.Model.overlap
            (Cryptix.CertiAkita.BookOracle.low input (Cryptix.CertiAkita.BookPacking.packingBits l))
            (Cryptix.CertiAkita.BookOracle.low r (Cryptix.CertiAkita.BookPacking.packingBits l)) *
        Cryptix.CertiAkita.BookOracle.Model.window a
          (Cryptix.CertiAkita.BookOracle.high r (Cryptix.CertiAkita.BookPacking.packingBits l)) l.level.lowBits *
      Cryptix.CertiAkita.BookPacking.Model.zBlock l input r)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Model.zTerm

/--
info: def Cryptix.CertiAkita.BookPacking.Model.total : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F →
        Cryptix.CertiAkita.BookSum.K → Array Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.BookSum.K :=
fun l input r tau a cs =>
  Cryptix.CertiAkita.BookPacking.Model.eTerm l a (Cryptix.CertiAkita.BookRhs.basis tau 0) r cs +
      Cryptix.CertiAkita.BookPacking.Model.qTerm l a (Cryptix.CertiAkita.BookRhs.basis tau 0) r +
    (Cryptix.CertiAkita.BookPacking.Model.openingTerm l (Cryptix.CertiAkita.BookRhs.basis tau l.rhs.scalarRow) input r +
      Cryptix.CertiAkita.BookPacking.Model.zTerm l a (Cryptix.CertiAkita.BookRhs.basis tau 0) input r)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Model.total

/--
info: def Cryptix.CertiAkita.BookPacking.Geometry : Cryptix.CertiAkita.BookOracle.Plan → Prop :=
fun l =>
  l.shape.dimension = 2 ^ Cryptix.CertiAkita.BookPacking.ringBits l ∧
    Cryptix.CertiAkita.BookPacking.packingBits l + l.level.lowBits = Cryptix.CertiAkita.BookPacking.ringBits l ∧
      l.shape.dimension = 2 ^ Cryptix.CertiAkita.BookPacking.packingBits l * l.width ∧
        Cryptix.CertiAkita.BookPacking.ringBits l + l.shape.positionBits ≤ l.shape.inputBits ∧
          Cryptix.CertiAkita.BookPacking.ringBits l ≤ l.level.rounds ∧
            l.shape.blocks ≤
                2 ^ (l.shape.inputBits - (Cryptix.CertiAkita.BookPacking.ringBits l + l.shape.positionBits)) ∧
              l.zLen % l.width = 0 ∧
                l.body % l.width = 0 ∧
                  l.zLen + l.eLen ≤ l.body ∧
                    l.body + l.quotientDepth * l.width ≤ l.shape.fields ∧
                      l.shape.fields ≤ 2 ^ l.level.rounds ∧
                        l.shape.openDigits = 43 ∧
                          l.quotientDepth = 43 ∧
                            l.level.basis = 8 ∧
                              (l.shape.innerDigits = 8 ∧ Cryptix.CertiAkita.BookPacking.innerBase l = 65536 ∨
                                l.shape.innerDigits = 1 ∧ Cryptix.CertiAkita.BookPacking.innerBase l = 8)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Geometry

/--
info: def Cryptix.CertiAkita.BookPacking.Sized : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.BookSparse.Challenge → Prop :=
fun l input r tau cs =>
  input.size = l.shape.inputBits ∧
    r.size = l.level.rounds ∧ tau.size = l.rhs.rowBits ∧ cs.size = l.shape.blocks ∧ ∀ c ∈ cs, c.row.size = l.width
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookPacking.Sized

/--
info: def Cryptix.CertiAkita.BookReduced.Model.lane : Cryptix.CertiAkita.Book.Equation → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun e =>
  Cryptix.CertiAkita.BookOracle.Model.shift false (Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha) 6
    e.body.challenges
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookReduced.Model.lane

/--
info: def Cryptix.CertiAkita.BookReduced.Model.challenge : Cryptix.CertiAkita.Book.Equation →
  Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.BookSum.K :=
fun e c =>
  Cryptix.CertiAkita.BookOracle.Model.series 64 fun i =>
    Cryptix.CertiAkita.BookReduced.Model.lane e i * Cryptix.CertiAkita.Fp128.Ext.scalar (c.row.getD i 0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookReduced.Model.challenge

/--
info: def Cryptix.CertiAkita.BookReduced.Model.block : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p tau lanes i =>
  have depth := p.shape.openDigits;
  have radix := p.level.basis;
  Cryptix.CertiAkita.BookRhs.basis tau 0 *
      Cryptix.CertiAkita.BookOracle.Model.powers lanes (p.zLen / 64 + i * depth) depth radix +
    Cryptix.CertiAkita.BookOracle.Model.series p.innerRows fun j =>
      Cryptix.CertiAkita.BookRhs.basis tau (1 + j) *
        Cryptix.CertiAkita.BookOracle.Model.powers lanes ((p.zLen + p.eLen) / 64 + (i * p.innerRows + j) * depth) depth
          radix
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookReduced.Model.block

/--
info: def Cryptix.CertiAkita.BookReduced.Model.z : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K :=
fun p input lanes =>
  Cryptix.CertiAkita.BookOracle.Model.series (2 ^ p.shape.positionBits) fun i =>
    Cryptix.CertiAkita.BookRhs.basis (input.extract 6 (6 + p.shape.positionBits)) i *
      Cryptix.CertiAkita.BookOracle.Model.powers lanes (i * p.shape.depth) p.shape.depth p.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookReduced.Model.z

/--
info: def Cryptix.CertiAkita.BookReduced.Model.structured : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → Array Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.BookSum.K :=
fun p e cs =>
  have tau := e.stage.prepared.tau1;
  have lanes := Cryptix.CertiAkita.BookOracle.high e.body.challenges 6;
  (List.map
        (fun pair =>
          Cryptix.CertiAkita.BookReduced.Model.challenge e pair.1 *
            Cryptix.CertiAkita.BookReduced.Model.block p tau lanes pair.2)
        cs.toList.zipIdx).sum -
    Cryptix.CertiAkita.BookRhs.basis tau 0 * Cryptix.CertiAkita.BookReduced.Model.lane e 0 *
      Cryptix.CertiAkita.BookReduced.Model.z p e.input.point lanes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookReduced.Model.structured

/--
info: def Cryptix.CertiAkita.BookRhs.dot : Cryptix.CertiAkita.Fp128.F →
  List Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun alpha cs => (List.map (fun x => alpha ^ x.2 * x.1) cs.zipIdx).sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.dot

/--
info: def Cryptix.CertiAkita.BookRhs.matrix : Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → List (List Cryptix.CertiAkita.Fp128.F) → Cryptix.CertiAkita.Fp128.F :=
fun alpha tau1 rs =>
  (List.map (fun x => Cryptix.CertiAkita.BookRhs.weight tau1 x.2 * Cryptix.CertiAkita.BookRhs.dot alpha x.1)
      rs.zipIdx).sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.matrix

/--
info: def Cryptix.CertiAkita.BookRhs.rootFirst : Cryptix.CertiAkita.BookWire.Profile → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 => 9
  | Cryptix.CertiAkita.BookWire.Profile.nv30 => 9
  | Cryptix.CertiAkita.BookWire.Profile.nv28 => 13
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.rootFirst

/--
info: def Cryptix.CertiAkita.BookRhs.basis : Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun tau1 i =>
  (List.map
      (fun x =>
        if i.testBit x.2 = true then Cryptix.CertiAkita.Fp128.Ext.scalar x.1
        else 1 - Cryptix.CertiAkita.Fp128.Ext.scalar x.1)
      tau1.toList.zipIdx).prod
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.basis

/--
info: def Cryptix.CertiAkita.BookRhs.interpolate : Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → List (List Cryptix.CertiAkita.Fp128.F) → Cryptix.CertiAkita.BookSum.K :=
fun alpha tau1 rows =>
  (List.map
      (fun r =>
        Cryptix.CertiAkita.BookRhs.basis tau1 r.2 *
          Polynomial.eval (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) (Cryptix.CertiAkita.BookSum.polynomial r.1))
      rows.zipIdx).sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.interpolate

/--
info: def Cryptix.CertiAkita.BookRhs.Realizes : Cryptix.CertiAkita.BookRhs.Layout →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F →
      Cryptix.CertiAkita.Fp128.F →
        Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookRhs.Claims → Prop :=
fun l cm h₂ opening alpha tau1 out =>
  ∀ (pad : List (List Cryptix.CertiAkita.Fp128.F)),
    pad.length = l.first →
      (∀ r ∈ pad, ∀ x ∈ r, x = 0) →
        Cryptix.CertiAkita.Fp128.Ext.scalar out.relation =
            Cryptix.CertiAkita.BookRhs.interpolate alpha tau1 (pad ++ l.rows cm h₂) ∧
          Cryptix.CertiAkita.Fp128.Ext.scalar out.opening =
            Cryptix.CertiAkita.BookRhs.basis tau1 (pad ++ l.rows cm h₂).length *
              Cryptix.CertiAkita.Fp128.Ext.scalar opening
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookRhs.Realizes

/--
info: Cryptix.CertiAkita.BookReduced.functional_size : ∀ (e : Cryptix.CertiAkita.Book.Equation),
  (Cryptix.CertiAkita.BookReduced.functional e).size = 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookReduced.functional_size

/--
info: Cryptix.CertiAkita.BookRhs.level?_iff : ∀ (p : Cryptix.CertiAkita.BookWire.Profile) (level : ℕ)
  (cm h₂ : Array Cryptix.CertiAkita.Fp128.F) (opening alpha : Cryptix.CertiAkita.Fp128.F)
  (tau1 : Array Cryptix.CertiAkita.Fp128.F) (out : Cryptix.CertiAkita.BookRhs.Claims),
  Cryptix.CertiAkita.BookRhs.level? p level cm h₂ opening alpha tau1 = some out ↔
    ∃ l,
      (Cryptix.CertiAkita.BookRhs.layouts p)[level]? = some l ∧
        cm.size = l.cmRows * l.width ∧
          h₂.size = l.width ∧
            tau1.size = l.rowBits ∧ out = Cryptix.CertiAkita.BookRhs.compute l cm h₂ opening alpha tau1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.level?_iff

/--
info: @Cryptix.CertiAkita.BookLift.weight_iff : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {e : Cryptix.CertiAkita.Book.Equation} {cs : Array Cryptix.CertiAkita.BookSparse.Challenge}
  {w : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookLift.weight? p e cs = some w ↔
    ∃ l,
      Cryptix.CertiAkita.BookOracle.plan? p e.index = some l ∧
        e.index < 2 ∧
          Cryptix.CertiAkita.BookLift.Aligned l ∧
            Cryptix.CertiAkita.BookPacking.Geometry l ∧
              Cryptix.CertiAkita.BookPacking.Sized l e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
                Cryptix.CertiAkita.Fp128.Ext.scalar w =
                  Cryptix.CertiAkita.BookLift.Model.total l e.body.challenges e.stage.prepared.tau1
                    (Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha) cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.weight_iff

/--
info: @Cryptix.CertiAkita.BookLift.paired_iff : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {e : Cryptix.CertiAkita.Book.Equation} {cs : Array Cryptix.CertiAkita.BookSparse.Challenge}
  {w v : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookLift.weight? p e cs = some w ∧ Cryptix.CertiAkita.BookPacking.weight? p e cs = some v ↔
    ∃ l,
      Cryptix.CertiAkita.BookOracle.plan? p e.index = some l ∧
        e.index < 2 ∧
          Cryptix.CertiAkita.BookLift.Aligned l ∧
            Cryptix.CertiAkita.BookPacking.Geometry l ∧
              Cryptix.CertiAkita.BookPacking.Sized l e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
                Cryptix.CertiAkita.Fp128.Ext.scalar w =
                    Cryptix.CertiAkita.BookLift.Model.total l e.body.challenges e.stage.prepared.tau1
                      (Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha) cs ∧
                  Cryptix.CertiAkita.Fp128.Ext.scalar v =
                    Cryptix.CertiAkita.BookPacking.Model.total l e.input.point e.body.challenges e.stage.prepared.tau1
                      (Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha) cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.paired_iff

/--
info: Cryptix.CertiAkita.BookLift.Model.scalar_ambient : ∀ (ratio : ℕ) (alpha : Cryptix.CertiAkita.Fp128.F)
  (cs : Array Cryptix.CertiAkita.BookSparse.Challenge) (b : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookPacking.challengeAt (alpha ^ ratio) cs b) =
    Cryptix.CertiAkita.BookLift.Model.ambient ratio (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) cs b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.Model.scalar_ambient

/--
info: Cryptix.CertiAkita.BookLift.Model.scalar_tRow : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (v : Cryptix.CertiAkita.BookLift.Volumes) (point : Array Cryptix.CertiAkita.Fp128.F)
  (alpha : Cryptix.CertiAkita.Fp128.F) (b row : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookLift.tRow l v point (alpha ^ l.width) b row) =
    Cryptix.CertiAkita.BookLift.Model.tLane l v point (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) b row
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.Model.scalar_tRow

/--
info: Cryptix.CertiAkita.BookLift.Model.scalar_structured : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (v : Cryptix.CertiAkita.BookLift.Volumes) (alpha : Cryptix.CertiAkita.Fp128.F)
  (point tau : Array Cryptix.CertiAkita.Fp128.F) (cs : Array Cryptix.CertiAkita.BookSparse.Challenge),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookLift.structured l v alpha point tau cs) =
    Cryptix.CertiAkita.BookLift.Model.tTerm l v (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) point tau cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.Model.scalar_structured

/--
info: Cryptix.CertiAkita.BookLift.Model.scalar_aRow : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (v : Cryptix.CertiAkita.BookLift.Volumes) (point : Array Cryptix.CertiAkita.Fp128.F)
  (alpha : Cryptix.CertiAkita.Fp128.F) (row : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookLift.aRow l v point (alpha ^ l.width) row) =
    Cryptix.CertiAkita.BookLift.Model.aLane l v point (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) row
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.Model.scalar_aRow

/--
info: Cryptix.CertiAkita.BookLift.Model.scalar_inner : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (v : Cryptix.CertiAkita.BookLift.Volumes) (alpha : Cryptix.CertiAkita.Fp128.F)
  (point tau : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookLift.inner l v alpha point tau) =
    Cryptix.CertiAkita.BookLift.Model.aTerm l v (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) point tau
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.Model.scalar_inner

/--
info: Cryptix.CertiAkita.BookLift.Model.scalar_outer : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (v : Cryptix.CertiAkita.BookLift.Volumes) (alpha : Cryptix.CertiAkita.Fp128.F)
  (point tau : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookLift.outer l v alpha point tau) =
    Cryptix.CertiAkita.BookLift.Model.bTerm l v (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) point tau
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.Model.scalar_outer

/--
info: Cryptix.CertiAkita.BookLift.Model.scalar_opening : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (v : Cryptix.CertiAkita.BookLift.Volumes) (alpha : Cryptix.CertiAkita.Fp128.F)
  (point tau : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookLift.opening l v alpha point tau) =
    Cryptix.CertiAkita.BookLift.Model.dTerm l v (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) point tau
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.Model.scalar_opening

/--
info: Cryptix.CertiAkita.BookLift.Model.scalar_total : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (r tau : Array Cryptix.CertiAkita.Fp128.F) (alpha : Cryptix.CertiAkita.Fp128.F)
  (cs : Array Cryptix.CertiAkita.BookSparse.Challenge),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookLift.components l r tau alpha cs).total =
    Cryptix.CertiAkita.BookLift.Model.total l r tau (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.Model.scalar_total

/--
info: Cryptix.CertiAkita.BookLift.pinned : ∀ (p : Cryptix.CertiAkita.BookWire.Profile),
  ((List.range (Cryptix.CertiAkita.BookOracle.shapes p).size).all fun i =>
      match Cryptix.CertiAkita.BookOracle.plan? p i with
      | none => false
      | some l => decide (i < 2 → Cryptix.CertiAkita.BookLift.Aligned l)) =
    true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.pinned

/--
info: @Cryptix.CertiAkita.BookLift.selected : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {l : Cryptix.CertiAkita.BookOracle.Plan},
  Cryptix.CertiAkita.BookOracle.plan? p i = some l → i < 2 → Cryptix.CertiAkita.BookLift.Aligned l
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.selected

/--
info: @Cryptix.CertiAkita.BookLift.components_iff : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {e : Cryptix.CertiAkita.Book.Equation} {cs : Array Cryptix.CertiAkita.BookSparse.Challenge}
  {out : Cryptix.CertiAkita.BookLift.Components},
  Cryptix.CertiAkita.BookLift.components? p e cs = some out ↔
    ∃ l,
      Cryptix.CertiAkita.BookOracle.plan? p e.index = some l ∧
        e.index < 2 ∧
          Cryptix.CertiAkita.BookLift.Aligned l ∧
            Cryptix.CertiAkita.BookPacking.Geometry l ∧
              Cryptix.CertiAkita.BookPacking.Sized l e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
                Cryptix.CertiAkita.BookLift.components l e.body.challenges e.stage.prepared.tau1 e.stage.prepared.alpha
                    cs =
                  out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookLift.components_iff

/--
info: @Cryptix.CertiAkita.BookPacking.weight_iff : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {e : Cryptix.CertiAkita.Book.Equation} {cs : Array Cryptix.CertiAkita.BookSparse.Challenge}
  {w : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookPacking.weight? p e cs = some w ↔
    ∃ l,
      Cryptix.CertiAkita.BookOracle.plan? p e.index = some l ∧
        e.index < 2 ∧
          Cryptix.CertiAkita.BookPacking.Geometry l ∧
            Cryptix.CertiAkita.BookPacking.Sized l e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
              Cryptix.CertiAkita.Fp128.Ext.scalar w =
                Cryptix.CertiAkita.BookPacking.Model.total l e.input.point e.body.challenges e.stage.prepared.tau1
                  (Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha) cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.weight_iff

/--
info: Cryptix.CertiAkita.BookPacking.Model.scalar_challenge : ∀ (alpha : Cryptix.CertiAkita.Fp128.F)
  (cs : Array Cryptix.CertiAkita.BookSparse.Challenge) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookPacking.challengeAt alpha cs i) =
    Cryptix.CertiAkita.BookPacking.Model.challenge (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) cs i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.Model.scalar_challenge

/--
info: Cryptix.CertiAkita.BookPacking.Model.scalar_row : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (r : Array Cryptix.CertiAkita.Fp128.F),
  ∀ i < l.shape.blocks,
    Cryptix.CertiAkita.Fp128.Ext.scalar ((Cryptix.CertiAkita.BookPacking.eRows l r).getD i 0) =
      Cryptix.CertiAkita.BookPacking.Model.row l r i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.Model.scalar_row

/--
info: Cryptix.CertiAkita.BookPacking.Model.scalar_affine : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (alpha consistency : Cryptix.CertiAkita.Fp128.F) (r : Array Cryptix.CertiAkita.Fp128.F)
  (cs : Array Cryptix.CertiAkita.BookSparse.Challenge),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookPacking.affine l alpha consistency r cs (Cryptix.CertiAkita.BookPacking.eRows l r)) =
    Cryptix.CertiAkita.BookPacking.Model.eTerm l (Cryptix.CertiAkita.Fp128.Ext.scalar alpha)
      (Cryptix.CertiAkita.Fp128.Ext.scalar consistency) r cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.Model.scalar_affine

/--
info: Cryptix.CertiAkita.BookPacking.Model.scalar_quotient : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (alpha consistency : Cryptix.CertiAkita.Fp128.F) (r : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookPacking.quotient l alpha consistency r) =
    Cryptix.CertiAkita.BookPacking.Model.qTerm l (Cryptix.CertiAkita.Fp128.Ext.scalar alpha)
      (Cryptix.CertiAkita.Fp128.Ext.scalar consistency) r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.Model.scalar_quotient

/--
info: Cryptix.CertiAkita.BookPacking.Model.scalar_direct : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (opening : Cryptix.CertiAkita.Fp128.F) (input r : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookPacking.direct l opening input r (Cryptix.CertiAkita.BookPacking.eRows l r)) =
    Cryptix.CertiAkita.BookPacking.Model.openingTerm l (Cryptix.CertiAkita.Fp128.Ext.scalar opening) input r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.Model.scalar_direct

/--
info: Cryptix.CertiAkita.BookPacking.Model.scalar_zRows : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (input r : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookPacking.zRows l input r) =
    Cryptix.CertiAkita.BookPacking.Model.zBlock l input r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.Model.scalar_zRows

/--
info: Cryptix.CertiAkita.BookPacking.Model.scalar_z : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (alpha consistency : Cryptix.CertiAkita.Fp128.F) (input r : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookPacking.packingZ l alpha consistency input r) =
    Cryptix.CertiAkita.BookPacking.Model.zTerm l (Cryptix.CertiAkita.Fp128.Ext.scalar alpha)
      (Cryptix.CertiAkita.Fp128.Ext.scalar consistency) input r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.Model.scalar_z

/--
info: Cryptix.CertiAkita.BookPacking.Model.scalar_total : ∀ (l : Cryptix.CertiAkita.BookOracle.Plan)
  (input r tau : Array Cryptix.CertiAkita.Fp128.F) (alpha : Cryptix.CertiAkita.Fp128.F)
  (cs : Array Cryptix.CertiAkita.BookSparse.Challenge),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookPacking.components l input r tau alpha cs).total =
    Cryptix.CertiAkita.BookPacking.Model.total l input r tau (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.Model.scalar_total

/--
info: Cryptix.CertiAkita.BookPacking.pinned : ∀ (p : Cryptix.CertiAkita.BookWire.Profile),
  ((List.range (Cryptix.CertiAkita.BookOracle.shapes p).size).all fun i =>
      match Cryptix.CertiAkita.BookOracle.plan? p i with
      | none => false
      | some l =>
        decide
          ((l.level.packing = true ↔ i < 2) ∧ (l.level.packing = true → Cryptix.CertiAkita.BookPacking.Geometry l))) =
    true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.pinned

/--
info: @Cryptix.CertiAkita.BookPacking.selected : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {l : Cryptix.CertiAkita.BookOracle.Plan},
  Cryptix.CertiAkita.BookOracle.plan? p i = some l →
    (l.level.packing = true ↔ i < 2) ∧ (l.level.packing = true → Cryptix.CertiAkita.BookPacking.Geometry l)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.selected

/--
info: @Cryptix.CertiAkita.BookPacking.fits_iff : ∀ {l : Cryptix.CertiAkita.BookOracle.Plan}
  {input r tau : Array Cryptix.CertiAkita.Fp128.F} {cs : Array Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookPacking.fits l input r tau cs = true ↔
    l.level.packing = true ∧ Cryptix.CertiAkita.BookPacking.Sized l input r tau cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.fits_iff

/--
info: @Cryptix.CertiAkita.BookPacking.Sized.axes : ∀ {l : Cryptix.CertiAkita.BookOracle.Plan}
  {input r tau : Array Cryptix.CertiAkita.Fp128.F} {cs : Array Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookPacking.Geometry l →
    Cryptix.CertiAkita.BookPacking.Sized l input r tau cs →
      (Cryptix.CertiAkita.BookOracle.low input (Cryptix.CertiAkita.BookPacking.packingBits l)).size =
          Cryptix.CertiAkita.BookPacking.packingBits l ∧
        (input.extract (Cryptix.CertiAkita.BookPacking.packingBits l)
                (Cryptix.CertiAkita.BookPacking.ringBits l)).size =
            l.level.lowBits ∧
          (input.extract (Cryptix.CertiAkita.BookPacking.ringBits l)
                  (Cryptix.CertiAkita.BookPacking.ringBits l + l.shape.positionBits)).size =
              l.shape.positionBits ∧
            l.shape.blocks ≤
                2 ^
                  (Cryptix.CertiAkita.BookOracle.high input
                      (Cryptix.CertiAkita.BookPacking.ringBits l + l.shape.positionBits)).size ∧
              (Cryptix.CertiAkita.BookOracle.low r l.level.lowBits).size = l.level.lowBits ∧
                (Cryptix.CertiAkita.BookOracle.low
                      (Cryptix.CertiAkita.BookOracle.high r (Cryptix.CertiAkita.BookPacking.packingBits l))
                      l.level.lowBits).size =
                  l.level.lowBits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.Sized.axes

/--
info: @Cryptix.CertiAkita.BookPacking.components_iff : ∀ {p : Cryptix.CertiAkita.BookWire.Profile}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge} {e : Cryptix.CertiAkita.Book.Equation}
  {out : Cryptix.CertiAkita.BookPacking.Components},
  Cryptix.CertiAkita.BookPacking.components? p e cs = some out ↔
    ∃ l,
      Cryptix.CertiAkita.BookOracle.plan? p e.index = some l ∧
        e.index < 2 ∧
          Cryptix.CertiAkita.BookPacking.Geometry l ∧
            Cryptix.CertiAkita.BookPacking.Sized l e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
              Cryptix.CertiAkita.BookPacking.components l e.input.point e.body.challenges e.stage.prepared.tau1
                  e.stage.prepared.alpha cs =
                out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookPacking.components_iff

/--
info: Cryptix.CertiAkita.BookReduced.Model.scalar_functional : ∀ (e : Cryptix.CertiAkita.Book.Equation),
  ∀ i < 64,
    Cryptix.CertiAkita.Fp128.Ext.scalar ((Cryptix.CertiAkita.BookReduced.functional e).getD i 0) =
      Cryptix.CertiAkita.BookReduced.Model.lane e i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookReduced.Model.scalar_functional

/--
info: Cryptix.CertiAkita.BookReduced.Model.scalar_multiplier : ∀ (e : Cryptix.CertiAkita.Book.Equation)
  (c : Cryptix.CertiAkita.BookSparse.Challenge),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookReduced.multiplier (Cryptix.CertiAkita.BookReduced.functional e) c) =
    Cryptix.CertiAkita.BookReduced.Model.challenge e c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookReduced.Model.scalar_multiplier

/--
info: Cryptix.CertiAkita.BookReduced.Model.scalar_cell : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (tau lanes : Array Cryptix.CertiAkita.Fp128.F) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookReduced.cell p tau lanes i) =
    Cryptix.CertiAkita.BookReduced.Model.block p tau lanes i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookReduced.Model.scalar_cell

/--
info: Cryptix.CertiAkita.BookReduced.Model.scalar_response : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (input lanes : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookReduced.response p input lanes) =
    Cryptix.CertiAkita.BookReduced.Model.z p input lanes
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookReduced.Model.scalar_response

/--
info: Cryptix.CertiAkita.BookReduced.Model.scalar_evaluate : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (cs : Array Cryptix.CertiAkita.BookSparse.Challenge),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookReduced.evaluate p e cs) =
    Cryptix.CertiAkita.BookReduced.Model.structured p e cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookReduced.Model.scalar_evaluate

/--
info: Cryptix.CertiAkita.BookReduced.weight_iff : ∀ (profile : Cryptix.CertiAkita.BookWire.Profile)
  (e : Cryptix.CertiAkita.Book.Equation) (cs : Array Cryptix.CertiAkita.BookSparse.Challenge)
  (x : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookReduced.weight? profile e cs = some x ↔
    ∃ p,
      Cryptix.CertiAkita.BookOracle.Inputs profile e p cs ∧
        p.level.packing = false ∧
          Cryptix.CertiAkita.BookReduced.Model.structured p e cs = Cryptix.CertiAkita.Fp128.Ext.scalar x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookReduced.weight_iff

/--
info: Cryptix.CertiAkita.BookRhs.level_count : ∀ (p : Cryptix.CertiAkita.BookWire.Profile),
  (Cryptix.CertiAkita.BookRhs.layouts p).size + 1 = (Cryptix.CertiAkita.BookWire.levels p).length
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.level_count

/--
info: @Cryptix.CertiAkita.BookRhs.row_bits : ∀ {p : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {l : Cryptix.CertiAkita.BookRhs.Layout},
  (Cryptix.CertiAkita.BookRhs.layouts p)[i]? = some l → 2 ^ (l.rowBits - 1) ≤ l.scalarRow ∧ l.scalarRow < 2 ^ l.rowBits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.row_bits

/--
info: Cryptix.CertiAkita.BookRhs.Layout.flatten : ∀ (l : Cryptix.CertiAkita.BookRhs.Layout)
  (cm h₂ : Array Cryptix.CertiAkita.Fp128.F), (l.rows cm h₂).flatten = cm.toList ++ h₂.toList
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.Layout.flatten

/--
info: Cryptix.CertiAkita.BookRhs.Layout.widths : ∀ (l : Cryptix.CertiAkita.BookRhs.Layout)
  (cm h₂ : Array Cryptix.CertiAkita.Fp128.F),
  cm.size = l.cmRows * l.width → h₂.size = l.width → ∀ r ∈ l.rows cm h₂, r.length = l.width
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.Layout.widths

/--
info: Cryptix.CertiAkita.BookRhs.Layout.last : ∀ (l : Cryptix.CertiAkita.BookRhs.Layout)
  (cm h₂ : Array Cryptix.CertiAkita.Fp128.F), l.first + (l.rows cm h₂).length = l.scalarRow
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.Layout.last

/--
info: Cryptix.CertiAkita.BookRhs.weight_eq : ∀ (tau1 : Array Cryptix.CertiAkita.Fp128.F) (row : ℕ),
  Cryptix.CertiAkita.BookRhs.weight tau1 row =
    (List.map (fun x => if row.testBit x.2 = true then x.1 else 1 - x.1) tau1.toList.zipIdx).prod
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.weight_eq

/--
info: Cryptix.CertiAkita.BookRhs.eval_eq_dot : ∀ (alpha : Cryptix.CertiAkita.Fp128.F) (cs : List Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSum.eval alpha cs = Cryptix.CertiAkita.BookRhs.dot alpha cs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.eval_eq_dot

/--
info: Cryptix.CertiAkita.BookRhs.matrix_eq : ∀ (alpha : Cryptix.CertiAkita.Fp128.F) (tau1 : Array Cryptix.CertiAkita.Fp128.F)
  (rs : List (List Cryptix.CertiAkita.Fp128.F)),
  Cryptix.CertiAkita.BookRhs.matrix alpha tau1 rs = Cryptix.CertiAkita.BookRhs.relation alpha tau1 0 rs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.matrix_eq

/--
info: Cryptix.CertiAkita.BookRhs.compute_matrix : ∀ (l : Cryptix.CertiAkita.BookRhs.Layout)
  (cm h₂ : Array Cryptix.CertiAkita.Fp128.F) (opening alpha : Cryptix.CertiAkita.Fp128.F)
  (tau1 : Array Cryptix.CertiAkita.Fp128.F) (pad : List (List Cryptix.CertiAkita.Fp128.F)),
  pad.length = l.first →
    (∀ r ∈ pad, ∀ x ∈ r, x = 0) →
      Cryptix.CertiAkita.BookRhs.compute l cm h₂ opening alpha tau1 =
        { relation := Cryptix.CertiAkita.BookRhs.matrix alpha tau1 (pad ++ l.rows cm h₂),
          opening := Cryptix.CertiAkita.BookRhs.weight tau1 (pad ++ l.rows cm h₂).length * opening }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.compute_matrix

/--
info: Cryptix.CertiAkita.BookRhs.root?_iff : ∀ (p : Cryptix.CertiAkita.BookWire.Profile)
  (cm h₂ : Array Cryptix.CertiAkita.Fp128.F) (opening alpha : Cryptix.CertiAkita.Fp128.F)
  (tau1 : Array Cryptix.CertiAkita.Fp128.F) (out : Cryptix.CertiAkita.BookRhs.Claims),
  Cryptix.CertiAkita.BookRhs.root? p cm h₂ opening alpha tau1 = some out ↔
    cm.size = 16 ∧
      h₂.size = 16 ∧
        tau1.size = 4 ∧
          out =
            {
              relation :=
                Cryptix.CertiAkita.BookRhs.weight tau1 (Cryptix.CertiAkita.BookRhs.rootFirst p) *
                    Cryptix.CertiAkita.BookRhs.dot alpha cm.toList +
                  Cryptix.CertiAkita.BookRhs.weight tau1 (Cryptix.CertiAkita.BookRhs.rootFirst p + 1) *
                    Cryptix.CertiAkita.BookRhs.dot alpha h₂.toList,
              opening := Cryptix.CertiAkita.BookRhs.weight tau1 (Cryptix.CertiAkita.BookRhs.rootFirst p + 2) * opening }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.root?_iff

/--
info: Cryptix.CertiAkita.BookRhs.scalar_weight : ∀ (tau1 : Array Cryptix.CertiAkita.Fp128.F) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookRhs.weight tau1 i) =
    Cryptix.CertiAkita.BookRhs.basis tau1 i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.scalar_weight

/--
info: Cryptix.CertiAkita.BookRhs.scalar_matrix : ∀ (alpha : Cryptix.CertiAkita.Fp128.F)
  (tau1 : Array Cryptix.CertiAkita.Fp128.F) (rows : List (List Cryptix.CertiAkita.Fp128.F)),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookRhs.matrix alpha tau1 rows) =
    Cryptix.CertiAkita.BookRhs.interpolate alpha tau1 rows
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.scalar_matrix

/--
info: Cryptix.CertiAkita.BookRhs.realizes_iff : ∀ (l : Cryptix.CertiAkita.BookRhs.Layout)
  (cm h₂ : Array Cryptix.CertiAkita.Fp128.F) (opening alpha : Cryptix.CertiAkita.Fp128.F)
  (tau1 : Array Cryptix.CertiAkita.Fp128.F) (out : Cryptix.CertiAkita.BookRhs.Claims),
  Cryptix.CertiAkita.BookRhs.Realizes l cm h₂ opening alpha tau1 out ↔
    out = Cryptix.CertiAkita.BookRhs.compute l cm h₂ opening alpha tau1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.realizes_iff

/--
info: Cryptix.CertiAkita.BookRhs.level_field_iff : ∀ (p : Cryptix.CertiAkita.BookWire.Profile) (i : ℕ)
  (cm h₂ : Array Cryptix.CertiAkita.Fp128.F) (opening alpha : Cryptix.CertiAkita.Fp128.F)
  (tau1 : Array Cryptix.CertiAkita.Fp128.F) (out : Cryptix.CertiAkita.BookRhs.Claims),
  Cryptix.CertiAkita.BookRhs.level? p i cm h₂ opening alpha tau1 = some out ↔
    ∃ l,
      (Cryptix.CertiAkita.BookRhs.layouts p)[i]? = some l ∧
        cm.size = l.cmRows * l.width ∧
          h₂.size = l.width ∧ tau1.size = l.rowBits ∧ Cryptix.CertiAkita.BookRhs.Realizes l cm h₂ opening alpha tau1 out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookRhs.level_field_iff

/--
info: 'Cryptix.CertiAkita.BookReduced.functional_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookReduced.functional_size

/--
info: 'Cryptix.CertiAkita.BookRhs.level?_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.level?_iff

/--
info: 'Cryptix.CertiAkita.BookLift.weight_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.weight_iff

/--
info: 'Cryptix.CertiAkita.BookLift.paired_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.paired_iff

/--
info: 'Cryptix.CertiAkita.BookLift.Model.scalar_ambient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.Model.scalar_ambient

/--
info: 'Cryptix.CertiAkita.BookLift.Model.scalar_tRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.Model.scalar_tRow

/--
info: 'Cryptix.CertiAkita.BookLift.Model.scalar_structured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.Model.scalar_structured

/--
info: 'Cryptix.CertiAkita.BookLift.Model.scalar_aRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.Model.scalar_aRow

/--
info: 'Cryptix.CertiAkita.BookLift.Model.scalar_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.Model.scalar_inner

/--
info: 'Cryptix.CertiAkita.BookLift.Model.scalar_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.Model.scalar_outer

/--
info: 'Cryptix.CertiAkita.BookLift.Model.scalar_opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.Model.scalar_opening

/--
info: 'Cryptix.CertiAkita.BookLift.Model.scalar_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.Model.scalar_total

/--
info: 'Cryptix.CertiAkita.BookLift.pinned' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.pinned

/--
info: 'Cryptix.CertiAkita.BookLift.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.selected

/--
info: 'Cryptix.CertiAkita.BookLift.components_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookLift.components_iff

/--
info: 'Cryptix.CertiAkita.BookPacking.weight_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.weight_iff

/--
info: 'Cryptix.CertiAkita.BookPacking.Model.scalar_challenge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.Model.scalar_challenge

/--
info: 'Cryptix.CertiAkita.BookPacking.Model.scalar_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.Model.scalar_row

/--
info: 'Cryptix.CertiAkita.BookPacking.Model.scalar_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.Model.scalar_affine

/--
info: 'Cryptix.CertiAkita.BookPacking.Model.scalar_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.Model.scalar_quotient

/--
info: 'Cryptix.CertiAkita.BookPacking.Model.scalar_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.Model.scalar_direct

/--
info: 'Cryptix.CertiAkita.BookPacking.Model.scalar_zRows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.Model.scalar_zRows

/--
info: 'Cryptix.CertiAkita.BookPacking.Model.scalar_z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.Model.scalar_z

/--
info: 'Cryptix.CertiAkita.BookPacking.Model.scalar_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.Model.scalar_total

/--
info: 'Cryptix.CertiAkita.BookPacking.pinned' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.pinned

/--
info: 'Cryptix.CertiAkita.BookPacking.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.selected

/--
info: 'Cryptix.CertiAkita.BookPacking.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.fits_iff

/--
info: 'Cryptix.CertiAkita.BookPacking.Sized.axes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.Sized.axes

/--
info: 'Cryptix.CertiAkita.BookPacking.components_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookPacking.components_iff

/--
info: 'Cryptix.CertiAkita.BookReduced.Model.scalar_functional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookReduced.Model.scalar_functional

/--
info: 'Cryptix.CertiAkita.BookReduced.Model.scalar_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookReduced.Model.scalar_multiplier

/--
info: 'Cryptix.CertiAkita.BookReduced.Model.scalar_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookReduced.Model.scalar_cell

/--
info: 'Cryptix.CertiAkita.BookReduced.Model.scalar_response' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookReduced.Model.scalar_response

/--
info: 'Cryptix.CertiAkita.BookReduced.Model.scalar_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookReduced.Model.scalar_evaluate

/--
info: 'Cryptix.CertiAkita.BookReduced.weight_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookReduced.weight_iff

/--
info: 'Cryptix.CertiAkita.BookRhs.level_count' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.level_count

/--
info: 'Cryptix.CertiAkita.BookRhs.row_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.row_bits

/--
info: 'Cryptix.CertiAkita.BookRhs.Layout.flatten' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.Layout.flatten

/--
info: 'Cryptix.CertiAkita.BookRhs.Layout.widths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.Layout.widths

/--
info: 'Cryptix.CertiAkita.BookRhs.Layout.last' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.Layout.last

/--
info: 'Cryptix.CertiAkita.BookRhs.weight_eq' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.weight_eq

/--
info: 'Cryptix.CertiAkita.BookRhs.eval_eq_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.eval_eq_dot

/--
info: 'Cryptix.CertiAkita.BookRhs.matrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.matrix_eq

/--
info: 'Cryptix.CertiAkita.BookRhs.compute_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.compute_matrix

/--
info: 'Cryptix.CertiAkita.BookRhs.root?_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.root?_iff

/--
info: 'Cryptix.CertiAkita.BookRhs.scalar_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.scalar_weight

/--
info: 'Cryptix.CertiAkita.BookRhs.scalar_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.scalar_matrix

/--
info: 'Cryptix.CertiAkita.BookRhs.realizes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.realizes_iff

/--
info: 'Cryptix.CertiAkita.BookRhs.level_field_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookRhs.level_field_iff
