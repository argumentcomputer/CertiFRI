import CryptixProofs.CertiAkita.BookComplete

/-! Public matrix scan and per-level scalar equalities. -/

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.BookOracle.Weights : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookOracle.Weights.relation : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookOracle.Weights.packing : Option Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookOracle.Weights.mk (relation : Cryptix.CertiAkita.Fp128.F)
    (packing : Option Cryptix.CertiAkita.Fp128.F) : Cryptix.CertiAkita.BookOracle.Weights
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Weights

/--
info: structure Cryptix.CertiAkita.BookOracle.Components : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookOracle.Components.virtualTerm : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookOracle.Components.compression : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookOracle.Components.traceTerm : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookOracle.Components.physicalTerm : Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookOracle.Components.mk
    (virtualTerm compression traceTerm physicalTerm : Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.BookOracle.Components
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Components

/--
info: def Cryptix.CertiAkita.BookOracle.Components.total : Cryptix.CertiAkita.BookOracle.Components →
  Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.BookOracle.Weights → Cryptix.CertiAkita.Fp128.F :=
fun v e w =>
  have relation := e.witness * (w.relation + w.packing.getD 0) + v.compression;
  e.stage.mix * v.virtualTerm + relation + v.traceTerm + v.physicalTerm
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Components.total

/--
info: def Cryptix.CertiAkita.BookOracle.pieces : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.BookOracle.Setup → Cryptix.CertiAkita.BookOracle.Components :=
fun p e setup =>
  have r := e.body.challenges;
  have u := e.stage.endpoint.point;
  have tau := e.stage.prepared.tau1;
  have alpha := e.stage.prepared.alpha;
  have v := e.witness;
  have virtualTerm := Cryptix.CertiAkita.BookOracle.eq u r * v * (v + 1);
  have compression :=
    v * Cryptix.CertiAkita.BookOracle.compressionWeight p setup alpha tau r +
      e.stage.binary * Cryptix.CertiAkita.BookOracle.binaryWeight p u r * v * (v + 1);
  have traceTerm :=
    if p.level.packing = true then 0
    else
      Cryptix.CertiAkita.BookRhs.weight tau p.rhs.scalarRow * v *
        Cryptix.CertiAkita.BookOracle.trace e.input.point r p.shape.positionBits p.shape.blocks p.shape.depth
          p.shape.openDigits p.level.basis;
  have physicalTerm :=
    match e.stage.tree.direct with
    | none => 0
    | some d =>
      v * Cryptix.CertiAkita.BookOracle.physical u r d.eta (2 ^ p.shape.positionBits) p.shape.depth p.level.basis;
  { virtualTerm := virtualTerm, compression := compression, traceTerm := traceTerm, physicalTerm := physicalTerm }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.pieces

/--
info: def Cryptix.CertiAkita.BookOracle.matchesPlan : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.BookOracle.Plan → Cryptix.CertiAkita.Book.Equation → Bool :=
fun profile p e =>
  have s := e.stage;
  have t := s.prepared;
  p.valid && e.input.point.size == p.shape.inputBits && t.tau0.size == p.level.rounds &&
              s.endpoint.point.size == p.level.rounds &&
            e.body.challenges.size == p.level.rounds &&
          (p.slices != 0 || s.binary == 0) &&
        Cryptix.CertiAkita.Book.Tree.validate? profile e.index t.tau0 s.tree == some s.endpoint &&
      Cryptix.CertiAkita.BookRhs.level? profile e.index e.input.cm t.payload e.input.value t.alpha t.tau1 ==
        some e.claims &&
    Cryptix.CertiAkita.BookSum.replay? p.level.rounds 3 (Cryptix.CertiAkita.Book.linear e.claims s) none e.body.bodies
        e.body.challenges ==
      some e.target
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.matchesPlan

/--
info: def Cryptix.CertiAkita.BookOracle.context? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation →
    Option (Cryptix.CertiAkita.BookOracle.Plan × Array Cryptix.CertiAkita.BookSparse.Challenge) :=
fun profile e => do
  let p ← Cryptix.CertiAkita.BookOracle.plan? profile e.index
  guard (Cryptix.CertiAkita.BookOracle.matchesPlan profile p e = true)
  let rows ← Cryptix.CertiAkita.BookSparse.decodeLevel? profile.nv e.index e.stage.prepared.tape
  guard ((rows.size == p.shape.blocks) = true)
  pure (p, rows)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.context?

/--
info: def Cryptix.CertiAkita.BookOracle.components? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation → Option Cryptix.CertiAkita.BookOracle.Components :=
fun profile e => do
  let __x ← Cryptix.CertiAkita.BookOracle.context? profile e
  match __x with
    | (p, snd) => do
      let setup ← Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed
      pure (Cryptix.CertiAkita.BookOracle.pieces p e setup)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.components?

/--
info: def Cryptix.CertiAkita.BookOracle.finish? : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation →
    Cryptix.CertiAkita.BookOracle.Setup → Cryptix.CertiAkita.BookOracle.Weights → Option Cryptix.CertiAkita.Fp128.F :=
fun p e setup w =>
  if w.packing.isSome = p.level.packing then some ((Cryptix.CertiAkita.BookOracle.pieces p e setup).total e w) else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.finish?

/--
info: def Cryptix.CertiAkita.BookOracle.expected? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.BookOracle.Weights → Option Cryptix.CertiAkita.Fp128.F :=
fun profile e w => do
  let __x ← Cryptix.CertiAkita.BookOracle.context? profile e
  match __x with
    | (p, snd) => do
      let setup ← Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed
      Cryptix.CertiAkita.BookOracle.finish? p e setup w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.expected?

/--
info: def Cryptix.CertiAkita.BookOracle.check : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.BookOracle.Weights → Bool :=
fun profile e w => Cryptix.CertiAkita.BookOracle.expected? profile e w == some e.target
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.check

/--
info: @[reducible] def Cryptix.CertiAkita.BookOracle.Resolve : Type :=
Cryptix.CertiAkita.Book.Equation →
  Array Cryptix.CertiAkita.BookSparse.Challenge → Option Cryptix.CertiAkita.BookOracle.Weights
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Resolve

/--
info: def Cryptix.CertiAkita.BookOracle.resolved? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.BookOracle.Setup →
    Cryptix.CertiAkita.BookOracle.Resolve → Cryptix.CertiAkita.Book.Equation → Option Cryptix.CertiAkita.Fp128.F :=
fun profile setup resolve e => do
  let __x ← Cryptix.CertiAkita.BookOracle.context? profile e
  match __x with
    | (p, rows) => do
      let w ← resolve e rows
      Cryptix.CertiAkita.BookOracle.finish? p e setup w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.resolved?

/--
info: def Cryptix.CertiAkita.BookOracle.checkAll : Cryptix.CertiAkita.BookWire.Profile →
  List Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.BookOracle.Resolve → Bool :=
fun profile es resolve =>
  es.length == (Cryptix.CertiAkita.BookOracle.shapes profile).size &&
    match Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed with
    | none => false
    | some setup =>
      es.zipIdx.all fun x =>
        x.1.index == x.2 && Cryptix.CertiAkita.BookOracle.resolved? profile setup resolve x.1 == some x.1.target
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.checkAll

/--
info: @[reducible] def Cryptix.CertiAkita.BookOracle.Setup : Type :=
Vector Cryptix.CertiAkita.Fp128.F 65536
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Setup

/--
info: def Cryptix.CertiAkita.BookOracle.monomial : Bool →
  Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun lifted alpha d i j => if (lifted || decide (i + j < d)) = true then alpha ^ (i + j) else -alpha ^ (i + j - d)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.monomial

/--
info: def Cryptix.CertiAkita.BookOracle.kernel : Bool →
  Cryptix.CertiAkita.Fp128.F → ℕ → Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F :=
fun lifted alpha bits r =>
  have point := Cryptix.CertiAkita.BookOracle.low r bits;
  have d := 2 ^ bits;
  Array.ofFn fun i =>
    Cryptix.CertiAkita.BookOracle.sum d fun j =>
      Cryptix.CertiAkita.BookRhs.weight point j * Cryptix.CertiAkita.BookOracle.monomial lifted alpha d (↑i) j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.kernel

/--
info: def Cryptix.CertiAkita.BookOracle.mapWeight : Cryptix.CertiAkita.BookOracle.Setup →
  Bool →
    Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookOracle.Span → Cryptix.CertiAkita.Fp128.F :=
fun setup lifted alpha r s =>
  have d := 2 ^ s.bits;
  have ks := Cryptix.CertiAkita.BookOracle.kernel lifted alpha s.bits r;
  have point := Cryptix.CertiAkita.BookOracle.high r s.bits;
  Cryptix.CertiAkita.BookOracle.sum (s.len / d) fun i =>
    Cryptix.CertiAkita.BookRhs.weight point (s.start / d + i) *
      Cryptix.CertiAkita.BookOracle.sum d fun j => setup.toArray.getD (i * d + j) 0 * ks.getD j 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.mapWeight

/--
info: def Cryptix.CertiAkita.BookOracle.alphaWindow : Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun alpha r bits =>
  have point := Cryptix.CertiAkita.BookOracle.low r bits;
  Cryptix.CertiAkita.BookOracle.sum (2 ^ bits) fun i => Cryptix.CertiAkita.BookRhs.weight point i * alpha ^ i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.alphaWindow

/--
info: def Cryptix.CertiAkita.BookOracle.recompose : Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookOracle.Span → Cryptix.CertiAkita.Fp128.F :=
fun alpha tau r s =>
  have coeff := Cryptix.CertiAkita.BookOracle.alphaWindow alpha r s.sourceBits;
  have point := Cryptix.CertiAkita.BookOracle.high r s.sourceBits;
  have start := s.start / 2 ^ s.sourceBits;
  coeff *
    Cryptix.CertiAkita.BookOracle.sum s.sourceRows fun i =>
      Cryptix.CertiAkita.BookRhs.weight tau (s.sourceRow + i) *
        Cryptix.CertiAkita.BookOracle.sum 128 fun bit =>
          2 ^ bit * Cryptix.CertiAkita.BookRhs.weight point (start + bit * s.sourceRows + i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.recompose

/--
info: def Cryptix.CertiAkita.BookOracle.quotient : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookOracle.Span → Cryptix.CertiAkita.Fp128.F :=
fun p alpha r s =>
  have d := 2 ^ s.bits;
  have point := Cryptix.CertiAkita.BookOracle.high r s.bits;
  (alpha ^ d + 1) * Cryptix.CertiAkita.BookOracle.alphaWindow alpha r s.bits *
    Cryptix.CertiAkita.BookOracle.digits point (s.quotient / d) p.quotientDepth p.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.quotient

/--
info: def Cryptix.CertiAkita.BookOracle.layer : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookOracle.Setup →
    Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F →
        Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookOracle.Span → Cryptix.CertiAkita.Fp128.F :=
fun p setup alpha tau r s =>
  Cryptix.CertiAkita.BookRhs.weight tau s.row *
      (Cryptix.CertiAkita.BookOracle.mapWeight setup p.level.packing alpha r s -
        Cryptix.CertiAkita.BookOracle.quotient p alpha r s) -
    Cryptix.CertiAkita.BookOracle.recompose alpha tau r s
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.layer

/--
info: def Cryptix.CertiAkita.BookOracle.compressionWeight : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookOracle.Setup →
    Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun p setup alpha tau r => (List.map (Cryptix.CertiAkita.BookOracle.layer p setup alpha tau r) p.spans).sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.compressionWeight

/--
info: def Cryptix.CertiAkita.BookOracle.binaryWeight : Cryptix.CertiAkita.BookOracle.Plan →
  Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun p stage1 stage2 =>
  (List.map (fun s => Cryptix.CertiAkita.BookOracle.restricted stage1 stage2 s.start s.len) p.spans).sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.binaryWeight

/--
info: structure Cryptix.CertiAkita.BookOracle.Shape : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookOracle.Shape.inputBits : ℕ
  Cryptix.CertiAkita.BookOracle.Shape.positionBits : ℕ
  Cryptix.CertiAkita.BookOracle.Shape.blocks : ℕ
  Cryptix.CertiAkita.BookOracle.Shape.dimension : ℕ
  Cryptix.CertiAkita.BookOracle.Shape.innerDigits : ℕ
  Cryptix.CertiAkita.BookOracle.Shape.depth : ℕ
  Cryptix.CertiAkita.BookOracle.Shape.openDigits : ℕ
  Cryptix.CertiAkita.BookOracle.Shape.fields : ℕ
constructor:
  Cryptix.CertiAkita.BookOracle.Shape.mk
    (inputBits positionBits blocks dimension innerDigits depth openDigits fields : ℕ) :
    Cryptix.CertiAkita.BookOracle.Shape
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Shape

/--
info: def Cryptix.CertiAkita.BookOracle.shapes : Cryptix.CertiAkita.BookWire.Profile →
  Array Cryptix.CertiAkita.BookOracle.Shape :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookWire.Profile.nv32 =>
    #[{ inputBits := 32, positionBits := 11, blocks := 2048, dimension := 1024, innerDigits := 8, depth := 9,
        openDigits := 43, fields := 252616064 },
      { inputBits := 28, positionBits := 11, blocks := 241, dimension := 512, innerDigits := 1, depth := 4,
        openDigits := 43, fields := 10299008 },
      { inputBits := 24, positionBits := 12, blocks := 40, dimension := 64, innerDigits := 1, depth := 4,
        openDigits := 43, fields := 1843712 },
      { inputBits := 21, positionBits := 10, blocks := 29, dimension := 64, innerDigits := 1, depth := 4,
        openDigits := 43, fields := 765568 },
      { inputBits := 20, positionBits := 10, blocks := 12, dimension := 64, innerDigits := 1, depth := 2,
        openDigits := 26, fields := 275456 },
      { inputBits := 19, positionBits := 9, blocks := 9, dimension := 64, innerDigits := 1, depth := 2,
        openDigits := 22, fields := 128896 },
      { inputBits := 17, positionBits := 9, blocks := 4, dimension := 64, innerDigits := 1, depth := 2,
        openDigits := 22, fields := 93696 }]
  | Cryptix.CertiAkita.BookWire.Profile.nv30 =>
    #[{ inputBits := 30, positionBits := 10, blocks := 1024, dimension := 1024, innerDigits := 8, depth := 9,
        openDigits := 43, fields := 126393728 },
      { inputBits := 27, positionBits := 12, blocks := 242, dimension := 128, innerDigits := 1, depth := 4,
        openDigits := 43, fields := 6845376 },
      { inputBits := 23, positionBits := 11, blocks := 53, dimension := 64, innerDigits := 1, depth := 4,
        openDigits := 43, fields := 1569856 },
      { inputBits := 21, positionBits := 10, blocks := 24, dimension := 64, innerDigits := 1, depth := 4,
        openDigits := 43, fields := 683008 },
      { inputBits := 20, positionBits := 10, blocks := 11, dimension := 64, innerDigits := 1, depth := 2,
        openDigits := 26, fields := 265472 },
      { inputBits := 19, positionBits := 9, blocks := 9, dimension := 64, innerDigits := 1, depth := 2,
        openDigits := 22, fields := 128896 },
      { inputBits := 17, positionBits := 9, blocks := 4, dimension := 64, innerDigits := 1, depth := 2,
        openDigits := 22, fields := 93696 }]
  | Cryptix.CertiAkita.BookWire.Profile.nv28 =>
    #[{ inputBits := 28, positionBits := 9, blocks := 512, dimension := 1024, innerDigits := 8, depth := 9,
        openDigits := 43, fields := 61859776 },
      { inputBits := 26, positionBits := 12, blocks := 118, dimension := 128, innerDigits := 1, depth := 4,
        openDigits := 43, fields := 4434752 },
      { inputBits := 23, positionBits := 11, blocks := 34, dimension := 64, innerDigits := 1, depth := 4,
        openDigits := 43, fields := 1203840 },
      { inputBits := 21, positionBits := 10, blocks := 19, dimension := 64, innerDigits := 1, depth := 2,
        openDigits := 26, fields := 289152 },
      { inputBits := 19, positionBits := 9, blocks := 9, dimension := 64, innerDigits := 1, depth := 2,
        openDigits := 22, fields := 128896 },
      { inputBits := 17, positionBits := 9, blocks := 4, dimension := 64, innerDigits := 1, depth := 2,
        openDigits := 22, fields := 93696 }]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.shapes

/--
info: structure Cryptix.CertiAkita.BookOracle.Plan : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookOracle.Plan.shape : Cryptix.CertiAkita.BookOracle.Shape
  Cryptix.CertiAkita.BookOracle.Plan.level : Cryptix.CertiAkita.BookSum.Level
  Cryptix.CertiAkita.BookOracle.Plan.rhs : Cryptix.CertiAkita.BookRhs.Layout
constructor:
  Cryptix.CertiAkita.BookOracle.Plan.mk (shape : Cryptix.CertiAkita.BookOracle.Shape)
    (level : Cryptix.CertiAkita.BookSum.Level) (rhs : Cryptix.CertiAkita.BookRhs.Layout) :
    Cryptix.CertiAkita.BookOracle.Plan
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan

/--
info: def Cryptix.CertiAkita.BookOracle.plan? : Cryptix.CertiAkita.BookWire.Profile →
  ℕ → Option Cryptix.CertiAkita.BookOracle.Plan :=
fun p i => do
  let s ← (Cryptix.CertiAkita.BookOracle.shapes p)[i]?
  let l ← (Cryptix.CertiAkita.BookSum.levels p.nv)[i]?
  let r ← (Cryptix.CertiAkita.BookRhs.layouts p)[i]?
  pure { shape := s, level := l, rhs := r }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.plan?

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.innerRows : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p =>
  match p.rhs with
  | Cryptix.CertiAkita.BookRhs.Layout.compressed rows slices => rows
  | x => 4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.innerRows

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.slices : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p =>
  match p.rhs with
  | Cryptix.CertiAkita.BookRhs.Layout.compressed innerRank slices => slices
  | x => 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.slices

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.width : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => 2 ^ p.level.lowBits
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.width

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.zLen : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => 2 ^ p.shape.positionBits * p.shape.innerDigits * p.shape.depth * p.shape.dimension
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.zLen

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.eLen : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => p.shape.blocks * p.shape.openDigits * p.width
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.eLen

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.tLen : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => p.shape.blocks * p.innerRows * p.shape.openDigits * p.shape.dimension
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.tLen

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.body : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => p.zLen + p.eLen + p.tLen
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.body

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.quotientDepth : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => if p.level.packing = true then 43 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.quotientDepth

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.firstStart : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => p.body + p.quotientDepth * (p.innerRows * p.shape.dimension + (p.slices + 2) * p.width)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.firstStart

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.firstLen : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => (p.slices + 1) * p.width * 128
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.firstLen

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.secondStart : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p => p.firstStart + p.firstLen + 2 * 32 * p.quotientDepth
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.secondStart

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.live : Cryptix.CertiAkita.BookOracle.Plan → ℕ :=
fun p =>
  if p.slices = 0 then p.body
  else
    have last := p.secondStart + 2 * 32 * 128 + 2 * 16 * p.quotientDepth;
    (last + p.width - 1) / p.width * p.width
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.live

/--
info: structure Cryptix.CertiAkita.BookOracle.Span : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookOracle.Span.start : ℕ
  Cryptix.CertiAkita.BookOracle.Span.bits : ℕ
  Cryptix.CertiAkita.BookOracle.Span.row : ℕ
  Cryptix.CertiAkita.BookOracle.Span.sourceBits : ℕ
  Cryptix.CertiAkita.BookOracle.Span.sourceRows : ℕ
  Cryptix.CertiAkita.BookOracle.Span.sourceRow : ℕ
  Cryptix.CertiAkita.BookOracle.Span.quotient : ℕ
constructor:
  Cryptix.CertiAkita.BookOracle.Span.mk (start bits row sourceBits sourceRows sourceRow quotient : ℕ) :
    Cryptix.CertiAkita.BookOracle.Span
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Span

/--
info: def Cryptix.CertiAkita.BookOracle.Span.len : Cryptix.CertiAkita.BookOracle.Span → ℕ :=
fun s => s.sourceRows * 2 ^ s.sourceBits * 128
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Span.len

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.spans : Cryptix.CertiAkita.BookOracle.Plan →
  List Cryptix.CertiAkita.BookOracle.Span :=
fun p =>
  match p.rhs with
  | Cryptix.CertiAkita.BookRhs.Layout.compressed a slices =>
    have b := 1 + a;
    have d := b + slices;
    have f := d + 1;
    have h := f + 1;
    have q₁ := p.firstStart + p.firstLen;
    have q₂ := p.secondStart + 2 * 32 * 128;
    [{ start := p.firstStart, bits := 5, row := f, sourceBits := p.level.lowBits, sourceRows := slices, sourceRow := b,
        quotient := q₁ },
      { start := p.firstStart + slices * p.width * 128, bits := 5, row := h, sourceBits := p.level.lowBits,
        sourceRows := 1, sourceRow := d, quotient := q₁ + 32 * p.quotientDepth },
      { start := p.secondStart, bits := 4, row := f + 2, sourceBits := 5, sourceRows := 1, sourceRow := f,
        quotient := q₂ },
      { start := p.secondStart + 32 * 128, bits := 4, row := h + 2, sourceBits := 5, sourceRows := 1, sourceRow := h,
        quotient := q₂ + 16 * p.quotientDepth }]
  | x => []
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.spans

/--
info: def Cryptix.CertiAkita.BookOracle.Span.fits : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookOracle.Span → Bool :=
fun p s =>
  decide
    (s.start % 2 ^ s.sourceBits = 0 ∧
      s.bits ≤ s.sourceBits ∧
        s.len ≤ 65536 ∧
          s.start + s.len ≤ p.shape.fields ∧
            s.quotient % 2 ^ s.bits = 0 ∧
              s.quotient + p.quotientDepth * 2 ^ s.bits ≤ p.shape.fields ∧
                s.row < p.rhs.scalarRow ∧ s.sourceRow + s.sourceRows ≤ s.row)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Span.fits

/--
info: def Cryptix.CertiAkita.BookOracle.Plan.valid : Cryptix.CertiAkita.BookOracle.Plan → Bool :=
fun p =>
  decide
      (p.live = p.shape.fields ∧
        p.live ≤ 2 ^ p.level.rounds ∧
          2 ^ (p.level.rounds - 1) < p.live ∧
            (p.level.packing = false →
              p.shape.dimension = 64 ∧
                p.shape.innerDigits = 1 ∧
                  p.level.lowBits = 6 ∧
                    6 + p.shape.positionBits ≤ p.shape.inputBits ∧
                      p.shape.blocks ≤ 2 ^ (p.shape.inputBits - (6 + p.shape.positionBits)))) &&
    p.spans.all (Cryptix.CertiAkita.BookOracle.Span.fits p)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Plan.valid

/--
info: def Cryptix.CertiAkita.BookOracle.sum : ℕ → (ℕ → Cryptix.CertiAkita.Fp128.F) → Cryptix.CertiAkita.Fp128.F :=
fun n f => (List.map f (List.range n)).sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.sum

/--
info: def Cryptix.CertiAkita.BookOracle.low : Array Cryptix.CertiAkita.Fp128.F → ℕ → Array Cryptix.CertiAkita.Fp128.F :=
fun p bits => p.extract 0 bits
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.low

/--
info: def Cryptix.CertiAkita.BookOracle.high : Array Cryptix.CertiAkita.Fp128.F → ℕ → Array Cryptix.CertiAkita.Fp128.F :=
fun p bits => p.extract bits
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.high

/--
info: def Cryptix.CertiAkita.BookOracle.eq : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F :=
fun p r => Cryptix.CertiAkita.BookSum.equality p.toList r.toList
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.eq

/--
info: def Cryptix.CertiAkita.BookOracle.restricted : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun p r start len =>
  have a := Cryptix.CertiAkita.BookOracle.high p 4;
  have b := Cryptix.CertiAkita.BookOracle.high r 4;
  Cryptix.CertiAkita.BookOracle.eq (Cryptix.CertiAkita.BookOracle.low p 4) (Cryptix.CertiAkita.BookOracle.low r 4) *
    Cryptix.CertiAkita.BookOracle.sum (len / 16) fun i =>
      Cryptix.CertiAkita.BookRhs.weight a (start / 16 + i) * Cryptix.CertiAkita.BookRhs.weight b (start / 16 + i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.restricted

/--
info: def Cryptix.CertiAkita.BookOracle.digits : Array Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun point start count basis =>
  Cryptix.CertiAkita.BookOracle.sum count fun i =>
    Fin.ofNat Cryptix.CertiAkita.Fp128.q basis ^ i * Cryptix.CertiAkita.BookRhs.weight point (start + i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.digits

/--
info: def Cryptix.CertiAkita.BookOracle.physical : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun p r eta rows depth basis =>
  have a := Cryptix.CertiAkita.BookOracle.high p 6;
  have b := Cryptix.CertiAkita.BookOracle.high r 6;
  eta *
      Cryptix.CertiAkita.BookOracle.eq (Cryptix.CertiAkita.BookOracle.low p 6) (Cryptix.CertiAkita.BookOracle.low r 6) *
    Cryptix.CertiAkita.BookOracle.sum rows fun i =>
      Cryptix.CertiAkita.BookRhs.weight a i * Cryptix.CertiAkita.BookOracle.digits b (i * depth) depth basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.physical

/--
info: def Cryptix.CertiAkita.BookOracle.trace : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → ℕ → ℕ → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun input r positionBits blocks depth count basis =>
  have selector := Cryptix.CertiAkita.BookOracle.high input (6 + positionBits);
  have point := Cryptix.CertiAkita.BookOracle.high r 6;
  have start := 2 ^ positionBits * depth;
  Cryptix.CertiAkita.BookOracle.eq (Cryptix.CertiAkita.BookOracle.low input 6) (Cryptix.CertiAkita.BookOracle.low r 6) *
    Cryptix.CertiAkita.BookOracle.sum blocks fun i =>
      Cryptix.CertiAkita.BookRhs.weight selector i *
        Cryptix.CertiAkita.BookOracle.digits point (start + i * count) count basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.trace

/--
info: def Cryptix.CertiAkita.BookScan.expand : Array Cryptix.CertiAkita.Fp128.F →
  Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F :=
fun v x => Array.map (fun a => a * (1 - x)) v ++ Array.map (fun a => a * x) v
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.expand

/--
info: def Cryptix.CertiAkita.BookScan.eqs : Array Cryptix.CertiAkita.Fp128.F → Array Cryptix.CertiAkita.Fp128.F :=
fun xs => Array.foldl Cryptix.CertiAkita.BookScan.expand #[1] xs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.eqs

/--
info: def Cryptix.CertiAkita.BookScan.cell : Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun xs idx => xs.getD idx 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.cell

/--
info: def Cryptix.CertiAkita.BookScan.sum : ℕ → (ℕ → Cryptix.CertiAkita.Fp128.F) → Cryptix.CertiAkita.Fp128.F :=
fun n f => List.foldl (fun a i => a + f i) 0 (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.sum

/--
info: structure Cryptix.CertiAkita.BookScan.Tables : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookScan.Tables.address : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookScan.Tables.rows : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookScan.Tables.projection : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookScan.Tables.gadget : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookScan.Tables.kernel : Array Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookScan.Tables.mk (address rows projection gadget kernel : Array Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.BookScan.Tables
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Tables

/--
info: def Cryptix.CertiAkita.BookScan.prepare : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.BookScan.Tables :=
fun p e =>
  have r := e.body.challenges;
  have alpha := e.stage.prepared.alpha;
  have width := p.width;
  have stride := alpha ^ width;
  have proj := Array.ofFn fun j => stride ^ ↑j;
  have gadget := Array.ofFn fun j => Fin.ofNat Cryptix.CertiAkita.Fp128.q p.level.basis ^ ↑j;
  have k :=
    if p.level.packing = true then
      have common := Cryptix.CertiAkita.BookOracle.alphaWindow alpha r p.level.lowBits;
      Array.ofFn fun j => alpha ^ ↑j * common
    else Cryptix.CertiAkita.BookReduced.functional e;
  { address := Cryptix.CertiAkita.BookScan.eqs (Cryptix.CertiAkita.BookOracle.high r p.level.lowBits),
    rows := Cryptix.CertiAkita.BookScan.eqs e.stage.prepared.tau1, projection := proj, gadget := gadget, kernel := k }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.prepare

/--
info: def Cryptix.CertiAkita.BookScan.zColumn : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookScan.Tables → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun p t column =>
  -Cryptix.CertiAkita.BookScan.sum p.shape.depth fun digit =>
      have start := (column * p.shape.depth + digit) * Cryptix.CertiAkita.BookSetup.ratio p;
      Cryptix.CertiAkita.BookScan.cell t.gadget digit *
        Cryptix.CertiAkita.BookScan.sum (Cryptix.CertiAkita.BookSetup.ratio p) fun j =>
          Cryptix.CertiAkita.BookScan.cell t.projection j * Cryptix.CertiAkita.BookScan.cell t.address (start + j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.zColumn

/--
info: def Cryptix.CertiAkita.BookScan.aWeight : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookScan.Tables → Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun p t z i =>
  have row := i / (Cryptix.CertiAkita.BookSetup.ratio p * Cryptix.CertiAkita.BookSetup.aColumns p);
  if row < p.innerRows then
    have col := i / Cryptix.CertiAkita.BookSetup.ratio p % Cryptix.CertiAkita.BookSetup.aColumns p;
    Cryptix.CertiAkita.BookScan.cell t.rows (1 + row) * Cryptix.CertiAkita.BookScan.cell z col *
      Cryptix.CertiAkita.BookScan.cell t.projection (i % Cryptix.CertiAkita.BookSetup.ratio p)
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.aWeight

/--
info: def Cryptix.CertiAkita.BookScan.startBlock : Cryptix.CertiAkita.BookOracle.Plan → ℕ → ℕ :=
fun p slice => p.shape.blocks * slice / Cryptix.CertiAkita.BookSetup.nSlices p
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.startBlock

/--
info: def Cryptix.CertiAkita.BookScan.sliceTerm : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookScan.Tables → ℕ → ℕ → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun p t row col slice =>
  have lo := Cryptix.CertiAkita.BookScan.startBlock p slice;
  have hi := Cryptix.CertiAkita.BookScan.startBlock p (slice + 1);
  if col < (hi - lo) * Cryptix.CertiAkita.BookSetup.bStride p then
    have source := (p.zLen + p.eLen) / p.width + lo * Cryptix.CertiAkita.BookSetup.bStride p + col;
    Cryptix.CertiAkita.BookScan.cell t.rows (1 + p.innerRows + slice * p.rhs.cmRows + row) *
      Cryptix.CertiAkita.BookScan.cell t.address source
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.sliceTerm

/--
info: def Cryptix.CertiAkita.BookScan.bWeight : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookScan.Tables → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun p t i =>
  have row := i / Cryptix.CertiAkita.BookSetup.bColumns p;
  if row < p.rhs.cmRows then
    Cryptix.CertiAkita.BookScan.sum (Cryptix.CertiAkita.BookSetup.nSlices p)
      (Cryptix.CertiAkita.BookScan.sliceTerm p t row (i % Cryptix.CertiAkita.BookSetup.bColumns p))
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.bWeight

/--
info: def Cryptix.CertiAkita.BookScan.dWeight : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookScan.Tables → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun p t i =>
  if i < Cryptix.CertiAkita.BookSetup.dColumns p then
    Cryptix.CertiAkita.BookScan.cell t.rows (1 + p.innerRows + Cryptix.CertiAkita.BookSetup.nSlices p * p.rhs.cmRows) *
      Cryptix.CertiAkita.BookScan.cell t.address (p.zLen / p.width + i)
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.dWeight

/--
info: def Cryptix.CertiAkita.BookScan.dot : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → Cryptix.CertiAkita.Fp128.F :=
fun xs ys start n =>
  Cryptix.CertiAkita.BookScan.sum n fun j =>
    Cryptix.CertiAkita.BookScan.cell xs (start + j) * Cryptix.CertiAkita.BookScan.cell ys j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.dot

/--
info: structure Cryptix.CertiAkita.BookScan.Contributions : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookScan.Contributions.a : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookScan.Contributions.b : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.BookScan.Contributions.d : Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.BookScan.Contributions.mk (a b d : Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.BookScan.Contributions
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Contributions

/--
info: def Cryptix.CertiAkita.BookScan.Contributions.total : Cryptix.CertiAkita.BookScan.Contributions →
  Cryptix.CertiAkita.Fp128.F :=
fun v => v.a + v.b + v.d
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Contributions.total

/--
info: def Cryptix.CertiAkita.BookScan.zero : Cryptix.CertiAkita.BookScan.Contributions :=
{ a := 0, b := 0, d := 0 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.zero

/--
info: def Cryptix.CertiAkita.BookScan.add : Cryptix.CertiAkita.BookScan.Contributions →
  Cryptix.CertiAkita.BookScan.Contributions → Cryptix.CertiAkita.BookScan.Contributions :=
fun x y => { a := x.a + y.a, b := x.b + y.b, d := x.d + y.d }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.add

/--
info: def Cryptix.CertiAkita.BookScan.contribution : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookScan.Tables →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.BookScan.Contributions :=
fun p t z setup i =>
  have v := Cryptix.CertiAkita.BookScan.dot setup t.kernel (i * p.width) p.width;
  { a := Cryptix.CertiAkita.BookScan.aWeight p t z i * v, b := Cryptix.CertiAkita.BookScan.bWeight p t i * v,
    d := Cryptix.CertiAkita.BookScan.dWeight p t i * v }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.contribution

/--
info: def Cryptix.CertiAkita.BookScan.scan : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookScan.Tables → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookScan.Contributions :=
fun p t setup =>
  have z := Array.ofFn fun j => Cryptix.CertiAkita.BookScan.zColumn p t ↑j;
  List.foldl (fun acc i => Cryptix.CertiAkita.BookScan.add acc (Cryptix.CertiAkita.BookScan.contribution p t z setup i))
    Cryptix.CertiAkita.BookScan.zero (List.range (Cryptix.CertiAkita.BookSetup.need p / p.width))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.scan

/--
info: def Cryptix.CertiAkita.BookScan.fits : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookScan.Tables → Array Cryptix.CertiAkita.Fp128.F → Bool :=
fun p t setup =>
  decide
    (Cryptix.CertiAkita.BookSetup.need p ≤ setup.size ∧
      Cryptix.CertiAkita.BookSetup.need p % p.width = 0 ∧
        t.kernel.size = p.width ∧
          t.projection.size = Cryptix.CertiAkita.BookSetup.ratio p ∧
            t.gadget.size = p.shape.depth ∧
              p.body ≤ t.address.size * p.width ∧
                1 + p.innerRows + Cryptix.CertiAkita.BookSetup.nSlices p * p.rhs.cmRows < t.rows.size)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.fits

/--
info: def Cryptix.CertiAkita.BookScan.scan? : Array Cryptix.CertiAkita.Fp128.F →
  Cryptix.CertiAkita.BookOracle.Plan →
    Cryptix.CertiAkita.Book.Equation → Option Cryptix.CertiAkita.BookScan.Contributions :=
fun setup p e =>
  have t := Cryptix.CertiAkita.BookScan.prepare p e;
  do
  guard (Cryptix.CertiAkita.BookScan.fits p t setup = true)
  pure (Cryptix.CertiAkita.BookScan.scan p t setup)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.scan?

/--
info: def Cryptix.CertiAkita.BookScan.structured? : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.Book.Equation →
    Array Cryptix.CertiAkita.BookSparse.Challenge → Option Cryptix.CertiAkita.Fp128.F :=
fun p e cs =>
  if e.index < 2 then Cryptix.CertiAkita.BookLift.weight? p e cs else Cryptix.CertiAkita.BookReduced.weight? p e cs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.structured?

/--
info: def Cryptix.CertiAkita.BookScan.weights? : Cryptix.CertiAkita.BookWire.Profile →
  Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookOracle.Resolve :=
fun p setup e cs => do
  let plan ← Cryptix.CertiAkita.BookOracle.plan? p e.index
  let fixed ← Cryptix.CertiAkita.BookScan.scan? setup plan e
  let structured ← Cryptix.CertiAkita.BookScan.structured? p e cs
  have __do_jp : Option Cryptix.CertiAkita.Fp128.F → Option Cryptix.CertiAkita.BookOracle.Weights := fun packing =>
    pure { relation := fixed.total + structured, packing := packing }
  if e.index < 2 then do
      let packing ← Option.map some (Cryptix.CertiAkita.BookPacking.weight? p e cs)
      __do_jp packing
    else do
      let packing ← some none
      __do_jp packing
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.weights?

/--
info: structure Cryptix.CertiAkita.BookOracle.Inputs (profile : Cryptix.CertiAkita.BookWire.Profile)
  (e : Cryptix.CertiAkita.Book.Equation) (p : Cryptix.CertiAkita.BookOracle.Plan)
  (rows : Array Cryptix.CertiAkita.BookSparse.Challenge) : Prop
number of parameters: 4
fields:
  Cryptix.CertiAkita.BookOracle.Inputs.plan : Cryptix.CertiAkita.BookOracle.plan? profile e.index = some p
  Cryptix.CertiAkita.BookOracle.Inputs.shape : Cryptix.CertiAkita.BookOracle.matchesPlan profile p e = true
  Cryptix.CertiAkita.BookOracle.Inputs.tape : Cryptix.CertiAkita.BookSparse.decodeLevel? profile.nv e.index
        e.stage.prepared.tape =
      some rows
  Cryptix.CertiAkita.BookOracle.Inputs.count : rows.size = p.shape.blocks
constructor:
  Cryptix.CertiAkita.BookOracle.Inputs.mk {profile : Cryptix.CertiAkita.BookWire.Profile}
    {e : Cryptix.CertiAkita.Book.Equation} {p : Cryptix.CertiAkita.BookOracle.Plan}
    {rows : Array Cryptix.CertiAkita.BookSparse.Challenge}
    (plan : Cryptix.CertiAkita.BookOracle.plan? profile e.index = some p)
    (shape : Cryptix.CertiAkita.BookOracle.matchesPlan profile p e = true)
    (tape : Cryptix.CertiAkita.BookSparse.decodeLevel? profile.nv e.index e.stage.prepared.tape = some rows)
    (count : rows.size = p.shape.blocks) : Cryptix.CertiAkita.BookOracle.Inputs profile e p rows
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Inputs

/--
info: def Cryptix.CertiAkita.BookOracle.Resolved : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.BookOracle.Setup →
    Cryptix.CertiAkita.BookOracle.Resolve → Cryptix.CertiAkita.Book.Equation → Prop :=
fun profile setup resolve e =>
  ∃ p rows w,
    Cryptix.CertiAkita.BookOracle.Inputs profile e p rows ∧
      resolve e rows = some w ∧
        w.packing.isSome = p.level.packing ∧
          Cryptix.CertiAkita.BookOracle.Model.expected p e setup w = Cryptix.CertiAkita.Fp128.Ext.scalar e.target
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Resolved

/--
info: def Cryptix.CertiAkita.BookOracle.Model.window : Cryptix.CertiAkita.BookSum.K →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun a r bits =>
  Cryptix.CertiAkita.BookOracle.Model.series (2 ^ bits) fun i =>
    Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.BookOracle.low r bits) i * a ^ i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.window

/--
info: def Cryptix.CertiAkita.BookOracle.Model.product : Bool →
  Cryptix.CertiAkita.BookSum.K → ℕ → ℕ → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun lifted a d i j => if (lifted || decide (i + j < d)) = true then a ^ (i + j) else -a ^ (i + j - d)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.product

/--
info: def Cryptix.CertiAkita.BookOracle.Model.shift : Bool →
  Cryptix.CertiAkita.BookSum.K → ℕ → Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun lifted a bits r i =>
  Cryptix.CertiAkita.BookOracle.Model.series (2 ^ bits) fun j =>
    Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.BookOracle.low r bits) j *
      Cryptix.CertiAkita.BookOracle.Model.product lifted a (2 ^ bits) i j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.shift

/--
info: def Cryptix.CertiAkita.BookOracle.Model.matrix : Cryptix.CertiAkita.BookOracle.Setup →
  Bool →
    Cryptix.CertiAkita.BookSum.K →
      Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookOracle.Span → Cryptix.CertiAkita.BookSum.K :=
fun setup lifted a r s =>
  have d := 2 ^ s.bits;
  Cryptix.CertiAkita.BookOracle.Model.series (s.len / d) fun i =>
    Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.BookOracle.high r s.bits) (s.start / d + i) *
      Cryptix.CertiAkita.BookOracle.Model.series d fun j =>
        Cryptix.CertiAkita.Fp128.Ext.scalar (setup.toArray.getD (i * d + j) 0) *
          Cryptix.CertiAkita.BookOracle.Model.shift lifted a s.bits r j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.matrix

/--
info: def Cryptix.CertiAkita.BookOracle.Model.source : Cryptix.CertiAkita.BookSum.K →
  Array Cryptix.CertiAkita.Fp128.F →
    Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookOracle.Span → Cryptix.CertiAkita.BookSum.K :=
fun a tau r s =>
  have first := s.start / 2 ^ s.sourceBits;
  Cryptix.CertiAkita.BookOracle.Model.window a r s.sourceBits *
    Cryptix.CertiAkita.BookOracle.Model.series s.sourceRows fun i =>
      Cryptix.CertiAkita.BookRhs.basis tau (s.sourceRow + i) *
        Cryptix.CertiAkita.BookOracle.Model.series 128 fun bit =>
          2 ^ bit *
            Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.BookOracle.high r s.sourceBits)
              (first + bit * s.sourceRows + i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.source

/--
info: def Cryptix.CertiAkita.BookOracle.Model.modulus : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookSum.K →
    Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookOracle.Span → Cryptix.CertiAkita.BookSum.K :=
fun p a r s =>
  have d := 2 ^ s.bits;
  (a ^ d + 1) * Cryptix.CertiAkita.BookOracle.Model.window a r s.bits *
    Cryptix.CertiAkita.BookOracle.Model.powers (Cryptix.CertiAkita.BookOracle.high r s.bits) (s.quotient / d)
      p.quotientDepth p.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.modulus

/--
info: def Cryptix.CertiAkita.BookOracle.Model.row : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.BookOracle.Setup →
    Cryptix.CertiAkita.BookSum.K →
      Array Cryptix.CertiAkita.Fp128.F →
        Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookOracle.Span → Cryptix.CertiAkita.BookSum.K :=
fun p setup a tau r s =>
  Cryptix.CertiAkita.BookRhs.basis tau s.row *
      (Cryptix.CertiAkita.BookOracle.Model.matrix setup p.level.packing a r s -
        Cryptix.CertiAkita.BookOracle.Model.modulus p a r s) -
    Cryptix.CertiAkita.BookOracle.Model.source a tau r s
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.row

/--
info: def Cryptix.CertiAkita.BookOracle.Model.traceWeight : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.BookSum.K :=
fun p e =>
  if p.level.packing = true then 0
  else
    Cryptix.CertiAkita.BookRhs.basis e.stage.prepared.tau1 p.rhs.scalarRow *
      Cryptix.CertiAkita.BookOracle.Model.opening e.input.point e.body.challenges p.shape.positionBits p.shape.blocks
        p.shape.depth p.shape.openDigits p.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.traceWeight

/--
info: def Cryptix.CertiAkita.BookOracle.Model.physicalWeight : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.BookSum.K :=
fun p e =>
  match e.stage.tree.direct with
  | none => 0
  | some d =>
    Cryptix.CertiAkita.BookOracle.Model.response e.stage.endpoint.point e.body.challenges
      (Cryptix.CertiAkita.Fp128.Ext.scalar d.eta) (2 ^ p.shape.positionBits) p.shape.depth p.level.basis
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.physicalWeight

/--
info: def Cryptix.CertiAkita.BookOracle.Model.linear : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation →
    Cryptix.CertiAkita.BookOracle.Setup → Cryptix.CertiAkita.BookOracle.Weights → Cryptix.CertiAkita.BookSum.K :=
fun p e s w =>
  Cryptix.CertiAkita.Fp128.Ext.scalar w.relation + Cryptix.CertiAkita.Fp128.Ext.scalar (w.packing.getD 0) +
        (List.map
            (Cryptix.CertiAkita.BookOracle.Model.row p s (Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha)
              e.stage.prepared.tau1 e.body.challenges)
            p.spans).sum +
      Cryptix.CertiAkita.BookOracle.Model.traceWeight p e +
    Cryptix.CertiAkita.BookOracle.Model.physicalWeight p e
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.linear

/--
info: def Cryptix.CertiAkita.BookOracle.Model.rangeWeight : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → Cryptix.CertiAkita.BookSum.K :=
fun p e =>
  have u := e.stage.endpoint.point;
  have r := e.body.challenges;
  Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.mix * Cryptix.CertiAkita.BookOracle.Model.overlap u r +
    Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.binary *
      (List.map (fun span => Cryptix.CertiAkita.BookOracle.Model.support u r span.start span.len) p.spans).sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.rangeWeight

/--
info: def Cryptix.CertiAkita.BookOracle.Model.expected : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation →
    Cryptix.CertiAkita.BookOracle.Setup → Cryptix.CertiAkita.BookOracle.Weights → Cryptix.CertiAkita.BookSum.K :=
fun p e s w =>
  have v := Cryptix.CertiAkita.Fp128.Ext.scalar e.witness;
  v * Cryptix.CertiAkita.BookOracle.Model.linear p e s w +
    v * (v + 1) * Cryptix.CertiAkita.BookOracle.Model.rangeWeight p e
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.expected

/--
info: def Cryptix.CertiAkita.BookOracle.Model.series : ℕ →
  (ℕ → Cryptix.CertiAkita.BookSum.K) → Cryptix.CertiAkita.BookSum.K :=
fun n f => (List.map f (List.range n)).sum
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.series

/--
info: def Cryptix.CertiAkita.BookOracle.Model.overlap : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K :=
fun p r =>
  Cryptix.CertiAkita.BookSum.eqMle (List.map Cryptix.CertiAkita.Fp128.Ext.scalar p.toList)
    (List.map Cryptix.CertiAkita.Fp128.Ext.scalar r.toList)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.overlap

/--
info: def Cryptix.CertiAkita.BookOracle.Model.support : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p r start len =>
  Cryptix.CertiAkita.BookOracle.Model.overlap (Cryptix.CertiAkita.BookOracle.low p 4)
      (Cryptix.CertiAkita.BookOracle.low r 4) *
    Cryptix.CertiAkita.BookOracle.Model.series (len / 16) fun i =>
      Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.BookOracle.high p 4) (start / 16 + i) *
        Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.BookOracle.high r 4) (start / 16 + i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.support

/--
info: def Cryptix.CertiAkita.BookOracle.Model.powers : Array Cryptix.CertiAkita.Fp128.F →
  ℕ → ℕ → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun point start count radix =>
  Cryptix.CertiAkita.BookOracle.Model.series count fun i =>
    ↑radix ^ i * Cryptix.CertiAkita.BookRhs.basis point (start + i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.powers

/--
info: def Cryptix.CertiAkita.BookOracle.Model.response : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K → ℕ → ℕ → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p r eta rows depth radix =>
  eta *
      Cryptix.CertiAkita.BookOracle.Model.overlap (Cryptix.CertiAkita.BookOracle.low p 6)
        (Cryptix.CertiAkita.BookOracle.low r 6) *
    Cryptix.CertiAkita.BookOracle.Model.series rows fun i =>
      Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.BookOracle.high p 6) i *
        Cryptix.CertiAkita.BookOracle.Model.powers (Cryptix.CertiAkita.BookOracle.high r 6) (i * depth) depth radix
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.response

/--
info: def Cryptix.CertiAkita.BookOracle.Model.opening : Array Cryptix.CertiAkita.Fp128.F →
  Array Cryptix.CertiAkita.Fp128.F → ℕ → ℕ → ℕ → ℕ → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun input r pos blocks depth count radix =>
  Cryptix.CertiAkita.BookOracle.Model.overlap (Cryptix.CertiAkita.BookOracle.low input 6)
      (Cryptix.CertiAkita.BookOracle.low r 6) *
    Cryptix.CertiAkita.BookOracle.Model.series blocks fun i =>
      Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.BookOracle.high input (6 + pos)) i *
        Cryptix.CertiAkita.BookOracle.Model.powers (Cryptix.CertiAkita.BookOracle.high r 6)
          (2 ^ pos * depth + i * count) count radix
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookOracle.Model.opening

/--
info: def Cryptix.CertiAkita.BookScan.Account : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation →
    Array Cryptix.CertiAkita.Fp128.F →
      Array Cryptix.CertiAkita.BookSparse.Challenge → Cryptix.CertiAkita.BookOracle.Weights → Prop :=
fun p e setup cs w =>
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup ∧
    if e.index < 2 then
      Cryptix.CertiAkita.BookLift.Aligned p ∧
        Cryptix.CertiAkita.BookPacking.Geometry p ∧
          Cryptix.CertiAkita.BookPacking.Sized p e.input.point e.body.challenges e.stage.prepared.tau1 cs ∧
            Cryptix.CertiAkita.Fp128.Ext.scalar w.relation =
                Cryptix.CertiAkita.BookScan.Model.matrix p e setup +
                  Cryptix.CertiAkita.BookLift.Model.total p e.body.challenges e.stage.prepared.tau1
                    (Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha) cs ∧
              ∃ v,
                w.packing = some v ∧
                  Cryptix.CertiAkita.Fp128.Ext.scalar v =
                    Cryptix.CertiAkita.BookPacking.Model.total p e.input.point e.body.challenges e.stage.prepared.tau1
                      (Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha) cs
    else
      p.level.packing = false ∧
        w.packing = none ∧
          Cryptix.CertiAkita.Fp128.Ext.scalar w.relation =
            Cryptix.CertiAkita.BookScan.Model.matrix p e setup + Cryptix.CertiAkita.BookReduced.Model.structured p e cs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Account

/--
info: structure Cryptix.CertiAkita.BookScan.Evaluated (profile : Cryptix.CertiAkita.BookWire.Profile)
  (setup : Array Cryptix.CertiAkita.Fp128.F) (s : Cryptix.CertiAkita.BookOracle.Setup)
  (e : Cryptix.CertiAkita.Book.Equation) (p : Cryptix.CertiAkita.BookOracle.Plan)
  (cs : Array Cryptix.CertiAkita.BookSparse.Challenge) (w : Cryptix.CertiAkita.BookOracle.Weights) : Prop
number of parameters: 7
fields:
  Cryptix.CertiAkita.BookScan.Evaluated.inputs : Cryptix.CertiAkita.BookOracle.Inputs profile e p cs
  Cryptix.CertiAkita.BookScan.Evaluated.history : Cryptix.CertiAkita.BookSum.Accepted p.level.rounds 3
      (Cryptix.CertiAkita.Book.linear e.claims e.stage) none e.body.bodies e.body.challenges e.target
  Cryptix.CertiAkita.BookScan.Evaluated.weights : Cryptix.CertiAkita.BookScan.Account p e setup cs w
  Cryptix.CertiAkita.BookScan.Evaluated.mode : w.packing.isSome = p.level.packing
  Cryptix.CertiAkita.BookScan.Evaluated.terminal : Cryptix.CertiAkita.BookOracle.Model.expected p e s w =
      Cryptix.CertiAkita.Fp128.Ext.scalar e.target
constructor:
  Cryptix.CertiAkita.BookScan.Evaluated.mk {profile : Cryptix.CertiAkita.BookWire.Profile}
    {setup : Array Cryptix.CertiAkita.Fp128.F} {s : Cryptix.CertiAkita.BookOracle.Setup}
    {e : Cryptix.CertiAkita.Book.Equation} {p : Cryptix.CertiAkita.BookOracle.Plan}
    {cs : Array Cryptix.CertiAkita.BookSparse.Challenge} {w : Cryptix.CertiAkita.BookOracle.Weights}
    (inputs : Cryptix.CertiAkita.BookOracle.Inputs profile e p cs)
    (history :
      Cryptix.CertiAkita.BookSum.Accepted p.level.rounds 3 (Cryptix.CertiAkita.Book.linear e.claims e.stage) none
        e.body.bodies e.body.challenges e.target)
    (weights : Cryptix.CertiAkita.BookScan.Account p e setup cs w) (mode : w.packing.isSome = p.level.packing)
    (terminal : Cryptix.CertiAkita.BookOracle.Model.expected p e s w = Cryptix.CertiAkita.Fp128.Ext.scalar e.target) :
    Cryptix.CertiAkita.BookScan.Evaluated profile setup s e p cs w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Evaluated

/--
info: def Cryptix.CertiAkita.BookScan.Model.rowSum : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e setup i =>
  Cryptix.CertiAkita.BookOracle.Model.series p.width fun j =>
    Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookScan.cell setup (i * p.width + j)) *
      Cryptix.CertiAkita.BookScan.Model.kernel p e j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.rowSum

/--
info: def Cryptix.CertiAkita.BookScan.Model.rowTerm : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e setup i =>
  (Cryptix.CertiAkita.BookScan.Model.a p e i + Cryptix.CertiAkita.BookScan.Model.b p e i +
      Cryptix.CertiAkita.BookScan.Model.d p e i) *
    Cryptix.CertiAkita.BookScan.Model.rowSum p e setup i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.rowTerm

/--
info: def Cryptix.CertiAkita.BookScan.Model.matrix : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.BookSum.K :=
fun p e setup =>
  Cryptix.CertiAkita.BookOracle.Model.series (Cryptix.CertiAkita.BookSetup.need p / p.width)
    (Cryptix.CertiAkita.BookScan.Model.rowTerm p e setup)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.matrix

/--
info: def Cryptix.CertiAkita.BookScan.Model.columns : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → Array Cryptix.CertiAkita.Fp128.F :=
fun p e => Array.ofFn fun j => Cryptix.CertiAkita.BookScan.zColumn p (Cryptix.CertiAkita.BookScan.prepare p e) ↑j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.columns

/--
info: def Cryptix.CertiAkita.BookScan.Model.z : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e column =>
  -Cryptix.CertiAkita.BookOracle.Model.series p.shape.depth fun digit =>
      ↑p.level.basis ^ digit *
        Cryptix.CertiAkita.BookOracle.Model.series (Cryptix.CertiAkita.BookSetup.ratio p) fun j =>
          Cryptix.CertiAkita.BookScan.Model.power p e j *
            Cryptix.CertiAkita.BookScan.Model.address p e
              ((column * p.shape.depth + digit) * Cryptix.CertiAkita.BookSetup.ratio p + j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.z

/--
info: def Cryptix.CertiAkita.BookScan.Model.a : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e i =>
  have r := i / (Cryptix.CertiAkita.BookSetup.ratio p * Cryptix.CertiAkita.BookSetup.aColumns p);
  if r < p.innerRows then
    have col := i / Cryptix.CertiAkita.BookSetup.ratio p % Cryptix.CertiAkita.BookSetup.aColumns p;
    (Cryptix.CertiAkita.BookScan.Model.row e (1 + r) *
        if col < Cryptix.CertiAkita.BookSetup.aColumns p then Cryptix.CertiAkita.BookScan.Model.z p e col else 0) *
      if i % Cryptix.CertiAkita.BookSetup.ratio p < Cryptix.CertiAkita.BookSetup.ratio p then
        Cryptix.CertiAkita.BookScan.Model.power p e (i % Cryptix.CertiAkita.BookSetup.ratio p)
      else 0
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.a

/--
info: def Cryptix.CertiAkita.BookScan.Model.part : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → ℕ → ℕ → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e r col slice =>
  have lo := Cryptix.CertiAkita.BookScan.startBlock p slice;
  have hi := Cryptix.CertiAkita.BookScan.startBlock p (slice + 1);
  if col < (hi - lo) * Cryptix.CertiAkita.BookSetup.bStride p then
    Cryptix.CertiAkita.BookScan.Model.row e (1 + p.innerRows + slice * p.rhs.cmRows + r) *
      Cryptix.CertiAkita.BookScan.Model.address p e
        ((p.zLen + p.eLen) / p.width + lo * Cryptix.CertiAkita.BookSetup.bStride p + col)
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.part

/--
info: def Cryptix.CertiAkita.BookScan.Model.b : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e i =>
  have r := i / Cryptix.CertiAkita.BookSetup.bColumns p;
  if r < p.rhs.cmRows then
    Cryptix.CertiAkita.BookOracle.Model.series (Cryptix.CertiAkita.BookSetup.nSlices p)
      (Cryptix.CertiAkita.BookScan.Model.part p e r (i % Cryptix.CertiAkita.BookSetup.bColumns p))
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.b

/--
info: def Cryptix.CertiAkita.BookScan.Model.d : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e i =>
  if i < Cryptix.CertiAkita.BookSetup.dColumns p then
    Cryptix.CertiAkita.BookScan.Model.row e (1 + p.innerRows + Cryptix.CertiAkita.BookSetup.nSlices p * p.rhs.cmRows) *
      Cryptix.CertiAkita.BookScan.Model.address p e (p.zLen / p.width + i)
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.d

/--
info: def Cryptix.CertiAkita.BookScan.Model.zBasis : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e column =>
  -Cryptix.CertiAkita.BookOracle.Model.series p.shape.depth fun digit =>
      ↑p.level.basis ^ digit *
        Cryptix.CertiAkita.BookOracle.Model.series (Cryptix.CertiAkita.BookSetup.ratio p) fun j =>
          Cryptix.CertiAkita.BookScan.Model.power p e j *
            Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.BookOracle.high e.body.challenges p.level.lowBits)
              ((column * p.shape.depth + digit) * Cryptix.CertiAkita.BookSetup.ratio p + j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.zBasis

/--
info: def Cryptix.CertiAkita.BookScan.Model.sliceBasis : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → ℕ → ℕ → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e r col s =>
  if
      col <
        (Cryptix.CertiAkita.BookScan.startBlock p (s + 1) - Cryptix.CertiAkita.BookScan.startBlock p s) *
          Cryptix.CertiAkita.BookSetup.bStride p then
    Cryptix.CertiAkita.BookRhs.basis e.stage.prepared.tau1 (1 + p.innerRows + s * p.rhs.cmRows + r) *
      Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.BookOracle.high e.body.challenges p.level.lowBits)
        ((p.zLen + p.eLen) / p.width +
            Cryptix.CertiAkita.BookScan.startBlock p s * Cryptix.CertiAkita.BookSetup.bStride p +
          col)
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.sliceBasis

/--
info: def Cryptix.CertiAkita.BookScan.Model.Geometry : Cryptix.CertiAkita.BookOracle.Plan → Prop :=
fun p =>
  (0 < Cryptix.CertiAkita.BookSetup.ratio p ∧
      0 < Cryptix.CertiAkita.BookSetup.aColumns p ∧ 0 < Cryptix.CertiAkita.BookSetup.bColumns p ∧ 0 < p.width) ∧
    (Cryptix.CertiAkita.BookSetup.aColumns p * p.shape.depth * Cryptix.CertiAkita.BookSetup.ratio p = p.zLen / p.width ∧
        p.zLen / p.width + Cryptix.CertiAkita.BookSetup.dColumns p = (p.zLen + p.eLen) / p.width ∧
          (p.zLen + p.eLen) / p.width + p.shape.blocks * Cryptix.CertiAkita.BookSetup.bStride p = p.body / p.width) ∧
      (Cryptix.CertiAkita.BookScan.startBlock p 0 = 0 ∧
          Cryptix.CertiAkita.BookScan.startBlock p (Cryptix.CertiAkita.BookSetup.nSlices p) = p.shape.blocks ∧
            ∀ (s : Fin (Cryptix.CertiAkita.BookSetup.nSlices p)),
              Cryptix.CertiAkita.BookScan.startBlock p ↑s ≤ Cryptix.CertiAkita.BookScan.startBlock p (↑s + 1) ∧
                Cryptix.CertiAkita.BookScan.startBlock p (↑s + 1) ≤ p.shape.blocks ∧
                  Cryptix.CertiAkita.BookScan.startBlock p (↑s + 1) - Cryptix.CertiAkita.BookScan.startBlock p ↑s ≤
                    Cryptix.CertiAkita.BookSetup.maxBlocks p) ∧
        (Cryptix.CertiAkita.BookSetup.aCount p =
              p.innerRows * (Cryptix.CertiAkita.BookSetup.ratio p * Cryptix.CertiAkita.BookSetup.aColumns p) * p.width ∧
            Cryptix.CertiAkita.BookSetup.bCount p = p.rhs.cmRows * Cryptix.CertiAkita.BookSetup.bColumns p * p.width ∧
              Cryptix.CertiAkita.BookSetup.dCount p = Cryptix.CertiAkita.BookSetup.dColumns p * p.width) ∧
          Cryptix.CertiAkita.BookSetup.need p / p.width =
            max (p.innerRows * (Cryptix.CertiAkita.BookSetup.ratio p * Cryptix.CertiAkita.BookSetup.aColumns p))
              (max (p.rhs.cmRows * Cryptix.CertiAkita.BookSetup.bColumns p) (Cryptix.CertiAkita.BookSetup.dColumns p))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.Geometry

/--
info: def Cryptix.CertiAkita.BookScan.Model.Active : Cryptix.CertiAkita.BookOracle.Plan → ℕ → Prop :=
fun p i =>
  i / (Cryptix.CertiAkita.BookSetup.ratio p * Cryptix.CertiAkita.BookSetup.aColumns p) < p.innerRows ∨
    i / Cryptix.CertiAkita.BookSetup.bColumns p < p.rhs.cmRows ∨ i < Cryptix.CertiAkita.BookSetup.dColumns p
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.Active

/--
info: structure Cryptix.CertiAkita.BookScan.Model.Covered (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (setup : Array Cryptix.CertiAkita.Fp128.F) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.BookScan.Model.Covered.shape : Cryptix.CertiAkita.BookScan.Model.Geometry p
  Cryptix.CertiAkita.BookScan.Model.Covered.enough : Cryptix.CertiAkita.BookSetup.need p ≤ setup.size
  Cryptix.CertiAkita.BookScan.Model.Covered.whole : Cryptix.CertiAkita.BookSetup.need p % p.width = 0
  Cryptix.CertiAkita.BookScan.Model.Covered.kernel_size : (Cryptix.CertiAkita.BookScan.prepare p e).kernel.size =
      p.width
  Cryptix.CertiAkita.BookScan.Model.Covered.body : p.body / p.width ≤
      2 ^ (Cryptix.CertiAkita.BookOracle.high e.body.challenges p.level.lowBits).size
  Cryptix.CertiAkita.BookScan.Model.Covered.rows : 1 + p.innerRows +
        Cryptix.CertiAkita.BookSetup.nSlices p * p.rhs.cmRows <
      2 ^ e.stage.prepared.tau1.size
constructor:
  Cryptix.CertiAkita.BookScan.Model.Covered.mk {p : Cryptix.CertiAkita.BookOracle.Plan}
    {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F}
    (shape : Cryptix.CertiAkita.BookScan.Model.Geometry p) (enough : Cryptix.CertiAkita.BookSetup.need p ≤ setup.size)
    (whole : Cryptix.CertiAkita.BookSetup.need p % p.width = 0)
    (kernel_size : (Cryptix.CertiAkita.BookScan.prepare p e).kernel.size = p.width)
    (body : p.body / p.width ≤ 2 ^ (Cryptix.CertiAkita.BookOracle.high e.body.challenges p.level.lowBits).size)
    (rows : 1 + p.innerRows + Cryptix.CertiAkita.BookSetup.nSlices p * p.rhs.cmRows < 2 ^ e.stage.prepared.tau1.size) :
    Cryptix.CertiAkita.BookScan.Model.Covered p e setup
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.Covered

/--
info: def Cryptix.CertiAkita.BookScan.Model.address : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e i =>
  Cryptix.CertiAkita.BookScan.Model.table (Cryptix.CertiAkita.BookOracle.high e.body.challenges p.level.lowBits) i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.address

/--
info: def Cryptix.CertiAkita.BookScan.Model.row : Cryptix.CertiAkita.Book.Equation → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun e i => Cryptix.CertiAkita.BookScan.Model.table e.stage.prepared.tau1 i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.row

/--
info: def Cryptix.CertiAkita.BookScan.Model.power : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e i => Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha ^ (p.width * i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.power

/--
info: def Cryptix.CertiAkita.BookScan.Model.kernel : Cryptix.CertiAkita.BookOracle.Plan →
  Cryptix.CertiAkita.Book.Equation → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun p e i =>
  if p.level.packing = true then
    if i < p.width then
      Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha ^ i *
        Cryptix.CertiAkita.BookOracle.Model.window (Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha)
          e.body.challenges p.level.lowBits
    else 0
  else if i < 64 then Cryptix.CertiAkita.BookReduced.Model.lane e i else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.kernel

/--
info: def Cryptix.CertiAkita.BookScan.Model.table : Array Cryptix.CertiAkita.Fp128.F → ℕ → Cryptix.CertiAkita.BookSum.K :=
fun xs i => if i < 2 ^ xs.size then Cryptix.CertiAkita.BookRhs.basis xs i else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookScan.Model.table

/--
info: Cryptix.CertiAkita.BookOracle.shape_count : ∀ (p : Cryptix.CertiAkita.BookWire.Profile),
  (Cryptix.CertiAkita.BookOracle.shapes p).size = (Cryptix.CertiAkita.BookSum.levels p.nv).size ∧
    (Cryptix.CertiAkita.BookOracle.shapes p).size = (Cryptix.CertiAkita.BookRhs.layouts p).size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.shape_count

/--
info: Cryptix.CertiAkita.BookOracle.shapes_valid : ∀ (p : Cryptix.CertiAkita.BookWire.Profile),
  ((List.range (Cryptix.CertiAkita.BookOracle.shapes p).size).all fun i =>
      match Cryptix.CertiAkita.BookOracle.plan? p i with
      | none => false
      | some v => v.valid) =
    true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.shapes_valid

/--
info: @Cryptix.CertiAkita.BookOracle.context_iff : ∀ {profile : Cryptix.CertiAkita.BookWire.Profile}
  {e : Cryptix.CertiAkita.Book.Equation} {p : Cryptix.CertiAkita.BookOracle.Plan}
  {rows : Array Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookOracle.context? profile e = some (p, rows) ↔
    Cryptix.CertiAkita.BookOracle.Inputs profile e p rows
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.context_iff

/--
info: @Cryptix.CertiAkita.BookOracle.Inputs.history : ∀ {profile : Cryptix.CertiAkita.BookWire.Profile}
  {e : Cryptix.CertiAkita.Book.Equation} {p : Cryptix.CertiAkita.BookOracle.Plan}
  {rows : Array Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookOracle.Inputs profile e p rows →
    Cryptix.CertiAkita.BookSum.Accepted p.level.rounds 3 (Cryptix.CertiAkita.Book.linear e.claims e.stage) none
      e.body.bodies e.body.challenges e.target
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Inputs.history

/--
info: @Cryptix.CertiAkita.BookOracle.Inputs.challenges : ∀ {profile : Cryptix.CertiAkita.BookWire.Profile}
  {e : Cryptix.CertiAkita.Book.Equation} {p : Cryptix.CertiAkita.BookOracle.Plan}
  {rows : Array Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookOracle.Inputs profile e p rows →
    ∃ l,
      Cryptix.CertiAkita.BookSparse.layout? profile.nv e.index = some l ∧
        e.stage.prepared.tape.size = l.bytes ∧ rows.size = l.count ∧ ∀ c ∈ rows, l.Admissible c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Inputs.challenges

/--
info: @Cryptix.CertiAkita.BookOracle.check_iff : ∀ {profile : Cryptix.CertiAkita.BookWire.Profile}
  {e : Cryptix.CertiAkita.Book.Equation} (w : Cryptix.CertiAkita.BookOracle.Weights),
  Cryptix.CertiAkita.BookOracle.check profile e w = true ↔
    ∃ p rows setup,
      Cryptix.CertiAkita.BookOracle.Inputs profile e p rows ∧
        Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some setup ∧
          w.packing.isSome = p.level.packing ∧
            Cryptix.CertiAkita.BookOracle.Model.expected p e setup w = Cryptix.CertiAkita.Fp128.Ext.scalar e.target
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.check_iff

/--
info: @Cryptix.CertiAkita.BookOracle.resolved_iff : ∀ {profile : Cryptix.CertiAkita.BookWire.Profile}
  {e : Cryptix.CertiAkita.Book.Equation} (s : Cryptix.CertiAkita.BookOracle.Setup)
  (resolve : Cryptix.CertiAkita.BookOracle.Resolve),
  Cryptix.CertiAkita.BookOracle.resolved? profile s resolve e = some e.target ↔
    Cryptix.CertiAkita.BookOracle.Resolved profile s resolve e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.resolved_iff

/--
info: @Cryptix.CertiAkita.BookOracle.checkAll_iff : ∀ {profile : Cryptix.CertiAkita.BookWire.Profile}
  (es : List Cryptix.CertiAkita.Book.Equation) (resolve : Cryptix.CertiAkita.BookOracle.Resolve),
  Cryptix.CertiAkita.BookOracle.checkAll profile es resolve = true ↔
    es.length = (Cryptix.CertiAkita.BookOracle.shapes profile).size ∧
      ∃ s,
        Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
          ∀ x ∈ es.zipIdx, x.1.index = x.2 ∧ Cryptix.CertiAkita.BookOracle.Resolved profile s resolve x.1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.checkAll_iff

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_alphaWindow : ∀ (alpha : Cryptix.CertiAkita.Fp128.F)
  (r : Array Cryptix.CertiAkita.Fp128.F) (bits : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.alphaWindow alpha r bits) =
    Cryptix.CertiAkita.BookOracle.Model.window (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) r bits
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_alphaWindow

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_neg : ∀ (x : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (-x) = -Cryptix.CertiAkita.Fp128.Ext.scalar x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_neg

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_monomial : ∀ (lifted : Bool) (alpha : Cryptix.CertiAkita.Fp128.F)
  (d i j : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.monomial lifted alpha d i j) =
    Cryptix.CertiAkita.BookOracle.Model.product lifted (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) d i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_monomial

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_kernel : ∀ (lifted : Bool) (alpha : Cryptix.CertiAkita.Fp128.F) (bits : ℕ)
  (r : Array Cryptix.CertiAkita.Fp128.F),
  ∀ i < 2 ^ bits,
    Cryptix.CertiAkita.Fp128.Ext.scalar ((Cryptix.CertiAkita.BookOracle.kernel lifted alpha bits r).getD i 0) =
      Cryptix.CertiAkita.BookOracle.Model.shift lifted (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) bits r i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_kernel

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_mapWeight : ∀ (setup : Cryptix.CertiAkita.BookOracle.Setup) (lifted : Bool)
  (alpha : Cryptix.CertiAkita.Fp128.F) (r : Array Cryptix.CertiAkita.Fp128.F) (s : Cryptix.CertiAkita.BookOracle.Span),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.mapWeight setup lifted alpha r s) =
    Cryptix.CertiAkita.BookOracle.Model.matrix setup lifted (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_mapWeight

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_two : Cryptix.CertiAkita.Fp128.Ext.scalar 2 = 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_two

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_recompose : ∀ (alpha : Cryptix.CertiAkita.Fp128.F)
  (tau r : Array Cryptix.CertiAkita.Fp128.F) (s : Cryptix.CertiAkita.BookOracle.Span),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.recompose alpha tau r s) =
    Cryptix.CertiAkita.BookOracle.Model.source (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) tau r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_recompose

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_quotient : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (alpha : Cryptix.CertiAkita.Fp128.F) (r : Array Cryptix.CertiAkita.Fp128.F) (s : Cryptix.CertiAkita.BookOracle.Span),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.quotient p alpha r s) =
    Cryptix.CertiAkita.BookOracle.Model.modulus p (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_quotient

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_layer : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (setup : Cryptix.CertiAkita.BookOracle.Setup) (alpha : Cryptix.CertiAkita.Fp128.F)
  (tau r : Array Cryptix.CertiAkita.Fp128.F) (s : Cryptix.CertiAkita.BookOracle.Span),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.layer p setup alpha tau r s) =
    Cryptix.CertiAkita.BookOracle.Model.row p setup (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) tau r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_layer

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_compressionWeight : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (setup : Cryptix.CertiAkita.BookOracle.Setup) (alpha : Cryptix.CertiAkita.Fp128.F)
  (tau r : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.compressionWeight p setup alpha tau r) =
    (List.map (Cryptix.CertiAkita.BookOracle.Model.row p setup (Cryptix.CertiAkita.Fp128.Ext.scalar alpha) tau r)
        p.spans).sum
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_compressionWeight

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_binaryWeight : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (u r : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.binaryWeight p u r) =
    (List.map (fun s => Cryptix.CertiAkita.BookOracle.Model.support u r s.start s.len) p.spans).sum
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_binaryWeight

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_traceTerm : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (s : Cryptix.CertiAkita.BookOracle.Setup),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.pieces p e s).traceTerm =
    Cryptix.CertiAkita.Fp128.Ext.scalar e.witness * Cryptix.CertiAkita.BookOracle.Model.traceWeight p e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_traceTerm

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_physicalTerm : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (s : Cryptix.CertiAkita.BookOracle.Setup),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.pieces p e s).physicalTerm =
    Cryptix.CertiAkita.Fp128.Ext.scalar e.witness * Cryptix.CertiAkita.BookOracle.Model.physicalWeight p e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_physicalTerm

/--
info: Cryptix.CertiAkita.BookOracle.Model.total_eq : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (s : Cryptix.CertiAkita.BookOracle.Setup)
  (w : Cryptix.CertiAkita.BookOracle.Weights),
  Cryptix.CertiAkita.Fp128.Ext.scalar ((Cryptix.CertiAkita.BookOracle.pieces p e s).total e w) =
    Cryptix.CertiAkita.BookOracle.Model.expected p e s w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.total_eq

/--
info: Cryptix.CertiAkita.BookOracle.Model.finish_iff : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (s : Cryptix.CertiAkita.BookOracle.Setup)
  (w : Cryptix.CertiAkita.BookOracle.Weights) (y : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookOracle.finish? p e s w = some y ↔
    w.packing.isSome = p.level.packing ∧
      Cryptix.CertiAkita.BookOracle.Model.expected p e s w = Cryptix.CertiAkita.Fp128.Ext.scalar y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.finish_iff

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_sum : ∀ (xs : List Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar xs.sum = (List.map Cryptix.CertiAkita.Fp128.Ext.scalar xs).sum
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_sum

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_series : ∀ (n : ℕ) (f : ℕ → Cryptix.CertiAkita.Fp128.F)
  (g : ℕ → Cryptix.CertiAkita.BookSum.K),
  (∀ i < n, Cryptix.CertiAkita.Fp128.Ext.scalar (f i) = g i) →
    Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.sum n f) =
      Cryptix.CertiAkita.BookOracle.Model.series n g
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_series

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_pow : ∀ (x : Cryptix.CertiAkita.Fp128.F) (n : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (x ^ n) = Cryptix.CertiAkita.Fp128.Ext.scalar x ^ n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_pow

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_eq : ∀ (p r : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.eq p r) =
    Cryptix.CertiAkita.BookOracle.Model.overlap p r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_eq

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_restricted : ∀ (p r : Array Cryptix.CertiAkita.Fp128.F) (start len : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.restricted p r start len) =
    Cryptix.CertiAkita.BookOracle.Model.support p r start len
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_restricted

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_digits : ∀ (point : Array Cryptix.CertiAkita.Fp128.F)
  (start count radix : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.digits point start count radix) =
    Cryptix.CertiAkita.BookOracle.Model.powers point start count radix
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_digits

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_physical : ∀ (p r : Array Cryptix.CertiAkita.Fp128.F)
  (eta : Cryptix.CertiAkita.Fp128.F) (rows depth radix : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.physical p r eta rows depth radix) =
    Cryptix.CertiAkita.BookOracle.Model.response p r (Cryptix.CertiAkita.Fp128.Ext.scalar eta) rows depth radix
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_physical

/--
info: Cryptix.CertiAkita.BookOracle.Model.scalar_trace : ∀ (input r : Array Cryptix.CertiAkita.Fp128.F)
  (pos blocks depth count radix : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookOracle.trace input r pos blocks depth count radix) =
    Cryptix.CertiAkita.BookOracle.Model.opening input r pos blocks depth count radix
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookOracle.Model.scalar_trace

/--
info: @Cryptix.CertiAkita.BookScan.account : ∀ {profile : Cryptix.CertiAkita.BookWire.Profile}
  {setup : Array Cryptix.CertiAkita.Fp128.F} {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {cs : Array Cryptix.CertiAkita.BookSparse.Challenge}
  {w : Cryptix.CertiAkita.BookOracle.Weights},
  Cryptix.CertiAkita.BookOracle.plan? profile e.index = some p →
    Cryptix.CertiAkita.BookScan.weights? profile setup e cs = some w →
      Cryptix.CertiAkita.BookScan.Account p e setup cs w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.account

/--
info: @Cryptix.CertiAkita.BookScan.evaluated : ∀ {profile : Cryptix.CertiAkita.BookWire.Profile}
  {setup : Array Cryptix.CertiAkita.Fp128.F} {e : Cryptix.CertiAkita.Book.Equation}
  {s : Cryptix.CertiAkita.BookOracle.Setup},
  Cryptix.CertiAkita.BookOracle.Resolved profile s (Cryptix.CertiAkita.BookScan.weights? profile setup) e →
    ∃ p cs w, Cryptix.CertiAkita.BookScan.Evaluated profile setup s e p cs w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.evaluated

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_dot : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (setup : Array Cryptix.CertiAkita.Fp128.F) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.dot setup (Cryptix.CertiAkita.BookScan.prepare p e).kernel (i * p.width) p.width) =
    Cryptix.CertiAkita.BookScan.Model.rowSum p e setup i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_dot

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_contribution : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (setup : Array Cryptix.CertiAkita.Fp128.F) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.contribution p (Cryptix.CertiAkita.BookScan.prepare p e)
          (Cryptix.CertiAkita.BookScan.Model.columns p e) setup i).total =
    Cryptix.CertiAkita.BookScan.Model.rowTerm p e setup i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_contribution

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_scan : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (setup : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.scan p (Cryptix.CertiAkita.BookScan.prepare p e) setup).total =
    Cryptix.CertiAkita.BookScan.Model.matrix p e setup
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_scan

/--
info: @Cryptix.CertiAkita.BookScan.Model.scan_correct : ∀ {profile : Cryptix.CertiAkita.BookWire.Profile}
  {p : Cryptix.CertiAkita.BookOracle.Plan} {e : Cryptix.CertiAkita.Book.Equation}
  {setup : Array Cryptix.CertiAkita.Fp128.F} {r : Cryptix.CertiAkita.BookScan.Contributions},
  Cryptix.CertiAkita.BookOracle.plan? profile e.index = some p →
    Cryptix.CertiAkita.BookScan.scan? setup p e = some r →
      Cryptix.CertiAkita.BookScan.Model.Covered p e setup ∧
        Cryptix.CertiAkita.Fp128.Ext.scalar r.total = Cryptix.CertiAkita.BookScan.Model.matrix p e setup
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scan_correct

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_zColumn : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (column : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.zColumn p (Cryptix.CertiAkita.BookScan.prepare p e) column) =
    Cryptix.CertiAkita.BookScan.Model.z p e column
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_zColumn

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_zCell : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.cell
        (Array.ofFn fun j => Cryptix.CertiAkita.BookScan.zColumn p (Cryptix.CertiAkita.BookScan.prepare p e) ↑j) i) =
    if i < Cryptix.CertiAkita.BookSetup.aColumns p then Cryptix.CertiAkita.BookScan.Model.z p e i else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_zCell

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_projectionCell : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.cell (Cryptix.CertiAkita.BookScan.prepare p e).projection i) =
    if i < Cryptix.CertiAkita.BookSetup.ratio p then Cryptix.CertiAkita.BookScan.Model.power p e i else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_projectionCell

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_aWeight : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.aWeight p (Cryptix.CertiAkita.BookScan.prepare p e)
        (Array.ofFn fun j => Cryptix.CertiAkita.BookScan.zColumn p (Cryptix.CertiAkita.BookScan.prepare p e) ↑j) i) =
    Cryptix.CertiAkita.BookScan.Model.a p e i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_aWeight

/--
info: @Cryptix.CertiAkita.BookScan.Model.a_active : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  (e : Cryptix.CertiAkita.Book.Equation) (i : ℕ),
  0 < Cryptix.CertiAkita.BookSetup.ratio p →
    0 < Cryptix.CertiAkita.BookSetup.aColumns p →
      i / (Cryptix.CertiAkita.BookSetup.ratio p * Cryptix.CertiAkita.BookSetup.aColumns p) < p.innerRows →
        Cryptix.CertiAkita.BookScan.Model.a p e i =
          Cryptix.CertiAkita.BookScan.Model.row e
                (1 + i / (Cryptix.CertiAkita.BookSetup.ratio p * Cryptix.CertiAkita.BookSetup.aColumns p)) *
              Cryptix.CertiAkita.BookScan.Model.z p e
                (i / Cryptix.CertiAkita.BookSetup.ratio p % Cryptix.CertiAkita.BookSetup.aColumns p) *
            Cryptix.CertiAkita.BookScan.Model.power p e (i % Cryptix.CertiAkita.BookSetup.ratio p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.a_active

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_sliceTerm : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (r col slice : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.sliceTerm p (Cryptix.CertiAkita.BookScan.prepare p e) r col slice) =
    Cryptix.CertiAkita.BookScan.Model.part p e r col slice
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_sliceTerm

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_bWeight : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.bWeight p (Cryptix.CertiAkita.BookScan.prepare p e) i) =
    Cryptix.CertiAkita.BookScan.Model.b p e i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_bWeight

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_dWeight : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.dWeight p (Cryptix.CertiAkita.BookScan.prepare p e) i) =
    Cryptix.CertiAkita.BookScan.Model.d p e i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_dWeight

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.kernel_basis : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F} {j : ℕ},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    j < p.width →
      Cryptix.CertiAkita.BookScan.Model.kernel p e j =
        if p.level.packing = true then
          Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha ^ j *
            Cryptix.CertiAkita.BookOracle.Model.window (Cryptix.CertiAkita.Fp128.Ext.scalar e.stage.prepared.alpha)
              e.body.challenges p.level.lowBits
        else Cryptix.CertiAkita.BookReduced.Model.lane e j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.kernel_basis

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.z_basis : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F} {col : ℕ},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    col < Cryptix.CertiAkita.BookSetup.aColumns p →
      Cryptix.CertiAkita.BookScan.Model.z p e col = Cryptix.CertiAkita.BookScan.Model.zBasis p e col
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.z_basis

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.a_basis : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F} {i : ℕ},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    i / (Cryptix.CertiAkita.BookSetup.ratio p * Cryptix.CertiAkita.BookSetup.aColumns p) < p.innerRows →
      Cryptix.CertiAkita.BookScan.Model.a p e i =
        Cryptix.CertiAkita.BookRhs.basis e.stage.prepared.tau1
              (1 + i / (Cryptix.CertiAkita.BookSetup.ratio p * Cryptix.CertiAkita.BookSetup.aColumns p)) *
            Cryptix.CertiAkita.BookScan.Model.zBasis p e
              (i / Cryptix.CertiAkita.BookSetup.ratio p % Cryptix.CertiAkita.BookSetup.aColumns p) *
          Cryptix.CertiAkita.BookScan.Model.power p e (i % Cryptix.CertiAkita.BookSetup.ratio p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.a_basis

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.b_basis : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F} {i : ℕ},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    i / Cryptix.CertiAkita.BookSetup.bColumns p < p.rhs.cmRows →
      Cryptix.CertiAkita.BookScan.Model.b p e i =
        Cryptix.CertiAkita.BookOracle.Model.series (Cryptix.CertiAkita.BookSetup.nSlices p)
          (Cryptix.CertiAkita.BookScan.Model.sliceBasis p e (i / Cryptix.CertiAkita.BookSetup.bColumns p)
            (i % Cryptix.CertiAkita.BookSetup.bColumns p))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.b_basis

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.d_basis : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F} {i : ℕ},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    i < Cryptix.CertiAkita.BookSetup.dColumns p →
      Cryptix.CertiAkita.BookScan.Model.d p e i =
        Cryptix.CertiAkita.BookRhs.basis e.stage.prepared.tau1
            (1 + p.innerRows + Cryptix.CertiAkita.BookSetup.nSlices p * p.rhs.cmRows) *
          Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.BookOracle.high e.body.challenges p.level.lowBits)
            (p.zLen / p.width + i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.d_basis

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.setup_cell : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F} {i j : ℕ},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    Cryptix.CertiAkita.BookScan.Model.Active p i →
      j < p.width →
        i < Cryptix.CertiAkita.BookSetup.need p / p.width ∧
          j < (Cryptix.CertiAkita.BookScan.prepare p e).kernel.size ∧
            i * p.width + j < Cryptix.CertiAkita.BookSetup.need p ∧ i * p.width + j < setup.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.setup_cell

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.coefficient : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    ∀ {k : ℕ},
      k < Cryptix.CertiAkita.BookSetup.need p →
        Cryptix.CertiAkita.BookScan.Model.Active p (k / p.width) ∧
          k % p.width < p.width ∧ k / p.width * p.width + k % p.width = k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.coefficient

/--
info: @Cryptix.CertiAkita.BookScan.Model.coefficient_inverse : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan} {j : ℕ} (i : ℕ),
  j < p.width → (i * p.width + j) / p.width = i ∧ (i * p.width + j) % p.width = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.coefficient_inverse

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.z_bound : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F} {col digit lane : ℕ},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    col < Cryptix.CertiAkita.BookSetup.aColumns p →
      digit < p.shape.depth →
        lane < Cryptix.CertiAkita.BookSetup.ratio p →
          (col * p.shape.depth + digit) * Cryptix.CertiAkita.BookSetup.ratio p + lane < p.zLen / p.width ∧
            (col * p.shape.depth + digit) * Cryptix.CertiAkita.BookSetup.ratio p + lane <
              2 ^ (Cryptix.CertiAkita.BookOracle.high e.body.challenges p.level.lowBits).size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.z_bound

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.e_bound : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F} {i : ℕ},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    i < Cryptix.CertiAkita.BookSetup.dColumns p →
      p.zLen / p.width + i < (p.zLen + p.eLen) / p.width ∧
        p.zLen / p.width + i < 2 ^ (Cryptix.CertiAkita.BookOracle.high e.body.challenges p.level.lowBits).size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.e_bound

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.t_bound : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F} {s col : ℕ},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    s < Cryptix.CertiAkita.BookSetup.nSlices p →
      col <
          (Cryptix.CertiAkita.BookScan.startBlock p (s + 1) - Cryptix.CertiAkita.BookScan.startBlock p s) *
            Cryptix.CertiAkita.BookSetup.bStride p →
        col < Cryptix.CertiAkita.BookSetup.bColumns p ∧
          (p.zLen + p.eLen) / p.width +
                  Cryptix.CertiAkita.BookScan.startBlock p s * Cryptix.CertiAkita.BookSetup.bStride p +
                col <
              p.body / p.width ∧
            (p.zLen + p.eLen) / p.width +
                  Cryptix.CertiAkita.BookScan.startBlock p s * Cryptix.CertiAkita.BookSetup.bStride p +
                col <
              2 ^ (Cryptix.CertiAkita.BookOracle.high e.body.challenges p.level.lowBits).size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.t_bound

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.a_bound : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F} {i : ℕ},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    i / (Cryptix.CertiAkita.BookSetup.ratio p * Cryptix.CertiAkita.BookSetup.aColumns p) < p.innerRows →
      i / Cryptix.CertiAkita.BookSetup.ratio p % Cryptix.CertiAkita.BookSetup.aColumns p <
          Cryptix.CertiAkita.BookSetup.aColumns p ∧
        i % Cryptix.CertiAkita.BookSetup.ratio p < Cryptix.CertiAkita.BookSetup.ratio p ∧
          1 + i / (Cryptix.CertiAkita.BookSetup.ratio p * Cryptix.CertiAkita.BookSetup.aColumns p) <
            2 ^ e.stage.prepared.tau1.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.a_bound

/--
info: @Cryptix.CertiAkita.BookScan.Model.Covered.b_bound : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan}
  {e : Cryptix.CertiAkita.Book.Equation} {setup : Array Cryptix.CertiAkita.Fp128.F} {r s : ℕ},
  Cryptix.CertiAkita.BookScan.Model.Covered p e setup →
    r < p.rhs.cmRows →
      s < Cryptix.CertiAkita.BookSetup.nSlices p →
        1 + p.innerRows + s * p.rhs.cmRows + r < 2 ^ e.stage.prepared.tau1.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Covered.b_bound

/--
info: Cryptix.CertiAkita.BookScan.Model.pinned : ∀ (profile : Cryptix.CertiAkita.BookWire.Profile),
  ((List.range (Cryptix.CertiAkita.BookOracle.shapes profile).size).all fun i =>
      match Cryptix.CertiAkita.BookOracle.plan? profile i with
      | none => false
      | some p => decide (Cryptix.CertiAkita.BookScan.Model.Geometry p)) =
    true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.pinned

/--
info: @Cryptix.CertiAkita.BookScan.Model.geometry : ∀ {profile : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {p : Cryptix.CertiAkita.BookOracle.Plan},
  Cryptix.CertiAkita.BookOracle.plan? profile i = some p → Cryptix.CertiAkita.BookScan.Model.Geometry p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.geometry

/--
info: @Cryptix.CertiAkita.BookScan.Model.Geometry.active_iff : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan},
  Cryptix.CertiAkita.BookScan.Model.Geometry p →
    ∀ (i : ℕ), Cryptix.CertiAkita.BookScan.Model.Active p i ↔ i < Cryptix.CertiAkita.BookSetup.need p / p.width
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Geometry.active_iff

/--
info: @Cryptix.CertiAkita.BookScan.Model.pair_lt : ∀ {i n j m : ℕ}, i < n → j < m → i * m + j < n * m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.pair_lt

/--
info: @Cryptix.CertiAkita.BookScan.Model.Geometry.slice : ∀ {p : Cryptix.CertiAkita.BookOracle.Plan},
  Cryptix.CertiAkita.BookScan.Model.Geometry p →
    ∀ {s : ℕ},
      s < Cryptix.CertiAkita.BookSetup.nSlices p →
        Cryptix.CertiAkita.BookScan.startBlock p s ≤ Cryptix.CertiAkita.BookScan.startBlock p (s + 1) ∧
          Cryptix.CertiAkita.BookScan.startBlock p (s + 1) ≤ p.shape.blocks ∧
            (Cryptix.CertiAkita.BookScan.startBlock p (s + 1) - Cryptix.CertiAkita.BookScan.startBlock p s) *
                Cryptix.CertiAkita.BookSetup.bStride p ≤
              Cryptix.CertiAkita.BookSetup.bColumns p
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.Geometry.slice

/--
info: @Cryptix.CertiAkita.BookScan.Model.coverage : ∀ {profile : Cryptix.CertiAkita.BookWire.Profile} {i : ℕ}
  {p : Cryptix.CertiAkita.BookOracle.Plan} {e : Cryptix.CertiAkita.Book.Equation}
  {setup : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookOracle.plan? profile i = some p →
    Cryptix.CertiAkita.BookScan.fits p (Cryptix.CertiAkita.BookScan.prepare p e) setup = true →
      Cryptix.CertiAkita.BookScan.Model.Covered p e setup
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.coverage

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_scanSum : ∀ (n : ℕ) (f : ℕ → Cryptix.CertiAkita.Fp128.F)
  (g : ℕ → Cryptix.CertiAkita.BookSum.K),
  (∀ i < n, Cryptix.CertiAkita.Fp128.Ext.scalar (f i) = g i) →
    Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookScan.sum n f) =
      Cryptix.CertiAkita.BookOracle.Model.series n g
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_scanSum

/--
info: @Cryptix.CertiAkita.BookScan.Model.cell_ofFn : ∀ {n : ℕ} (f : Fin n → Cryptix.CertiAkita.Fp128.F) (i : ℕ) (hi : i < n),
  Cryptix.CertiAkita.BookScan.cell (Array.ofFn f) i = f ⟨i, hi⟩
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.cell_ofFn

/--
info: @Cryptix.CertiAkita.BookScan.Model.cell_out : ∀ {xs : Array Cryptix.CertiAkita.Fp128.F} {i : ℕ},
  xs.size ≤ i → Cryptix.CertiAkita.BookScan.cell xs i = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.cell_out

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_address : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.cell (Cryptix.CertiAkita.BookScan.prepare p e).address i) =
    Cryptix.CertiAkita.BookScan.Model.address p e i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_address

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_rows : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.cell (Cryptix.CertiAkita.BookScan.prepare p e).rows i) =
    Cryptix.CertiAkita.BookScan.Model.row e i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_rows

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_projection : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation),
  ∀ i < Cryptix.CertiAkita.BookSetup.ratio p,
    Cryptix.CertiAkita.Fp128.Ext.scalar
        (Cryptix.CertiAkita.BookScan.cell (Cryptix.CertiAkita.BookScan.prepare p e).projection i) =
      Cryptix.CertiAkita.BookScan.Model.power p e i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_projection

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_gadget : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation),
  ∀ i < p.shape.depth,
    Cryptix.CertiAkita.Fp128.Ext.scalar
        (Cryptix.CertiAkita.BookScan.cell (Cryptix.CertiAkita.BookScan.prepare p e).gadget i) =
      ↑p.level.basis ^ i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_gadget

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_kernel : ∀ (p : Cryptix.CertiAkita.BookOracle.Plan)
  (e : Cryptix.CertiAkita.Book.Equation) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar
      (Cryptix.CertiAkita.BookScan.cell (Cryptix.CertiAkita.BookScan.prepare p e).kernel i) =
    Cryptix.CertiAkita.BookScan.Model.kernel p e i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_kernel

/--
info: Cryptix.CertiAkita.BookScan.Model.eqs_push : ∀ (xs : Array Cryptix.CertiAkita.Fp128.F) (x : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookScan.eqs (xs.push x) =
    Cryptix.CertiAkita.BookScan.expand (Cryptix.CertiAkita.BookScan.eqs xs) x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.eqs_push

/--
info: Cryptix.CertiAkita.BookScan.Model.eqs_size : ∀ (xs : Array Cryptix.CertiAkita.Fp128.F),
  (Cryptix.CertiAkita.BookScan.eqs xs).size = 2 ^ xs.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.eqs_size

/--
info: Cryptix.CertiAkita.BookScan.Model.basis_push : ∀ (xs : Array Cryptix.CertiAkita.Fp128.F)
  (x : Cryptix.CertiAkita.Fp128.F) (i : ℕ),
  Cryptix.CertiAkita.BookRhs.basis (xs.push x) i =
    Cryptix.CertiAkita.BookRhs.basis xs i *
      if i.testBit xs.size = true then Cryptix.CertiAkita.Fp128.Ext.scalar x
      else 1 - Cryptix.CertiAkita.Fp128.Ext.scalar x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.basis_push

/--
info: Cryptix.CertiAkita.BookScan.Model.basis_high : ∀ (xs : Array Cryptix.CertiAkita.Fp128.F) (i : ℕ),
  Cryptix.CertiAkita.BookRhs.basis xs (2 ^ xs.size + i) = Cryptix.CertiAkita.BookRhs.basis xs i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.basis_high

/--
info: Cryptix.CertiAkita.BookScan.Model.expand_low : ∀ (v : Array Cryptix.CertiAkita.Fp128.F)
  (x : Cryptix.CertiAkita.Fp128.F),
  ∀ i < v.size,
    Cryptix.CertiAkita.BookScan.cell (Cryptix.CertiAkita.BookScan.expand v x) i =
      Cryptix.CertiAkita.BookScan.cell v i * (1 - x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.expand_low

/--
info: Cryptix.CertiAkita.BookScan.Model.expand_high : ∀ (v : Array Cryptix.CertiAkita.Fp128.F)
  (x : Cryptix.CertiAkita.Fp128.F),
  ∀ i < v.size,
    Cryptix.CertiAkita.BookScan.cell (Cryptix.CertiAkita.BookScan.expand v x) (v.size + i) =
      Cryptix.CertiAkita.BookScan.cell v i * x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.expand_high

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_eqs : ∀ (xs : Array Cryptix.CertiAkita.Fp128.F),
  ∀ i < 2 ^ xs.size,
    Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookScan.cell (Cryptix.CertiAkita.BookScan.eqs xs) i) =
      Cryptix.CertiAkita.BookRhs.basis xs i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_eqs

/--
info: Cryptix.CertiAkita.BookScan.Model.scalar_table : ∀ (xs : Array Cryptix.CertiAkita.Fp128.F) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.BookScan.cell (Cryptix.CertiAkita.BookScan.eqs xs) i) =
    Cryptix.CertiAkita.BookScan.Model.table xs i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookScan.Model.scalar_table

/--
info: 'Cryptix.CertiAkita.BookOracle.shape_count' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.shape_count

/--
info: 'Cryptix.CertiAkita.BookOracle.shapes_valid' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.shapes_valid

/--
info: 'Cryptix.CertiAkita.BookOracle.context_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.context_iff

/--
info: 'Cryptix.CertiAkita.BookOracle.Inputs.history' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Inputs.history

/--
info: 'Cryptix.CertiAkita.BookOracle.Inputs.challenges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Inputs.challenges

/--
info: 'Cryptix.CertiAkita.BookOracle.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.check_iff

/--
info: 'Cryptix.CertiAkita.BookOracle.resolved_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.resolved_iff

/--
info: 'Cryptix.CertiAkita.BookOracle.checkAll_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.checkAll_iff

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_alphaWindow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_alphaWindow

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_neg

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_monomial

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_kernel

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_mapWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_mapWeight

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_two

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_recompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_recompose

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_quotient

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_layer

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_compressionWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_compressionWeight

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_binaryWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_binaryWeight

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_traceTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_traceTerm

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_physicalTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_physicalTerm

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.total_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.total_eq

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.finish_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.finish_iff

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_sum

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_series' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_series

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_pow

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_eq

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_restricted

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_digits

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_physical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_physical

/--
info: 'Cryptix.CertiAkita.BookOracle.Model.scalar_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookOracle.Model.scalar_trace

/--
info: 'Cryptix.CertiAkita.BookScan.account' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.account

/--
info: 'Cryptix.CertiAkita.BookScan.evaluated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.evaluated

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_dot

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_contribution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_contribution

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_scan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_scan

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scan_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scan_correct

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_zColumn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_zColumn

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_zCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_zCell

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_projectionCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_projectionCell

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_aWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_aWeight

/--
info: 'Cryptix.CertiAkita.BookScan.Model.a_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.a_active

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_sliceTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_sliceTerm

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_bWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_bWeight

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_dWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_dWeight

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.kernel_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.kernel_basis

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.z_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.z_basis

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.a_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.a_basis

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.b_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.b_basis

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.d_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.d_basis

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.setup_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.setup_cell

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.coefficient

/--
info: 'Cryptix.CertiAkita.BookScan.Model.coefficient_inverse' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.coefficient_inverse

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.z_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.z_bound

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.e_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.e_bound

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.t_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.t_bound

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.a_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.a_bound

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Covered.b_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Covered.b_bound

/--
info: 'Cryptix.CertiAkita.BookScan.Model.pinned' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.pinned

/--
info: 'Cryptix.CertiAkita.BookScan.Model.geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.geometry

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Geometry.active_iff' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Geometry.active_iff

/--
info: 'Cryptix.CertiAkita.BookScan.Model.pair_lt' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.pair_lt

/--
info: 'Cryptix.CertiAkita.BookScan.Model.Geometry.slice' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.Geometry.slice

/--
info: 'Cryptix.CertiAkita.BookScan.Model.coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.coverage

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_scanSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_scanSum

/--
info: 'Cryptix.CertiAkita.BookScan.Model.cell_ofFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.cell_ofFn

/--
info: 'Cryptix.CertiAkita.BookScan.Model.cell_out' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.cell_out

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_address' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_address

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_rows

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_projection

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_gadget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_gadget

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_kernel

/--
info: 'Cryptix.CertiAkita.BookScan.Model.eqs_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.eqs_push

/--
info: 'Cryptix.CertiAkita.BookScan.Model.eqs_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.eqs_size

/--
info: 'Cryptix.CertiAkita.BookScan.Model.basis_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.basis_push

/--
info: 'Cryptix.CertiAkita.BookScan.Model.basis_high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.basis_high

/--
info: 'Cryptix.CertiAkita.BookScan.Model.expand_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.expand_low

/--
info: 'Cryptix.CertiAkita.BookScan.Model.expand_high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.expand_high

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_eqs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_eqs

/--
info: 'Cryptix.CertiAkita.BookScan.Model.scalar_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookScan.Model.scalar_table
