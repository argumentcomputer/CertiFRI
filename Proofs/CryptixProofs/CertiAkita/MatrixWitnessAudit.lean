import CryptixProofs.CertiAkita.MatrixWitnessOutput

/-!
# Audit of the paired matrix witness

The checks pin all four layouts, the signed subtraction, public setup
views, the selected rows and the calibrated bit format. The two replay
programs return exactly the measured event as a bounded relation. The
probability theorem retains the success term and the public pin.
The 100 oracle calls do not include a classical bit-operation budget.
-/

open Cryptix.CertiAkita.OuterAir.Paired.Pinned

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.limit : Cryptix.CertiAkita.Fp128.CommitBinding.Stage → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.a => 2 * Cryptix.CertiAkita.Fp128.QuadraticResponse.cap
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.b => 7
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.first => 1
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.last => 1
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.limit

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.shape : Cryptix.CertiAkita.Fp128.CommitBinding.Stage →
  ℕ × ℕ × ℕ × ℕ :=
fun t => (t.width, t.dimension, MatrixWitness.limit t, t.width * t.dimension)
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.shape

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.view : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  (t : Cryptix.CertiAkita.Fp128.CommitBinding.Stage) →
    Cryptix.CertiAkita.RingMatrix Cryptix.CertiAkita.Fp128.q t.dimension 1 t.width :=
fun s t => Cryptix.CertiAkita.Poly.setupMatrix (Cryptix.CertiAkita.Poly.read (Vector.get s)) t.dimension 1 t.width
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.view

/--
info: structure Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Witness : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Witness.stage : Cryptix.CertiAkita.Fp128.CommitBinding.Stage
  Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Witness.coeff : Fin self.stage.width →
      Fin self.stage.dimension → ℤ
constructor:
  Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Witness.mk
    (stage : Cryptix.CertiAkita.Fp128.CommitBinding.Stage) (coeff : Fin stage.width → Fin stage.dimension → ℤ) :
    MatrixWitness.Witness
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Witness

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.signed : Cryptix.CertiAkita.Fp128.F → ℤ :=
fun x => if ↑x ≤ Cryptix.CertiAkita.Fp128.q / 2 then ↑↑x else ↑↑x - ↑Cryptix.CertiAkita.Fp128.q
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.signed

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.difference : (t :
    Cryptix.CertiAkita.Fp128.CommitBinding.Stage) →
  Cryptix.CertiAkita.Fp128.CommitBinding.Input t →
    Cryptix.CertiAkita.Fp128.CommitBinding.Input t → MatrixWitness.Witness :=
fun t x y => { stage := t, coeff := fun j k => MatrixWitness.signed (x j k) - MatrixWitness.signed (y j k) }
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.difference

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.residues : (w : MatrixWitness.Witness) →
  Cryptix.CertiAkita.Fp128.CommitBinding.Input w.stage :=
fun w j k => ↑(w.coeff j k)
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.residues

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Relation : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  MatrixWitness.Witness → Prop :=
fun s w =>
  (∃ j k, w.coeff j k ≠ 0) ∧
    (∀ (j : Fin w.stage.width) (k : Fin w.stage.dimension), (w.coeff j k).natAbs ≤ MatrixWitness.limit w.stage) ∧
      (MatrixWitness.residues w ≠ fun x x_1 => 0) ∧
        Cryptix.CertiAkita.Poly.action (MatrixWitness.view s w.stage) (MatrixWitness.residues w) 0 = fun x => 0
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Relation

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Success : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Option MatrixWitness.Witness → Prop :=
fun s out => ∃ w, out = some w ∧ MatrixWitness.Relation s w
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Success

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.index : Cryptix.CertiAkita.OuterAir.FirstFold.Blocks →
  Cryptix.CertiAkita.OuterAir.FirstFold.Blocks → Fin 8 :=
fun x y => (List.find? (fun i => decide (Vector.get x i ≠ Vector.get y i)) (List.finRange 8)).getD 0
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.index

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.input : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterAir.FirstFold.Blocks → Cryptix.CertiAkita.OuterAir.FirstFold.Blocks → MatrixWitness.Witness :=
fun s x y =>
  have u := Cryptix.CertiAkita.Fp128.CommitBinding.stack s x;
  have v := Cryptix.CertiAkita.Fp128.CommitBinding.stack s y;
  if u = v then
    have i := MatrixWitness.index x y;
    MatrixWitness.difference Cryptix.CertiAkita.Fp128.CommitBinding.Stage.b
      (Cryptix.CertiAkita.Fp128.outerDigits (Vector.get x i)) (Cryptix.CertiAkita.Fp128.outerDigits (Vector.get y i))
  else
    have a := Cryptix.CertiAkita.Fp128.CommitBinding.first s u;
    have b := Cryptix.CertiAkita.Fp128.CommitBinding.first s v;
    if a = b then
      MatrixWitness.difference Cryptix.CertiAkita.Fp128.CommitBinding.Stage.first
        (Cryptix.CertiAkita.Fp128.compressionDigits u MatrixWitness.input._proof_1)
        (Cryptix.CertiAkita.Fp128.compressionDigits v MatrixWitness.input._proof_1)
    else
      MatrixWitness.difference Cryptix.CertiAkita.Fp128.CommitBinding.Stage.last
        (Cryptix.CertiAkita.Fp128.compressionDigits a MatrixWitness.input._proof_2)
        (Cryptix.CertiAkita.Fp128.compressionDigits b MatrixWitness.input._proof_2)
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.input

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.post : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterAir.Grid →
    Cryptix.CertiAkita.OuterAir.Paired.Proof →
      Cryptix.CertiAkita.OuterAir.Paired.Answers → Option MatrixWitness.Witness :=
fun s g o h =>
  have ref := Cryptix.CertiAkita.Fp128.CommitBinding.blocks s g;
  if o.first.inputs = ref then
    have a := Cryptix.CertiAkita.Fp128.QuadraticResponse.response g (Cryptix.CertiAkita.OuterAir.Paired.left h);
    if o.first.z = a then
      have b := Cryptix.CertiAkita.Fp128.QuadraticResponse.response g (Cryptix.CertiAkita.OuterAir.Paired.right h);
      if o.second = b then none
      else
        some
          (MatrixWitness.difference Cryptix.CertiAkita.Fp128.CommitBinding.Stage.a
            (Cryptix.CertiAkita.OuterAir.FirstFold.zCols o.second) (Cryptix.CertiAkita.OuterAir.FirstFold.zCols b))
    else
      some
        (MatrixWitness.difference Cryptix.CertiAkita.Fp128.CommitBinding.Stage.a
          (Cryptix.CertiAkita.OuterAir.FirstFold.zCols o.first.z) (Cryptix.CertiAkita.OuterAir.FirstFold.zCols a))
  else some (MatrixWitness.input s o.first.inputs ref)
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.post

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Residual : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterAir.Grid →
    Cryptix.CertiAkita.OuterAir.Paired.Proof → Cryptix.CertiAkita.OuterAir.Paired.Answers → Prop :=
fun s g o h =>
  Cryptix.CertiAkita.OuterAir.FirstFold.BindingResidual s g o.first (Cryptix.CertiAkita.OuterAir.Paired.left h) ∨
    Cryptix.CertiAkita.OuterAir.FirstFold.BindingResidual s g
      (Cryptix.CertiAkita.OuterAir.Paired.again o.first o.second) (Cryptix.CertiAkita.OuterAir.Paired.right h)
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Residual

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.decideRows : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterAir.Paired.Proof →
    Cryptix.CertiAkita.OuterAir.Request →
      Cryptix.CertiAkita.Fp128.QuadraticRoot.Point →
        Cryptix.CertiAkita.OuterAir.Paired.Answers → Option MatrixWitness.Witness :=
fun s o r p h =>
  if finalTest s o r p h = true then
    MatrixWitness.post s (Cryptix.CertiAkita.OuterAir.grid Cryptix.CertiAkita.OuterAir.Example.rows) o h
  else none
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.decideRows

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.finalRows : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterAir.Paired.Proof →
    Cryptix.CertiAkita.OuterAir.Request →
      Cryptix.CertiAkita.OuterAir.Sequence.Comp Lane (Option MatrixWitness.Witness) :=
fun s o r =>
  match Cryptix.CertiAkita.Fp128.QuadraticRoot.Point.ofCoords? r.point with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure none
  | some p =>
    Cryptix.CertiFRI.Oracle.OracleComp.bind
      (collect 17 fun i =>
        (Cryptix.CertiAkita.OuterAir.Paired.ticket Cryptix.CertiAkita.OuterAir.Example.commitment r p o, i))
      fun h => Cryptix.CertiFRI.Oracle.OracleComp.pure (MatrixWitness.decideRows s o r p h)
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.finalRows

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.runProof : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterAir.Paired.Proof →
    Cryptix.CertiAkita.OuterAir.Sequence.Comp Domain (Option MatrixWitness.Witness) :=
fun s o =>
  Cryptix.CertiFRI.Oracle.OracleComp.bind
    (Cryptix.CertiAkita.OuterAir.Sequence.move Sum.inl
      (Cryptix.CertiAkita.OuterAir.Sequence.reanswer Cryptix.CertiAkita.OuterAir.Work.filter
        (Cryptix.CertiAkita.OuterAir.program 9 Cryptix.CertiAkita.OuterAir.Example.context
          Cryptix.CertiAkita.OuterAir.Example.commitment o.pre)))
    fun r =>
    match r with
    | some req => Cryptix.CertiAkita.OuterAir.Sequence.move Sum.inr (MatrixWitness.finalRows s o req)
    | none => Cryptix.CertiFRI.Oracle.OracleComp.pure none
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.runProof

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.extract : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  ByteArray → Cryptix.CertiAkita.OuterAir.Sequence.Comp Domain (Option MatrixWitness.Witness) :=
fun s b =>
  if compactInput b = true then
    match Cryptix.CertiAkita.OuterAir.Paired.decode? b with
    | some o => MatrixWitness.runProof s o
    | none => Cryptix.CertiFRI.Oracle.OracleComp.pure none
  else Cryptix.CertiFRI.Oracle.OracleComp.pure none
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.extract

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.event : {W : Type} →
  (W → ByteArray) → Cryptix.CertiAkita.OuterAir.FirstFold.Setup → W → Hash → Prop :=
fun {W} packet s z H =>
  MatrixWitness.Success s (Cryptix.CertiFRI.Oracle.OracleComp.run H (MatrixWitness.extract s (packet z)))
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.event

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.publicAt : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterAir.Grid →
    Cryptix.CertiAkita.OuterAir.Paired.Proof →
      Cryptix.CertiAkita.OuterAir.Request →
        Cryptix.CertiAkita.Fp128.QuadraticRoot.Point →
          Cryptix.CertiAkita.OuterAir.Paired.Answers → Option MatrixWitness.Witness :=
fun s g o r p h =>
  if
      Cryptix.CertiAkita.OuterAir.Paired.checkAt (fun k => h k.2) s (Cryptix.CertiAkita.Fp128.commit s g) r p o =
        true then
    MatrixWitness.post s g o h
  else none
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.publicAt

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.publicFinish : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterAir.Grid →
    Cryptix.CertiAkita.OuterAir.Paired.Proof →
      Cryptix.CertiAkita.OuterAir.Request →
        Cryptix.CertiAkita.OuterAir.Sequence.Comp Domain (Option MatrixWitness.Witness) :=
fun s g o r =>
  match Cryptix.CertiAkita.Fp128.QuadraticRoot.Point.ofCoords? r.point with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure none
  | some p =>
    Cryptix.CertiFRI.Oracle.OracleComp.bind
      (Cryptix.CertiAkita.OuterAir.Sequence.move Sum.inr
        (collect 17 fun i =>
          (Cryptix.CertiAkita.OuterAir.Paired.ticket (Cryptix.CertiAkita.Fp128.commit s g) r p o, i)))
      fun h => Cryptix.CertiFRI.Oracle.OracleComp.pure (MatrixWitness.publicAt s g o r p h)
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.publicFinish

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.extractPublic : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterGkr.Context →
    Cryptix.CertiAkita.OuterAir.Grid →
      ByteArray → Cryptix.CertiAkita.OuterAir.Sequence.Comp Domain (Option MatrixWitness.Witness) :=
fun s ctx g b =>
  match Cryptix.CertiAkita.OuterAir.Paired.decode? b with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure none
  | some o =>
    Cryptix.CertiFRI.Oracle.OracleComp.bind
      (Cryptix.CertiAkita.OuterAir.Sequence.move Sum.inl
        (Cryptix.CertiAkita.OuterAir.Sequence.reanswer Cryptix.CertiAkita.OuterAir.Work.filter
          (Cryptix.CertiAkita.OuterAir.program 9 ctx (Cryptix.CertiAkita.Fp128.commit s g) o.pre)))
      fun r =>
      match r with
      | some req => MatrixWitness.publicFinish s g o req
      | none => Cryptix.CertiFRI.Oracle.OracleComp.pure none
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.extractPublic

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.width : Cryptix.CertiAkita.Fp128.CommitBinding.Stage →
  ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.a => 20
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.b => 4
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.first => 2
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.last => 2
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Bits.width

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.active : Cryptix.CertiAkita.Fp128.CommitBinding.Stage →
  ℕ :=
fun t => t.width * t.dimension * MatrixWitness.Bits.width t
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Bits.active

/--
info: @[reducible] def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.capacity : ℕ :=
532480
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Bits.capacity

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.scalar : (t :
    Cryptix.CertiAkita.Fp128.CommitBinding.Stage) →
  ℤ → Cryptix.CertiAkita.Meter.Word (MatrixWitness.Bits.width t) :=
fun t x i => (BitVec.ofNat (MatrixWitness.Bits.width t) (x + ↑(MatrixWitness.limit t)).toNat).getLsbD ↑i
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Bits.scalar

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.slot : (t :
    Cryptix.CertiAkita.Fp128.CommitBinding.Stage) →
  (Fin t.width × Fin t.dimension) × Fin (MatrixWitness.Bits.width t) ≃ Fin (MatrixWitness.Bits.active t) :=
fun t => (finProdFinEquiv.prodCongr (Equiv.refl (Fin (MatrixWitness.Bits.width t)))).trans finProdFinEquiv
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Bits.slot

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.body : MatrixWitness.Witness →
  Cryptix.CertiAkita.Meter.Word MatrixWitness.Bits.capacity :=
fun w i =>
  if h : ↑i < MatrixWitness.Bits.active w.stage then
    have p := (MatrixWitness.Bits.slot w.stage).symm ⟨↑i, h⟩;
    MatrixWitness.Bits.scalar w.stage (w.coeff p.1.1 p.1.2) p.2
  else false
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Bits.body

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.header : Cryptix.CertiAkita.Fp128.CommitBinding.Stage →
  Cryptix.CertiAkita.Meter.Word 3 :=
fun x =>
  match x with
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.a => ![true, false, false]
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.b => ![true, true, false]
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.first => ![true, false, true]
  | Cryptix.CertiAkita.Fp128.CommitBinding.Stage.last => ![true, true, true]
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Bits.header

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.word : MatrixWitness.Witness →
  Cryptix.CertiAkita.Meter.Word (3 + MatrixWitness.Bits.capacity) :=
fun w => Fin.append (MatrixWitness.Bits.header w.stage) (MatrixWitness.Bits.body w)
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Bits.word

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.Valid : MatrixWitness.Witness → Prop :=
fun w => ∀ (j : Fin w.stage.width) (k : Fin w.stage.dimension), (w.coeff j k).natAbs ≤ MatrixWitness.limit w.stage
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Bits.Valid

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.within : MatrixWitness.Witness → Bool :=
fun w =>
  (List.finRange w.stage.width).all fun j =>
    (List.finRange w.stage.dimension).all fun k => decide ((w.coeff j k).natAbs ≤ MatrixWitness.limit w.stage)
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Bits.within

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.code : Option MatrixWitness.Witness →
  Option (Cryptix.CertiAkita.Meter.Word (3 + MatrixWitness.Bits.capacity)) :=
fun x =>
  match x with
  | none => some fun x => false
  | some w => if MatrixWitness.Bits.within w = true then some (MatrixWitness.Bits.word w) else none
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.Bits.code

/--
info: def Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.output : Cryptix.CertiAkita.Meter.Output
  (Option MatrixWitness.Witness) :=
{ width := 3 + MatrixWitness.Bits.capacity, code := MatrixWitness.Bits.code, unique := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print MatrixWitness.output

/--
info: MatrixWitness.shapes : MatrixWitness.shape Cryptix.CertiAkita.Fp128.CommitBinding.Stage.a = (52, 512, 417792, 26624) ∧
  MatrixWitness.shape Cryptix.CertiAkita.Fp128.CommitBinding.Stage.b = (344, 64, 7, 22016) ∧
    MatrixWitness.shape Cryptix.CertiAkita.Fp128.CommitBinding.Stage.first = (2048, 32, 1, 65536) ∧
      MatrixWitness.shape Cryptix.CertiAkita.Fp128.CommitBinding.Stage.last = (256, 16, 1, 4096)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.shapes

/--
info: MatrixWitness.view_at : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (t : Cryptix.CertiAkita.Fp128.CommitBinding.Stage) (j : Fin t.width) (k : Fin t.dimension),
  MatrixWitness.view s t 0 j k = Vector.get s ⟨↑j * t.dimension + ↑k, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.view_at

/--
info: MatrixWitness.overlap : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (t u : Cryptix.CertiAkita.Fp128.CommitBinding.Stage) (j : Fin t.width) (k : Fin t.dimension) (a : Fin u.width)
  (b : Fin u.dimension),
  ↑j * t.dimension + ↑k = ↑a * u.dimension + ↑b → MatrixWitness.view s t 0 j k = MatrixWitness.view s u 0 a b
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.overlap

/--
info: MatrixWitness.signed_mod : ∀ (x : Cryptix.CertiAkita.Fp128.F), ↑(MatrixWitness.signed x) = x
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.signed_mod

/--
info: MatrixWitness.reduction : ∀ (t : Cryptix.CertiAkita.Fp128.CommitBinding.Stage)
  (x y : Cryptix.CertiAkita.Fp128.CommitBinding.Input t),
  MatrixWitness.residues (MatrixWitness.difference t x y) = fun j => Cryptix.CertiAkita.Poly.mix (-1) (y j) (x j)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.reduction

/--
info: MatrixWitness.homogeneous : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (t : Cryptix.CertiAkita.Fp128.CommitBinding.Stage) (x y : Cryptix.CertiAkita.Fp128.CommitBinding.Input t),
  Cryptix.CertiAkita.Fp128.directImage (Cryptix.CertiAkita.Poly.read (Vector.get s)) x =
      Cryptix.CertiAkita.Fp128.directImage (Cryptix.CertiAkita.Poly.read (Vector.get s)) y →
    Cryptix.CertiAkita.Poly.action (MatrixWitness.view s t) (MatrixWitness.residues (MatrixWitness.difference t x y))
        0 =
      fun x => 0
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.homogeneous

/--
info: MatrixWitness.of_images : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (t : Cryptix.CertiAkita.Fp128.CommitBinding.Stage) (x y : Cryptix.CertiAkita.Fp128.CommitBinding.Input t),
  x ≠ y →
    Cryptix.CertiAkita.Fp128.directImage (Cryptix.CertiAkita.Poly.read (Vector.get s)) x =
        Cryptix.CertiAkita.Fp128.directImage (Cryptix.CertiAkita.Poly.read (Vector.get s)) y →
      (∀ (j : Fin t.width) (k : Fin t.dimension),
          (MatrixWitness.signed (x j k) - MatrixWitness.signed (y j k)).natAbs ≤ MatrixWitness.limit t) →
        MatrixWitness.Relation s (MatrixWitness.difference t x y)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.of_images

/--
info: MatrixWitness.response_bound : ∀ (a : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.Fp128.QuadraticResponse.Within Cryptix.CertiAkita.Fp128.QuadraticResponse.cap a →
    -↑Cryptix.CertiAkita.Fp128.QuadraticResponse.cap ≤ MatrixWitness.signed a ∧
      MatrixWitness.signed a ≤ ↑Cryptix.CertiAkita.Fp128.QuadraticResponse.cap
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.response_bound

/--
info: @MatrixWitness.digit_bound : ∀ {m : ℕ},
  2 * m < Cryptix.CertiAkita.Fp128.q →
    ∀ (a : Cryptix.CertiAkita.Fp128.F),
      (∃ u < 2 * m, a = Fin.ofNat Cryptix.CertiAkita.Fp128.q u - Fin.ofNat Cryptix.CertiAkita.Fp128.q m) →
        -↑m ≤ MatrixWitness.signed a ∧ MatrixWitness.signed a < ↑m
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.digit_bound

/--
info: @MatrixWitness.of_response : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {x y : Cryptix.CertiAkita.Fp128.QuadraticResponse.Response},
  Cryptix.CertiAkita.OuterAir.FirstFold.ResponseMismatch s x y →
    MatrixWitness.Relation s
      (MatrixWitness.difference Cryptix.CertiAkita.Fp128.CommitBinding.Stage.a
        (Cryptix.CertiAkita.OuterAir.FirstFold.zCols x) (Cryptix.CertiAkita.OuterAir.FirstFold.zCols y))
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.of_response

/--
info: @MatrixWitness.of_digits : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  (t : Cryptix.CertiAkita.Fp128.CommitBinding.Stage) {x y : Cryptix.CertiAkita.Fp128.CommitBinding.Input t} {m : ℕ},
  2 * m < Cryptix.CertiAkita.Fp128.q →
    2 * m - 1 = MatrixWitness.limit t →
      Cryptix.CertiAkita.Fp128.CommitBinding.Mismatch s m x y →
        MatrixWitness.Relation s (MatrixWitness.difference t x y)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.of_digits

/--
info: @MatrixWitness.index_ne : ∀ {x y : Cryptix.CertiAkita.OuterAir.FirstFold.Blocks},
  x ≠ y → Vector.get x (MatrixWitness.index x y) ≠ Vector.get y (MatrixWitness.index x y)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.index_ne

/--
info: @MatrixWitness.input_relation : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {x y : Cryptix.CertiAkita.OuterAir.FirstFold.Blocks},
  x ≠ y →
    Cryptix.CertiAkita.OuterAir.FirstFold.inputPayload s x = Cryptix.CertiAkita.OuterAir.FirstFold.inputPayload s y →
      MatrixWitness.Relation s (MatrixWitness.input s x y)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.input_relation

/--
info: MatrixWitness.post : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterAir.Grid →
    Cryptix.CertiAkita.OuterAir.Paired.Proof → Cryptix.CertiAkita.OuterAir.Paired.Answers → Option MatrixWitness.Witness
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.post

/--
info: @MatrixWitness.post_spec : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} {g : Cryptix.CertiAkita.OuterAir.Grid}
  {o : Cryptix.CertiAkita.OuterAir.Paired.Proof} {h : Cryptix.CertiAkita.OuterAir.Paired.Answers}
  {r : Cryptix.CertiAkita.OuterAir.Request} {p : Cryptix.CertiAkita.Fp128.QuadraticRoot.Point},
  Cryptix.CertiAkita.OuterAir.FirstFold.checkRows s (Cryptix.CertiAkita.Fp128.commit s g) r p o.first
        (Cryptix.CertiAkita.OuterAir.Paired.left h) =
      true →
    Cryptix.CertiAkita.OuterAir.FirstFold.checkRows s (Cryptix.CertiAkita.Fp128.commit s g) r p
          (Cryptix.CertiAkita.OuterAir.Paired.again o.first o.second) (Cryptix.CertiAkita.OuterAir.Paired.right h) =
        true →
      match MatrixWitness.post s g o h with
      | none => ¬MatrixWitness.Residual s g o h
      | some w => MatrixWitness.Relation s w ∧ MatrixWitness.Residual s g o h
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.post_spec

/--
info: @MatrixWitness.post_success : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} {g : Cryptix.CertiAkita.OuterAir.Grid}
  {o : Cryptix.CertiAkita.OuterAir.Paired.Proof} {h : Cryptix.CertiAkita.OuterAir.Paired.Answers}
  {r : Cryptix.CertiAkita.OuterAir.Request} {p : Cryptix.CertiAkita.Fp128.QuadraticRoot.Point},
  Cryptix.CertiAkita.OuterAir.FirstFold.checkRows s (Cryptix.CertiAkita.Fp128.commit s g) r p o.first
        (Cryptix.CertiAkita.OuterAir.Paired.left h) =
      true →
    Cryptix.CertiAkita.OuterAir.FirstFold.checkRows s (Cryptix.CertiAkita.Fp128.commit s g) r p
          (Cryptix.CertiAkita.OuterAir.Paired.again o.first o.second) (Cryptix.CertiAkita.OuterAir.Paired.right h) =
        true →
      MatrixWitness.Residual s g o h → MatrixWitness.Success s (MatrixWitness.post s g o h)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.post_success

/--
info: @MatrixWitness.post_some : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} {g : Cryptix.CertiAkita.OuterAir.Grid}
  {o : Cryptix.CertiAkita.OuterAir.Paired.Proof} {h : Cryptix.CertiAkita.OuterAir.Paired.Answers}
  {r : Cryptix.CertiAkita.OuterAir.Request} {p : Cryptix.CertiAkita.Fp128.QuadraticRoot.Point},
  Cryptix.CertiAkita.OuterAir.FirstFold.checkRows s (Cryptix.CertiAkita.Fp128.commit s g) r p o.first
        (Cryptix.CertiAkita.OuterAir.Paired.left h) =
      true →
    Cryptix.CertiAkita.OuterAir.FirstFold.checkRows s (Cryptix.CertiAkita.Fp128.commit s g) r p
          (Cryptix.CertiAkita.OuterAir.Paired.again o.first o.second) (Cryptix.CertiAkita.OuterAir.Paired.right h) =
        true →
      ∀ {w : MatrixWitness.Witness},
        MatrixWitness.post s g o h = some w → MatrixWitness.Relation s w ∧ MatrixWitness.Residual s g o h
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.post_some

/--
info: MatrixWitness.extract : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  ByteArray → Cryptix.CertiAkita.OuterAir.Sequence.Comp Domain (Option MatrixWitness.Witness)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.extract

/--
info: MatrixWitness.extract_cost : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (b : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (MatrixWitness.extract s b) 100
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.extract_cost

/--
info: MatrixWitness.extract_run : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (b : ByteArray) (H : Hash),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (MatrixWitness.extract s b) =
    if compactInput b = true then
      (Cryptix.CertiAkita.OuterAir.Paired.decode? b).bind fun o =>
        MatrixWitness.atProof s Cryptix.CertiAkita.OuterAir.Example.commitment o H
    else none
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.extract_run

/--
info: @MatrixWitness.of_binding : ∀ {W : Type} (packet : W → ByteArray) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {z : W} {H : Hash},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    binding packet s z H →
      MatrixWitness.Success s (Cryptix.CertiFRI.Oracle.OracleComp.run H (MatrixWitness.extract s (packet z)))
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.of_binding

/--
info: @MatrixWitness.emitted : ∀ {W : Type} (packet : W → ByteArray) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} {z : W}
  {H : Hash},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    ∀ {w : MatrixWitness.Witness},
      Cryptix.CertiFRI.Oracle.OracleComp.run H (MatrixWitness.extract s (packet z)) = some w →
        MatrixWitness.Relation s w ∧ binding packet s z H
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.emitted

/--
info: @MatrixWitness.binding_iff : ∀ {W : Type} (packet : W → ByteArray) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {z : W} {H : Hash},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    (binding packet s z H ↔
      MatrixWitness.Success s (Cryptix.CertiFRI.Oracle.OracleComp.run H (MatrixWitness.extract s (packet z))))
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.binding_iff

/--
info: @MatrixWitness.event_eq : ∀ {W : Type} (packet : W → ByteArray) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s → binding packet s = MatrixWitness.event packet s
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.event_eq

/--
info: @MatrixWitness.probability_eq : ∀ {W : Type} (packet : W → ByteArray) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  [inst : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (binding packet s) =
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (MatrixWitness.event packet s)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.probability_eq

/--
info: @MatrixWitness.standard_reduction : ∀ {W : Type} (packet : W → ByteArray)
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (bad packet s) ≤
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (MatrixWitness.event packet s) +
        21 / 256 * target Q
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.standard_reduction

/--
info: @MatrixWitness.standard_at_64 : ∀ {W : Type} (packet : W → ByteArray) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  [inst : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    Q + 101 ≤ 2 ^ 64 →
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (bad packet s) ≤
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (MatrixWitness.event packet s) +
          21 / 2 ^ 136
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.standard_at_64

/--
info: @MatrixWitness.standard_conditional : ∀ {W : Type} (packet : W → ByteArray)
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover Domain Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    Q + 101 ≤ 2 ^ 64 →
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (MatrixWitness.event packet s) ≤
          235 / 256 * target Q →
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (bad packet s) ≤ target Q ∧
          target Q ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.standard_conditional

/--
info: MatrixWitness.extractPublic : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  Cryptix.CertiAkita.OuterGkr.Context →
    Cryptix.CertiAkita.OuterAir.Grid →
      ByteArray → Cryptix.CertiAkita.OuterAir.Sequence.Comp Domain (Option MatrixWitness.Witness)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.extractPublic

/--
info: MatrixWitness.public_cost : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiAkita.OuterGkr.Context) (g : Cryptix.CertiAkita.OuterAir.Grid) (b : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (MatrixWitness.extractPublic s ctx g b) 100
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.public_cost

/--
info: MatrixWitness.public_run : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiAkita.OuterGkr.Context) (g : Cryptix.CertiAkita.OuterAir.Grid) (b : ByteArray) (H : Hash),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (MatrixWitness.extractPublic s ctx g b) =
    (Cryptix.CertiAkita.OuterAir.Paired.decode? b).bind fun o =>
      (Cryptix.CertiAkita.OuterAir.requestWith (Cryptix.CertiAkita.OuterAir.Work.coins (H ∘ Sum.inl)) ctx
            (Cryptix.CertiAkita.Fp128.commit s g) o.pre).bind
        fun r =>
        (Cryptix.CertiAkita.Fp128.QuadraticRoot.Point.ofCoords? r.point).bind fun p =>
          if
              Cryptix.CertiAkita.OuterAir.Paired.checkAt (H ∘ Sum.inr) s (Cryptix.CertiAkita.Fp128.commit s g) r p o =
                true then
            MatrixWitness.post s g o
              (Cryptix.CertiAkita.OuterAir.Paired.answers (H ∘ Sum.inr)
                (Cryptix.CertiAkita.OuterAir.Paired.ticket (Cryptix.CertiAkita.Fp128.commit s g) r p o))
          else none
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.public_run

/--
info: MatrixWitness.public_emitted : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiAkita.OuterGkr.Context) (g : Cryptix.CertiAkita.OuterAir.Grid) (b : ByteArray) (H : Hash)
  {w : MatrixWitness.Witness},
  Cryptix.CertiFRI.Oracle.OracleComp.run H (MatrixWitness.extractPublic s ctx g b) = some w →
    MatrixWitness.Relation s w ∧
      Cryptix.CertiAkita.OuterAir.Paired.verifyWith (Cryptix.CertiAkita.OuterAir.Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr)
            s ctx (Cryptix.CertiAkita.Fp128.commit s g) b =
          true ∧
        Cryptix.CertiAkita.OuterAir.Paired.Matrix s ctx g b (Cryptix.CertiAkita.OuterAir.Work.coins (H ∘ Sum.inl))
          (H ∘ Sum.inr)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.public_emitted

/--
info: MatrixWitness.public_iff : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiAkita.OuterGkr.Context) (g : Cryptix.CertiAkita.OuterAir.Grid) (b : ByteArray) (H : Hash),
  Cryptix.CertiAkita.OuterAir.Paired.verifyWith (Cryptix.CertiAkita.OuterAir.Work.coins (H ∘ Sum.inl)) (H ∘ Sum.inr) s
          ctx (Cryptix.CertiAkita.Fp128.commit s g) b =
        true ∧
      Cryptix.CertiAkita.OuterAir.Paired.Matrix s ctx g b (Cryptix.CertiAkita.OuterAir.Work.coins (H ∘ Sum.inl))
        (H ∘ Sum.inr) ↔
    MatrixWitness.Success s (Cryptix.CertiFRI.Oracle.OracleComp.run H (MatrixWitness.extractPublic s ctx g b))
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.public_iff

/--
info: MatrixWitness.script_eq : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (b : ByteArray) (H : Hash),
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    Cryptix.CertiFRI.Oracle.OracleComp.run H (MatrixWitness.extract s b) =
      if compactInput b = true then
        Cryptix.CertiFRI.Oracle.OracleComp.run H
          (MatrixWitness.extractPublic s Cryptix.CertiAkita.OuterAir.Example.context
            (Cryptix.CertiAkita.OuterAir.grid Cryptix.CertiAkita.OuterAir.Example.rows) b)
      else none
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.script_eq

/--
info: MatrixWitness.Bits.fits : ∀ (t : Cryptix.CertiAkita.Fp128.CommitBinding.Stage),
  MatrixWitness.Bits.active t ≤ MatrixWitness.Bits.capacity ∧ 2 * MatrixWitness.limit t < 2 ^ MatrixWitness.Bits.width t
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.Bits.fits

/--
info: @MatrixWitness.Bits.scalar_inj : ∀ {t : Cryptix.CertiAkita.Fp128.CommitBinding.Stage} {x y : ℤ},
  x.natAbs ≤ MatrixWitness.limit t →
    y.natAbs ≤ MatrixWitness.limit t → MatrixWitness.Bits.scalar t x = MatrixWitness.Bits.scalar t y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.Bits.scalar_inj

/--
info: MatrixWitness.Bits.read : ∀ (w : MatrixWitness.Witness) (j : Fin w.stage.width) (k : Fin w.stage.dimension)
  (b : Fin (MatrixWitness.Bits.width w.stage)),
  MatrixWitness.Bits.body w (Fin.castLE ⋯ ((MatrixWitness.Bits.slot w.stage) ((j, k), b))) =
    MatrixWitness.Bits.scalar w.stage (w.coeff j k) b
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.Bits.read

/--
info: @MatrixWitness.Bits.word_inj : ∀ {u v : MatrixWitness.Witness},
  MatrixWitness.Bits.Valid u →
    MatrixWitness.Bits.Valid v → MatrixWitness.Bits.word u = MatrixWitness.Bits.word v → u = v
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.Bits.word_inj

/--
info: MatrixWitness.Bits.within_iff : ∀ (w : MatrixWitness.Witness),
  MatrixWitness.Bits.within w = true ↔ MatrixWitness.Bits.Valid w
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.Bits.within_iff

/--
info: MatrixWitness.Bits.code : Option MatrixWitness.Witness →
  Option (Cryptix.CertiAkita.Meter.Word (3 + MatrixWitness.Bits.capacity))
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.Bits.code

/--
info: @MatrixWitness.Bits.unique : ∀ {a b : Option MatrixWitness.Witness}
  {v : Cryptix.CertiAkita.Meter.Word (3 + MatrixWitness.Bits.capacity)},
  MatrixWitness.Bits.code a = some v → MatrixWitness.Bits.code b = some v → a = b
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.Bits.unique

/--
info: MatrixWitness.width : MatrixWitness.output.width = 532483
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.width

/--
info: @MatrixWitness.relation_code : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} {w : MatrixWitness.Witness},
  MatrixWitness.Relation s w → MatrixWitness.output.code (some w) = some (MatrixWitness.Bits.word w)
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.relation_code

/--
info: @MatrixWitness.pinned_code : ∀ {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    ∀ (b : ByteArray) (H : Hash),
      ∃ v, MatrixWitness.output.code (Cryptix.CertiFRI.Oracle.OracleComp.run H (MatrixWitness.extract s b)) = some v
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.pinned_code

/--
info: MatrixWitness.public_code : ∀ (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiAkita.OuterGkr.Context) (g : Cryptix.CertiAkita.OuterAir.Grid) (b : ByteArray) (H : Hash),
  ∃ v,
    MatrixWitness.output.code (Cryptix.CertiFRI.Oracle.OracleComp.run H (MatrixWitness.extractPublic s ctx g b)) =
      some v
-/
#guard_msgs (whitespace := lax) in
#check @MatrixWitness.public_code

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.shapes' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.shapes

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.view_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.view_at

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.overlap

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.signed_mod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.signed_mod

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.homogeneous

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.of_images' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.of_images

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.response_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.response_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.digit_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.digit_bound

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.of_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.of_response

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.of_digits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.of_digits

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.index_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.index_ne

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.input_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.input_relation

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.post

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.post_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.post_spec

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.post_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.post_success

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.post_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.post_some

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.extract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.extract

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.extract_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.extract_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.extract_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.extract_run

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.of_binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.of_binding

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.emitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.emitted

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.binding_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.binding_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.event_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.event_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.probability_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.probability_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.standard_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.standard_reduction

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.standard_at_64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.standard_at_64

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.standard_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.standard_conditional

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.extractPublic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.extractPublic

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.public_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.public_cost

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.public_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.public_run

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.public_emitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.public_emitted

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.public_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.public_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.script_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.script_eq

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.fits' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.Bits.fits

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.scalar_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.Bits.scalar_inj

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.Bits.read

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.word_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.Bits.word_inj

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.within_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.Bits.within_iff

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.Bits.code

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Bits.unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.Bits.unique

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.width

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.relation_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.relation_code

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.pinned_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.pinned_code

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.public_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MatrixWitness.public_code
