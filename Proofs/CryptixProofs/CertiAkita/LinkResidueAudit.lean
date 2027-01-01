import CryptixProofs.CertiAkita.LinkResult

/-! Goldilocks columns and bounded integer lifting. -/

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.LinkAxis.Axes : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkAxis.Axes.a : Array Cryptix.CertiFRI.P3.GoldilocksExt5
  Cryptix.CertiAkita.LinkAxis.Axes.b : Array Cryptix.CertiFRI.P3.GoldilocksExt5
constructor:
  Cryptix.CertiAkita.LinkAxis.Axes.mk (a b : Array Cryptix.CertiFRI.P3.GoldilocksExt5) :
    Cryptix.CertiAkita.LinkAxis.Axes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.Axes

/--
info: def Cryptix.CertiAkita.LinkAxis.nv? : ℕ → Option ℕ :=
fun x =>
  match x with
  | 24 => some 30
  | 27 => some 32
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.nv?

/--
info: def Cryptix.CertiAkita.LinkAxis.signed : ℤ → Cryptix.CertiFRI.P3.Goldilocks :=
fun x =>
  match x with
  | Int.ofNat n => Cryptix.CertiFRI.P3.Goldilocks.ofNat n
  | Int.negSucc n => (Cryptix.CertiFRI.P3.Goldilocks.ofNat (n + 1)).neg
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.signed

/--
info: def Cryptix.CertiAkita.LinkAxis.atTwo : Array ℤ → ℕ → ℕ → Cryptix.CertiFRI.P3.Goldilocks :=
fun xs start x =>
  Nat.brecOn (motive := fun x => ℕ → Cryptix.CertiFRI.P3.Goldilocks) x (Cryptix.CertiAkita.LinkAxis.atTwo._f xs) start
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.atTwo

/--
info: def Cryptix.CertiAkita.LinkAxis.momentValue : Array ℤ → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun xs =>
  have component := fun k =>
    Cryptix.CertiAkita.LinkAxis.atTwo xs (k * Cryptix.CertiAkita.LinkWire.momentCount)
      Cryptix.CertiAkita.LinkWire.momentCount;
  { c0 := component 0, c1 := component 1, c2 := component 2, c3 := component 3, c4 := component 4 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.momentValue

/--
info: def Cryptix.CertiAkita.LinkAxis.powers : Cryptix.CertiAkita.LinkWire.Transcript →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun t => Cryptix.CertiWHIR.powersExt5 (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis t.gold) 20
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.powers

/--
info: def Cryptix.CertiAkita.LinkAxis.mixed : Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun targets weights =>
  List.foldl
    (fun acc i =>
      acc.add
        ((targets.getD i Cryptix.CertiFRI.P3.GoldilocksExt5.zero).mul
          (weights.getD i Cryptix.CertiFRI.P3.GoldilocksExt5.zero)))
    Cryptix.CertiFRI.P3.GoldilocksExt5.zero (List.range 20)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.mixed

/--
info: def Cryptix.CertiAkita.LinkAxis.fourTarget : Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun targets weights =>
  have y := Cryptix.CertiAkita.LinkAxis.mixed targets weights;
  ((y.add y).add y).add y
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.fourTarget

/--
info: def Cryptix.CertiAkita.LinkAxis.right : Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 → ℕ → Cryptix.CertiFRI.P3.GoldilocksExt5 :=
fun hi weights j =>
  have col := j / hi.size;
  if col < 20 then
    (hi.getD (j % hi.size) Cryptix.CertiFRI.P3.GoldilocksExt5.zero).mul
      (weights.getD col Cryptix.CertiFRI.P3.GoldilocksExt5.zero)
  else Cryptix.CertiFRI.P3.GoldilocksExt5.zero
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.right

/--
info: def Cryptix.CertiAkita.LinkAxis.factors : ℕ →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiAkita.LinkAxis.Axes :=
fun k point weights =>
  have a := Cryptix.CertiWHIR.buildEqTable (point.extract 0 k);
  have hi := Cryptix.CertiWHIR.buildEqTable (point.extract k);
  { a := a, b := Array.ofFn fun j => Cryptix.CertiAkita.LinkAxis.right hi weights ↑j }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.factors

/--
info: def Cryptix.CertiAkita.LinkAxis.shape : Cryptix.CertiAkita.LinkWire.Transcript →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Bool :=
fun t o =>
  decide
      (Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some t.nv ∧
        t.nonce < 16 ∧
          t.gold.size = Cryptix.CertiAkita.LinkWire.componentCount ∧
            o.targets.size = 20 ∧
              t.moments.size = Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount) &&
    t.moments.all fun x => decide (x.natAbs ≤ Cryptix.CertiAkita.LinkWire.momentBound)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.shape

/--
info: def Cryptix.CertiAkita.LinkAxis.axes? : Cryptix.CertiAkita.LinkWire.Transcript →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Option Cryptix.CertiAkita.LinkAxis.Axes :=
fun t o =>
  if Cryptix.CertiAkita.LinkAxis.shape t o = true then
    have weights := Cryptix.CertiAkita.LinkAxis.powers t;
    if Cryptix.CertiAkita.LinkAxis.momentValue t.moments = Cryptix.CertiAkita.LinkAxis.fourTarget o.targets weights then
      some (Cryptix.CertiAkita.LinkAxis.factors (t.nv / 2) o.zWhir weights)
    else none
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.axes?

/--
info: def Cryptix.CertiAkita.LinkLift.lifted.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → (I → J → Cryptix.CertiAkita.LinkLift.K) → I → J → ℤ :=
fun {I} {J} X i j => ZMod.valMinAbs (4 * X i j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.lifted

/--
info: def Cryptix.CertiAkita.LinkLift.gold : Cryptix.CertiAkita.LinkLift.K → Cryptix.CertiFRI.P3.Fp5Model :=
fun x => ↑(ZMod.valMinAbs (4 * x)) / 4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.gold

/--
info: def Cryptix.CertiAkita.LinkLift.Bounded : Cryptix.CertiAkita.LinkLift.Diagonals → Prop :=
fun d => ∀ (k : Fin 5) (t : Fin 127), (d k t).natAbs ≤ Cryptix.CertiAkita.LinkLift.cap
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.Bounded

/--
info: def Cryptix.CertiAkita.LinkLift.table.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} →
    [Fintype I] →
      [Fintype J] →
        (I → J → Cryptix.CertiAkita.LinkLift.K) →
          (I → Cryptix.CertiFRI.P3.Fp5Model) →
            (J → Cryptix.CertiFRI.P3.Fp5Model) → Cryptix.CertiAkita.LinkLift.Diagonals :=
fun {I} {J} [Fintype I] [Fintype J] X A B => Cryptix.CertiAkita.LinkLift.D (Cryptix.CertiAkita.LinkLift.lifted X) A B
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.table

/--
info: def Cryptix.CertiAkita.LinkLift.weighted.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} →
    [Fintype I] →
      [Fintype J] →
        (I → J → Cryptix.CertiAkita.LinkLift.K) →
          (I → Cryptix.CertiFRI.P3.Fp5Model) → (J → Cryptix.CertiFRI.P3.Fp5Model) → Cryptix.CertiFRI.P3.Fp5Model :=
fun {I} {J} [Fintype I] [Fintype J] X A B => ∑ i, ∑ j, Cryptix.CertiAkita.LinkLift.gold (X i j) * A i * B j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.weighted

/--
info: def Cryptix.CertiAkita.LinkLift.unflatten : Array ℤ → Cryptix.CertiAkita.LinkLift.Diagonals :=
fun xs k t => xs.getD (↑k * 127 + ↑t) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.unflatten

/--
info: def Cryptix.CertiAkita.LinkLift.flatten : Cryptix.CertiAkita.LinkLift.Diagonals → Array ℤ :=
fun d => Array.ofFn (Cryptix.CertiAkita.LinkLift.entry✝ d)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.flatten

/--
info: @[reducible] def Cryptix.CertiAkita.LinkAxis.Index : Cryptix.CertiAkita.LinkWire.Transcript → Type :=
fun t => Fin (2 ^ (t.nv / 2))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.Index

/--
info: def Cryptix.CertiAkita.LinkAxis.view : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiFRI.P3.Fp5Model :=
fun t xs i => (xs.getD (↑i) Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.view

/--
info: def Cryptix.CertiAkita.LinkAxis.span : Cryptix.CertiAkita.LinkWire.Transcript →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → ℕ :=
fun t o => 2 ^ (o.zWhir.size - t.nv / 2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.span

/--
info: def Cryptix.CertiAkita.LinkAxis.low : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult →
    Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiFRI.P3.Fp5Model :=
fun t o i => Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight (o.zWhir.extract 0 (t.nv / 2)) ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.low

/--
info: def Cryptix.CertiAkita.LinkAxis.high : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult →
    Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiFRI.P3.Fp5Model :=
fun t o j =>
  have col := ↑j / Cryptix.CertiAkita.LinkAxis.span t o;
  if col < 20 then
    Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight (o.zWhir.extract (t.nv / 2))
        (↑j % Cryptix.CertiAkita.LinkAxis.span t o) *
      Cryptix.CertiAkita.LinkAxis.mixer t ^ col
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.high

/--
info: structure Cryptix.CertiAkita.LinkAxis.Receipt (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) (x : Cryptix.CertiAkita.LinkAxis.Axes) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.LinkAxis.Receipt.domain : Cryptix.CertiAkita.LinkAxis.Domain t o
  Cryptix.CertiAkita.LinkAxis.Receipt.target : Cryptix.CertiAkita.LinkLift.reduce
        (Cryptix.CertiAkita.LinkLift.unflatten t.moments) =
      Cryptix.CertiAkita.LinkAxis.mixedTarget t o
  Cryptix.CertiAkita.LinkAxis.Receipt.aSize : x.a.size = 2 ^ (t.nv / 2)
  Cryptix.CertiAkita.LinkAxis.Receipt.bSize : x.b.size = 2 ^ (t.nv / 2)
  Cryptix.CertiAkita.LinkAxis.Receipt.left : Cryptix.CertiAkita.LinkAxis.view t x.a =
      Cryptix.CertiAkita.LinkAxis.low t o
  Cryptix.CertiAkita.LinkAxis.Receipt.right : Cryptix.CertiAkita.LinkAxis.view t x.b =
      Cryptix.CertiAkita.LinkAxis.high t o
constructor:
  Cryptix.CertiAkita.LinkAxis.Receipt.mk {t : Cryptix.CertiAkita.LinkWire.Transcript}
    {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {x : Cryptix.CertiAkita.LinkAxis.Axes}
    (domain : Cryptix.CertiAkita.LinkAxis.Domain t o)
    (target :
      Cryptix.CertiAkita.LinkLift.reduce (Cryptix.CertiAkita.LinkLift.unflatten t.moments) =
        Cryptix.CertiAkita.LinkAxis.mixedTarget t o)
    (aSize : x.a.size = 2 ^ (t.nv / 2)) (bSize : x.b.size = 2 ^ (t.nv / 2))
    (left : Cryptix.CertiAkita.LinkAxis.view t x.a = Cryptix.CertiAkita.LinkAxis.low t o)
    (right : Cryptix.CertiAkita.LinkAxis.view t x.b = Cryptix.CertiAkita.LinkAxis.high t o) :
    Cryptix.CertiAkita.LinkAxis.Receipt t o x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.Receipt

/--
info: @[reducible] def Cryptix.CertiAkita.LinkAxis.HiIndex : Cryptix.CertiAkita.LinkWire.Transcript →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Type :=
fun t o => Fin (Cryptix.CertiAkita.LinkAxis.span t o)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.HiIndex

/--
info: @[reducible] def Cryptix.CertiAkita.LinkAxis.Row : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Type :=
fun o => Fin (2 ^ o.zWhir.size)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.Row

/--
info: def Cryptix.CertiAkita.LinkAxis.rowEquiv : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} →
    Cryptix.CertiAkita.LinkAxis.Domain t o →
      Cryptix.CertiAkita.LinkAxis.HiIndex t o × Cryptix.CertiAkita.LinkAxis.Index t ≃
        Cryptix.CertiAkita.LinkAxis.Row o :=
fun {t} {o} h => finProdFinEquiv.trans (finCongr (Cryptix.CertiAkita.LinkAxis.Domain.rows h))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.rowEquiv

/--
info: def Cryptix.CertiAkita.LinkAxis.columnSlot : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} →
    Cryptix.CertiAkita.LinkAxis.Domain t o →
      Fin 20 → Cryptix.CertiAkita.LinkAxis.HiIndex t o → Cryptix.CertiAkita.LinkAxis.Index t :=
fun {t} {o} h c u => Fin.castLE (Cryptix.CertiAkita.LinkAxis.columnSlot._proof_1 h) (finProdFinEquiv (c, u))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.columnSlot

/--
info: def Cryptix.CertiAkita.LinkAxis.mixer : Cryptix.CertiAkita.LinkWire.Transcript → Cryptix.CertiFRI.P3.Fp5Model :=
fun t => (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis t.gold).toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.mixer

/--
info: def Cryptix.CertiAkita.LinkAxis.mixedTarget : Cryptix.CertiAkita.LinkWire.Transcript →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Cryptix.CertiFRI.P3.Fp5Model :=
fun t o =>
  ∑ i, (o.targets.getD (↑i) Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toModel * Cryptix.CertiAkita.LinkAxis.mixer t ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.mixedTarget

/--
info: structure Cryptix.CertiAkita.LinkAxis.Domain (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.LinkAxis.Domain.modes : o.zWhir.size = 24 ∧ t.nv = 30 ∨ o.zWhir.size = 27 ∧ t.nv = 32
  Cryptix.CertiAkita.LinkAxis.Domain.nonce : t.nonce < 16
  Cryptix.CertiAkita.LinkAxis.Domain.gold : t.gold.size = 5
  Cryptix.CertiAkita.LinkAxis.Domain.targets : o.targets.size = 20
  Cryptix.CertiAkita.LinkAxis.Domain.length : t.moments.size = 5 * 127
  Cryptix.CertiAkita.LinkAxis.Domain.bounded : Cryptix.CertiAkita.LinkLift.Bounded
      (Cryptix.CertiAkita.LinkLift.unflatten t.moments)
constructor:
  Cryptix.CertiAkita.LinkAxis.Domain.mk {t : Cryptix.CertiAkita.LinkWire.Transcript}
    {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
    (modes : o.zWhir.size = 24 ∧ t.nv = 30 ∨ o.zWhir.size = 27 ∧ t.nv = 32) (nonce : t.nonce < 16)
    (gold : t.gold.size = 5) (targets : o.targets.size = 20) (length : t.moments.size = 5 * 127)
    (bounded : Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.LinkLift.unflatten t.moments)) :
    Cryptix.CertiAkita.LinkAxis.Domain t o
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.Domain

/--
info: def Cryptix.CertiAkita.LinkLift.mass : Fin 5 → ℕ :=
fun k =>
  ∑ a, ∑ b, if Cryptix.CertiAkita.LinkLift.slot a b = k then (Cryptix.CertiAkita.LinkLift.factor a b).natAbs else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.mass

/--
info: def Cryptix.CertiAkita.LinkLift.encodeCell : Cryptix.CertiFRI.P3.GoldilocksField → Cryptix.CertiAkita.LinkLift.K :=
fun x => ↑(ZMod.valMinAbs x)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.encodeCell

/--
info: def Cryptix.CertiAkita.LinkAxis.address : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} →
    Cryptix.CertiAkita.LinkAxis.Domain t o →
      Fin 20 →
        Cryptix.CertiAkita.LinkAxis.Row o → Cryptix.CertiAkita.LinkAxis.Index t × Cryptix.CertiAkita.LinkAxis.Index t :=
fun {t} {o} h c n =>
  have split := (Cryptix.CertiAkita.LinkAxis.rowEquiv h).symm n;
  (split.2, Cryptix.CertiAkita.LinkAxis.columnSlot h c split.1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.address

/--
info: def Cryptix.CertiAkita.LinkAxis.column : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} →
    Cryptix.CertiAkita.LinkAxis.Domain t o →
      (Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K) →
        Fin 20 → Cryptix.CertiAkita.LinkAxis.Row o → Cryptix.CertiAkita.LinkLift.K :=
fun {t} {o} h X c n => X (Cryptix.CertiAkita.LinkAxis.address h c n).1 (Cryptix.CertiAkita.LinkAxis.address h c n).2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.column

/--
info: def Cryptix.CertiAkita.LinkAxis.columnValue : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} →
    Cryptix.CertiAkita.LinkAxis.Domain t o →
      (Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K) →
        Fin 20 → Cryptix.CertiFRI.P3.Fp5Model :=
fun {t} {o} h X c =>
  ∑ n,
    Cryptix.CertiAkita.LinkLift.gold (Cryptix.CertiAkita.LinkAxis.column h X c n) *
      Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight o.zWhir ↑n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.columnValue

/--
info: def Cryptix.CertiAkita.LinkAxis.decodeCell : Cryptix.CertiAkita.LinkLift.K → Cryptix.CertiFRI.P3.GoldilocksField :=
fun x => ↑(ZMod.valMinAbs (4 * x)) / 4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.decodeCell

/--
info: def Cryptix.CertiAkita.LinkAxis.opening : (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) →
  (Cryptix.CertiAkita.LinkAxis.Row o → Cryptix.CertiFRI.P3.GoldilocksField) → Cryptix.CertiFRI.P3.Fp5Model :=
fun o xs =>
  ∑ n, Cryptix.CertiFRI.P3.Fp5Model.embedHom (xs n) * Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight o.zWhir ↑n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.opening

/--
info: @[reducible] def Cryptix.CertiAkita.LinkLift.K : Type :=
ZMod Cryptix.CertiAkita.Fp128.q
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.K

/--
info: @[reducible] def Cryptix.CertiAkita.LinkLift.Diagonals : Type :=
Fin 5 → Fin 127 → ℤ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.Diagonals

/--
info: def Cryptix.CertiAkita.LinkLift.component : Cryptix.CertiFRI.P3.Fp5Model →
  Fin 5 → Cryptix.CertiFRI.P3.GoldilocksField :=
fun x a =>
  match ↑a with
  | 0 => x.c0
  | 1 => x.c1
  | 2 => x.c2
  | 3 => x.c3
  | x_1 => x.c4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.component

/--
info: def Cryptix.CertiAkita.LinkLift.digit : Cryptix.CertiFRI.P3.Fp5Model → Fin 5 → Fin 64 → ℤ :=
fun x a u => ↑(ZMod.val (Cryptix.CertiAkita.LinkLift.component x a) / 2 ^ ↑u % 2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.digit

/--
info: def Cryptix.CertiAkita.LinkLift.slot : Fin 5 → Fin 5 → Fin 5 :=
fun a b => ⟨(↑a + ↑b) % 5, Cryptix.CertiAkita.LinkLift.slot._proof_2 a b⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.slot

/--
info: def Cryptix.CertiAkita.LinkLift.factor : Fin 5 → Fin 5 → ℤ :=
fun a b => if 5 ≤ ↑a + ↑b then 3 else 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.factor

/--
info: def Cryptix.CertiAkita.LinkLift.degree : Fin 64 → Fin 64 → Fin 127 :=
fun u v => ⟨↑u + ↑v, Cryptix.CertiAkita.LinkLift.degree._proof_2 u v⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.degree

/--
info: def Cryptix.CertiAkita.LinkLift.convolution : Cryptix.CertiFRI.P3.Fp5Model →
  Cryptix.CertiFRI.P3.Fp5Model → Fin 5 → Fin 5 → Fin 127 → ℤ :=
fun x y a b t =>
  ∑ u,
    ∑ v,
      if Cryptix.CertiAkita.LinkLift.degree u v = t then
        Cryptix.CertiAkita.LinkLift.digit x a u * Cryptix.CertiAkita.LinkLift.digit y b v
      else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.convolution

/--
info: def Cryptix.CertiAkita.LinkLift.block : Cryptix.CertiFRI.P3.Fp5Model →
  Cryptix.CertiFRI.P3.Fp5Model → Fin 5 → Fin 5 → Cryptix.CertiAkita.LinkLift.Diagonals :=
fun x y a b k t =>
  if Cryptix.CertiAkita.LinkLift.slot a b = k then
    Cryptix.CertiAkita.LinkLift.factor a b * Cryptix.CertiAkita.LinkLift.convolution x y a b t
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.block

/--
info: def Cryptix.CertiAkita.LinkLift.kernel : Cryptix.CertiFRI.P3.Fp5Model →
  Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiAkita.LinkLift.Diagonals :=
fun x y k t => ∑ a, ∑ b, Cryptix.CertiAkita.LinkLift.block x y a b k t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.kernel

/--
info: def Cryptix.CertiAkita.LinkLift.D.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} →
    [Fintype I] →
      [Fintype J] →
        (I → J → ℤ) →
          (I → Cryptix.CertiFRI.P3.Fp5Model) →
            (J → Cryptix.CertiFRI.P3.Fp5Model) → Cryptix.CertiAkita.LinkLift.Diagonals :=
fun {I} {J} [Fintype I] [Fintype J] Y A B k t => ∑ i, ∑ j, Y i j * Cryptix.CertiAkita.LinkLift.kernel (A i) (B j) k t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.D

/--
info: def Cryptix.CertiAkita.LinkLift.cap : ℕ :=
2 ^ 85 * 2 ^ 32 * 13 * 64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.cap

/--
info: def Cryptix.CertiAkita.LinkLift.evalAt.{u_3} : {R : Type u_3} →
  [CommRing R] → Cryptix.CertiAkita.LinkLift.Diagonals → R → R → R :=
fun {R} [CommRing R] d r s => ∑ k, ∑ t, ↑(d k t) * r ^ ↑t * s ^ ↑k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.evalAt

/--
info: def Cryptix.CertiAkita.LinkLift.eval : Cryptix.CertiAkita.LinkLift.Diagonals →
  Cryptix.CertiAkita.LinkLift.K → Cryptix.CertiAkita.LinkLift.K → Cryptix.CertiAkita.LinkLift.K :=
fun d r s => Cryptix.CertiAkita.LinkLift.evalAt d r s
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.eval

/--
info: def Cryptix.CertiAkita.LinkLift.reduce : Cryptix.CertiAkita.LinkLift.Diagonals → Cryptix.CertiFRI.P3.Fp5Model :=
fun d => Cryptix.CertiAkita.LinkLift.evalAt d 2 Cryptix.CertiFRI.P3.Fp5Model.xElem / 4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.reduce

/--
info: def Cryptix.CertiAkita.LinkLift.left.{u_3} : {R : Type u_3} →
  [CommRing R] → Cryptix.CertiFRI.P3.Fp5Model → R → Fin 5 → R :=
fun {R} [CommRing R] x r a => ∑ u, ↑(Cryptix.CertiAkita.LinkLift.digit x a u) * r ^ ↑u
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.left

/--
info: def Cryptix.CertiAkita.LinkLift.right.{u_3} : {R : Type u_3} →
  [CommRing R] → Cryptix.CertiFRI.P3.Fp5Model → R → R → Fin 5 → R :=
fun {R} [CommRing R] y r s a =>
  ∑ b,
    ↑(Cryptix.CertiAkita.LinkLift.factor a b) * Cryptix.CertiAkita.LinkLift.left y r b *
      s ^ ↑(Cryptix.CertiAkita.LinkLift.slot a b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.right

/--
info: def Cryptix.CertiAkita.LinkLift.separated.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} →
    [Fintype I] →
      [Fintype J] →
        (I → J → Cryptix.CertiAkita.LinkLift.K) →
          (I → Cryptix.CertiFRI.P3.Fp5Model) →
            (J → Cryptix.CertiFRI.P3.Fp5Model) →
              Cryptix.CertiAkita.LinkLift.K → Cryptix.CertiAkita.LinkLift.K → Cryptix.CertiAkita.LinkLift.K :=
fun {I} {J} [Fintype I] [Fintype J] X A B r s =>
  ∑ a, ∑ i, ∑ j, X i j * Cryptix.CertiAkita.LinkLift.left (A i) r a * Cryptix.CertiAkita.LinkLift.right (B j) r s a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.separated

/--
info: def Cryptix.CertiAkita.LinkAxis.targets : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult →
  Fin 20 → Cryptix.CertiFRI.P3.Fp5Model :=
fun o c => (o.targets.getD (↑c) Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.targets

/--
info: def Cryptix.CertiAkita.LinkAxis.combine : (Fin 20 → Cryptix.CertiFRI.P3.Fp5Model) →
  Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model :=
fun v z => ∑ i, v i * z ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.combine

/--
info: def Cryptix.CertiAkita.LinkAxis.highAt : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult →
    Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiFRI.P3.Fp5Model :=
fun t o z j =>
  have col := ↑j / Cryptix.CertiAkita.LinkAxis.span t o;
  if col < 20 then
    Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight (o.zWhir.extract (t.nv / 2))
        (↑j % Cryptix.CertiAkita.LinkAxis.span t o) *
      z ^ col
  else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.highAt

/--
info: def Cryptix.CertiAkita.LinkAxis.Event : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult →
    (Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K) →
      (Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiAkita.LinkLift.Diagonals) →
        Cryptix.CertiFRI.P3.Fp5Model × Cryptix.CertiAkita.LinkLift.K × Cryptix.CertiAkita.LinkLift.K → Prop :=
fun t o X report draw =>
  Cryptix.CertiAkita.LinkLift.Bounded (report draw.1) ∧
    Cryptix.CertiAkita.LinkLift.reduce (report draw.1) =
        Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.LinkAxis.targets o) draw.1 ∧
      Cryptix.CertiAkita.LinkLift.eval (report draw.1) draw.2.1 draw.2.2 =
        4 *
          Cryptix.CertiAkita.LinkLift.separated X (Cryptix.CertiAkita.LinkAxis.low t o)
            (Cryptix.CertiAkita.LinkAxis.highAt t o draw.1) draw.2.1 draw.2.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkAxis.Event

/--
info: def Cryptix.CertiAkita.LinkLift.row.{u_1} : {L : Type u_1} →
  [Field L] → Cryptix.CertiAkita.LinkLift.Diagonals → L → Fin 5 → L :=
fun {L} [Field L] d r k => ∑ t, ↑(d k t) * r ^ ↑t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkLift.row

/--
info: Cryptix.CertiAkita.LinkAxis.axes_iff : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) (axes : Cryptix.CertiAkita.LinkAxis.Axes),
  Cryptix.CertiAkita.LinkAxis.axes? t o = some axes ↔
    Cryptix.CertiAkita.LinkAxis.shape t o = true ∧
      Cryptix.CertiAkita.LinkAxis.momentValue t.moments =
          Cryptix.CertiAkita.LinkAxis.fourTarget o.targets (Cryptix.CertiAkita.LinkAxis.powers t) ∧
        Cryptix.CertiAkita.LinkAxis.factors (t.nv / 2) o.zWhir (Cryptix.CertiAkita.LinkAxis.powers t) = axes
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.axes_iff

/--
info: Cryptix.CertiAkita.LinkLift.four_ne : 4 ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.four_ne

/--
info: @Cryptix.CertiAkita.LinkLift.gold_eq : ∀ {x : Cryptix.CertiAkita.LinkLift.K} {y : ℤ},
  y.natAbs ≤ 2 ^ 85 → ↑y = 4 * x → Cryptix.CertiAkita.LinkLift.gold x = ↑y / 4
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.gold_eq

/--
info: Cryptix.CertiAkita.LinkLift.gold_scaled : ∀ (x : Cryptix.CertiAkita.LinkLift.K),
  4 * Cryptix.CertiAkita.LinkLift.gold x = ↑(ZMod.valMinAbs (4 * x))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.gold_scaled

/--
info: @Cryptix.CertiAkita.LinkLift.lifted_cast : ∀ {I : Type u_1} {J : Type u_2} (X : I → J → Cryptix.CertiAkita.LinkLift.K)
  (i : I) (j : J), ↑(Cryptix.CertiAkita.LinkLift.lifted X i j) = 4 * X i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.lifted_cast

/--
info: @Cryptix.CertiAkita.LinkLift.lifted_small : ∀ {I : Type u_1} {J : Type u_2} {X : I → J → Cryptix.CertiAkita.LinkLift.K},
  (∀ (i : I) (j : J), Cryptix.CertiAkita.LinkSign.Small (4 * X i j)) →
    ∀ (i : I) (j : J), (Cryptix.CertiAkita.LinkLift.lifted X i j).natAbs ≤ 2 ^ 85
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.lifted_small

/--
info: @Cryptix.CertiAkita.LinkLift.bounded_injective : ∀ {d e : Cryptix.CertiAkita.LinkLift.Diagonals},
  Cryptix.CertiAkita.LinkLift.Bounded d →
    Cryptix.CertiAkita.LinkLift.Bounded e → (∀ (k : Fin 5) (t : Fin 127), ↑(d k t) = ↑(e k t)) → d = e
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.bounded_injective

/--
info: @Cryptix.CertiAkita.LinkLift.reduce_D_fp : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkLift.K) (Y : I → J → ℤ) (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model),
  (∀ (i : I) (j : J), (Y i j).natAbs ≤ 2 ^ 85) →
    (∀ (i : I) (j : J), ↑(Y i j) = 4 * X i j) →
      Cryptix.CertiAkita.LinkLift.reduce (Cryptix.CertiAkita.LinkLift.D Y A B) =
        Cryptix.CertiAkita.LinkLift.weighted X A B
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.reduce_D_fp

/--
info: @Cryptix.CertiAkita.LinkLift.table_bounded : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  {X : I → J → Cryptix.CertiAkita.LinkLift.K} (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    (∀ (i : I) (j : J), Cryptix.CertiAkita.LinkSign.Small (4 * X i j)) →
      Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.LinkLift.table X A B)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.table_bounded

/--
info: @Cryptix.CertiAkita.LinkLift.table_eval : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkLift.K) (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model) (r s : Cryptix.CertiAkita.LinkLift.K),
  Cryptix.CertiAkita.LinkLift.eval (Cryptix.CertiAkita.LinkLift.table X A B) r s =
    4 * Cryptix.CertiAkita.LinkLift.separated X A B r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.table_eval

/--
info: @Cryptix.CertiAkita.LinkLift.table_reduce : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkLift.K) (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiAkita.LinkLift.reduce (Cryptix.CertiAkita.LinkLift.table X A B) =
    Cryptix.CertiAkita.LinkLift.weighted X A B
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.table_reduce

/--
info: @Cryptix.CertiAkita.LinkLift.table_iff : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  {X : I → J → Cryptix.CertiAkita.LinkLift.K} (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    (∀ (i : I) (j : J), Cryptix.CertiAkita.LinkSign.Small (4 * X i j)) →
      ∀ (d : Cryptix.CertiAkita.LinkLift.Diagonals),
        d = Cryptix.CertiAkita.LinkLift.table X A B ↔
          Cryptix.CertiAkita.LinkLift.Bounded d ∧
            ∀ (k : Fin 5) (t : Fin 127),
              ↑(d k t) = 4 * ∑ i, ∑ j, X i j * ↑(Cryptix.CertiAkita.LinkLift.kernel (A i) (B j) k t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.table_iff

/--
info: Cryptix.CertiAkita.LinkLift.flatten_size : ∀ (d : Cryptix.CertiAkita.LinkLift.Diagonals),
  (Cryptix.CertiAkita.LinkLift.flatten d).size = 5 * 127
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.flatten_size

/--
info: @Cryptix.CertiAkita.LinkLift.unflatten_at : ∀ {xs : Array ℤ} (len : xs.size = 5 * 127) (k : Fin 5) (t : Fin 127),
  Cryptix.CertiAkita.LinkLift.unflatten xs k t = xs[↑k * 127 + ↑t]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.unflatten_at

/--
info: @Cryptix.CertiAkita.LinkLift.flatten_unflatten : ∀ {xs : Array ℤ},
  xs.size = 5 * 127 → Cryptix.CertiAkita.LinkLift.flatten (Cryptix.CertiAkita.LinkLift.unflatten xs) = xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.flatten_unflatten

/--
info: Cryptix.CertiAkita.LinkLift.unflatten_flatten : ∀ (d : Cryptix.CertiAkita.LinkLift.Diagonals),
  Cryptix.CertiAkita.LinkLift.unflatten (Cryptix.CertiAkita.LinkLift.flatten d) = d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.unflatten_flatten

/--
info: @Cryptix.CertiAkita.LinkLift.unflatten_injective : ∀ {xs ys : Array ℤ},
  xs.size = 5 * 127 →
    ys.size = 5 * 127 → Cryptix.CertiAkita.LinkLift.unflatten xs = Cryptix.CertiAkita.LinkLift.unflatten ys → xs = ys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.unflatten_injective

/--
info: @Cryptix.CertiAkita.LinkLift.bounded_iff : ∀ {xs : Array ℤ},
  xs.size = 5 * 127 →
    (Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.LinkLift.unflatten xs) ↔
      ∀ x ∈ xs, x.natAbs ≤ Cryptix.CertiAkita.LinkLift.cap)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.bounded_iff

/--
info: @Cryptix.CertiAkita.LinkLift.bounded_of_all : ∀ {xs : Array ℤ},
  xs.size = 5 * 127 →
    (xs.all fun x => decide (x.natAbs ≤ Cryptix.CertiAkita.LinkLift.cap)) = true →
      Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.LinkLift.unflatten xs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.bounded_of_all

/--
info: @Cryptix.CertiAkita.LinkLift.bounded_of_list : ∀ {xs : Array ℤ},
  xs.size = 5 * 127 →
    (xs.toList.all fun x => decide (x.natAbs ≤ Cryptix.CertiAkita.LinkLift.cap)) = true →
      Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.LinkLift.unflatten xs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.bounded_of_list

/--
info: @Cryptix.CertiAkita.LinkLift.evalAt_unflatten : ∀ {R : Type u_1} [inst : CommRing R] (xs : Array ℤ) (r s : R),
  Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.unflatten xs) r s =
    ∑ i, ↑(xs.getD (↑i) 0) * r ^ (↑i % 127) * s ^ (↑i / 127)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.evalAt_unflatten

/--
info: Cryptix.CertiAkita.LinkAxis.high_size : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult),
  (Cryptix.CertiWHIR.buildEqTable (o.zWhir.extract (t.nv / 2))).size = Cryptix.CertiAkita.LinkAxis.span t o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.high_size

/--
info: @Cryptix.CertiAkita.LinkAxis.low_size : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
  Cryptix.CertiAkita.LinkAxis.Domain t o →
    (Cryptix.CertiWHIR.buildEqTable (o.zWhir.extract 0 (t.nv / 2))).size = 2 ^ (t.nv / 2)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.low_size

/--
info: Cryptix.CertiAkita.LinkAxis.high_eq : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) (j : Cryptix.CertiAkita.LinkAxis.Index t),
  (Cryptix.CertiAkita.LinkAxis.right (Cryptix.CertiWHIR.buildEqTable (o.zWhir.extract (t.nv / 2)))
        (Cryptix.CertiAkita.LinkAxis.powers t) ↑j).toModel =
    Cryptix.CertiAkita.LinkAxis.high t o j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.high_eq

/--
info: @Cryptix.CertiAkita.LinkAxis.axes_receipt : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {x : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkAxis.axes? t o = some x → Cryptix.CertiAkita.LinkAxis.Receipt t o x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.axes_receipt

/--
info: @Cryptix.CertiAkita.LinkAxis.Domain.cells : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
  Cryptix.CertiAkita.LinkAxis.Domain t o →
    Fintype.card (Cryptix.CertiAkita.LinkAxis.Index t) * Fintype.card (Cryptix.CertiAkita.LinkAxis.Index t) ≤ 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.Domain.cells

/--
info: @Cryptix.CertiAkita.LinkAxis.Domain.index_bound : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
  Cryptix.CertiAkita.LinkAxis.Domain t o →
    ∀ (col : Fin 20) (i : Fin (Cryptix.CertiAkita.LinkAxis.span t o)),
      ↑col * Cryptix.CertiAkita.LinkAxis.span t o + ↑i < 2 ^ (t.nv / 2)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.Domain.index_bound

/--
info: @Cryptix.CertiAkita.LinkAxis.high_live : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o) (col : Fin 20)
  (i : Fin (Cryptix.CertiAkita.LinkAxis.span t o)),
  Cryptix.CertiAkita.LinkAxis.high t o
      ⟨↑col * Cryptix.CertiAkita.LinkAxis.span t o + ↑i, Cryptix.CertiAkita.LinkAxis.Domain.index_bound h col i⟩ =
    Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight (o.zWhir.extract (t.nv / 2)) ↑i *
      Cryptix.CertiAkita.LinkAxis.mixer t ^ ↑col
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.high_live

/--
info: @Cryptix.CertiAkita.LinkAxis.high_padding : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (j : Cryptix.CertiAkita.LinkAxis.Index t),
  20 * Cryptix.CertiAkita.LinkAxis.span t o ≤ ↑j → Cryptix.CertiAkita.LinkAxis.high t o j = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.high_padding

/--
info: @Cryptix.CertiAkita.LinkAxis.Receipt.false_rate : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {x : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkAxis.Receipt t o x →
    ∀ (X : Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K),
      (∀ (i j : Cryptix.CertiAkita.LinkAxis.Index t), Cryptix.CertiAkita.LinkSign.Small (4 * X i j)) →
        Cryptix.CertiAkita.LinkAxis.mixedTarget t o ≠
            Cryptix.CertiAkita.LinkLift.weighted X (Cryptix.CertiAkita.LinkAxis.low t o)
              (Cryptix.CertiAkita.LinkAxis.high t o) →
          Cryptix.CertiFRI.Oracle.FractionLE
            (fun z =>
              Cryptix.CertiAkita.LinkLift.eval (Cryptix.CertiAkita.LinkLift.unflatten t.moments) z.1 z.2 =
                4 *
                  Cryptix.CertiAkita.LinkLift.separated X (Cryptix.CertiAkita.LinkAxis.view t x.a)
                    (Cryptix.CertiAkita.LinkAxis.view t x.b) z.1 z.2)
            (130 / ↑Cryptix.CertiAkita.Fp128.q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.Receipt.false_rate

/--
info: Cryptix.CertiAkita.LinkAxis.signed_model : ∀ (x : ℤ), (Cryptix.CertiAkita.LinkAxis.signed x).toZMod = ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.signed_model

/--
info: Cryptix.CertiAkita.LinkAxis.atTwo_model : ∀ (xs : Array ℤ) (start n : ℕ),
  Cryptix.CertiFRI.P3.Fp5Model.embedHom (Cryptix.CertiAkita.LinkAxis.atTwo xs start n).toZMod =
    ∑ u, ↑(xs.getD (start + ↑u) 0) * 2 ^ ↑u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.atTwo_model

/--
info: Cryptix.CertiAkita.LinkAxis.moment_component : ∀ (xs : Array ℤ) (k : Fin 5),
  Cryptix.CertiAkita.LinkLift.component (Cryptix.CertiAkita.LinkAxis.momentValue xs).toModel k =
    (Cryptix.CertiAkita.LinkAxis.atTwo xs (↑k * 127) 127).toZMod
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.moment_component

/--
info: Cryptix.CertiAkita.LinkAxis.moment_model : ∀ (xs : Array ℤ),
  (Cryptix.CertiAkita.LinkAxis.momentValue xs).toModel =
    Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.unflatten xs) 2 Cryptix.CertiFRI.P3.Fp5Model.xElem
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.moment_model

/--
info: Cryptix.CertiAkita.LinkAxis.split_weight : ∀ (p : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  ∀ k ≤ p.size,
    ∀ (x : ℕ),
      Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight p x =
        Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight (p.extract 0 k) (x % 2 ^ k) *
          Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight (p.extract k) (x / 2 ^ k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.split_weight

/--
info: @Cryptix.CertiAkita.LinkAxis.Domain.rows : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
  Cryptix.CertiAkita.LinkAxis.Domain t o → Cryptix.CertiAkita.LinkAxis.span t o * 2 ^ (t.nv / 2) = 2 ^ o.zWhir.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.Domain.rows

/--
info: @Cryptix.CertiAkita.LinkAxis.row_index : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (u : Cryptix.CertiAkita.LinkAxis.HiIndex t o) (i : Cryptix.CertiAkita.LinkAxis.Index t),
  ↑((Cryptix.CertiAkita.LinkAxis.rowEquiv h) (u, i)) = ↑i + 2 ^ (t.nv / 2) * ↑u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.row_index

/--
info: @Cryptix.CertiAkita.LinkAxis.row_weight : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (u : Cryptix.CertiAkita.LinkAxis.HiIndex t o) (i : Cryptix.CertiAkita.LinkAxis.Index t),
  Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight o.zWhir ↑((Cryptix.CertiAkita.LinkAxis.rowEquiv h) (u, i)) =
    Cryptix.CertiAkita.LinkAxis.low t o i *
      Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight (o.zWhir.extract (t.nv / 2)) ↑u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.row_weight

/--
info: @Cryptix.CertiAkita.LinkAxis.column_index : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o) (c : Fin 20)
  (u : Cryptix.CertiAkita.LinkAxis.HiIndex t o),
  ↑(Cryptix.CertiAkita.LinkAxis.columnSlot h c u) = ↑c * Cryptix.CertiAkita.LinkAxis.span t o + ↑u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.column_index

/--
info: @Cryptix.CertiAkita.LinkAxis.column_weight : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o) (c : Fin 20)
  (u : Cryptix.CertiAkita.LinkAxis.HiIndex t o),
  Cryptix.CertiAkita.LinkAxis.high t o (Cryptix.CertiAkita.LinkAxis.columnSlot h c u) =
    Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight (o.zWhir.extract (t.nv / 2)) ↑u *
      Cryptix.CertiAkita.LinkAxis.mixer t ^ ↑c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.column_weight

/--
info: Cryptix.CertiAkita.LinkAxis.power_at : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  ∀ i < 20,
    ((Cryptix.CertiAkita.LinkAxis.powers t).getD i Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toModel =
      Cryptix.CertiAkita.LinkAxis.mixer t ^ i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.power_at

/--
info: Cryptix.CertiAkita.LinkAxis.mixed_model : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult),
  (Cryptix.CertiAkita.LinkAxis.mixed o.targets (Cryptix.CertiAkita.LinkAxis.powers t)).toModel =
    Cryptix.CertiAkita.LinkAxis.mixedTarget t o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.mixed_model

/--
info: Cryptix.CertiAkita.LinkAxis.four_model : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult),
  (Cryptix.CertiAkita.LinkAxis.fourTarget o.targets (Cryptix.CertiAkita.LinkAxis.powers t)).toModel =
    4 * Cryptix.CertiAkita.LinkAxis.mixedTarget t o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.four_model

/--
info: Cryptix.CertiAkita.LinkAxis.target_iff : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult),
  Cryptix.CertiAkita.LinkAxis.momentValue t.moments =
      Cryptix.CertiAkita.LinkAxis.fourTarget o.targets (Cryptix.CertiAkita.LinkAxis.powers t) ↔
    Cryptix.CertiAkita.LinkLift.reduce (Cryptix.CertiAkita.LinkLift.unflatten t.moments) =
      Cryptix.CertiAkita.LinkAxis.mixedTarget t o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.target_iff

/--
info: Cryptix.CertiAkita.LinkAxis.nv_iff : ∀ (m n : ℕ),
  Cryptix.CertiAkita.LinkAxis.nv? m = some n ↔ m = 24 ∧ n = 30 ∨ m = 27 ∧ n = 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.nv_iff

/--
info: Cryptix.CertiAkita.LinkAxis.domain_iff : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult),
  Cryptix.CertiAkita.LinkAxis.shape t o = true ↔ Cryptix.CertiAkita.LinkAxis.Domain t o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.domain_iff

/--
info: @Cryptix.CertiAkita.LinkAxis.Domain.dimensions : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
  Cryptix.CertiAkita.LinkAxis.Domain t o →
    t.nv / 2 ≤ o.zWhir.size ∧
      20 * 2 ^ (o.zWhir.size - t.nv / 2) ≤ 2 ^ (t.nv / 2) ∧ 2 ^ (t.nv / 2) * 2 ^ (t.nv / 2) ≤ 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.Domain.dimensions

/--
info: Cryptix.CertiAkita.LinkAxis.axes_model : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) (axes : Cryptix.CertiAkita.LinkAxis.Axes),
  Cryptix.CertiAkita.LinkAxis.axes? t o = some axes ↔
    Cryptix.CertiAkita.LinkAxis.Domain t o ∧
      Cryptix.CertiAkita.LinkLift.reduce (Cryptix.CertiAkita.LinkLift.unflatten t.moments) =
          Cryptix.CertiAkita.LinkAxis.mixedTarget t o ∧
        Cryptix.CertiAkita.LinkAxis.factors (t.nv / 2) o.zWhir (Cryptix.CertiAkita.LinkAxis.powers t) = axes
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.axes_model

/--
info: Cryptix.CertiAkita.LinkLift.digit_bound : ∀ (x : Cryptix.CertiFRI.P3.Fp5Model) (a : Fin 5) (u : Fin 64),
  (Cryptix.CertiAkita.LinkLift.digit x a u).natAbs ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.digit_bound

/--
info: Cryptix.CertiAkita.LinkLift.convolution_bound : ∀ (x y : Cryptix.CertiFRI.P3.Fp5Model) (a b : Fin 5) (t : Fin 127),
  (Cryptix.CertiAkita.LinkLift.convolution x y a b t).natAbs ≤ 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.convolution_bound

/--
info: Cryptix.CertiAkita.LinkLift.mass_eq : ∀ (k : Fin 5), Cryptix.CertiAkita.LinkLift.mass k = 13 - 2 * ↑k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.mass_eq

/--
info: Cryptix.CertiAkita.LinkLift.kernel_bound : ∀ (x y : Cryptix.CertiFRI.P3.Fp5Model) (k : Fin 5) (t : Fin 127),
  (Cryptix.CertiAkita.LinkLift.kernel x y k t).natAbs ≤ 13 * 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.kernel_bound

/--
info: @Cryptix.CertiAkita.LinkLift.D_bound : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  {Y : I → J → ℤ} (A : I → Cryptix.CertiFRI.P3.Fp5Model) (B : J → Cryptix.CertiFRI.P3.Fp5Model),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    (∀ (i : I) (j : J), (Y i j).natAbs ≤ 2 ^ 85) →
      ∀ (k : Fin 5) (t : Fin 127), (Cryptix.CertiAkita.LinkLift.D Y A B k t).natAbs ≤ Cryptix.CertiAkita.LinkLift.cap
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.D_bound

/--
info: Cryptix.CertiAkita.LinkLift.cap_lt : Cryptix.CertiAkita.LinkLift.cap < Cryptix.CertiAkita.Fp128.q / 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.cap_lt

/--
info: @Cryptix.CertiAkita.LinkLift.centered : ∀ {z : ℤ}, z.natAbs ≤ Cryptix.CertiAkita.LinkLift.cap → ZMod.valMinAbs ↑z = z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.centered

/--
info: @Cryptix.CertiAkita.LinkLift.unique : ∀ {x y : ℤ},
  x.natAbs ≤ Cryptix.CertiAkita.LinkLift.cap → y.natAbs ≤ Cryptix.CertiAkita.LinkLift.cap → ↑x = ↑y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.unique

/--
info: @Cryptix.CertiAkita.LinkLift.centered_D : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  {Y : I → J → ℤ} (A : I → Cryptix.CertiFRI.P3.Fp5Model) (B : J → Cryptix.CertiFRI.P3.Fp5Model),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    (∀ (i : I) (j : J), (Y i j).natAbs ≤ 2 ^ 85) →
      ∀ (k : Fin 5) (t : Fin 127),
        ZMod.valMinAbs ↑(Cryptix.CertiAkita.LinkLift.D Y A B k t) = Cryptix.CertiAkita.LinkLift.D Y A B k t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.centered_D

/--
info: Cryptix.CertiAkita.LinkLift.encode_word : ∀ (x : Cryptix.CertiFRI.P3.Goldilocks),
  Cryptix.CertiAkita.LinkLift.encodeCell x.toZMod =
    if x.toNat ≤ Cryptix.CertiFRI.P3.Goldilocks.order / 2 then ↑x.toNat
    else -↑(Cryptix.CertiFRI.P3.Goldilocks.order - x.toNat)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.encode_word

/--
info: Cryptix.CertiAkita.LinkLift.cell_bound : ∀ (x : Cryptix.CertiFRI.P3.GoldilocksField),
  (4 * ZMod.valMinAbs x).natAbs ≤ 2 ^ 85
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.cell_bound

/--
info: Cryptix.CertiAkita.LinkLift.cell_cast : ∀ (x : Cryptix.CertiFRI.P3.GoldilocksField),
  ↑(4 * ZMod.valMinAbs x) = 4 * Cryptix.CertiAkita.LinkLift.encodeCell x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.cell_cast

/--
info: Cryptix.CertiAkita.LinkLift.cell_small : ∀ (x : Cryptix.CertiFRI.P3.GoldilocksField),
  Cryptix.CertiAkita.LinkSign.Small (4 * Cryptix.CertiAkita.LinkLift.encodeCell x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.cell_small

/--
info: Cryptix.CertiAkita.LinkLift.gold_encodeCell : ∀ (x : Cryptix.CertiFRI.P3.GoldilocksField),
  Cryptix.CertiAkita.LinkLift.gold (Cryptix.CertiAkita.LinkLift.encodeCell x) = Cryptix.CertiFRI.P3.Fp5Model.embedHom x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.gold_encodeCell

/--
info: Cryptix.CertiAkita.LinkLift.encodeCell_injective : Function.Injective Cryptix.CertiAkita.LinkLift.encodeCell
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.encodeCell_injective

/--
info: @Cryptix.CertiAkita.LinkAxis.column_address : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o) (c : Fin 20)
  (n : Cryptix.CertiAkita.LinkAxis.Row o),
  ↑(Cryptix.CertiAkita.LinkAxis.address h c n).1 + 2 ^ (t.nv / 2) * ↑(Cryptix.CertiAkita.LinkAxis.address h c n).2 =
    ↑n + 2 ^ o.zWhir.size * ↑c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.column_address

/--
info: @Cryptix.CertiAkita.LinkAxis.column_at : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (X : Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K)
  (c : Fin 20) (u : Cryptix.CertiAkita.LinkAxis.HiIndex t o) (i : Cryptix.CertiAkita.LinkAxis.Index t),
  Cryptix.CertiAkita.LinkAxis.column h X c ((Cryptix.CertiAkita.LinkAxis.rowEquiv h) (u, i)) =
    X i (Cryptix.CertiAkita.LinkAxis.columnSlot h c u)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.column_at

/--
info: @Cryptix.CertiAkita.LinkAxis.weighted_by : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (X : Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K)
  (axis : Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiFRI.P3.Fp5Model) (z : Cryptix.CertiFRI.P3.Fp5Model),
  (∀ (c : Fin 20) (u : Cryptix.CertiAkita.LinkAxis.HiIndex t o),
      axis (Cryptix.CertiAkita.LinkAxis.columnSlot h c u) =
        Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight (o.zWhir.extract (t.nv / 2)) ↑u * z ^ ↑c) →
    (∀ (j : Cryptix.CertiAkita.LinkAxis.Index t), 20 * Cryptix.CertiAkita.LinkAxis.span t o ≤ ↑j → axis j = 0) →
      Cryptix.CertiAkita.LinkLift.weighted X (Cryptix.CertiAkita.LinkAxis.low t o) axis =
        ∑ c, Cryptix.CertiAkita.LinkAxis.columnValue h X c * z ^ ↑c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.weighted_by

/--
info: @Cryptix.CertiAkita.LinkAxis.weighted_columns : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (X : Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K),
  Cryptix.CertiAkita.LinkLift.weighted X (Cryptix.CertiAkita.LinkAxis.low t o) (Cryptix.CertiAkita.LinkAxis.high t o) =
    ∑ c, Cryptix.CertiAkita.LinkAxis.columnValue h X c * Cryptix.CertiAkita.LinkAxis.mixer t ^ ↑c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.weighted_columns

/--
info: Cryptix.CertiAkita.LinkAxis.decode_model : ∀ (x : Cryptix.CertiAkita.LinkLift.K),
  Cryptix.CertiFRI.P3.Fp5Model.embedHom (Cryptix.CertiAkita.LinkAxis.decodeCell x) = Cryptix.CertiAkita.LinkLift.gold x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.decode_model

/--
info: Cryptix.CertiAkita.LinkAxis.decode_encode : ∀ (x : Cryptix.CertiFRI.P3.GoldilocksField),
  Cryptix.CertiAkita.LinkAxis.decodeCell (Cryptix.CertiAkita.LinkLift.encodeCell x) = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.decode_encode

/--
info: @Cryptix.CertiAkita.LinkAxis.decoded_opening : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (X : Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K)
  (c : Fin 20),
  Cryptix.CertiAkita.LinkAxis.columnValue h X c =
    Cryptix.CertiAkita.LinkAxis.opening o
      (Cryptix.CertiAkita.LinkAxis.decodeCell ∘ Cryptix.CertiAkita.LinkAxis.column h X c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.decoded_opening

/--
info: @Cryptix.CertiAkita.LinkAxis.honest_opening : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (X : Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K)
  (c : Fin 20) (xs : Cryptix.CertiAkita.LinkAxis.Row o → Cryptix.CertiFRI.P3.GoldilocksField),
  (∀ (n : Cryptix.CertiAkita.LinkAxis.Row o),
      Cryptix.CertiAkita.LinkAxis.column h X c n = Cryptix.CertiAkita.LinkLift.encodeCell (xs n)) →
    Cryptix.CertiAkita.LinkAxis.columnValue h X c = Cryptix.CertiAkita.LinkAxis.opening o xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.honest_opening

/--
info: Cryptix.CertiAkita.LinkLift.digit_eq : ∀ (x : Cryptix.CertiFRI.P3.Fp5Model) (a : Fin 5) (u : Fin 64),
  Cryptix.CertiAkita.LinkLift.digit x a u =
    if (ZMod.val (Cryptix.CertiAkita.LinkLift.component x a)).testBit ↑u = true then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.digit_eq

/--
info: @Cryptix.CertiAkita.LinkLift.evalAt_sum : ∀ {R : Type u_1} [inst : CommRing R] {T : Type u_2} [inst_1 : Fintype T]
  (f : T → Cryptix.CertiAkita.LinkLift.Diagonals) (r s : R),
  Cryptix.CertiAkita.LinkLift.evalAt (fun k t => ∑ i, f i k t) r s = ∑ i, Cryptix.CertiAkita.LinkLift.evalAt (f i) r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.evalAt_sum

/--
info: @Cryptix.CertiAkita.LinkLift.evalAt_scale : ∀ {R : Type u_1} [inst : CommRing R] (z : ℤ)
  (d : Cryptix.CertiAkita.LinkLift.Diagonals) (r s : R),
  Cryptix.CertiAkita.LinkLift.evalAt (fun k t => z * d k t) r s = ↑z * Cryptix.CertiAkita.LinkLift.evalAt d r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.evalAt_scale

/--
info: @Cryptix.CertiAkita.LinkLift.eval_convolution : ∀ {R : Type u_1} [inst : CommRing R]
  (x y : Cryptix.CertiFRI.P3.Fp5Model) (a b : Fin 5) (r : R),
  ∑ t, ↑(Cryptix.CertiAkita.LinkLift.convolution x y a b t) * r ^ ↑t =
    Cryptix.CertiAkita.LinkLift.left x r a * Cryptix.CertiAkita.LinkLift.left y r b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.eval_convolution

/--
info: @Cryptix.CertiAkita.LinkLift.eval_block : ∀ {R : Type u_1} [inst : CommRing R] (x y : Cryptix.CertiFRI.P3.Fp5Model)
  (a b : Fin 5) (r s : R),
  Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.block x y a b) r s =
    ↑(Cryptix.CertiAkita.LinkLift.factor a b) *
        (Cryptix.CertiAkita.LinkLift.left x r a * Cryptix.CertiAkita.LinkLift.left y r b) *
      s ^ ↑(Cryptix.CertiAkita.LinkLift.slot a b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.eval_block

/--
info: @Cryptix.CertiAkita.LinkLift.eval_kernel : ∀ {R : Type u_1} [inst : CommRing R] (x y : Cryptix.CertiFRI.P3.Fp5Model)
  (r s : R),
  Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.kernel x y) r s =
    ∑ a, Cryptix.CertiAkita.LinkLift.left x r a * Cryptix.CertiAkita.LinkLift.right y r s a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.eval_kernel

/--
info: @Cryptix.CertiAkita.LinkLift.eval_D_at : ∀ {R : Type u_1} [inst : CommRing R] {I : Type u_2} {J : Type u_3}
  [inst_1 : Fintype I] [inst_2 : Fintype J] (Y : I → J → ℤ) (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model) (r s : R),
  Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.D Y A B) r s =
    ∑ i, ∑ j, ↑(Y i j) * Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.kernel (A i) (B j)) r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.eval_D_at

/--
info: @Cryptix.CertiAkita.LinkLift.eval_D : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  (Y : I → J → ℤ) (A : I → Cryptix.CertiFRI.P3.Fp5Model) (B : J → Cryptix.CertiFRI.P3.Fp5Model)
  (r s : Cryptix.CertiAkita.LinkLift.K),
  Cryptix.CertiAkita.LinkLift.eval (Cryptix.CertiAkita.LinkLift.D Y A B) r s =
    ∑ i, ∑ j, ↑(Y i j) * ∑ a, Cryptix.CertiAkita.LinkLift.left (A i) r a * Cryptix.CertiAkita.LinkLift.right (B j) r s a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.eval_D

/--
info: @Cryptix.CertiAkita.LinkLift.cast_D : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkLift.K) (Y : I → J → ℤ) (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model),
  (∀ (i : I) (j : J), ↑(Y i j) = 4 * X i j) →
    ∀ (k : Fin 5) (t : Fin 127),
      ↑(Cryptix.CertiAkita.LinkLift.D Y A B k t) =
        4 * ∑ i, ∑ j, X i j * ↑(Cryptix.CertiAkita.LinkLift.kernel (A i) (B j) k t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.cast_D

/--
info: @Cryptix.CertiAkita.LinkLift.eval_D_fp : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkLift.K) (Y : I → J → ℤ) (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model),
  (∀ (i : I) (j : J), ↑(Y i j) = 4 * X i j) →
    ∀ (r s : Cryptix.CertiAkita.LinkLift.K),
      Cryptix.CertiAkita.LinkLift.eval (Cryptix.CertiAkita.LinkLift.D Y A B) r s =
        4 * Cryptix.CertiAkita.LinkLift.separated X A B r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.eval_D_fp

/--
info: Cryptix.CertiAkita.LinkLift.left_two : ∀ (x : Cryptix.CertiFRI.P3.Fp5Model) (a : Fin 5),
  Cryptix.CertiAkita.LinkLift.left x 2 a =
    Cryptix.CertiFRI.P3.Fp5Model.embedHom (Cryptix.CertiAkita.LinkLift.component x a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.left_two

/--
info: Cryptix.CertiAkita.LinkLift.expand : ∀ (x : Cryptix.CertiFRI.P3.Fp5Model),
  ∑ a, Cryptix.CertiAkita.LinkLift.left x 2 a * Cryptix.CertiFRI.P3.Fp5Model.xElem ^ ↑a = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.expand

/--
info: @Cryptix.CertiAkita.LinkLift.wrap : ∀ {R : Type u_1} [inst : CommRing R] (s : R),
  s ^ 5 = 3 →
    ∀ (a b : Fin 5),
      ↑(Cryptix.CertiAkita.LinkLift.factor a b) * s ^ ↑(Cryptix.CertiAkita.LinkLift.slot a b) = s ^ ↑a * s ^ ↑b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.wrap

/--
info: @Cryptix.CertiAkita.LinkLift.kernel_root : ∀ {R : Type u_1} [inst : CommRing R] (x y : Cryptix.CertiFRI.P3.Fp5Model)
  (r s : R),
  s ^ 5 = 3 →
    Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.kernel x y) r s =
      (∑ a, Cryptix.CertiAkita.LinkLift.left x r a * s ^ ↑a) * ∑ b, Cryptix.CertiAkita.LinkLift.left y r b * s ^ ↑b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.kernel_root

/--
info: Cryptix.CertiAkita.LinkLift.kernel_gold : ∀ (x y : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.kernel x y) 2 Cryptix.CertiFRI.P3.Fp5Model.xElem =
    x * y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.kernel_gold

/--
info: @Cryptix.CertiAkita.LinkLift.reduce_D : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  (Y : I → J → ℤ) (A : I → Cryptix.CertiFRI.P3.Fp5Model) (B : J → Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiAkita.LinkLift.reduce (Cryptix.CertiAkita.LinkLift.D Y A B) = ∑ i, ∑ j, ↑(Y i j) / 4 * A i * B j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.reduce_D

/--
info: Cryptix.CertiAkita.LinkAxis.highAt_mixer : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult),
  Cryptix.CertiAkita.LinkAxis.highAt t o (Cryptix.CertiAkita.LinkAxis.mixer t) = Cryptix.CertiAkita.LinkAxis.high t o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.highAt_mixer

/--
info: Cryptix.CertiAkita.LinkAxis.combine_mixer : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult),
  Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.LinkAxis.targets o) (Cryptix.CertiAkita.LinkAxis.mixer t) =
    Cryptix.CertiAkita.LinkAxis.mixedTarget t o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.combine_mixer

/--
info: @Cryptix.CertiAkita.LinkAxis.weighted_at : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (X : Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K)
  (z : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiAkita.LinkLift.weighted X (Cryptix.CertiAkita.LinkAxis.low t o)
      (Cryptix.CertiAkita.LinkAxis.highAt t o z) =
    Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.LinkAxis.columnValue h X) z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.weighted_at

/--
info: @Cryptix.CertiAkita.LinkAxis.mixer_rate : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (X : Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K),
  (∃ c, Cryptix.CertiAkita.LinkAxis.targets o c ≠ Cryptix.CertiAkita.LinkAxis.columnValue h X c) →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun z =>
        Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.LinkAxis.targets o) z =
          Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.LinkAxis.columnValue h X) z)
      (19 / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.mixer_rate

/--
info: @Cryptix.CertiAkita.LinkAxis.Receipt.event : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {axes : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkAxis.Receipt t o axes →
    ∀ (X : Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K)
      (report : Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiAkita.LinkLift.Diagonals),
      report (Cryptix.CertiAkita.LinkAxis.mixer t) = Cryptix.CertiAkita.LinkLift.unflatten t.moments →
        ∀ (r s : Cryptix.CertiAkita.LinkLift.K),
          Cryptix.CertiAkita.LinkLift.eval (Cryptix.CertiAkita.LinkLift.unflatten t.moments) r s =
              4 *
                Cryptix.CertiAkita.LinkLift.separated X (Cryptix.CertiAkita.LinkAxis.view t axes.a)
                  (Cryptix.CertiAkita.LinkAxis.view t axes.b) r s →
            Cryptix.CertiAkita.LinkAxis.Event t o X report (Cryptix.CertiAkita.LinkAxis.mixer t, r, s)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.Receipt.event

/--
info: @Cryptix.CertiAkita.LinkAxis.false_column_rate : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (X : Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkLift.K),
  (∀ (i j : Cryptix.CertiAkita.LinkAxis.Index t), Cryptix.CertiAkita.LinkSign.Small (4 * X i j)) →
    (∃ c, Cryptix.CertiAkita.LinkAxis.targets o c ≠ Cryptix.CertiAkita.LinkAxis.columnValue h X c) →
      ∀ (report : Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiAkita.LinkLift.Diagonals),
        Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkAxis.Event t o X report)
          (19 / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model) + 130 / ↑Cryptix.CertiAkita.Fp128.q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkAxis.false_column_rate

/--
info: @Cryptix.CertiAkita.LinkLift.eval_rows : ∀ {L : Type u_1} [inst : Field L] (d : Cryptix.CertiAkita.LinkLift.Diagonals)
  (r s : L), Cryptix.CertiAkita.LinkLift.evalAt d r s = ∑ k, Cryptix.CertiAkita.LinkLift.row d r k * s ^ ↑k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.eval_rows

/--
info: @Cryptix.CertiAkita.LinkLift.cast_difference : ∀ {L : Type u_1} [inst : Field L]
  {d e : Cryptix.CertiAkita.LinkLift.Diagonals} (φ : Cryptix.CertiAkita.LinkLift.K →+* L),
  Cryptix.CertiAkita.LinkLift.Bounded d → Cryptix.CertiAkita.LinkLift.Bounded e → d ≠ e → ∃ k t, ↑(d k t) ≠ ↑(e k t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.cast_difference

/--
info: @Cryptix.CertiAkita.LinkLift.mismatch_extension_rate : ∀ {L : Type u_1} [inst : Field L]
  {d e : Cryptix.CertiAkita.LinkLift.Diagonals} [inst_1 : Fintype L] (φ : Cryptix.CertiAkita.LinkLift.K →+* L),
  Cryptix.CertiAkita.LinkLift.Bounded d →
    Cryptix.CertiAkita.LinkLift.Bounded e →
      d ≠ e →
        Cryptix.CertiFRI.Oracle.FractionLE
          (fun z => Cryptix.CertiAkita.LinkLift.evalAt d z.1 z.2 = Cryptix.CertiAkita.LinkLift.evalAt e z.1 z.2)
          (130 / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.mismatch_extension_rate

/--
info: @Cryptix.CertiAkita.LinkLift.mismatch_rate : ∀ {d e : Cryptix.CertiAkita.LinkLift.Diagonals},
  Cryptix.CertiAkita.LinkLift.Bounded d →
    Cryptix.CertiAkita.LinkLift.Bounded e →
      d ≠ e →
        Cryptix.CertiFRI.Oracle.FractionLE
          (fun z => Cryptix.CertiAkita.LinkLift.eval d z.1 z.2 = Cryptix.CertiAkita.LinkLift.eval e z.1 z.2)
          (130 / ↑Cryptix.CertiAkita.Fp128.q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.mismatch_rate

/--
info: @Cryptix.CertiAkita.LinkLift.false_opening_rate : ∀ {d : Cryptix.CertiAkita.LinkLift.Diagonals} {I : Type u_1}
  {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J] (X : I → J → Cryptix.CertiAkita.LinkLift.K)
  (A : I → Cryptix.CertiFRI.P3.Fp5Model) (B : J → Cryptix.CertiFRI.P3.Fp5Model),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    (∀ (i : I) (j : J), Cryptix.CertiAkita.LinkSign.Small (4 * X i j)) →
      Cryptix.CertiAkita.LinkLift.Bounded d →
        Cryptix.CertiAkita.LinkLift.reduce d ≠ Cryptix.CertiAkita.LinkLift.weighted X A B →
          Cryptix.CertiFRI.Oracle.FractionLE
            (fun z =>
              Cryptix.CertiAkita.LinkLift.eval d z.1 z.2 = 4 * Cryptix.CertiAkita.LinkLift.separated X A B z.1 z.2)
            (130 / ↑Cryptix.CertiAkita.Fp128.q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.false_opening_rate

/--
info: @Cryptix.CertiAkita.LinkLift.pair_rate : ∀ {U : Type u_1} {V : Type u_2} [inst : Fintype U] [inst_1 : Fintype V]
  [Nonempty U] [Nonempty V] {ε δ : ℝ} (bad : U → Prop) (test : U × V → Prop),
  0 ≤ δ →
    Cryptix.CertiFRI.Oracle.FractionLE bad ε →
      (∀ (x : U), ¬bad x → Cryptix.CertiFRI.Oracle.FractionLE (fun y => test (x, y)) δ) →
        Cryptix.CertiFRI.Oracle.FractionLE test (ε + δ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.pair_rate

/--
info: @Cryptix.CertiAkita.LinkLift.univariate_rate : ∀ {L : Type u_1} [inst : Field L] {n : ℕ} [inst_1 : Fintype L]
  (xs ys : Fin (n + 1) → L),
  (∃ i, xs i ≠ ys i) →
    Cryptix.CertiFRI.Oracle.FractionLE (fun w => ∑ i, xs i * w ^ ↑i = ∑ i, ys i * w ^ ↑i) (↑n / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkLift.univariate_rate

/--
info: 'Cryptix.CertiAkita.LinkAxis.axes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.axes_iff

/--
info: 'Cryptix.CertiAkita.LinkLift.four_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.four_ne

/--
info: 'Cryptix.CertiAkita.LinkLift.gold_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.gold_eq

/--
info: 'Cryptix.CertiAkita.LinkLift.gold_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.gold_scaled

/--
info: 'Cryptix.CertiAkita.LinkLift.lifted_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.lifted_cast

/--
info: 'Cryptix.CertiAkita.LinkLift.lifted_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.lifted_small

/--
info: 'Cryptix.CertiAkita.LinkLift.bounded_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.bounded_injective

/--
info: 'Cryptix.CertiAkita.LinkLift.reduce_D_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.reduce_D_fp

/--
info: 'Cryptix.CertiAkita.LinkLift.table_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.table_bounded

/--
info: 'Cryptix.CertiAkita.LinkLift.table_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.table_eval

/--
info: 'Cryptix.CertiAkita.LinkLift.table_reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.table_reduce

/--
info: 'Cryptix.CertiAkita.LinkLift.table_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.table_iff

/--
info: 'Cryptix.CertiAkita.LinkLift.flatten_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.flatten_size

/--
info: 'Cryptix.CertiAkita.LinkLift.unflatten_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.unflatten_at

/--
info: 'Cryptix.CertiAkita.LinkLift.flatten_unflatten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.flatten_unflatten

/--
info: 'Cryptix.CertiAkita.LinkLift.unflatten_flatten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.unflatten_flatten

/--
info: 'Cryptix.CertiAkita.LinkLift.unflatten_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.unflatten_injective

/--
info: 'Cryptix.CertiAkita.LinkLift.bounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.bounded_iff

/--
info: 'Cryptix.CertiAkita.LinkLift.bounded_of_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.bounded_of_all

/--
info: 'Cryptix.CertiAkita.LinkLift.bounded_of_list' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.bounded_of_list

/--
info: 'Cryptix.CertiAkita.LinkLift.evalAt_unflatten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.evalAt_unflatten

/--
info: 'Cryptix.CertiAkita.LinkAxis.high_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.high_size

/--
info: 'Cryptix.CertiAkita.LinkAxis.low_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.low_size

/--
info: 'Cryptix.CertiAkita.LinkAxis.high_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.high_eq

/--
info: 'Cryptix.CertiAkita.LinkAxis.axes_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.axes_receipt

/--
info: 'Cryptix.CertiAkita.LinkAxis.Domain.cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.Domain.cells

/--
info: 'Cryptix.CertiAkita.LinkAxis.Domain.index_bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.Domain.index_bound

/--
info: 'Cryptix.CertiAkita.LinkAxis.high_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.high_live

/--
info: 'Cryptix.CertiAkita.LinkAxis.high_padding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.high_padding

/--
info: 'Cryptix.CertiAkita.LinkAxis.Receipt.false_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.Receipt.false_rate

/--
info: 'Cryptix.CertiAkita.LinkAxis.signed_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.signed_model

/--
info: 'Cryptix.CertiAkita.LinkAxis.atTwo_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.atTwo_model

/--
info: 'Cryptix.CertiAkita.LinkAxis.moment_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.moment_component

/--
info: 'Cryptix.CertiAkita.LinkAxis.moment_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.moment_model

/--
info: 'Cryptix.CertiAkita.LinkAxis.split_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.split_weight

/--
info: 'Cryptix.CertiAkita.LinkAxis.Domain.rows' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.Domain.rows

/--
info: 'Cryptix.CertiAkita.LinkAxis.row_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.row_index

/--
info: 'Cryptix.CertiAkita.LinkAxis.row_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.row_weight

/--
info: 'Cryptix.CertiAkita.LinkAxis.column_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.column_index

/--
info: 'Cryptix.CertiAkita.LinkAxis.column_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.column_weight

/--
info: 'Cryptix.CertiAkita.LinkAxis.power_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.power_at

/--
info: 'Cryptix.CertiAkita.LinkAxis.mixed_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.mixed_model

/--
info: 'Cryptix.CertiAkita.LinkAxis.four_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.four_model

/--
info: 'Cryptix.CertiAkita.LinkAxis.target_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.target_iff

/--
info: 'Cryptix.CertiAkita.LinkAxis.nv_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.nv_iff

/--
info: 'Cryptix.CertiAkita.LinkAxis.domain_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.domain_iff

/--
info: 'Cryptix.CertiAkita.LinkAxis.Domain.dimensions' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.Domain.dimensions

/--
info: 'Cryptix.CertiAkita.LinkAxis.axes_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.axes_model

/--
info: 'Cryptix.CertiAkita.LinkLift.digit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.digit_bound

/--
info: 'Cryptix.CertiAkita.LinkLift.convolution_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.convolution_bound

/--
info: 'Cryptix.CertiAkita.LinkLift.mass_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.mass_eq

/--
info: 'Cryptix.CertiAkita.LinkLift.kernel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.kernel_bound

/--
info: 'Cryptix.CertiAkita.LinkLift.D_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.D_bound

/--
info: 'Cryptix.CertiAkita.LinkLift.cap_lt' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.cap_lt

/--
info: 'Cryptix.CertiAkita.LinkLift.centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.centered

/--
info: 'Cryptix.CertiAkita.LinkLift.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.unique

/--
info: 'Cryptix.CertiAkita.LinkLift.centered_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.centered_D

/--
info: 'Cryptix.CertiAkita.LinkLift.encode_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.encode_word

/--
info: 'Cryptix.CertiAkita.LinkLift.cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.cell_bound

/--
info: 'Cryptix.CertiAkita.LinkLift.cell_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.cell_cast

/--
info: 'Cryptix.CertiAkita.LinkLift.cell_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.cell_small

/--
info: 'Cryptix.CertiAkita.LinkLift.gold_encodeCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.gold_encodeCell

/--
info: 'Cryptix.CertiAkita.LinkLift.encodeCell_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.encodeCell_injective

/--
info: 'Cryptix.CertiAkita.LinkAxis.column_address' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.column_address

/--
info: 'Cryptix.CertiAkita.LinkAxis.column_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.column_at

/--
info: 'Cryptix.CertiAkita.LinkAxis.weighted_by' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.weighted_by

/--
info: 'Cryptix.CertiAkita.LinkAxis.weighted_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.weighted_columns

/--
info: 'Cryptix.CertiAkita.LinkAxis.decode_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.decode_model

/--
info: 'Cryptix.CertiAkita.LinkAxis.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.decode_encode

/--
info: 'Cryptix.CertiAkita.LinkAxis.decoded_opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.decoded_opening

/--
info: 'Cryptix.CertiAkita.LinkAxis.honest_opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.honest_opening

/--
info: 'Cryptix.CertiAkita.LinkLift.digit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.digit_eq

/--
info: 'Cryptix.CertiAkita.LinkLift.evalAt_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.evalAt_sum

/--
info: 'Cryptix.CertiAkita.LinkLift.evalAt_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.evalAt_scale

/--
info: 'Cryptix.CertiAkita.LinkLift.eval_convolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.eval_convolution

/--
info: 'Cryptix.CertiAkita.LinkLift.eval_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.eval_block

/--
info: 'Cryptix.CertiAkita.LinkLift.eval_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.eval_kernel

/--
info: 'Cryptix.CertiAkita.LinkLift.eval_D_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.eval_D_at

/--
info: 'Cryptix.CertiAkita.LinkLift.eval_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.eval_D

/--
info: 'Cryptix.CertiAkita.LinkLift.cast_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.cast_D

/--
info: 'Cryptix.CertiAkita.LinkLift.eval_D_fp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.eval_D_fp

/--
info: 'Cryptix.CertiAkita.LinkLift.left_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.left_two

/--
info: 'Cryptix.CertiAkita.LinkLift.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.expand

/--
info: 'Cryptix.CertiAkita.LinkLift.wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.wrap

/--
info: 'Cryptix.CertiAkita.LinkLift.kernel_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.kernel_root

/--
info: 'Cryptix.CertiAkita.LinkLift.kernel_gold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.kernel_gold

/--
info: 'Cryptix.CertiAkita.LinkLift.reduce_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.reduce_D

/--
info: 'Cryptix.CertiAkita.LinkAxis.highAt_mixer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.highAt_mixer

/--
info: 'Cryptix.CertiAkita.LinkAxis.combine_mixer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.combine_mixer

/--
info: 'Cryptix.CertiAkita.LinkAxis.weighted_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.weighted_at

/--
info: 'Cryptix.CertiAkita.LinkAxis.mixer_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.mixer_rate

/--
info: 'Cryptix.CertiAkita.LinkAxis.Receipt.event' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.Receipt.event

/--
info: 'Cryptix.CertiAkita.LinkAxis.false_column_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkAxis.false_column_rate

/--
info: 'Cryptix.CertiAkita.LinkLift.eval_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.eval_rows

/--
info: 'Cryptix.CertiAkita.LinkLift.cast_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.cast_difference

/--
info: 'Cryptix.CertiAkita.LinkLift.mismatch_extension_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.mismatch_extension_rate

/--
info: 'Cryptix.CertiAkita.LinkLift.mismatch_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.mismatch_rate

/--
info: 'Cryptix.CertiAkita.LinkLift.false_opening_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.false_opening_rate

/--
info: 'Cryptix.CertiAkita.LinkLift.pair_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.pair_rate

/--
info: 'Cryptix.CertiAkita.LinkLift.univariate_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkLift.univariate_rate
