import CryptixProofs.CertiAkita.LinkResult
import CryptixProofs.CertiAkita.LinkPathSecurity

/-! Recorded path, selected challenge and full column reduction. -/

set_option pp.proofs true
attribute [local irreducible] Cryptix.CertiAkita.LinkPath.cost Cryptix.CertiAkita.LinkPath.density

/--
info: structure Cryptix.CertiAkita.LinkPath.Input : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkPath.Input.seed : Cryptix.CertiAkita.LinkDigest.Seed
  Cryptix.CertiAkita.LinkPath.Input.reports : ByteArray
  Cryptix.CertiAkita.LinkPath.Input.size : self.reports.size = 17904
  Cryptix.CertiAkita.LinkPath.Input.coeffs : ℕ → Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.LinkPath.Input.mk (seed : Cryptix.CertiAkita.LinkDigest.Seed) (reports : ByteArray)
    (size : reports.size = 17904) (coeffs : ℕ → Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.LinkPath.Input
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Input

/--
info: def Cryptix.CertiAkita.LinkPath.beginKey : Cryptix.CertiAkita.LinkPath.Input →
  Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkDigest.Key :=
fun p d =>
  Cryptix.CertiAkita.LinkDigest.Key.start
    (have __src := p.seed;
    { ctx := __src.ctx, root := d, air := __src.air, nonce := __src.nonce, ctxSize := __src.ctxSize,
      airBound := __src.airBound })
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.beginKey

/--
info: def Cryptix.CertiAkita.LinkPath.binding : Cryptix.CertiAkita.LinkPath.Input →
  Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkDigest.Key :=
fun p d => Cryptix.CertiAkita.LinkDigest.Key.bind { seed := d, reports := p.reports, size := p.size }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.binding

/--
info: def Cryptix.CertiAkita.LinkPath.message : Cryptix.CertiAkita.LinkPath.Input →
  ℕ → Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkDigest.Message :=
fun p i d => { prev := d, index := Fin.ofNat 32 i, c0 := (p.coeffs i).1, c2 := (p.coeffs i).2 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.message

/--
info: def Cryptix.CertiAkita.LinkPath.advance : Cryptix.CertiAkita.LinkPath.Input →
  ℕ → Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkDigest.Key :=
fun p i d => Cryptix.CertiAkita.LinkDigest.Key.step (Cryptix.CertiAkita.LinkPath.message p i d)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.advance

/--
info: def Cryptix.CertiAkita.LinkPath.steps : Cryptix.CertiAkita.LinkPath.Input →
  ℕ → Cryptix.CertiAkita.Qrom.Chain.Steps Cryptix.CertiAkita.LinkDigest.Key :=
fun p x => Nat.brecOn x (Cryptix.CertiAkita.LinkPath.steps._f p)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.steps

/--
info: def Cryptix.CertiAkita.LinkPath.seedHash : Cryptix.CertiAkita.LinkPath.Input →
  Cryptix.CertiAkita.LinkDigest.Full → Cryptix.CertiBlake2b.Digest64 :=
fun p H => H (Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.start p.seed))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.seedHash

/--
info: def Cryptix.CertiAkita.LinkPath.state : Cryptix.CertiAkita.LinkPath.Input →
  Cryptix.CertiAkita.LinkDigest.Full → ℕ → Cryptix.CertiBlake2b.Digest64 :=
fun p H x => Nat.brecOn x (Cryptix.CertiAkita.LinkPath.state._f p H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.state

/--
info: def Cryptix.CertiAkita.LinkPath.keys : Cryptix.CertiAkita.LinkPath.Input →
  Cryptix.CertiAkita.LinkDigest.Full → ℕ → List Cryptix.CertiAkita.LinkDigest.Key :=
fun p H x => Nat.brecOn x (Cryptix.CertiAkita.LinkPath.keys._f p H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.keys

/--
info: def Cryptix.CertiAkita.LinkPath.prior : Cryptix.CertiAkita.LinkPath.Input →
  Cryptix.CertiAkita.LinkDigest.Full → ℕ → List Cryptix.CertiBlake2b.Digest64 :=
fun p H j => List.map (fun i => Cryptix.CertiAkita.LinkPath.state p H (i + 1)) (List.range j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.prior

/--
info: structure Cryptix.CertiAkita.LinkPath.Side (W : Type) : Type
number of parameters: 1
fields:
  Cryptix.CertiAkita.LinkPath.Side.source : Cryptix.CertiAkita.LinkPath.Source
  Cryptix.CertiAkita.LinkPath.Side.air : Cryptix.CertiWHIR.WhirHashOracle
  Cryptix.CertiAkita.LinkPath.Side.statement : Cryptix.CertiAkita.WideAir.Public
  Cryptix.CertiAkita.LinkPath.Side.packet : W → Cryptix.CertiAkita.LinkCheck.Packet
constructor:
  Cryptix.CertiAkita.LinkPath.Side.mk {W : Type} (source : Cryptix.CertiAkita.LinkPath.Source)
    (air : Cryptix.CertiWHIR.WhirHashOracle) (statement : Cryptix.CertiAkita.WideAir.Public)
    (packet : W → Cryptix.CertiAkita.LinkCheck.Packet) : Cryptix.CertiAkita.LinkPath.Side W
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Side

/--
info: def Cryptix.CertiAkita.LinkPath.outside : {D : Type} →
  (e : Cryptix.CertiAkita.LinkDigest.FullAddr ↪ D) →
    (D → Cryptix.CertiBlake2b.Digest64) → Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiBlake2b.Digest64 :=
fun {D} e H z => H ↑z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.outside

/--
info: def Cryptix.CertiAkita.LinkPath.applySide : {W D : Type} →
  (e : Cryptix.CertiAkita.LinkDigest.FullAddr ↪ D) →
    (Cryptix.CertiAkita.LinkPath.Source →
        Cryptix.CertiWHIR.WhirHashOracle →
          Cryptix.CertiAkita.WideAir.Public →
            Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkDigest.Full → Prop) →
      ((Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiBlake2b.Digest64) →
          Cryptix.CertiAkita.LinkPath.Side W) →
        W → (D → Cryptix.CertiBlake2b.Digest64) → Prop :=
fun {W D} e E data w H =>
  have s := data (Cryptix.CertiAkita.LinkPath.outside e H);
  E s.source s.air s.statement (s.packet w) (H ∘ ⇑e)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.applySide

/--
info: def Cryptix.CertiAkita.LinkPath.frozen : Cryptix.CertiAkita.Qrom.Chain.Frozen 15 → Cryptix.CertiAkita.LinkPath.Rows :=
fun G d i => G (d, i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.frozen

/--
info: @[reducible] def Cryptix.CertiAkita.LinkPath.Database : Type :=
Cryptix.CertiAkita.Qrom.Chain.DB Cryptix.CertiAkita.LinkDigest.Key 15
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Database

/--
info: def Cryptix.CertiAkita.LinkPath.Recorded : Cryptix.CertiAkita.LinkPath.Input →
  Cryptix.CertiAkita.LinkDigest.Full → ℕ → Cryptix.CertiAkita.LinkPath.Database → Prop :=
fun p H j D =>
  Cryptix.CertiAkita.Qrom.Chain.path Cryptix.CertiAkita.LinkDigest.Key.prev D (Cryptix.CertiAkita.LinkPath.keys p H j)
    (Cryptix.CertiAkita.LinkPath.state p H j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Recorded

/--
info: def Cryptix.CertiAkita.LinkPath.Good : Cryptix.CertiAkita.LinkPath.Input →
  Cryptix.CertiAkita.LinkDigest.Full → ℕ → Cryptix.CertiAkita.Qrom.Chain.Color → Prop :=
fun p H j color =>
  Cryptix.CertiAkita.LinkPath.state p H (j + 1) ∉ Cryptix.CertiAkita.LinkPath.prior p H j →
    Cryptix.CertiAkita.Qrom.Chain.separates (Cryptix.CertiAkita.LinkPath.prior p H j)
      (Cryptix.CertiAkita.LinkPath.state p H (j + 1)) color
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Good

/--
info: def Cryptix.CertiAkita.LinkPath.target : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkCombined.Matrix t →
    Cryptix.CertiAkita.LinkCombined.Matrix t → Cryptix.CertiAkita.LinkRound.Target :=
fun t X Y =>
  { n := t.nv, initial := Cryptix.CertiAkita.LinkKernel.initial t, table := Cryptix.CertiAkita.LinkCube.product X Y }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.target

/--
info: def Cryptix.CertiAkita.LinkPath.Agrees : {coins : Cryptix.CertiAkita.LinkGame.Fields} →
  {H : Cryptix.CertiAkita.LinkDigest.Full} →
    {nv : ℕ} →
      {ctx air wire : ByteArray} →
        {root : Cryptix.CertiFRI.P3.Digest64} →
          {t : Cryptix.CertiAkita.LinkWire.Transcript} →
            Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
              Cryptix.CertiAkita.LinkPath.Policy →
                Cryptix.CertiAkita.LinkCombined.Matrix t → Cryptix.CertiAkita.LinkCombined.Matrix t → Prop :=
fun {coins} {H} {nv} {ctx air wire} {root} {t} h L X Y =>
  L (Cryptix.CertiAkita.LinkPath.chosen h).seed
      { seed := Cryptix.CertiAkita.LinkDigest.toDigest t.seed,
        reports := (Cryptix.CertiAkita.LinkPath.chosen h).reports, size := h.bindSize }
      (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) =
    some (Cryptix.CertiAkita.LinkPath.target t X Y)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Agrees

/--
info: def Cryptix.CertiAkita.LinkPath.fallback : Cryptix.CertiAkita.LinkPath.Input :=
{
  seed :=
    { ctx := { data := Array.replicate 280 0 }, root := Cryptix.CertiBlake2b.Digest64.zero, air := ByteArray.empty,
      nonce := 0, ctxSize := Cryptix.CertiAkita.LinkPath.fallback._proof_2,
      airBound := Cryptix.CertiAkita.LinkPath.fallback._proof_3 },
  reports := { data := Array.replicate 17904 0 }, size := Cryptix.CertiAkita.LinkPath.fallback._proof_4,
  coeffs := fun x => (0, 0) }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.fallback

/--
info: def Cryptix.CertiAkita.LinkPath.select : ByteArray →
  Cryptix.CertiFRI.P3.Digest64 → ByteArray → ByteArray → Cryptix.CertiAkita.LinkPath.Input :=
fun ctx root air wire =>
  let nonce := (Cryptix.CertiAkita.LinkWire.unsigned? wire 0 4).getD 16;
  let bs := wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart;
  if h : ctx.size = 280 ∧ air.size ≤ 2 ^ 20 ∧ nonce < 16 ∧ bs.size = 17904 then
    {
      seed :=
        { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air,
          nonce := ⟨nonce, Cryptix.CertiAkita.LinkPath.select._proof_1 ctx air wire h⟩,
          ctxSize := Cryptix.CertiAkita.LinkPath.select._proof_2 ctx air wire h,
          airBound := Cryptix.CertiAkita.LinkPath.select._proof_3 ctx air wire h },
      reports := bs, size := Cryptix.CertiAkita.LinkPath.select._proof_4 ctx air wire h,
      coeffs := Cryptix.CertiAkita.LinkGame.coeffs wire }
  else Cryptix.CertiAkita.LinkPath.fallback
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.select

/--
info: def Cryptix.CertiAkita.LinkPath.chosen : {coins : Cryptix.CertiAkita.LinkGame.Fields} →
  {H : Cryptix.CertiAkita.LinkDigest.Full} →
    {nv : ℕ} →
      {ctx air wire : ByteArray} →
        {root : Cryptix.CertiFRI.P3.Digest64} →
          {t : Cryptix.CertiAkita.LinkWire.Transcript} →
            Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins → Cryptix.CertiAkita.LinkPath.Input :=
fun {coins} {H} {nv} {ctx air wire} {root} {t} h =>
  {
    seed :=
      { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air, nonce := ⟨t.nonce, h.work⟩,
        ctxSize := h.ctxSize, airBound := h.airBound },
    reports := wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart, size := h.bindSize,
    coeffs := Cryptix.CertiAkita.LinkGame.coeffs wire }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.chosen

/--
info: @[reducible] def Cryptix.CertiAkita.LinkPath.Source : Type :=
Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Cryptix.CertiAkita.BookSum.K
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Source

/--
info: def Cryptix.CertiAkita.LinkPath.matrix : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiFRI.P3.Digest64 →
    (t : Cryptix.CertiAkita.LinkWire.Transcript) → Cryptix.CertiAkita.LinkCombined.Matrix t :=
fun X root t i j => X root ↑i ↑j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.matrix

/--
info: def Cryptix.CertiAkita.LinkPath.weight : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkAxis.Axes → Cryptix.CertiAkita.LinkCombined.Matrix t :=
fun t a => Cryptix.CertiAkita.LinkCombined.atWeight t a (Cryptix.CertiAkita.LinkCombined.sampleSigns t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.weight

/--
info: def Cryptix.CertiAkita.LinkPath.pair : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.LinkWire.Transcript → Cryptix.CertiAkita.LinkAxis.Axes → Cryptix.CertiAkita.LinkRound.Target :=
fun X root t a =>
  Cryptix.CertiAkita.LinkPath.target t (Cryptix.CertiAkita.LinkPath.matrix X root t)
    (Cryptix.CertiAkita.LinkPath.weight t a)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.pair

/--
info: def Cryptix.CertiAkita.LinkPath.policy : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle → Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.LinkPath.Policy :=
fun X A x s b d =>
  have root := Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root;
  do
  let o ← Cryptix.CertiAkita.WideAir.requestWith A x (s.ctx.extract 16 280) root s.air
  let n ← Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size
  let t ← Cryptix.CertiAkita.LinkHeader.parse? n s b d
  let a ← Cryptix.CertiAkita.LinkAxis.axes? t o
  pure (Cryptix.CertiAkita.LinkPath.pair X root t a)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.policy

/--
info: def Cryptix.CertiAkita.LinkPath.roundCost : ℕ → ℝ :=
fun Q => 128 * Cryptix.CertiAkita.Qrom.Chain.price Q 35 Cryptix.CertiAkita.LinkPath.density
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.roundCost

/--
info: @[irreducible] def Cryptix.CertiAkita.LinkPath.cost : ℕ → ℝ :=
fun Q => 32 * Cryptix.CertiAkita.LinkPath.roundCost Q
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.cost

/--
info: def Cryptix.CertiAkita.LinkPath.Marked : Cryptix.CertiAkita.LinkPath.Policy →
  Cryptix.CertiAkita.LinkPath.Input → Cryptix.CertiAkita.LinkDigest.Full → Prop :=
fun L p H => ∃ i < 32, Cryptix.CertiAkita.LinkPath.event L p H i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Marked

/--
info: def Cryptix.CertiAkita.LinkPath.Correct : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiAkita.WideAir.Obligations → Cryptix.CertiAkita.LinkWire.Transcript → Prop :=
fun X o t =>
  have T := Cryptix.CertiAkita.LinkPath.matrix X o.pcs.root t;
  (∀ (i j : Cryptix.CertiAkita.LinkAxis.Index t), Cryptix.CertiAkita.LinkSign.Small (4 * T i j)) ∧
    ∃ (h : Cryptix.CertiAkita.LinkAxis.Domain t o.air),
      ∀ (k : Fin 20), Cryptix.CertiAkita.LinkAxis.targets o.air k = Cryptix.CertiAkita.LinkAxis.columnValue h T k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Correct

/--
info: def Cryptix.CertiAkita.LinkPath.observed : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkAxis.Axes → Cryptix.CertiAkita.LinkCombined.Strategy t :=
fun t a x =>
  { a := fun x => Cryptix.CertiAkita.LinkAxis.view t a.a, b := fun x => Cryptix.CertiAkita.LinkAxis.view t a.b,
    moments := fun x => Cryptix.CertiAkita.LinkLift.unflatten t.moments,
    reports := fun x => Cryptix.CertiAkita.LinkKernel.reports t }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.observed

/--
info: def Cryptix.CertiAkita.LinkPath.OpeningError : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiAkita.WideAir.Obligations → Cryptix.CertiAkita.LinkWire.Transcript → Prop :=
fun X o t =>
  Cryptix.CertiAkita.Fp128.Ext.scalar o.pcs.value ≠
    Cryptix.CertiAkita.LinkCombined.mle t (Cryptix.CertiAkita.LinkPath.matrix X o.pcs.root t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.OpeningError

/--
info: def Cryptix.CertiAkita.LinkPath.SampleError : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiAkita.WideAir.Obligations → Cryptix.CertiAkita.LinkWire.Transcript → Prop :=
fun X o t =>
  ∃ a,
    Cryptix.CertiAkita.LinkAxis.axes? t o.air = some a ∧
      ∃ (d : Cryptix.CertiAkita.LinkAxis.Domain t o.air),
        Cryptix.CertiAkita.LinkCombined.Fault d (Cryptix.CertiAkita.LinkPath.matrix X o.pcs.root t)
          (Cryptix.CertiAkita.LinkPath.observed t a)
          (Cryptix.CertiAkita.LinkAxis.mixer t, Cryptix.CertiAkita.LinkCombined.sample t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.SampleError

/--
info: def Cryptix.CertiAkita.LinkPath.Failure : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkDigest.Full → Prop :=
fun X A x b H =>
  ∃ o t c, Cryptix.CertiAkita.LinkPath.verify H A x b = some (o, t, c) ∧ ¬Cryptix.CertiAkita.LinkPath.Correct X o t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Failure

/--
info: def Cryptix.CertiAkita.LinkPath.Residual : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkDigest.Full → Prop :=
fun X A x b H =>
  ∃ o t c,
    Cryptix.CertiAkita.LinkPath.verify H A x b = some (o, t, c) ∧
      (Cryptix.CertiAkita.LinkPath.OpeningError X o t ∨ Cryptix.CertiAkita.LinkPath.SampleError X o t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Residual

/--
info: def Cryptix.CertiAkita.LinkPath.SumError : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkDigest.Full → Prop :=
fun X A x b H =>
  ∃ o t c,
    Cryptix.CertiAkita.LinkPath.verify H A x b = some (o, t, c) ∧
      ∃ a,
        Cryptix.CertiAkita.LinkAxis.axes? t o.air = some a ∧
          Cryptix.CertiAkita.LinkCombined.SumcheckMiss t (Cryptix.CertiAkita.LinkPath.matrix X o.pcs.root t)
            (Cryptix.CertiAkita.LinkPath.weight t a)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.SumError

/--
info: @[reducible] def Cryptix.CertiAkita.LinkPath.Hash : Type :=
Cryptix.CertiAkita.LinkDigest.Space → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Hash

/--
info: def Cryptix.CertiAkita.LinkPath.run : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkCheck.Packet →
        Option
          (Cryptix.CertiAkita.WideAir.Obligations ×
            Cryptix.CertiAkita.LinkWire.Transcript × Cryptix.CertiAkita.Book.Checked) :=
fun H A x b => Cryptix.CertiAkita.LinkPath.verify (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place) A x b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.run

/--
info: @[reducible] def Cryptix.CertiAkita.LinkPath.Policy : Type :=
Cryptix.CertiAkita.LinkDigest.Seed →
  Cryptix.CertiAkita.LinkDigest.Bind → Cryptix.CertiBlake2b.Digest64 → Option Cryptix.CertiAkita.LinkRound.Target
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Policy

/--
info: @[reducible] def Cryptix.CertiAkita.LinkPath.Rows : Type :=
Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkDigest.Row
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Rows

/--
info: def Cryptix.CertiAkita.LinkPath.rows : Cryptix.CertiAkita.LinkDigest.Full →
  Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkDigest.Row :=
fun H d i => H (Sum.inr (((), d), i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.rows

/--
info: def Cryptix.CertiAkita.LinkPath.recover : Cryptix.CertiAkita.LinkPath.Policy →
  Cryptix.CertiAkita.LinkPath.Rows →
    List Cryptix.CertiAkita.LinkDigest.Key →
      Cryptix.CertiBlake2b.Digest64 →
        Option (Cryptix.CertiAkita.LinkRound.Target × Cryptix.CertiAkita.LinkRound.Cursor) :=
fun L get x x_1 =>
  List.brecOn (motive := fun x =>
    Cryptix.CertiBlake2b.Digest64 → Option (Cryptix.CertiAkita.LinkRound.Target × Cryptix.CertiAkita.LinkRound.Cursor))
    x (Cryptix.CertiAkita.LinkPath.recover._f L get) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.recover

/--
info: def Cryptix.CertiAkita.LinkPath.checkRow : Cryptix.CertiAkita.LinkRound.Target →
  Cryptix.CertiAkita.LinkRound.Cursor →
    Cryptix.CertiAkita.LinkDigest.Message → Cryptix.CertiAkita.LinkDigest.Row → Prop :=
fun t s m v => ∃ r, Cryptix.CertiAkita.LinkDigest.read v = some r ∧ Cryptix.CertiAkita.LinkRound.Hit t s m.c0 m.c2 r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.checkRow

/--
info: def Cryptix.CertiAkita.LinkPath.test : Cryptix.CertiAkita.LinkPath.Policy →
  Cryptix.CertiAkita.LinkPath.Rows →
    List Cryptix.CertiAkita.LinkDigest.Key → Cryptix.CertiAkita.LinkDigest.Row → Prop :=
fun L get x x_1 =>
  match x, x_1 with
  | Cryptix.CertiAkita.LinkDigest.Key.step m :: ms, v =>
    ∃ t s,
      Cryptix.CertiAkita.LinkPath.recover L get ms m.prev = some (t, s) ∧ Cryptix.CertiAkita.LinkPath.checkRow t s m v
  | x, x_2 => False
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.test

/--
info: def Cryptix.CertiAkita.LinkPath.event : Cryptix.CertiAkita.LinkPath.Policy →
  Cryptix.CertiAkita.LinkPath.Input → Cryptix.CertiAkita.LinkDigest.Full → ℕ → Prop :=
fun L p H i =>
  Cryptix.CertiAkita.LinkPath.test L (Cryptix.CertiAkita.LinkPath.rows H) (Cryptix.CertiAkita.LinkPath.keys p H (i + 1))
    (Cryptix.CertiAkita.LinkPath.rows H (Cryptix.CertiAkita.LinkPath.state p H (i + 1)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.event

/--
info: @[irreducible] def Cryptix.CertiAkita.LinkPath.density : ℝ :=
32 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.density

/--
info: def Cryptix.CertiAkita.LinkPath.replay : Cryptix.CertiAkita.LinkDigest.Full →
  Cryptix.CertiAkita.WideAir.Obligations →
    Cryptix.CertiAkita.LinkCheck.Packet → Option Cryptix.CertiAkita.LinkWire.Transcript :=
fun H o b => do
  let t ← Cryptix.CertiAkita.LinkGame.replay? H o.pcs.nv b.ctx o.pcs.root b.air b.link
  let a ← Cryptix.CertiAkita.LinkAxis.axes? t o.air
  guard (Cryptix.CertiAkita.LinkKernel.check t a o.pcs.value = true)
  pure t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.replay

/--
info: def Cryptix.CertiAkita.LinkPath.verify : Cryptix.CertiAkita.LinkDigest.Full →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkCheck.Packet →
        Option
          (Cryptix.CertiAkita.WideAir.Obligations ×
            Cryptix.CertiAkita.LinkWire.Transcript × Cryptix.CertiAkita.Book.Checked) :=
fun H A x b => do
  let o ← Cryptix.CertiAkita.LinkCheck.prepareWith A x b.ctx b.pcs b.air
  let t ← Cryptix.CertiAkita.LinkPath.replay H o b
  let c ← Cryptix.CertiAkita.LinkCheck.verifyAt? o.pcs t
  pure (o, t, c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.verify

/--
info: def Cryptix.CertiAkita.LinkPath.pick : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkPath.Input :=
fun A x b =>
  match Cryptix.CertiAkita.LinkCheck.prepareWith A x b.ctx b.pcs b.air with
  | none => Cryptix.CertiAkita.LinkPath.fallback
  | some o => Cryptix.CertiAkita.LinkPath.select b.ctx o.pcs.root b.air b.link
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.pick

/--
info: structure Cryptix.CertiAkita.LinkPath.Accepted (H : Cryptix.CertiAkita.LinkDigest.Full)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (b : Cryptix.CertiAkita.LinkCheck.Packet) (o : Cryptix.CertiAkita.WideAir.Obligations)
  (t : Cryptix.CertiAkita.LinkWire.Transcript) (c : Cryptix.CertiAkita.Book.Checked)
  (a : Cryptix.CertiAkita.LinkAxis.Axes) : Prop
number of parameters: 8
fields:
  Cryptix.CertiAkita.LinkPath.Accepted.prepared : Cryptix.CertiAkita.LinkCheck.Prepared A x b.ctx b.pcs b.air o
  Cryptix.CertiAkita.LinkPath.Accepted.chosen : Cryptix.CertiAkita.LinkPath.pick A x b =
      Cryptix.CertiAkita.LinkPath.select b.ctx o.pcs.root b.air b.link
  Cryptix.CertiAkita.LinkPath.Accepted.parsed : Cryptix.CertiAkita.LinkGame.Receipt H o.pcs.nv b.ctx o.pcs.root b.air
      b.link t
  Cryptix.CertiAkita.LinkPath.Accepted.axes : Cryptix.CertiAkita.LinkAxis.axes? t o.air = some a
  Cryptix.CertiAkita.LinkPath.Accepted.checked : Cryptix.CertiAkita.LinkKernel.check t a o.pcs.value = true
  Cryptix.CertiAkita.LinkPath.Accepted.opening : Cryptix.CertiAkita.LinkCheck.verifyAt? o.pcs t = some c
constructor:
  Cryptix.CertiAkita.LinkPath.Accepted.mk {H : Cryptix.CertiAkita.LinkDigest.Full}
    {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
    {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
    {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
    {a : Cryptix.CertiAkita.LinkAxis.Axes} (prepared : Cryptix.CertiAkita.LinkCheck.Prepared A x b.ctx b.pcs b.air o)
    (chosen : Cryptix.CertiAkita.LinkPath.pick A x b = Cryptix.CertiAkita.LinkPath.select b.ctx o.pcs.root b.air b.link)
    (parsed : Cryptix.CertiAkita.LinkGame.Receipt H o.pcs.nv b.ctx o.pcs.root b.air b.link t)
    (axes : Cryptix.CertiAkita.LinkAxis.axes? t o.air = some a)
    (checked : Cryptix.CertiAkita.LinkKernel.check t a o.pcs.value = true)
    (opening : Cryptix.CertiAkita.LinkCheck.verifyAt? o.pcs t = some c) :
    Cryptix.CertiAkita.LinkPath.Accepted H A x b o t c a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Accepted

/--
info: def Cryptix.CertiAkita.LinkPath.Aligned : Cryptix.CertiAkita.LinkPath.Input →
  Cryptix.CertiAkita.LinkDigest.Full →
    ℕ → List (Array Cryptix.CertiAkita.Fp128.F) → List Cryptix.CertiAkita.Fp128.F → Prop :=
fun p H i bs rs =>
  ∀ (k : ℕ) (b : Array Cryptix.CertiAkita.Fp128.F) (r : Cryptix.CertiAkita.Fp128.F),
    bs[k]? = some b →
      rs[k]? = some r →
        b = #[(p.coeffs (i + k)).1, (p.coeffs (i + k)).2] ∧
          Cryptix.CertiAkita.LinkDigest.read
              (Cryptix.CertiAkita.LinkPath.rows H (Cryptix.CertiAkita.LinkPath.state p H (i + k + 1))) =
            some r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Aligned

/--
info: def Cryptix.CertiAkita.LinkPath.Before : Cryptix.CertiAkita.LinkPath.Policy →
  Cryptix.CertiAkita.LinkPath.Input →
    Cryptix.CertiAkita.LinkDigest.Full →
      ℕ → Cryptix.CertiAkita.LinkRound.Target → Cryptix.CertiAkita.LinkRound.Cursor → Prop :=
fun L p H i t s =>
  Cryptix.CertiAkita.LinkPath.recover L (Cryptix.CertiAkita.LinkPath.rows H) (Cryptix.CertiAkita.LinkPath.keys p H i)
      (Cryptix.CertiAkita.LinkPath.state p H i) =
    some (t, s)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkPath.Before

/--
info: structure Cryptix.CertiAkita.LinkRound.Target : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkRound.Target.n : ℕ
  Cryptix.CertiAkita.LinkRound.Target.initial : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.LinkRound.Target.table : List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K
constructor:
  Cryptix.CertiAkita.LinkRound.Target.mk (n : ℕ) (initial : Cryptix.CertiAkita.Fp128.F)
    (table : List Cryptix.CertiAkita.BookSum.K → Cryptix.CertiAkita.BookSum.K) : Cryptix.CertiAkita.LinkRound.Target
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkRound.Target

/--
info: structure Cryptix.CertiAkita.LinkRound.Cursor : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkRound.Cursor.point : List Cryptix.CertiAkita.BookSum.K
  Cryptix.CertiAkita.LinkRound.Cursor.value : Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.LinkRound.Cursor.mk (point : List Cryptix.CertiAkita.BookSum.K)
    (value : Cryptix.CertiAkita.Fp128.F) : Cryptix.CertiAkita.LinkRound.Cursor
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkRound.Cursor

/--
info: def Cryptix.CertiAkita.LinkRound.beginAt : Cryptix.CertiAkita.LinkRound.Target → Cryptix.CertiAkita.LinkRound.Cursor :=
fun t => { point := [], value := t.initial }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkRound.beginAt

/--
info: def Cryptix.CertiAkita.LinkRound.step : Cryptix.CertiAkita.LinkRound.Cursor →
  Cryptix.CertiAkita.Fp128.F →
    Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.LinkRound.Cursor :=
fun s a b r =>
  { point := s.point ++ [Cryptix.CertiAkita.Fp128.Ext.scalar r],
    value := Cryptix.CertiAkita.BookSum.eval r (Cryptix.CertiAkita.BookSum.standard s.value a [b]) }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkRound.step

/--
info: def Cryptix.CertiAkita.LinkRound.Wrong : Cryptix.CertiAkita.LinkRound.Target →
  Cryptix.CertiAkita.LinkRound.Cursor → ℕ → Prop :=
fun t s remaining =>
  Cryptix.CertiAkita.Fp128.Ext.scalar s.value ≠ Cryptix.CertiAkita.LinkCube.cube t.table remaining s.point
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkRound.Wrong

/--
info: def Cryptix.CertiAkita.LinkRound.Hit : Cryptix.CertiAkita.LinkRound.Target →
  Cryptix.CertiAkita.LinkRound.Cursor →
    Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Cryptix.CertiAkita.Fp128.F → Prop :=
fun t s a b r =>
  Cryptix.CertiAkita.LinkCube.LowDegree t.n t.table ∧
    ∃ j,
      s.point.length + (j + 1) = t.n ∧
        Cryptix.CertiAkita.LinkRound.Wrong t s (j + 1) ∧
          ¬Cryptix.CertiAkita.LinkRound.Wrong t (Cryptix.CertiAkita.LinkRound.step s a b r) j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkRound.Hit

/--
info: Cryptix.CertiAkita.LinkPath.steps_size : ∀ (p : Cryptix.CertiAkita.LinkPath.Input) (i : ℕ),
  List.length (Cryptix.CertiAkita.LinkPath.steps p i) = i + 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.steps_size

/--
info: Cryptix.CertiAkita.LinkPath.layout : ∀ (p : Cryptix.CertiAkita.LinkPath.Input) (i : ℕ),
  Cryptix.CertiAkita.Qrom.Chain.copied Cryptix.CertiAkita.LinkDigest.Key.prev (Cryptix.CertiAkita.LinkPath.steps p i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.layout

/--
info: Cryptix.CertiAkita.LinkPath.path_eq : ∀ (p : Cryptix.CertiAkita.LinkPath.Input) (H : Cryptix.CertiAkita.LinkDigest.Full)
  (j : ℕ),
  Cryptix.CertiAkita.Qrom.Chain.book H (Cryptix.CertiAkita.LinkPath.steps p j) [] p.seed.root =
    (Cryptix.CertiAkita.LinkPath.keys p H j, Cryptix.CertiAkita.LinkPath.state p H j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.path_eq

/--
info: Cryptix.CertiAkita.LinkPath.overlay_keys : ∀ (p : Cryptix.CertiAkita.LinkPath.Input)
  (H : Cryptix.CertiAkita.LinkDigest.Full) (color : Cryptix.CertiAkita.Qrom.Chain.Color)
  (G : Cryptix.CertiAkita.Qrom.Chain.Frozen 15) (j : ℕ),
  Cryptix.CertiAkita.LinkPath.keys p (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) j =
      Cryptix.CertiAkita.LinkPath.keys p H j ∧
    Cryptix.CertiAkita.LinkPath.state p (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) j =
      Cryptix.CertiAkita.LinkPath.state p H j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.overlay_keys

/--
info: Cryptix.CertiAkita.LinkPath.prior_length : ∀ (p : Cryptix.CertiAkita.LinkPath.Input)
  (H : Cryptix.CertiAkita.LinkDigest.Full) (j : ℕ), (Cryptix.CertiAkita.LinkPath.prior p H j).length = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.prior_length

/--
info: Cryptix.CertiAkita.LinkPath.prior_mem : ∀ (p : Cryptix.CertiAkita.LinkPath.Input)
  (H : Cryptix.CertiAkita.LinkDigest.Full) {i j : ℕ},
  i < j → Cryptix.CertiAkita.LinkPath.state p H (i + 1) ∈ Cryptix.CertiAkita.LinkPath.prior p H j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.prior_mem

/--
info: Cryptix.CertiAkita.LinkPath.prior_overlay : ∀ (p : Cryptix.CertiAkita.LinkPath.Input)
  (H : Cryptix.CertiAkita.LinkDigest.Full) (color : Cryptix.CertiAkita.Qrom.Chain.Color)
  (G : Cryptix.CertiAkita.Qrom.Chain.Frozen 15) (j : ℕ),
  Cryptix.CertiAkita.LinkPath.prior p (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) j =
    Cryptix.CertiAkita.LinkPath.prior p H j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.prior_overlay

/--
info: @Cryptix.CertiAkita.LinkPath.sum_bound : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.LinkCheck.Packet) (Q : ℕ)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.FullAddr Cryptix.CertiBlake2b.Digest64 W),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.LinkPath.SumError X A x (bytes w) H) ≤
    Cryptix.CertiAkita.LinkPath.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.sum_bound

/--
info: @Cryptix.CertiAkita.LinkPath.reduction : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.LinkCheck.Packet) (Q : ℕ)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.FullAddr Cryptix.CertiBlake2b.Digest64 W),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.LinkPath.Failure X A x (bytes w) H) ≤
    (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Cryptix.CertiAkita.LinkPath.Residual X A x (bytes w) H) +
      Cryptix.CertiAkita.LinkPath.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.reduction

/--
info: Cryptix.CertiAkita.LinkPath.cost_eq : ∀ (Q : ℕ),
  Q + 36 ≤ 2 ^ 64 → Cryptix.CertiAkita.LinkPath.cost Q = ↑(Q + 36) ^ 2 / 2 ^ 108 + 286720 / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.cost_eq

/--
info: Cryptix.CertiAkita.LinkPath.price_limit : 1 < Cryptix.CertiAkita.LinkPath.cost (2 ^ 64 - 36)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.price_limit

/--
info: @Cryptix.CertiAkita.LinkPath.ambient_sum : ∀ {W : Type} [inst : Fintype W] (Q : ℕ) {D : Type} [inst_1 : Fintype D]
  [inst_2 : DecidableEq D] (e : Cryptix.CertiAkita.LinkDigest.FullAddr ↪ D)
  (C : Cryptix.CertiAkita.Qrom.Prover D Cryptix.CertiBlake2b.Digest64 W)
  (data :
    (Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiBlake2b.Digest64) → Cryptix.CertiAkita.LinkPath.Side W),
  Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q
      (Cryptix.CertiAkita.LinkPath.applySide e Cryptix.CertiAkita.LinkPath.SumError data) ≤
    Cryptix.CertiAkita.LinkPath.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.ambient_sum

/--
info: @Cryptix.CertiAkita.LinkPath.ambient_reduction : ∀ {W : Type} [inst : Fintype W] (Q : ℕ) {D : Type} [inst_1 : Fintype D]
  [inst_2 : DecidableEq D] (e : Cryptix.CertiAkita.LinkDigest.FullAddr ↪ D)
  (C : Cryptix.CertiAkita.Qrom.Prover D Cryptix.CertiBlake2b.Digest64 W)
  (data :
    (Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiBlake2b.Digest64) → Cryptix.CertiAkita.LinkPath.Side W),
  Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q
      (Cryptix.CertiAkita.LinkPath.applySide e Cryptix.CertiAkita.LinkPath.Failure data) ≤
    Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q
        (Cryptix.CertiAkita.LinkPath.applySide e Cryptix.CertiAkita.LinkPath.Residual data) +
      Cryptix.CertiAkita.LinkPath.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.ambient_reduction

/--
info: Cryptix.CertiAkita.LinkPath.recover_step : ∀ (L : Cryptix.CertiAkita.LinkPath.Policy)
  (p : Cryptix.CertiAkita.LinkPath.Input) (H : Cryptix.CertiAkita.LinkDigest.Full)
  (get : Cryptix.CertiAkita.LinkPath.Rows) (j : ℕ),
  Cryptix.CertiAkita.LinkPath.recover L get (Cryptix.CertiAkita.LinkPath.keys p H (j + 1))
      (Cryptix.CertiAkita.LinkPath.state p H (j + 1)) =
    do
    let __x ←
      Cryptix.CertiAkita.LinkPath.recover L get (Cryptix.CertiAkita.LinkPath.keys p H j)
          (Cryptix.CertiAkita.LinkPath.state p H j)
    match __x with
      | (t, s) => do
        let r ← Cryptix.CertiAkita.LinkDigest.read (get (Cryptix.CertiAkita.LinkPath.state p H (j + 1)))
        pure (t, Cryptix.CertiAkita.LinkRound.step s (p.coeffs j).1 (p.coeffs j).2 r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.recover_step

/--
info: @Cryptix.CertiAkita.LinkPath.recover_frozen : ∀ {p : Cryptix.CertiAkita.LinkPath.Input}
  {color : Cryptix.CertiAkita.Qrom.Chain.Color} {j : ℕ} (L : Cryptix.CertiAkita.LinkPath.Policy)
  (H : Cryptix.CertiAkita.LinkDigest.Full) (G : Cryptix.CertiAkita.Qrom.Chain.Frozen 15),
  (∀ d ∈ Cryptix.CertiAkita.LinkPath.prior p H j, color d ≠ 0) →
    Cryptix.CertiAkita.LinkPath.recover L
        (Cryptix.CertiAkita.LinkPath.rows (Cryptix.CertiAkita.Qrom.Chain.overlay color H G))
        (Cryptix.CertiAkita.LinkPath.keys p H j) (Cryptix.CertiAkita.LinkPath.state p H j) =
      Cryptix.CertiAkita.LinkPath.recover L (Cryptix.CertiAkita.LinkPath.frozen G)
        (Cryptix.CertiAkita.LinkPath.keys p H j) (Cryptix.CertiAkita.LinkPath.state p H j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.recover_frozen

/--
info: Cryptix.CertiAkita.LinkPath.event_iff : ∀ (L : Cryptix.CertiAkita.LinkPath.Policy)
  (p : Cryptix.CertiAkita.LinkPath.Input) (H : Cryptix.CertiAkita.LinkDigest.Full) (j : ℕ),
  Cryptix.CertiAkita.LinkPath.event L p H j ↔
    ∃ t s,
      Cryptix.CertiAkita.LinkPath.recover L (Cryptix.CertiAkita.LinkPath.rows H)
            (Cryptix.CertiAkita.LinkPath.keys p H j) (Cryptix.CertiAkita.LinkPath.state p H j) =
          some (t, s) ∧
        Cryptix.CertiAkita.LinkPath.checkRow t s
          (Cryptix.CertiAkita.LinkPath.message p j (Cryptix.CertiAkita.LinkPath.state p H j))
          (Cryptix.CertiAkita.LinkPath.rows H (Cryptix.CertiAkita.LinkPath.state p H (j + 1)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.event_iff

/--
info: @Cryptix.CertiAkita.LinkPath.separated : ∀ {L : Cryptix.CertiAkita.LinkPath.Policy}
  {p : Cryptix.CertiAkita.LinkPath.Input} {H : Cryptix.CertiAkita.LinkDigest.Full}
  {color : Cryptix.CertiAkita.Qrom.Chain.Color} {G : Cryptix.CertiAkita.Qrom.Chain.Frozen 15} {j : ℕ}
  {D : Cryptix.CertiAkita.LinkPath.Database},
  j < 32 →
    Cryptix.CertiAkita.LinkPath.event L p (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) j →
      Cryptix.CertiAkita.LinkPath.Good p (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) j color →
        Cryptix.CertiAkita.LinkPath.Recorded p H (j + 1) D →
          ¬Cryptix.CertiAkita.Qrom.Linked.clash Cryptix.CertiAkita.Qrom.Chain.level D →
            Cryptix.CertiAkita.LinkPath.test L (Cryptix.CertiAkita.LinkPath.frozen G)
              (Cryptix.CertiAkita.LinkPath.keys p H (j + 1))
              (Cryptix.CertiAkita.LinkPath.rows H (Cryptix.CertiAkita.LinkPath.state p H (j + 1)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.separated

/--
info: @Cryptix.CertiAkita.LinkPath.Recorded.uncons : ∀ {p : Cryptix.CertiAkita.LinkPath.Input}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {j : ℕ} {D : Cryptix.CertiAkita.LinkPath.Database},
  Cryptix.CertiAkita.LinkPath.Recorded p H (j + 1) D →
    (∃ x,
        D (Sum.inl (Cryptix.CertiAkita.LinkPath.advance p j (Cryptix.CertiAkita.LinkPath.state p H j))) = some x ∧
          x 0 = Cryptix.CertiAkita.LinkPath.state p H (j + 1)) ∧
      Cryptix.CertiAkita.LinkPath.Recorded p H j D
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.Recorded.uncons

/--
info: @Cryptix.CertiAkita.LinkPath.Recorded.take : ∀ {p : Cryptix.CertiAkita.LinkPath.Input}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {i j : ℕ} {D : Cryptix.CertiAkita.LinkPath.Database},
  Cryptix.CertiAkita.LinkPath.Recorded p H j D → i ≤ j → Cryptix.CertiAkita.LinkPath.Recorded p H i D
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.Recorded.take

/--
info: @Cryptix.CertiAkita.LinkPath.Recorded.fresh : ∀ {p : Cryptix.CertiAkita.LinkPath.Input}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {j : ℕ} {D : Cryptix.CertiAkita.LinkPath.Database},
  Cryptix.CertiAkita.LinkPath.Recorded p H (j + 1) D →
    j < 32 →
      ¬Cryptix.CertiAkita.Qrom.Linked.clash Cryptix.CertiAkita.Qrom.Chain.level D →
        Cryptix.CertiAkita.LinkPath.state p H (j + 1) ∉ Cryptix.CertiAkita.LinkPath.prior p H j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.Recorded.fresh

/--
info: Cryptix.CertiAkita.LinkPath.good_plenty : ∀ (p : Cryptix.CertiAkita.LinkPath.Input)
  (H : Cryptix.CertiAkita.LinkDigest.Full),
  ∀ j < 32, Cryptix.CertiAkita.Qrom.Chain.Plenty (Cryptix.CertiAkita.LinkPath.Good p H j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.good_plenty

/--
info: @Cryptix.CertiAkita.LinkPath.enters : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {L : Cryptix.CertiAkita.LinkPath.Policy}
  {X Y : Cryptix.CertiAkita.LinkCombined.Matrix t}
  {h : Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins},
  Cryptix.CertiAkita.LinkPath.Agrees h L X Y →
    Cryptix.CertiAkita.LinkPath.Before L (Cryptix.CertiAkita.LinkPath.chosen h) H 0
      (Cryptix.CertiAkita.LinkPath.target t X Y)
      (Cryptix.CertiAkita.LinkRound.beginAt (Cryptix.CertiAkita.LinkPath.target t X Y))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.enters

/--
info: @Cryptix.CertiAkita.LinkPath.marked : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {L : Cryptix.CertiAkita.LinkPath.Policy}
  {X Y : Cryptix.CertiAkita.LinkCombined.Matrix t}
  (h : Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins),
  Cryptix.CertiAkita.LinkPath.Agrees h L X Y →
    Cryptix.CertiAkita.LinkCombined.SumcheckMiss t X Y →
      Cryptix.CertiAkita.LinkPath.Marked L (Cryptix.CertiAkita.LinkPath.select ctx root air wire) H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.marked

/--
info: @Cryptix.CertiAkita.LinkPath.select_eq : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} (h : Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins),
  Cryptix.CertiAkita.LinkPath.select ctx root air wire = Cryptix.CertiAkita.LinkPath.chosen h
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.select_eq

/--
info: @Cryptix.CertiAkita.LinkPath.chosen_seed : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} (h : Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins),
  Cryptix.CertiAkita.LinkPath.seedHash (Cryptix.CertiAkita.LinkPath.chosen h) H =
    Cryptix.CertiAkita.LinkDigest.toDigest t.seed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.chosen_seed

/--
info: @Cryptix.CertiAkita.LinkPath.chosen_state : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} (h : Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins)
  (i : ℕ),
  Cryptix.CertiAkita.LinkPath.state (Cryptix.CertiAkita.LinkPath.chosen h) H i =
    Cryptix.CertiAkita.LinkGame.stateAt H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.chosen_state

/--
info: @Cryptix.CertiAkita.LinkPath.aligned : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} (h : Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins),
  Cryptix.CertiAkita.LinkPath.Aligned (Cryptix.CertiAkita.LinkPath.chosen h) H 0 t.bodies.toList t.point.toList
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.aligned

/--
info: @Cryptix.CertiAkita.LinkPath.request : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations},
  Cryptix.CertiAkita.LinkCheck.Prepared A x b.ctx b.pcs b.air o →
    Cryptix.CertiAkita.WideAir.requestWith A x (b.ctx.extract 16 280) o.pcs.root b.air = some o.air
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.request

/--
info: Cryptix.CertiAkita.LinkPath.truncate_axes : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiAkita.WideAir.Obligations),
  Cryptix.CertiAkita.LinkAxis.axes? (Cryptix.CertiAkita.LinkHeader.truncate t) o.air =
    Cryptix.CertiAkita.LinkAxis.axes? t o.air
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.truncate_axes

/--
info: Cryptix.CertiAkita.LinkPath.truncate_pair : ∀ (X : Cryptix.CertiAkita.LinkPath.Source)
  (root : Cryptix.CertiFRI.P3.Digest64) (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (a : Cryptix.CertiAkita.LinkAxis.Axes),
  Cryptix.CertiAkita.LinkPath.pair X root (Cryptix.CertiAkita.LinkHeader.truncate t) a =
    Cryptix.CertiAkita.LinkPath.pair X root t a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.truncate_pair

/--
info: @Cryptix.CertiAkita.LinkPath.agrees : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.LinkCheck.Packet}
  {o : Cryptix.CertiAkita.WideAir.Obligations} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} (X : Cryptix.CertiAkita.LinkPath.Source),
  Cryptix.CertiAkita.LinkCheck.Prepared A x b.ctx b.pcs b.air o →
    ∀ (h : Cryptix.CertiAkita.LinkGame.Receipt H o.pcs.nv b.ctx o.pcs.root b.air b.link t),
      Cryptix.CertiAkita.LinkAxis.axes? t o.air = some a →
        Cryptix.CertiAkita.LinkPath.Agrees h (Cryptix.CertiAkita.LinkPath.policy X A x)
          (Cryptix.CertiAkita.LinkPath.matrix X o.pcs.root t) (Cryptix.CertiAkita.LinkPath.weight t a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.agrees

/--
info: @Cryptix.CertiAkita.LinkPath.marks : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.LinkCheck.Packet}
  {o : Cryptix.CertiAkita.WideAir.Obligations} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} (X : Cryptix.CertiAkita.LinkPath.Source),
  Cryptix.CertiAkita.LinkCheck.Prepared A x b.ctx b.pcs b.air o →
    Cryptix.CertiAkita.LinkGame.Receipt H o.pcs.nv b.ctx o.pcs.root b.air b.link t →
      Cryptix.CertiAkita.LinkAxis.axes? t o.air = some a →
        Cryptix.CertiAkita.LinkCombined.SumcheckMiss t (Cryptix.CertiAkita.LinkPath.matrix X o.pcs.root t)
            (Cryptix.CertiAkita.LinkPath.weight t a) →
          Cryptix.CertiAkita.LinkPath.Marked (Cryptix.CertiAkita.LinkPath.policy X A x)
            (Cryptix.CertiAkita.LinkPath.select b.ctx o.pcs.root b.air b.link) H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.marks

/--
info: @Cryptix.CertiAkita.LinkPath.fixed_price : ∀ {W : Type} [inst : Fintype W] (L : Cryptix.CertiAkita.LinkPath.Policy)
  (select : W → Cryptix.CertiAkita.LinkPath.Input)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.FullAddr Cryptix.CertiBlake2b.Digest64 W) (Q i : ℕ),
  i < 32 →
    ∀ (color : Cryptix.CertiAkita.Qrom.Chain.Color) (G : Cryptix.CertiAkita.Qrom.Chain.Frozen 15),
      (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          Cryptix.CertiAkita.LinkPath.event L (select w) (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) i ∧
            Cryptix.CertiAkita.LinkPath.Good (select w) (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) i color) ≤
        Cryptix.CertiAkita.Qrom.Chain.price Q (i + 1 + 2 + 1) Cryptix.CertiAkita.LinkPath.density
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.fixed_price

/--
info: @Cryptix.CertiAkita.LinkPath.round_bound : ∀ {W : Type} [inst : Fintype W] (L : Cryptix.CertiAkita.LinkPath.Policy)
  (select : W → Cryptix.CertiAkita.LinkPath.Input)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.FullAddr Cryptix.CertiBlake2b.Digest64 W) (Q i : ℕ),
  i < 32 →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Cryptix.CertiAkita.LinkPath.event L (select w) H i) ≤
      Cryptix.CertiAkita.LinkPath.roundCost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.round_bound

/--
info: @Cryptix.CertiAkita.LinkPath.marked_bound : ∀ {W : Type} [inst : Fintype W] (L : Cryptix.CertiAkita.LinkPath.Policy)
  (select : W → Cryptix.CertiAkita.LinkPath.Input)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.FullAddr Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.LinkPath.Marked L (select w) H) ≤
    Cryptix.CertiAkita.LinkPath.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.marked_bound

/--
info: Cryptix.CertiAkita.LinkPath.observed_matches : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (a : Cryptix.CertiAkita.LinkAxis.Axes),
  Cryptix.CertiAkita.LinkCombined.Matches t a
    (Cryptix.CertiAkita.LinkPath.observed t a (Cryptix.CertiAkita.LinkAxis.mixer t))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.observed_matches

/--
info: @Cryptix.CertiAkita.LinkPath.split_failure : ∀ {X : Cryptix.CertiAkita.LinkPath.Source}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.LinkCheck.Packet},
  Cryptix.CertiAkita.LinkPath.Failure X A x b H →
    Cryptix.CertiAkita.LinkPath.Residual X A x b H ∨ Cryptix.CertiAkita.LinkPath.SumError X A x b H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.split_failure

/--
info: @Cryptix.CertiAkita.LinkPath.sum_marked : ∀ {X : Cryptix.CertiAkita.LinkPath.Source}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.LinkCheck.Packet},
  Cryptix.CertiAkita.LinkPath.SumError X A x b H →
    Cryptix.CertiAkita.LinkPath.Marked (Cryptix.CertiAkita.LinkPath.policy X A x)
      (Cryptix.CertiAkita.LinkPath.pick A x b) H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.sum_marked

/--
info: Cryptix.CertiAkita.LinkPath.run_blake : ∀ (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (b : Cryptix.CertiAkita.LinkCheck.Packet),
  Cryptix.CertiAkita.LinkPath.run Cryptix.CertiAkita.LinkDigest.blake A x b = b.run A x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.run_blake

/--
info: @Cryptix.CertiAkita.LinkPath.price_sum : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.LinkCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.LinkPath.SumError X A x (bytes w) (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place)) ≤
    Cryptix.CertiAkita.LinkPath.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.price_sum

/--
info: @Cryptix.CertiAkita.LinkPath.price_columns : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.LinkCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.LinkPath.Failure X A x (bytes w) (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place)) ≤
    (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Cryptix.CertiAkita.LinkPath.Residual X A x (bytes w) (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place)) +
      Cryptix.CertiAkita.LinkPath.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.price_columns

/--
info: @Cryptix.CertiAkita.LinkPath.price_columns_explicit : ∀ {W : Type} [inst : Fintype W]
  (X : Cryptix.CertiAkita.LinkPath.Source) (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (bytes : W → Cryptix.CertiAkita.LinkCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Q + 36 ≤ 2 ^ 64 →
    (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Cryptix.CertiAkita.LinkPath.Failure X A x (bytes w) (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place)) ≤
      (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          Cryptix.CertiAkita.LinkPath.Residual X A x (bytes w) (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place)) +
        (↑(Q + 36) ^ 2 / 2 ^ 108 + 286720 / 2 ^ 512)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.price_columns_explicit

/--
info: Cryptix.CertiAkita.LinkPath.density_pos : 0 < Cryptix.CertiAkita.LinkPath.density
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.density_pos

/--
info: Cryptix.CertiAkita.LinkPath.checkRow_rate : ∀ (t : Cryptix.CertiAkita.LinkRound.Target)
  (s : Cryptix.CertiAkita.LinkRound.Cursor) (m : Cryptix.CertiAkita.LinkDigest.Message),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkPath.checkRow t s m) Cryptix.CertiAkita.LinkPath.density
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.checkRow_rate

/--
info: Cryptix.CertiAkita.LinkPath.test_rate : ∀ (L : Cryptix.CertiAkita.LinkPath.Policy)
  (get : Cryptix.CertiAkita.LinkPath.Rows) (ms : List Cryptix.CertiAkita.LinkDigest.Key),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkPath.test L get ms) Cryptix.CertiAkita.LinkPath.density
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.test_rate

/--
info: Cryptix.CertiAkita.LinkPath.replay_eq : ∀ (o : Cryptix.CertiAkita.WideAir.Obligations)
  (b : Cryptix.CertiAkita.LinkCheck.Packet),
  b.air.size ≤ 2 ^ 20 →
    Cryptix.CertiAkita.LinkPath.replay Cryptix.CertiAkita.LinkDigest.fullHash o b =
      Cryptix.CertiAkita.LinkCheck.link? o b.ctx b.air b.link
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.replay_eq

/--
info: Cryptix.CertiAkita.LinkPath.concrete : ∀ (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (b : Cryptix.CertiAkita.LinkCheck.Packet),
  Cryptix.CertiAkita.LinkPath.verify Cryptix.CertiAkita.LinkDigest.fullHash A x b = b.run A x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.concrete

/--
info: @Cryptix.CertiAkita.LinkPath.accepted : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked},
  Cryptix.CertiAkita.LinkPath.verify H A x b = some (o, t, c) →
    ∃ a, Cryptix.CertiAkita.LinkPath.Accepted H A x b o t c a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.accepted

/--
info: @Cryptix.CertiAkita.LinkPath.Aligned.tail : ∀ {p : Cryptix.CertiAkita.LinkPath.Input}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {i : ℕ} {bs : List (Array Cryptix.CertiAkita.Fp128.F)}
  {rs : List Cryptix.CertiAkita.Fp128.F} {b : Array Cryptix.CertiAkita.Fp128.F} {r : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkPath.Aligned p H i (b :: bs) (r :: rs) → Cryptix.CertiAkita.LinkPath.Aligned p H (i + 1) bs rs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.Aligned.tail

/--
info: @Cryptix.CertiAkita.LinkPath.Before.advance : ∀ {L : Cryptix.CertiAkita.LinkPath.Policy}
  {p : Cryptix.CertiAkita.LinkPath.Input} {H : Cryptix.CertiAkita.LinkDigest.Full}
  {t : Cryptix.CertiAkita.LinkRound.Target} {s : Cryptix.CertiAkita.LinkRound.Cursor} {i : ℕ}
  {r : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkPath.Before L p H i t s →
    Cryptix.CertiAkita.LinkDigest.read
          (Cryptix.CertiAkita.LinkPath.rows H (Cryptix.CertiAkita.LinkPath.state p H (i + 1))) =
        some r →
      Cryptix.CertiAkita.LinkPath.Before L p H (i + 1) t
        (Cryptix.CertiAkita.LinkRound.step s (p.coeffs i).1 (p.coeffs i).2 r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.Before.advance

/--
info: @Cryptix.CertiAkita.LinkPath.found : ∀ {L : Cryptix.CertiAkita.LinkPath.Policy} {p : Cryptix.CertiAkita.LinkPath.Input}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {t : Cryptix.CertiAkita.LinkRound.Target}
  {s : Cryptix.CertiAkita.LinkRound.Cursor} {i n : ℕ} {bs : List (Array Cryptix.CertiAkita.Fp128.F)}
  {rs : List Cryptix.CertiAkita.Fp128.F} {last : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkCube.LowDegree t.n t.table →
    t.n ≤ 32 →
      Cryptix.CertiAkita.BookSum.History 2 s.value (List.replicate n none) bs rs last →
        Cryptix.CertiAkita.LinkPath.Aligned p H i bs rs →
          Cryptix.CertiAkita.LinkPath.Before L p H i t s →
            s.point.length = i →
              i + n = t.n →
                Cryptix.CertiAkita.LinkRound.Wrong t s n →
                  Cryptix.CertiAkita.Fp128.Ext.scalar last =
                      t.table (s.point ++ List.map Cryptix.CertiAkita.Fp128.Ext.scalar rs) →
                    Cryptix.CertiAkita.LinkPath.Marked L p H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.found

/--
info: @Cryptix.CertiAkita.LinkPath.starting : ∀ {L : Cryptix.CertiAkita.LinkPath.Policy}
  {p : Cryptix.CertiAkita.LinkPath.Input} {H : Cryptix.CertiAkita.LinkDigest.Full}
  {t : Cryptix.CertiAkita.LinkRound.Target},
  L p.seed { seed := Cryptix.CertiAkita.LinkPath.seedHash p H, reports := p.reports, size := p.size }
        (Cryptix.CertiAkita.LinkPath.state p H 0) =
      some t →
    Cryptix.CertiAkita.LinkPath.Before L p H 0 t (Cryptix.CertiAkita.LinkRound.beginAt t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkPath.starting

/--
info: Cryptix.CertiAkita.LinkRound.ends : ∀ (s : Cryptix.CertiAkita.LinkRound.Cursor) (a b : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.BookSum.endpoints none
      (Cryptix.CertiAkita.BookSum.polynomial (Cryptix.CertiAkita.BookSum.standard s.value a [b])) =
    Cryptix.CertiAkita.Fp128.Ext.scalar s.value
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkRound.ends

/--
info: Cryptix.CertiAkita.LinkRound.hit_roots : ∀ (t : Cryptix.CertiAkita.LinkRound.Target)
  (s : Cryptix.CertiAkita.LinkRound.Cursor) (a b : Cryptix.CertiAkita.Fp128.F),
  ∃ z, z.card ≤ 2 ∧ ∀ (r : Cryptix.CertiAkita.Fp128.F), Cryptix.CertiAkita.LinkRound.Hit t s a b r → r ∈ z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkRound.hit_roots

/--
info: 'Cryptix.CertiAkita.LinkPath.steps_size' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.steps_size

/--
info: 'Cryptix.CertiAkita.LinkPath.layout' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.layout

/--
info: 'Cryptix.CertiAkita.LinkPath.path_eq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.path_eq

/--
info: 'Cryptix.CertiAkita.LinkPath.overlay_keys' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.overlay_keys

/--
info: 'Cryptix.CertiAkita.LinkPath.prior_length' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.prior_length

/--
info: 'Cryptix.CertiAkita.LinkPath.prior_mem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.prior_mem

/--
info: 'Cryptix.CertiAkita.LinkPath.prior_overlay' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.prior_overlay

/--
info: 'Cryptix.CertiAkita.LinkPath.sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.sum_bound

/--
info: 'Cryptix.CertiAkita.LinkPath.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.reduction

/--
info: 'Cryptix.CertiAkita.LinkPath.cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.cost_eq

/--
info: 'Cryptix.CertiAkita.LinkPath.price_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.price_limit

/--
info: 'Cryptix.CertiAkita.LinkPath.ambient_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.ambient_sum

/--
info: 'Cryptix.CertiAkita.LinkPath.ambient_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.ambient_reduction

/--
info: 'Cryptix.CertiAkita.LinkPath.recover_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.recover_step

/--
info: 'Cryptix.CertiAkita.LinkPath.recover_frozen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.recover_frozen

/--
info: 'Cryptix.CertiAkita.LinkPath.event_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.event_iff

/--
info: 'Cryptix.CertiAkita.LinkPath.separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.separated

/--
info: 'Cryptix.CertiAkita.LinkPath.Recorded.uncons' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.Recorded.uncons

/--
info: 'Cryptix.CertiAkita.LinkPath.Recorded.take' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.Recorded.take

/--
info: 'Cryptix.CertiAkita.LinkPath.Recorded.fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.Recorded.fresh

/--
info: 'Cryptix.CertiAkita.LinkPath.good_plenty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.good_plenty

/--
info: 'Cryptix.CertiAkita.LinkPath.enters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.enters

/--
info: 'Cryptix.CertiAkita.LinkPath.marked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.marked

/--
info: 'Cryptix.CertiAkita.LinkPath.select_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.select_eq

/--
info: 'Cryptix.CertiAkita.LinkPath.chosen_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.chosen_seed

/--
info: 'Cryptix.CertiAkita.LinkPath.chosen_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.chosen_state

/--
info: 'Cryptix.CertiAkita.LinkPath.aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.aligned

/--
info: 'Cryptix.CertiAkita.LinkPath.request' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.request

/--
info: 'Cryptix.CertiAkita.LinkPath.truncate_axes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.truncate_axes

/--
info: 'Cryptix.CertiAkita.LinkPath.truncate_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.truncate_pair

/--
info: 'Cryptix.CertiAkita.LinkPath.agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.agrees

/--
info: 'Cryptix.CertiAkita.LinkPath.marks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.marks

/--
info: 'Cryptix.CertiAkita.LinkPath.fixed_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.fixed_price

/--
info: 'Cryptix.CertiAkita.LinkPath.round_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.round_bound

/--
info: 'Cryptix.CertiAkita.LinkPath.marked_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.marked_bound

/--
info: 'Cryptix.CertiAkita.LinkPath.observed_matches' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.observed_matches

/--
info: 'Cryptix.CertiAkita.LinkPath.split_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.split_failure

/--
info: 'Cryptix.CertiAkita.LinkPath.sum_marked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.sum_marked

/--
info: 'Cryptix.CertiAkita.LinkPath.run_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.run_blake

/--
info: 'Cryptix.CertiAkita.LinkPath.price_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.price_sum

/--
info: 'Cryptix.CertiAkita.LinkPath.price_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.price_columns

/--
info: 'Cryptix.CertiAkita.LinkPath.price_columns_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.price_columns_explicit

/--
info: 'Cryptix.CertiAkita.LinkPath.density_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.density_pos

/--
info: 'Cryptix.CertiAkita.LinkPath.checkRow_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.checkRow_rate

/--
info: 'Cryptix.CertiAkita.LinkPath.test_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.test_rate

/--
info: 'Cryptix.CertiAkita.LinkPath.replay_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.replay_eq

/--
info: 'Cryptix.CertiAkita.LinkPath.concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.concrete

/--
info: 'Cryptix.CertiAkita.LinkPath.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.accepted

/--
info: 'Cryptix.CertiAkita.LinkPath.Aligned.tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.Aligned.tail

/--
info: 'Cryptix.CertiAkita.LinkPath.Before.advance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.Before.advance

/--
info: 'Cryptix.CertiAkita.LinkPath.found' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.found

/--
info: 'Cryptix.CertiAkita.LinkPath.starting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkPath.starting

/--
info: 'Cryptix.CertiAkita.LinkRound.ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkRound.ends

/--
info: 'Cryptix.CertiAkita.LinkRound.hit_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkRound.hit_roots
