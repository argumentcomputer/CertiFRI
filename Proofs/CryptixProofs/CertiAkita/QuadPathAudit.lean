import CryptixProofs.CertiAkita.QuadSecurity
import CryptixProofs.CertiAkita.QuadWidths

/-! Shared digest labels, masked quadratic rounds and prefix recovery. -/

set_option pp.proofs true
attribute [local irreducible] Cryptix.CertiAkita.QuadPath.density Cryptix.CertiAkita.QuadPath.cost

/--
info: def Cryptix.CertiAkita.QuadPath.frozen : Cryptix.CertiAkita.Qrom.Chain.Frozen 0 → Cryptix.CertiAkita.QuadPath.Rows :=
fun G d i => G (d, i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.frozen

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPath.Full : Type :=
Cryptix.CertiAkita.Qrom.Chain.Oracle Cryptix.CertiAkita.QuadPath.Key 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Full

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPath.Row : Type :=
Cryptix.CertiAkita.Qrom.Chain.Row 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Row

/--
info: structure Cryptix.CertiAkita.QuadPath.Input : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadPath.Input.seed : Cryptix.CertiAkita.LinkDigest.Seed
  Cryptix.CertiAkita.QuadPath.Input.reports : ByteArray
  Cryptix.CertiAkita.QuadPath.Input.size : self.reports.size = 17908
  Cryptix.CertiAkita.QuadPath.Input.bodies : ℕ → { b // b.size = 68 }
constructor:
  Cryptix.CertiAkita.QuadPath.Input.mk (seed : Cryptix.CertiAkita.LinkDigest.Seed) (reports : ByteArray)
    (size : reports.size = 17908) (bodies : ℕ → { b // b.size = 68 }) : Cryptix.CertiAkita.QuadPath.Input
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Input

/--
info: def Cryptix.CertiAkita.QuadPath.beginKey : Cryptix.CertiAkita.QuadPath.Input →
  Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.QuadPath.Key :=
fun p d =>
  Cryptix.CertiAkita.QuadPath.Key.start
    (have __src := p.seed;
    { ctx := __src.ctx, root := d, air := __src.air, nonce := __src.nonce, ctxSize := __src.ctxSize,
      airBound := __src.airBound })
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.beginKey

/--
info: def Cryptix.CertiAkita.QuadPath.binding : Cryptix.CertiAkita.QuadPath.Input →
  Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.QuadPath.Key :=
fun p d => Cryptix.CertiAkita.QuadPath.Key.bind { seed := d, reports := p.reports, size := p.size }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.binding

/--
info: def Cryptix.CertiAkita.QuadPath.message : Cryptix.CertiAkita.QuadPath.Input →
  ℕ → Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.QuadPath.Message :=
fun p i d =>
  { prev := d, index := Fin.ofNat 32 i, body := ↑(p.bodies i),
    size := Cryptix.CertiAkita.QuadPath.message._proof_2 p i }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.message

/--
info: def Cryptix.CertiAkita.QuadPath.advance : Cryptix.CertiAkita.QuadPath.Input →
  ℕ → Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.QuadPath.Key :=
fun p i d => Cryptix.CertiAkita.QuadPath.Key.step (Cryptix.CertiAkita.QuadPath.message p i d)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.advance

/--
info: def Cryptix.CertiAkita.QuadPath.steps : Cryptix.CertiAkita.QuadPath.Input →
  ℕ → Cryptix.CertiAkita.Qrom.Chain.Steps Cryptix.CertiAkita.QuadPath.Key :=
fun p x => Nat.brecOn x (Cryptix.CertiAkita.QuadPath.steps._f p)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.steps

/--
info: def Cryptix.CertiAkita.QuadPath.seedHash : Cryptix.CertiAkita.QuadPath.Input →
  Cryptix.CertiAkita.QuadPath.Full → Cryptix.CertiBlake2b.Digest64 :=
fun p H => H (Sum.inl (Cryptix.CertiAkita.QuadPath.Key.start p.seed))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.seedHash

/--
info: def Cryptix.CertiAkita.QuadPath.state : Cryptix.CertiAkita.QuadPath.Input →
  Cryptix.CertiAkita.QuadPath.Full → ℕ → Cryptix.CertiBlake2b.Digest64 :=
fun p H x => Nat.brecOn x (Cryptix.CertiAkita.QuadPath.state._f p H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.state

/--
info: def Cryptix.CertiAkita.QuadPath.keys : Cryptix.CertiAkita.QuadPath.Input →
  Cryptix.CertiAkita.QuadPath.Full → ℕ → List Cryptix.CertiAkita.QuadPath.Key :=
fun p H x => Nat.brecOn x (Cryptix.CertiAkita.QuadPath.keys._f p H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.keys

/--
info: def Cryptix.CertiAkita.QuadPath.prior : Cryptix.CertiAkita.QuadPath.Input →
  Cryptix.CertiAkita.QuadPath.Full → ℕ → List Cryptix.CertiBlake2b.Digest64 :=
fun p H j => List.map (fun i => Cryptix.CertiAkita.QuadPath.state p H (i + 1)) (List.range j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.prior

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPath.Database : Type :=
Cryptix.CertiAkita.Qrom.Chain.DB Cryptix.CertiAkita.QuadPath.Key 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Database

/--
info: def Cryptix.CertiAkita.QuadPath.Recorded : Cryptix.CertiAkita.QuadPath.Input →
  Cryptix.CertiAkita.QuadPath.Full → ℕ → Cryptix.CertiAkita.QuadPath.Database → Prop :=
fun p H j D =>
  Cryptix.CertiAkita.Qrom.Chain.path Cryptix.CertiAkita.QuadPath.Key.prev D (Cryptix.CertiAkita.QuadPath.keys p H j)
    (Cryptix.CertiAkita.QuadPath.state p H j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Recorded

/--
info: def Cryptix.CertiAkita.QuadPath.Good : Cryptix.CertiAkita.QuadPath.Input →
  Cryptix.CertiAkita.QuadPath.Full → ℕ → Cryptix.CertiAkita.Qrom.Chain.Color → Prop :=
fun p H j color =>
  Cryptix.CertiAkita.QuadPath.state p H (j + 1) ∉ Cryptix.CertiAkita.QuadPath.prior p H j →
    Cryptix.CertiAkita.Qrom.Chain.separates (Cryptix.CertiAkita.QuadPath.prior p H j)
      (Cryptix.CertiAkita.QuadPath.state p H (j + 1)) color
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Good

/--
info: structure Cryptix.CertiAkita.QuadPath.Live (L : Cryptix.CertiAkita.QuadPath.Policy)
  (p : Cryptix.CertiAkita.QuadPath.Input) (G : Cryptix.CertiAkita.QuadPath.Full)
  (t : Cryptix.CertiAkita.QuadRound.Target) (j : ℕ) (u : Cryptix.CertiAkita.QuadWire.Progress) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.QuadPath.Live.digest : Cryptix.CertiAkita.QuadPath.state p G j =
      Cryptix.CertiAkita.LinkDigest.toDigest u.state
  Cryptix.CertiAkita.QuadPath.Live.seen : Cryptix.CertiAkita.QuadPath.Before L p G j t
      (Cryptix.CertiAkita.QuadPath.cursor u)
  Cryptix.CertiAkita.QuadPath.Live.length : (Cryptix.CertiAkita.QuadPath.cursor u).point.length = j
  Cryptix.CertiAkita.QuadPath.Live.wrong : Cryptix.CertiAkita.QuadRound.Wrong t (Cryptix.CertiAkita.QuadPath.cursor u)
      (t.n - j)
constructor:
  Cryptix.CertiAkita.QuadPath.Live.mk {L : Cryptix.CertiAkita.QuadPath.Policy} {p : Cryptix.CertiAkita.QuadPath.Input}
    {G : Cryptix.CertiAkita.QuadPath.Full} {t : Cryptix.CertiAkita.QuadRound.Target} {j : ℕ}
    {u : Cryptix.CertiAkita.QuadWire.Progress}
    (digest : Cryptix.CertiAkita.QuadPath.state p G j = Cryptix.CertiAkita.LinkDigest.toDigest u.state)
    (seen : Cryptix.CertiAkita.QuadPath.Before L p G j t (Cryptix.CertiAkita.QuadPath.cursor u))
    (length : (Cryptix.CertiAkita.QuadPath.cursor u).point.length = j)
    (wrong : Cryptix.CertiAkita.QuadRound.Wrong t (Cryptix.CertiAkita.QuadPath.cursor u) (t.n - j)) :
    Cryptix.CertiAkita.QuadPath.Live L p G t j u
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Live

/--
info: def Cryptix.CertiAkita.QuadPath.slice : ByteArray → ℕ → ByteArray :=
fun wire j => wire.extract (Cryptix.CertiAkita.QuadWire.offset j) (Cryptix.CertiAkita.QuadWire.offset (j + 1))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.slice

/--
info: def Cryptix.CertiAkita.QuadPath.body : ByteArray → ℕ → { b // b.size = 68 } :=
fun wire j =>
  if h : (Cryptix.CertiAkita.QuadPath.slice wire j).size = 68 then ⟨Cryptix.CertiAkita.QuadPath.slice wire j, h⟩
  else ⟨{ data := Array.replicate 68 0 }, Cryptix.CertiAkita.QuadPath.body._proof_1⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.body

/--
info: def Cryptix.CertiAkita.QuadPath.fallback : Cryptix.CertiAkita.QuadPath.Input :=
{
  seed :=
    { ctx := { data := Array.replicate 280 0 }, root := Cryptix.CertiBlake2b.Digest64.zero, air := ByteArray.empty,
      nonce := 0, ctxSize := Cryptix.CertiAkita.QuadPath.fallback._proof_2,
      airBound := Cryptix.CertiAkita.QuadPath.fallback._proof_3 },
  reports := { data := Array.replicate 17908 0 }, size := Cryptix.CertiAkita.QuadPath.fallback._proof_4,
  bodies := Cryptix.CertiAkita.QuadPath.body ByteArray.empty }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.fallback

/--
info: def Cryptix.CertiAkita.QuadPath.select : ByteArray →
  Cryptix.CertiFRI.P3.Digest64 → ByteArray → ByteArray → Cryptix.CertiAkita.QuadPath.Input :=
fun ctx root air wire =>
  let nonce := (Cryptix.CertiAkita.LinkWire.unsigned? wire 0 4).getD 16;
  let bs := wire.extract 4 Cryptix.CertiAkita.QuadWire.first;
  if h : ctx.size = 280 ∧ air.size ≤ 2 ^ 20 ∧ nonce < 16 ∧ bs.size = 17908 then
    {
      seed :=
        { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air,
          nonce := ⟨nonce, Cryptix.CertiAkita.QuadPath.select._proof_1 ctx air wire h⟩,
          ctxSize := Cryptix.CertiAkita.QuadPath.select._proof_2 ctx air wire h,
          airBound := Cryptix.CertiAkita.QuadPath.select._proof_3 ctx air wire h },
      reports := bs, size := Cryptix.CertiAkita.QuadPath.select._proof_4 ctx air wire h,
      bodies := Cryptix.CertiAkita.QuadPath.body wire }
  else Cryptix.CertiAkita.QuadPath.fallback
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.select

/--
info: def Cryptix.CertiAkita.QuadPath.chosen : {H : Cryptix.CertiAkita.LinkPath.Hash} →
  {nv : ℕ} →
    {ctx air wire : ByteArray} →
      {root : Cryptix.CertiFRI.P3.Digest64} →
        {t : Cryptix.CertiAkita.QuadWire.Header} →
          Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t → Cryptix.CertiAkita.QuadPath.Input :=
fun {H} {nv} {ctx air wire} {root} {t} h =>
  { seed := h.startKey, reports := wire.extract 4 Cryptix.CertiAkita.QuadWire.first, size := h.bindSize,
    bodies := Cryptix.CertiAkita.QuadPath.body wire }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.chosen

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPath.Side : Type :=
Cryptix.CertiAkita.Qrom.Restriction.Extra Cryptix.CertiAkita.QuadPath.place → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Side

/--
info: def Cryptix.CertiAkita.QuadPath.outside : Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.QuadPath.Side :=
fun H z => H ↑z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.outside

/--
info: def Cryptix.CertiAkita.QuadPath.fixed : Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.LinkPath.Hash :=
fun H => Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.QuadPath.place (Cryptix.CertiAkita.QuadPath.outside H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.fixed

/--
info: def Cryptix.CertiAkita.QuadPath.target : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiFRI.P3.Digest64 →
    Cryptix.CertiAkita.LinkPath.Hash →
      Cryptix.CertiAkita.QuadWire.Header → Cryptix.CertiAkita.LinkAxis.Axes → Cryptix.CertiAkita.QuadRound.Target :=
fun X root H h a =>
  { n := h.nv, initial := Cryptix.CertiAkita.QuadWire.initial h,
    table :=
      Cryptix.CertiAkita.QuadCube.product h.nv
        (Cryptix.CertiAkita.QuadDot.embedded (Cryptix.CertiAkita.QuadColumn.matrix X root h.nv))
        (Cryptix.CertiAkita.QuadWeight.kernel (Cryptix.CertiAkita.QuadPath.channel H) h a) }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.target

/--
info: def Cryptix.CertiAkita.QuadPath.policy : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadPath.Side → Cryptix.CertiAkita.QuadPath.Policy :=
fun X A x G s b d =>
  have H := Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.QuadPath.place G;
  do
  let o ← Cryptix.CertiAkita.LinkCoin.air? A x s
  let n ← Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size
  let h ←
    Cryptix.CertiAkita.QuadHeader.parse? n s b d (Cryptix.CertiAkita.QuadPath.channel H).gold
        (Cryptix.CertiAkita.QuadPath.postView H d)
  let a ← Cryptix.CertiAkita.QuadKernel.axes? h o
  pure (Cryptix.CertiAkita.QuadPath.target X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) H h a)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.policy

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPath.PostSide : Type :=
Cryptix.CertiAkita.Qrom.Restriction.Extra Cryptix.CertiAkita.QuadPath.postPlace → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.PostSide

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPath.PostOracle : Type :=
Cryptix.CertiAkita.Qrom.Chain.Oracle Cryptix.CertiAkita.QuadPath.Key 2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.PostOracle

/--
info: def Cryptix.CertiAkita.QuadPath.postPrior : Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.QuadPath.PostSide :=
fun H z => H ↑z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.postPrior

/--
info: def Cryptix.CertiAkita.QuadPath.postView : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.Qrom.Chain.Row 2 :=
fun H d i => H (Cryptix.CertiAkita.QuadPath.drawPlace d ↑i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.postView

/--
info: def Cryptix.CertiAkita.QuadPath.d0 : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.QuadPath.Input → Cryptix.CertiBlake2b.Digest64 :=
fun H p => Cryptix.CertiAkita.QuadPath.seedHash p (H ∘ ⇑Cryptix.CertiAkita.QuadPath.place)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.d0

/--
info: def Cryptix.CertiAkita.QuadPath.d1 : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.QuadPath.Input → Cryptix.CertiBlake2b.Digest64 :=
fun H p => Cryptix.CertiAkita.QuadPath.state p (H ∘ ⇑Cryptix.CertiAkita.QuadPath.place) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.d1

/--
info: def Cryptix.CertiAkita.QuadPath.boundKey : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiAkita.QuadPath.Input → Cryptix.CertiAkita.QuadPath.Bind :=
fun H p => { seed := Cryptix.CertiAkita.QuadPath.d0 H p, reports := p.reports, size := p.size }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.boundKey

/--
info: def Cryptix.CertiAkita.QuadPath.roundCost : ℕ → ℝ :=
fun Q => 128 * Cryptix.CertiAkita.Qrom.Chain.price Q 35 Cryptix.CertiAkita.QuadPath.density
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.roundCost

/--
info: @[irreducible] def Cryptix.CertiAkita.QuadPath.cost : ℕ → ℝ :=
fun Q => 32 * Cryptix.CertiAkita.QuadPath.roundCost Q
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.cost

/--
info: def Cryptix.CertiAkita.QuadPath.Marked : Cryptix.CertiAkita.QuadPath.Policy →
  Cryptix.CertiAkita.QuadPath.Input → Cryptix.CertiAkita.QuadPath.Full → Prop :=
fun L p H => ∃ i < 32, Cryptix.CertiAkita.QuadPath.event L p H i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Marked

/--
info: def Cryptix.CertiAkita.QuadPath.seedFrom : Cryptix.CertiAkita.LinkPath.Hash →
  ByteArray → Cryptix.CertiFRI.P3.Digest64 → ByteArray → ℕ → Cryptix.CertiFRI.P3.Digest64 :=
fun H ctx root air nonce =>
  if h : ctx.size = 280 ∧ air.size ≤ 2 ^ 20 ∧ nonce < 16 then
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (H
        (Cryptix.CertiAkita.QuadPath.parent
          (Cryptix.CertiAkita.QuadPath.Key.start
            { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air,
              nonce := ⟨nonce, Cryptix.CertiAkita.QuadPath.seedFrom._proof_1 ctx air nonce h⟩,
              ctxSize := Cryptix.CertiAkita.QuadPath.seedFrom._proof_2 ctx air nonce h,
              airBound := Cryptix.CertiAkita.QuadPath.seedFrom._proof_3 ctx air nonce h })))
  else Cryptix.CertiAkita.QuadWire.concrete.seed ctx root air nonce
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.seedFrom

/--
info: def Cryptix.CertiAkita.QuadPath.signFrom : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → ByteArray :=
fun H seed side index =>
  if h : side < 2 ∧ index < 65536 then
    Cryptix.CertiAkita.LinkCoin.signBuffer fun b =>
      H
        (Cryptix.CertiAkita.LinkCoin.signPlace (Cryptix.CertiAkita.LinkDigest.toDigest seed)
          (Cryptix.CertiAkita.LinkCoin.signIndex (decide (side = 1))
            ⟨index, Cryptix.CertiAkita.QuadPath.signFrom._proof_1 side index h⟩ b))
  else Cryptix.CertiAkita.QuadWire.concrete.signs seed side index
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.signFrom

/--
info: def Cryptix.CertiAkita.QuadPath.bindFrom : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiFRI.P3.Digest64 → ByteArray → Cryptix.CertiFRI.P3.Digest64 :=
fun H seed bytes =>
  if h : bytes.size = 17908 then
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (H
        (Cryptix.CertiAkita.QuadPath.parent
          (Cryptix.CertiAkita.QuadPath.Key.bind
            { seed := Cryptix.CertiAkita.LinkDigest.toDigest seed, reports := bytes, size := h })))
  else Cryptix.CertiAkita.QuadWire.concrete.bind seed bytes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.bindFrom

/--
info: def Cryptix.CertiAkita.QuadPath.stepFrom : Cryptix.CertiAkita.LinkPath.Hash →
  Cryptix.CertiFRI.P3.Digest64 → ℕ → ByteArray → Cryptix.CertiFRI.P3.Digest64 :=
fun H d i bytes =>
  if h : i < 32 ∧ bytes.size = 68 then
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (H
        (Cryptix.CertiAkita.QuadPath.parent
          (Cryptix.CertiAkita.QuadPath.Key.step
            { prev := Cryptix.CertiAkita.LinkDigest.toDigest d,
              index := ⟨i, Cryptix.CertiAkita.QuadPath.stepFrom._proof_1 i bytes h⟩, body := bytes,
              size := Cryptix.CertiAkita.QuadPath.stepFrom._proof_2 i bytes h })))
  else Cryptix.CertiAkita.QuadWire.concrete.step d i bytes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.stepFrom

/--
info: def Cryptix.CertiAkita.QuadPath.channel : Cryptix.CertiAkita.LinkPath.Hash → Cryptix.CertiAkita.QuadWire.Channel :=
fun H =>
  { seed := Cryptix.CertiAkita.QuadPath.seedFrom H, gold := (Cryptix.CertiAkita.LinkCoin.fields H).gold,
    signs := Cryptix.CertiAkita.QuadPath.signFrom H, bind := Cryptix.CertiAkita.QuadPath.bindFrom H,
    step := Cryptix.CertiAkita.QuadPath.stepFrom H,
    draw := fun d i => H (Cryptix.CertiAkita.QuadPath.drawPlace (Cryptix.CertiAkita.LinkDigest.toDigest d) i),
    session := fun r d => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H (Cryptix.CertiAkita.QuadPath.sessionPlace r d)) }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.channel

/--
info: structure Cryptix.CertiAkita.QuadPath.Bind : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadPath.Bind.seed : Cryptix.CertiBlake2b.Digest64
  Cryptix.CertiAkita.QuadPath.Bind.reports : ByteArray
  Cryptix.CertiAkita.QuadPath.Bind.size : self.reports.size = 17908
constructor:
  Cryptix.CertiAkita.QuadPath.Bind.mk (seed : Cryptix.CertiBlake2b.Digest64) (reports : ByteArray)
    (size : reports.size = 17908) : Cryptix.CertiAkita.QuadPath.Bind
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Bind

/--
info: structure Cryptix.CertiAkita.QuadPath.Message : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadPath.Message.prev : Cryptix.CertiBlake2b.Digest64
  Cryptix.CertiAkita.QuadPath.Message.index : Fin 32
  Cryptix.CertiAkita.QuadPath.Message.body : ByteArray
  Cryptix.CertiAkita.QuadPath.Message.size : self.body.size = 68
constructor:
  Cryptix.CertiAkita.QuadPath.Message.mk (prev : Cryptix.CertiBlake2b.Digest64) (index : Fin 32) (body : ByteArray)
    (size : body.size = 68) : Cryptix.CertiAkita.QuadPath.Message
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Message

/--
info: inductive Cryptix.CertiAkita.QuadPath.Key : Type
number of parameters: 0
constructors:
Cryptix.CertiAkita.QuadPath.Key.start : Cryptix.CertiAkita.LinkDigest.Seed → Cryptix.CertiAkita.QuadPath.Key
Cryptix.CertiAkita.QuadPath.Key.bind : Cryptix.CertiAkita.QuadPath.Bind → Cryptix.CertiAkita.QuadPath.Key
Cryptix.CertiAkita.QuadPath.Key.step : Cryptix.CertiAkita.QuadPath.Message → Cryptix.CertiAkita.QuadPath.Key
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Key

/--
info: def Cryptix.CertiAkita.QuadPath.Key.prev : Cryptix.CertiAkita.QuadPath.Key → Cryptix.CertiBlake2b.Digest64 :=
fun x =>
  match x with
  | Cryptix.CertiAkita.QuadPath.Key.start s => s.root
  | Cryptix.CertiAkita.QuadPath.Key.bind b => b.seed
  | Cryptix.CertiAkita.QuadPath.Key.step m => m.prev
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Key.prev

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPath.Addr : Type :=
Cryptix.CertiAkita.Qrom.Chain.Address Cryptix.CertiAkita.QuadPath.Key 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Addr

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPath.PostAddr : Type :=
Cryptix.CertiAkita.Qrom.Chain.Address Cryptix.CertiAkita.QuadPath.Key 2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.PostAddr

/--
info: def Cryptix.CertiAkita.QuadPath.bindInput : Cryptix.CertiAkita.QuadPath.Bind → ByteArray :=
fun b => Cryptix.CertiAkita.LinkDigest.payload [b.seed.toBytes, b.reports]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.bindInput

/--
info: def Cryptix.CertiAkita.QuadPath.stepInput : Cryptix.CertiAkita.QuadPath.Message → ByteArray :=
fun m => Cryptix.CertiAkita.LinkDigest.payload [m.prev.toBytes, Cryptix.CertiAkita.Fp128.le 4 ↑m.index, m.body]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.stepInput

/--
info: def Cryptix.CertiAkita.QuadPath.parent : Cryptix.CertiAkita.QuadPath.Key → Cryptix.CertiAkita.LinkDigest.Space :=
fun x =>
  match x with
  | Cryptix.CertiAkita.QuadPath.Key.start s =>
    Cryptix.CertiAkita.LinkDigest.place (Sum.inl (Cryptix.CertiAkita.LinkDigest.Key.start s))
  | Cryptix.CertiAkita.QuadPath.Key.bind b =>
    { personal := "IX.Akita.QBody01".toUTF8, message := Cryptix.CertiAkita.QuadPath.bindInput b,
      personalSize := Cryptix.CertiAkita.QuadPath.parent._proof_1,
      messageBound := Cryptix.CertiAkita.QuadPath.parent._proof_2 b }
  | Cryptix.CertiAkita.QuadPath.Key.step m =>
    { personal := "IX.Akita.QStep01".toUTF8, message := Cryptix.CertiAkita.QuadPath.stepInput m,
      personalSize := Cryptix.CertiAkita.QuadPath.parent._proof_3,
      messageBound := Cryptix.CertiAkita.QuadPath.parent._proof_4 m }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.parent

/--
info: def Cryptix.CertiAkita.QuadPath.drawPlace : Cryptix.CertiBlake2b.Digest64 → ℕ → Cryptix.CertiAkita.LinkDigest.Space :=
fun d i =>
  { personal := "IX.Akita.QDraw01".toUTF8, message := Cryptix.CertiAkita.LinkCoin.counter d i 0,
    personalSize := Cryptix.CertiAkita.QuadPath.drawPlace._proof_1,
    messageBound := Cryptix.CertiAkita.QuadPath.drawPlace._proof_2 d i }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.drawPlace

/--
info: def Cryptix.CertiAkita.QuadPath.sessionPlace : Cryptix.CertiFRI.P3.Digest64 →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.LinkDigest.Space :=
fun r d =>
  { personal := "IX.Akita.QOpen01".toUTF8, message := Cryptix.CertiAkita.LinkDigest.payload [r.toBytes, d.toBytes],
    personalSize := Cryptix.CertiAkita.QuadPath.sessionPlace._proof_1,
    messageBound := Cryptix.CertiAkita.QuadPath.sessionPlace._proof_2 r d }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.sessionPlace

/--
info: def Cryptix.CertiAkita.QuadPath.marker : Cryptix.CertiAkita.QuadPath.Key → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.QuadPath.Key.start s => 267
  | Cryptix.CertiAkita.QuadPath.Key.bind b => 243
  | Cryptix.CertiAkita.QuadPath.Key.step m => 282
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.marker

/--
info: def Cryptix.CertiAkita.QuadPath.place : Cryptix.CertiAkita.QuadPath.Addr ↪ Cryptix.CertiAkita.LinkDigest.Space :=
Cryptix.CertiAkita.QuadPath.indexed✝ { toFun := fun x => 3, inj' := Cryptix.CertiAkita.QuadPath.place._proof_3 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.place

/--
info: def Cryptix.CertiAkita.QuadPath.postPlace : Cryptix.CertiAkita.QuadPath.PostAddr ↪
  Cryptix.CertiAkita.LinkDigest.Space :=
Cryptix.CertiAkita.QuadPath.indexed✝
  { toFun := fun i => ⟨↑i, Cryptix.CertiAkita.QuadPath.postPlace._proof_2 i⟩,
    inj' := Cryptix.CertiAkita.QuadPath.postPlace._proof_3 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.postPlace

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPath.Policy : Type :=
Cryptix.CertiAkita.LinkDigest.Seed →
  Cryptix.CertiAkita.QuadPath.Bind → Cryptix.CertiBlake2b.Digest64 → Option Cryptix.CertiAkita.QuadRound.Target
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Policy

/--
info: @[reducible] def Cryptix.CertiAkita.QuadPath.Rows : Type :=
Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.QuadPath.Row
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Rows

/--
info: def Cryptix.CertiAkita.QuadPath.rows : Cryptix.CertiAkita.QuadPath.Full →
  Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.QuadPath.Row :=
fun H d i => H (Sum.inr (((), d), i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.rows

/--
info: def Cryptix.CertiAkita.QuadPath.parse : Cryptix.CertiAkita.QuadPath.Message →
  Option (Cryptix.CertiAkita.QuadField.E × Cryptix.CertiAkita.QuadField.E) :=
fun m => do
  let a ← Cryptix.CertiAkita.QuadField.read? m.body 0
  let b ← Cryptix.CertiAkita.QuadField.read? m.body 32
  pure (a, b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.parse

/--
info: def Cryptix.CertiAkita.QuadPath.recover : Cryptix.CertiAkita.QuadPath.Policy →
  Cryptix.CertiAkita.QuadPath.Rows →
    List Cryptix.CertiAkita.QuadPath.Key →
      Cryptix.CertiBlake2b.Digest64 →
        Option (Cryptix.CertiAkita.QuadRound.Target × Cryptix.CertiAkita.QuadRound.Cursor) :=
fun L get x x_1 =>
  List.brecOn (motive := fun x =>
    Cryptix.CertiBlake2b.Digest64 → Option (Cryptix.CertiAkita.QuadRound.Target × Cryptix.CertiAkita.QuadRound.Cursor))
    x (Cryptix.CertiAkita.QuadPath.recover._f L get) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.recover

/--
info: def Cryptix.CertiAkita.QuadPath.checkRow : Cryptix.CertiAkita.QuadRound.Target →
  Cryptix.CertiAkita.QuadRound.Cursor → Cryptix.CertiAkita.QuadPath.Message → Cryptix.CertiAkita.QuadPath.Row → Prop :=
fun t s m v =>
  ∃ a b r,
    Cryptix.CertiAkita.QuadPath.parse m = some (a, b) ∧
      Cryptix.CertiAkita.QuadDraw.draw? (v 0) = some r ∧ Cryptix.CertiAkita.QuadRound.Hit t s a b r
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.checkRow

/--
info: def Cryptix.CertiAkita.QuadPath.test : Cryptix.CertiAkita.QuadPath.Policy →
  Cryptix.CertiAkita.QuadPath.Rows → List Cryptix.CertiAkita.QuadPath.Key → Cryptix.CertiAkita.QuadPath.Row → Prop :=
fun L get x x_1 =>
  match x, x_1 with
  | Cryptix.CertiAkita.QuadPath.Key.step m :: ms, v =>
    ∃ t s,
      Cryptix.CertiAkita.QuadPath.recover L get ms m.prev = some (t, s) ∧ Cryptix.CertiAkita.QuadPath.checkRow t s m v
  | x, x_2 => False
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.test

/--
info: def Cryptix.CertiAkita.QuadPath.event : Cryptix.CertiAkita.QuadPath.Policy →
  Cryptix.CertiAkita.QuadPath.Input → Cryptix.CertiAkita.QuadPath.Full → ℕ → Prop :=
fun L p H i =>
  Cryptix.CertiAkita.QuadPath.test L (Cryptix.CertiAkita.QuadPath.rows H) (Cryptix.CertiAkita.QuadPath.keys p H (i + 1))
    (Cryptix.CertiAkita.QuadPath.rows H (Cryptix.CertiAkita.QuadPath.state p H (i + 1)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.event

/--
info: @[irreducible] def Cryptix.CertiAkita.QuadPath.density : ℝ :=
2 / 2 ^ 280
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.density

/--
info: def Cryptix.CertiAkita.QuadPath.cursor : Cryptix.CertiAkita.QuadWire.Progress → Cryptix.CertiAkita.QuadRound.Cursor :=
fun u => { point := List.map Cryptix.CertiAkita.QuadField.model u.point.toList, value := u.claim }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.cursor

/--
info: def Cryptix.CertiAkita.QuadPath.Before : Cryptix.CertiAkita.QuadPath.Policy →
  Cryptix.CertiAkita.QuadPath.Input →
    Cryptix.CertiAkita.QuadPath.Full →
      ℕ → Cryptix.CertiAkita.QuadRound.Target → Cryptix.CertiAkita.QuadRound.Cursor → Prop :=
fun L p H j t s =>
  Cryptix.CertiAkita.QuadPath.recover L (Cryptix.CertiAkita.QuadPath.rows H) (Cryptix.CertiAkita.QuadPath.keys p H j)
      (Cryptix.CertiAkita.QuadPath.state p H j) =
    some (t, s)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.Before

/--
info: def Cryptix.CertiAkita.QuadPath.next : Cryptix.CertiAkita.LinkPath.Hash →
  ByteArray → ℕ → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Digest64 :=
fun H wire j d => (Cryptix.CertiAkita.QuadPath.channel H).step d j (Cryptix.CertiAkita.QuadPath.slice wire j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.next

/--
info: def Cryptix.CertiAkita.QuadPath.prefix? : Cryptix.CertiAkita.LinkPath.Hash →
  ByteArray → Cryptix.CertiAkita.QuadWire.Header → ℕ → Option Cryptix.CertiAkita.QuadWire.Progress :=
fun H wire h j =>
  List.foldlM (Cryptix.CertiAkita.QuadWire.round? (Cryptix.CertiAkita.QuadPath.channel H) wire)
    (Cryptix.CertiAkita.QuadWire.start h) (List.range j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadPath.prefix?

/--
info: structure Cryptix.CertiAkita.QuadRound.Target : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadRound.Target.n : ℕ
  Cryptix.CertiAkita.QuadRound.Target.initial : Cryptix.CertiAkita.QuadField.E
  Cryptix.CertiAkita.QuadRound.Target.table : List Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L
constructor:
  Cryptix.CertiAkita.QuadRound.Target.mk (n : ℕ) (initial : Cryptix.CertiAkita.QuadField.E)
    (table : List Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L) : Cryptix.CertiAkita.QuadRound.Target
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRound.Target

/--
info: structure Cryptix.CertiAkita.QuadRound.Cursor : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadRound.Cursor.point : List Cryptix.CertiAkita.QuadField.L
  Cryptix.CertiAkita.QuadRound.Cursor.value : Cryptix.CertiAkita.QuadField.E
constructor:
  Cryptix.CertiAkita.QuadRound.Cursor.mk (point : List Cryptix.CertiAkita.QuadField.L)
    (value : Cryptix.CertiAkita.QuadField.E) : Cryptix.CertiAkita.QuadRound.Cursor
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRound.Cursor

/--
info: def Cryptix.CertiAkita.QuadRound.beginAt : Cryptix.CertiAkita.QuadRound.Target → Cryptix.CertiAkita.QuadRound.Cursor :=
fun t => { point := [], value := t.initial }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRound.beginAt

/--
info: def Cryptix.CertiAkita.QuadRound.step : Cryptix.CertiAkita.QuadRound.Cursor →
  Cryptix.CertiAkita.QuadField.E →
    Cryptix.CertiAkita.QuadField.E → Cryptix.CertiAkita.QuadField.E → Cryptix.CertiAkita.QuadRound.Cursor :=
fun s a b r =>
  { point := s.point ++ [Cryptix.CertiAkita.QuadField.model r],
    value := Cryptix.CertiAkita.QuadWire.update s.value a b r }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRound.step

/--
info: def Cryptix.CertiAkita.QuadRound.Wrong : Cryptix.CertiAkita.QuadRound.Target →
  Cryptix.CertiAkita.QuadRound.Cursor → ℕ → Prop :=
fun t s remaining =>
  Cryptix.CertiAkita.QuadField.model s.value ≠ Cryptix.CertiAkita.QuadCube.cube t.table remaining s.point
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRound.Wrong

/--
info: def Cryptix.CertiAkita.QuadRound.Hit : Cryptix.CertiAkita.QuadRound.Target →
  Cryptix.CertiAkita.QuadRound.Cursor →
    Cryptix.CertiAkita.QuadField.E → Cryptix.CertiAkita.QuadField.E → Cryptix.CertiAkita.QuadField.E → Prop :=
fun t s a b r =>
  Cryptix.CertiAkita.QuadCube.LowDegree t.n t.table ∧
    ∃ j,
      s.point.length + (j + 1) = t.n ∧
        Cryptix.CertiAkita.QuadRound.Wrong t s (j + 1) ∧
          ¬Cryptix.CertiAkita.QuadRound.Wrong t (Cryptix.CertiAkita.QuadRound.step s a b r) j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRound.Hit

/--
info: def Cryptix.CertiAkita.QuadRound.poly : Cryptix.CertiAkita.QuadRound.Cursor →
  Cryptix.CertiAkita.QuadField.E → Cryptix.CertiAkita.QuadField.E → Polynomial Cryptix.CertiAkita.QuadField.L :=
fun s a b =>
  Polynomial.C (Cryptix.CertiAkita.QuadField.model a) +
    Polynomial.X *
      (Polynomial.C
          (Cryptix.CertiAkita.QuadField.model s.value - Cryptix.CertiAkita.QuadField.model a -
              Cryptix.CertiAkita.QuadField.model a -
            Cryptix.CertiAkita.QuadField.model b) +
        Polynomial.X * Polynomial.C (Cryptix.CertiAkita.QuadField.model b))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadRound.poly

/--
info: Cryptix.CertiAkita.QuadPath.recover_step : ∀ (L : Cryptix.CertiAkita.QuadPath.Policy)
  (p : Cryptix.CertiAkita.QuadPath.Input) (H : Cryptix.CertiAkita.QuadPath.Full)
  (get : Cryptix.CertiAkita.QuadPath.Rows) (j : ℕ),
  Cryptix.CertiAkita.QuadPath.recover L get (Cryptix.CertiAkita.QuadPath.keys p H (j + 1))
      (Cryptix.CertiAkita.QuadPath.state p H (j + 1)) =
    do
    let __x ←
      Cryptix.CertiAkita.QuadPath.recover L get (Cryptix.CertiAkita.QuadPath.keys p H j)
          (Cryptix.CertiAkita.QuadPath.state p H j)
    match __x with
      | (t, s) => do
        let __x ←
          Cryptix.CertiAkita.QuadPath.parse
              (Cryptix.CertiAkita.QuadPath.message p j (Cryptix.CertiAkita.QuadPath.state p H j))
        match __x with
          | (a, b) => do
            let r ← Cryptix.CertiAkita.QuadDraw.draw? (get (Cryptix.CertiAkita.QuadPath.state p H (j + 1)) 0)
            pure (t, Cryptix.CertiAkita.QuadRound.step s a b r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.recover_step

/--
info: @Cryptix.CertiAkita.QuadPath.recover_frozen : ∀ {p : Cryptix.CertiAkita.QuadPath.Input}
  {color : Cryptix.CertiAkita.Qrom.Chain.Color} {j : ℕ} (L : Cryptix.CertiAkita.QuadPath.Policy)
  (H : Cryptix.CertiAkita.QuadPath.Full) (G : Cryptix.CertiAkita.Qrom.Chain.Frozen 0),
  (∀ d ∈ Cryptix.CertiAkita.QuadPath.prior p H j, color d ≠ 0) →
    Cryptix.CertiAkita.QuadPath.recover L
        (Cryptix.CertiAkita.QuadPath.rows (Cryptix.CertiAkita.Qrom.Chain.overlay color H G))
        (Cryptix.CertiAkita.QuadPath.keys p H j) (Cryptix.CertiAkita.QuadPath.state p H j) =
      Cryptix.CertiAkita.QuadPath.recover L (Cryptix.CertiAkita.QuadPath.frozen G)
        (Cryptix.CertiAkita.QuadPath.keys p H j) (Cryptix.CertiAkita.QuadPath.state p H j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.recover_frozen

/--
info: Cryptix.CertiAkita.QuadPath.event_iff : ∀ (L : Cryptix.CertiAkita.QuadPath.Policy)
  (p : Cryptix.CertiAkita.QuadPath.Input) (H : Cryptix.CertiAkita.QuadPath.Full) (j : ℕ),
  Cryptix.CertiAkita.QuadPath.event L p H j ↔
    ∃ t s,
      Cryptix.CertiAkita.QuadPath.recover L (Cryptix.CertiAkita.QuadPath.rows H)
            (Cryptix.CertiAkita.QuadPath.keys p H j) (Cryptix.CertiAkita.QuadPath.state p H j) =
          some (t, s) ∧
        Cryptix.CertiAkita.QuadPath.checkRow t s
          (Cryptix.CertiAkita.QuadPath.message p j (Cryptix.CertiAkita.QuadPath.state p H j))
          (Cryptix.CertiAkita.QuadPath.rows H (Cryptix.CertiAkita.QuadPath.state p H (j + 1)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.event_iff

/--
info: @Cryptix.CertiAkita.QuadPath.separated : ∀ {L : Cryptix.CertiAkita.QuadPath.Policy}
  {p : Cryptix.CertiAkita.QuadPath.Input} {H : Cryptix.CertiAkita.QuadPath.Full}
  {color : Cryptix.CertiAkita.Qrom.Chain.Color} {G : Cryptix.CertiAkita.Qrom.Chain.Frozen 0} {j : ℕ}
  {D : Cryptix.CertiAkita.QuadPath.Database},
  j < 32 →
    Cryptix.CertiAkita.QuadPath.event L p (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) j →
      Cryptix.CertiAkita.QuadPath.Good p (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) j color →
        Cryptix.CertiAkita.QuadPath.Recorded p H (j + 1) D →
          ¬Cryptix.CertiAkita.Qrom.Linked.clash Cryptix.CertiAkita.Qrom.Chain.level D →
            Cryptix.CertiAkita.QuadPath.test L (Cryptix.CertiAkita.QuadPath.frozen G)
              (Cryptix.CertiAkita.QuadPath.keys p H (j + 1))
              (Cryptix.CertiAkita.QuadPath.rows H (Cryptix.CertiAkita.QuadPath.state p H (j + 1)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.separated

/--
info: Cryptix.CertiAkita.QuadPath.steps_size : ∀ (p : Cryptix.CertiAkita.QuadPath.Input) (i : ℕ),
  List.length (Cryptix.CertiAkita.QuadPath.steps p i) = i + 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.steps_size

/--
info: Cryptix.CertiAkita.QuadPath.layout : ∀ (p : Cryptix.CertiAkita.QuadPath.Input) (i : ℕ),
  Cryptix.CertiAkita.Qrom.Chain.copied Cryptix.CertiAkita.QuadPath.Key.prev (Cryptix.CertiAkita.QuadPath.steps p i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.layout

/--
info: Cryptix.CertiAkita.QuadPath.path_eq : ∀ (p : Cryptix.CertiAkita.QuadPath.Input) (H : Cryptix.CertiAkita.QuadPath.Full)
  (j : ℕ),
  Cryptix.CertiAkita.Qrom.Chain.book H (Cryptix.CertiAkita.QuadPath.steps p j) [] p.seed.root =
    (Cryptix.CertiAkita.QuadPath.keys p H j, Cryptix.CertiAkita.QuadPath.state p H j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.path_eq

/--
info: Cryptix.CertiAkita.QuadPath.overlay_keys : ∀ (p : Cryptix.CertiAkita.QuadPath.Input)
  (H : Cryptix.CertiAkita.QuadPath.Full) (color : Cryptix.CertiAkita.Qrom.Chain.Color)
  (G : Cryptix.CertiAkita.Qrom.Chain.Frozen 0) (j : ℕ),
  Cryptix.CertiAkita.QuadPath.keys p (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) j =
      Cryptix.CertiAkita.QuadPath.keys p H j ∧
    Cryptix.CertiAkita.QuadPath.state p (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) j =
      Cryptix.CertiAkita.QuadPath.state p H j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.overlay_keys

/--
info: Cryptix.CertiAkita.QuadPath.prior_length : ∀ (p : Cryptix.CertiAkita.QuadPath.Input)
  (H : Cryptix.CertiAkita.QuadPath.Full) (j : ℕ), (Cryptix.CertiAkita.QuadPath.prior p H j).length = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.prior_length

/--
info: Cryptix.CertiAkita.QuadPath.prior_mem : ∀ (p : Cryptix.CertiAkita.QuadPath.Input) (H : Cryptix.CertiAkita.QuadPath.Full)
  {i j : ℕ}, i < j → Cryptix.CertiAkita.QuadPath.state p H (i + 1) ∈ Cryptix.CertiAkita.QuadPath.prior p H j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.prior_mem

/--
info: Cryptix.CertiAkita.QuadPath.prior_overlay : ∀ (p : Cryptix.CertiAkita.QuadPath.Input)
  (H : Cryptix.CertiAkita.QuadPath.Full) (color : Cryptix.CertiAkita.Qrom.Chain.Color)
  (G : Cryptix.CertiAkita.Qrom.Chain.Frozen 0) (j : ℕ),
  Cryptix.CertiAkita.QuadPath.prior p (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) j =
    Cryptix.CertiAkita.QuadPath.prior p H j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.prior_overlay

/--
info: @Cryptix.CertiAkita.QuadPath.first_bound : ∀ {k : ℕ} {W : Type} [inst : Fintype W]
  (s : Cryptix.CertiAkita.LinkCoin.Stream k)
  (test : Cryptix.CertiAkita.LinkDigest.Seed → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  (pick : W → Cryptix.CertiAkita.QuadPath.Input)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  {ε : ℝ},
  0 ≤ ε →
    (∀ (a : Cryptix.CertiAkita.LinkDigest.Seed), Cryptix.CertiFRI.Oracle.FractionLE (test a) ε) →
      (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          test (pick w).seed (s.view H (Cryptix.CertiAkita.QuadPath.d0 H (pick w)))) ≤
        Cryptix.CertiAkita.Qrom.Chain.price Q 2 ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.first_bound

/--
info: @Cryptix.CertiAkita.QuadPath.Recorded.uncons : ∀ {p : Cryptix.CertiAkita.QuadPath.Input}
  {H : Cryptix.CertiAkita.QuadPath.Full} {j : ℕ} {D : Cryptix.CertiAkita.QuadPath.Database},
  Cryptix.CertiAkita.QuadPath.Recorded p H (j + 1) D →
    (∃ x,
        D (Sum.inl (Cryptix.CertiAkita.QuadPath.advance p j (Cryptix.CertiAkita.QuadPath.state p H j))) = some x ∧
          x 0 = Cryptix.CertiAkita.QuadPath.state p H (j + 1)) ∧
      Cryptix.CertiAkita.QuadPath.Recorded p H j D
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.Recorded.uncons

/--
info: @Cryptix.CertiAkita.QuadPath.Recorded.take : ∀ {p : Cryptix.CertiAkita.QuadPath.Input}
  {H : Cryptix.CertiAkita.QuadPath.Full} {i j : ℕ} {D : Cryptix.CertiAkita.QuadPath.Database},
  Cryptix.CertiAkita.QuadPath.Recorded p H j D → i ≤ j → Cryptix.CertiAkita.QuadPath.Recorded p H i D
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.Recorded.take

/--
info: @Cryptix.CertiAkita.QuadPath.Recorded.fresh : ∀ {p : Cryptix.CertiAkita.QuadPath.Input}
  {H : Cryptix.CertiAkita.QuadPath.Full} {j : ℕ} {D : Cryptix.CertiAkita.QuadPath.Database},
  Cryptix.CertiAkita.QuadPath.Recorded p H (j + 1) D →
    j < 32 →
      ¬Cryptix.CertiAkita.Qrom.Linked.clash Cryptix.CertiAkita.Qrom.Chain.level D →
        Cryptix.CertiAkita.QuadPath.state p H (j + 1) ∉ Cryptix.CertiAkita.QuadPath.prior p H j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.Recorded.fresh

/--
info: Cryptix.CertiAkita.QuadPath.good_plenty : ∀ (p : Cryptix.CertiAkita.QuadPath.Input)
  (H : Cryptix.CertiAkita.QuadPath.Full),
  ∀ j < 32, Cryptix.CertiAkita.Qrom.Chain.Plenty (Cryptix.CertiAkita.QuadPath.Good p H j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.good_plenty

/--
info: @Cryptix.CertiAkita.QuadPath.live : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {h : Cryptix.CertiAkita.QuadWire.Header}
  (ok : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire h) {L : Cryptix.CertiAkita.QuadPath.Policy}
  {t : Cryptix.CertiAkita.QuadRound.Target},
  L ok.startKey ok.bindKey (Cryptix.CertiAkita.LinkDigest.toDigest h.state) = some t →
    t.initial = Cryptix.CertiAkita.QuadWire.initial h →
      t.n = nv →
        Cryptix.CertiAkita.QuadRound.Wrong t (Cryptix.CertiAkita.QuadRound.beginAt t) t.n →
          Cryptix.CertiAkita.QuadCube.LowDegree t.n t.table →
            ¬Cryptix.CertiAkita.QuadPath.Marked L (Cryptix.CertiAkita.QuadPath.chosen ok)
                  (H ∘ ⇑Cryptix.CertiAkita.QuadPath.place) →
              ∀ {j : ℕ} {u : Cryptix.CertiAkita.QuadWire.Progress},
                j ≤ nv →
                  Cryptix.CertiAkita.QuadPath.prefix? H wire h j = some u →
                    Cryptix.CertiAkita.QuadPath.Live L (Cryptix.CertiAkita.QuadPath.chosen ok)
                      (H ∘ ⇑Cryptix.CertiAkita.QuadPath.place) t j u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.live

/--
info: @Cryptix.CertiAkita.QuadPath.found : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {h : Cryptix.CertiAkita.QuadWire.Header}
  (ok : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire h) {L : Cryptix.CertiAkita.QuadPath.Policy}
  {t : Cryptix.CertiAkita.QuadRound.Target},
  L ok.startKey ok.bindKey (Cryptix.CertiAkita.LinkDigest.toDigest h.state) = some t →
    t.initial = Cryptix.CertiAkita.QuadWire.initial h →
      t.n = nv →
        Cryptix.CertiAkita.QuadRound.Wrong t (Cryptix.CertiAkita.QuadRound.beginAt t) t.n →
          Cryptix.CertiAkita.QuadCube.LowDegree t.n t.table →
            ∀ {u : Cryptix.CertiAkita.QuadWire.Progress},
              Cryptix.CertiAkita.QuadWire.rounds? (Cryptix.CertiAkita.QuadPath.channel H) h wire = some u →
                Cryptix.CertiAkita.QuadField.model u.claim =
                    t.table (List.map Cryptix.CertiAkita.QuadField.model u.point.toList) →
                  Cryptix.CertiAkita.QuadPath.Marked L (Cryptix.CertiAkita.QuadPath.chosen ok)
                    (H ∘ ⇑Cryptix.CertiAkita.QuadPath.place)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.found

/--
info: @Cryptix.CertiAkita.QuadPath.select_eq : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.QuadPath.select ctx root air wire = Cryptix.CertiAkita.QuadPath.chosen h
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.select_eq

/--
info: @Cryptix.CertiAkita.QuadPath.chosen_seed : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.QuadPath.d0 H (Cryptix.CertiAkita.QuadPath.chosen h) =
    Cryptix.CertiAkita.LinkDigest.toDigest t.seed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.chosen_seed

/--
info: @Cryptix.CertiAkita.QuadPath.chosen_key : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.QuadPath.boundKey H (Cryptix.CertiAkita.QuadPath.chosen h) = h.bindKey
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.chosen_key

/--
info: @Cryptix.CertiAkita.QuadPath.chosen_state : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.QuadPath.d1 H (Cryptix.CertiAkita.QuadPath.chosen h) =
    Cryptix.CertiAkita.LinkDigest.toDigest t.state
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.chosen_state

/--
info: @Cryptix.CertiAkita.QuadPath.slice_size : ∀ {nv : ℕ} {wire : ByteArray} {j : ℕ},
  wire.size = Cryptix.CertiAkita.QuadWire.size nv → j < nv → (Cryptix.CertiAkita.QuadPath.slice wire j).size = 68
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.slice_size

/--
info: @Cryptix.CertiAkita.QuadPath.message_body : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t),
  ∀ j < nv,
    ∀ (d : Cryptix.CertiBlake2b.Digest64),
      (Cryptix.CertiAkita.QuadPath.message (Cryptix.CertiAkita.QuadPath.chosen h) j d).body =
        Cryptix.CertiAkita.QuadPath.slice wire j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.message_body

/--
info: @Cryptix.CertiAkita.QuadPath.read_slice : ∀ {wire : ByteArray} {j k : ℕ} {x : Cryptix.CertiAkita.QuadField.E},
  k ≤ 32 →
    Cryptix.CertiAkita.QuadField.read? wire (Cryptix.CertiAkita.QuadWire.offset j + k) = some x →
      Cryptix.CertiAkita.QuadField.read? (Cryptix.CertiAkita.QuadPath.slice wire j) k = some x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.read_slice

/--
info: @Cryptix.CertiAkita.QuadPath.parse_body : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t),
  ∀ j < nv,
    ∀ (d : Cryptix.CertiBlake2b.Digest64) {a b : Cryptix.CertiAkita.QuadField.E},
      Cryptix.CertiAkita.QuadField.read? wire (Cryptix.CertiAkita.QuadWire.offset j) = some a →
        Cryptix.CertiAkita.QuadField.read? wire (Cryptix.CertiAkita.QuadWire.offset j + 32) = some b →
          Cryptix.CertiAkita.QuadPath.parse
              (Cryptix.CertiAkita.QuadPath.message (Cryptix.CertiAkita.QuadPath.chosen h) j d) =
            some (a, b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.parse_body

/--
info: Cryptix.CertiAkita.QuadPath.fixed_gold : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  (Cryptix.CertiAkita.QuadPath.channel (Cryptix.CertiAkita.QuadPath.fixed H)).gold =
    (Cryptix.CertiAkita.QuadPath.channel H).gold
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.fixed_gold

/--
info: Cryptix.CertiAkita.QuadPath.fixed_signs : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  (Cryptix.CertiAkita.QuadPath.channel (Cryptix.CertiAkita.QuadPath.fixed H)).signs =
    (Cryptix.CertiAkita.QuadPath.channel H).signs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.fixed_signs

/--
info: Cryptix.CertiAkita.QuadPath.fixed_post : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.QuadPath.postView (Cryptix.CertiAkita.QuadPath.fixed H) d =
    Cryptix.CertiAkita.QuadPath.postView H d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.fixed_post

/--
info: Cryptix.CertiAkita.QuadPath.fixed_kernel : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  (h : Cryptix.CertiAkita.QuadWire.Header) (a : Cryptix.CertiAkita.LinkAxis.Axes),
  Cryptix.CertiAkita.QuadWeight.kernel (Cryptix.CertiAkita.QuadPath.channel (Cryptix.CertiAkita.QuadPath.fixed H)) h a =
    Cryptix.CertiAkita.QuadWeight.kernel (Cryptix.CertiAkita.QuadPath.channel H) h a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.fixed_kernel

/--
info: @Cryptix.CertiAkita.QuadPath.root_eq : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {h : Cryptix.CertiAkita.QuadWire.Header}
  (ok : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx o.root0 air wire h),
  Cryptix.CertiBlake2b.P3Bridge.toP3Digest ok.startKey.root = o.root0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.root_eq

/--
info: @Cryptix.CertiAkita.QuadPath.policy_eq : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {h : Cryptix.CertiAkita.QuadWire.Header}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} (X : Cryptix.CertiAkita.QuadColumn.Source)
  (ok : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx o.root0 air wire h),
  Cryptix.CertiAkita.LinkCoin.air? A x ok.startKey = some o →
    Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some nv →
      Cryptix.CertiAkita.QuadKernel.axes? h o = some a →
        Cryptix.CertiAkita.QuadPath.policy X A x (Cryptix.CertiAkita.QuadPath.outside H) ok.startKey ok.bindKey
            (Cryptix.CertiAkita.LinkDigest.toDigest h.state) =
          some (Cryptix.CertiAkita.QuadPath.target X o.root0 H h a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.policy_eq

/--
info: @Cryptix.CertiAkita.QuadPath.second_bound : ∀ {W : Type} [inst : Fintype W]
  (test :
    Cryptix.CertiAkita.QuadPath.PostSide →
      Cryptix.CertiAkita.LinkDigest.Seed →
        Cryptix.CertiAkita.QuadPath.Bind → Cryptix.CertiAkita.Qrom.Chain.Row 2 → Prop)
  (pick : W → Cryptix.CertiAkita.QuadPath.Input)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  {ε : ℝ},
  0 ≤ ε →
    (∀ (G : Cryptix.CertiAkita.QuadPath.PostSide) (a : Cryptix.CertiAkita.LinkDigest.Seed)
        (b : Cryptix.CertiAkita.QuadPath.Bind), Cryptix.CertiFRI.Oracle.FractionLE (test G a b) ε) →
      (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          test (Cryptix.CertiAkita.QuadPath.postPrior H) (pick w).seed (Cryptix.CertiAkita.QuadPath.boundKey H (pick w))
            (Cryptix.CertiAkita.QuadPath.postView H (Cryptix.CertiAkita.QuadPath.d1 H (pick w)))) ≤
        Cryptix.CertiAkita.Qrom.Chain.price Q 3 ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.second_bound

/--
info: Cryptix.CertiAkita.QuadPath.d0_parent : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  (p : Cryptix.CertiAkita.QuadPath.Input),
  Cryptix.CertiAkita.QuadPath.d0 H p =
    H (Cryptix.CertiAkita.QuadPath.parent (Cryptix.CertiAkita.QuadPath.Key.start p.seed))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.d0_parent

/--
info: Cryptix.CertiAkita.QuadPath.d1_parent : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  (p : Cryptix.CertiAkita.QuadPath.Input),
  Cryptix.CertiAkita.QuadPath.d1 H p =
    H
      (Cryptix.CertiAkita.QuadPath.parent
        (Cryptix.CertiAkita.QuadPath.Key.bind (Cryptix.CertiAkita.QuadPath.boundKey H p)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.d1_parent

/--
info: Cryptix.CertiAkita.QuadPath.post_prior_splice : ∀ (F : Cryptix.CertiAkita.QuadPath.PostOracle)
  (G : Cryptix.CertiAkita.QuadPath.PostSide),
  Cryptix.CertiAkita.QuadPath.postPrior
      (Cryptix.CertiAkita.Qrom.Restriction.splice Cryptix.CertiAkita.QuadPath.postPlace F G) =
    G
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_prior_splice

/--
info: Cryptix.CertiAkita.QuadPath.post_view_splice : ∀ (F : Cryptix.CertiAkita.QuadPath.PostOracle)
  (G : Cryptix.CertiAkita.QuadPath.PostSide) (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.QuadPath.postView
      (Cryptix.CertiAkita.Qrom.Restriction.splice Cryptix.CertiAkita.QuadPath.postPlace F G) d =
    fun i => F (Sum.inr (((), d), i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_view_splice

/--
info: Cryptix.CertiAkita.QuadPath.post_parent_splice : ∀ (F : Cryptix.CertiAkita.QuadPath.PostOracle)
  (G : Cryptix.CertiAkita.QuadPath.PostSide) (a : Cryptix.CertiAkita.QuadPath.Key),
  Cryptix.CertiAkita.Qrom.Restriction.splice Cryptix.CertiAkita.QuadPath.postPlace F G
      (Cryptix.CertiAkita.QuadPath.parent a) =
    F (Sum.inl a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_parent_splice

/--
info: Cryptix.CertiAkita.QuadPath.channel_post : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64)
  (i : Fin 3),
  (Cryptix.CertiAkita.QuadPath.channel H).draw d ↑i =
    Cryptix.CertiAkita.QuadPath.postView H (Cryptix.CertiAkita.LinkDigest.toDigest d) i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.channel_post

/--
info: Cryptix.CertiAkita.QuadPath.channel_post_row : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  (d : Cryptix.CertiFRI.P3.Digest64),
  (fun i => (Cryptix.CertiAkita.QuadPath.channel H).draw d ↑i) =
    Cryptix.CertiAkita.QuadPath.postView H (Cryptix.CertiAkita.LinkDigest.toDigest d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.channel_post_row

/--
info: Cryptix.CertiAkita.QuadPath.post_gold_view : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  Cryptix.CertiAkita.LinkCoin.goldStream.view
      (Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.QuadPath.postPlace
        (Cryptix.CertiAkita.QuadPath.postPrior H)) =
    Cryptix.CertiAkita.LinkCoin.goldStream.view H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_gold_view

/--
info: Cryptix.CertiAkita.QuadPath.post_sign_view : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  Cryptix.CertiAkita.LinkCoin.signStream.view
      (Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.QuadPath.postPlace
        (Cryptix.CertiAkita.QuadPath.postPrior H)) =
    Cryptix.CertiAkita.LinkCoin.signStream.view H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_sign_view

/--
info: Cryptix.CertiAkita.QuadPath.post_gold_fixed : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  (Cryptix.CertiAkita.QuadPath.channel
        (Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.QuadPath.postPlace
          (Cryptix.CertiAkita.QuadPath.postPrior H))).gold =
    (Cryptix.CertiAkita.QuadPath.channel H).gold
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_gold_fixed

/--
info: Cryptix.CertiAkita.QuadPath.post_sign_fixed : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  (Cryptix.CertiAkita.QuadPath.channel
        (Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.QuadPath.postPlace
          (Cryptix.CertiAkita.QuadPath.postPrior H))).signs =
    (Cryptix.CertiAkita.QuadPath.channel H).signs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_sign_fixed

/--
info: Cryptix.CertiAkita.QuadPath.post_session_fixed : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  (Cryptix.CertiAkita.QuadPath.channel
        (Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.QuadPath.postPlace
          (Cryptix.CertiAkita.QuadPath.postPrior H))).session =
    (Cryptix.CertiAkita.QuadPath.channel H).session
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_session_fixed

/--
info: Cryptix.CertiAkita.QuadPath.post_draw_fixed : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  (d : Cryptix.CertiFRI.P3.Digest64),
  (Cryptix.CertiAkita.QuadPath.channel
          (Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.QuadPath.postPlace
            (Cryptix.CertiAkita.QuadPath.postPrior H))).draw
      d 3 =
    (Cryptix.CertiAkita.QuadPath.channel H).draw d 3
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_draw_fixed

/--
info: @Cryptix.CertiAkita.QuadPath.fixed_price : ∀ {W : Type} [inst : Fintype W] (L : Cryptix.CertiAkita.QuadPath.Policy)
  (select : W → Cryptix.CertiAkita.QuadPath.Input)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.QuadPath.Addr Cryptix.CertiBlake2b.Digest64 W) (Q i : ℕ),
  i < 32 →
    ∀ (color : Cryptix.CertiAkita.Qrom.Chain.Color) (G : Cryptix.CertiAkita.Qrom.Chain.Frozen 0),
      (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          Cryptix.CertiAkita.QuadPath.event L (select w) (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) i ∧
            Cryptix.CertiAkita.QuadPath.Good (select w) (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) i color) ≤
        Cryptix.CertiAkita.Qrom.Chain.price Q (i + 1 + 2 + 1) Cryptix.CertiAkita.QuadPath.density
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.fixed_price

/--
info: @Cryptix.CertiAkita.QuadPath.round_bound : ∀ {W : Type} [inst : Fintype W] (L : Cryptix.CertiAkita.QuadPath.Policy)
  (select : W → Cryptix.CertiAkita.QuadPath.Input)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.QuadPath.Addr Cryptix.CertiBlake2b.Digest64 W) (Q i : ℕ),
  i < 32 →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Cryptix.CertiAkita.QuadPath.event L (select w) H i) ≤
      Cryptix.CertiAkita.QuadPath.roundCost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.round_bound

/--
info: @Cryptix.CertiAkita.QuadPath.marked_bound : ∀ {W : Type} [inst : Fintype W] (L : Cryptix.CertiAkita.QuadPath.Policy)
  (select : W → Cryptix.CertiAkita.QuadPath.Input)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.QuadPath.Addr Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.QuadPath.Marked L (select w) H) ≤
    Cryptix.CertiAkita.QuadPath.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.marked_bound

/--
info: Cryptix.CertiAkita.QuadPath.seed_blake : Cryptix.CertiAkita.QuadPath.seedFrom Cryptix.CertiAkita.LinkDigest.blake =
  Cryptix.CertiAkita.QuadWire.concrete.seed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.seed_blake

/--
info: Cryptix.CertiAkita.QuadPath.sign_blake : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (side : Bool) (i : Fin 65536),
  (Cryptix.CertiAkita.LinkCoin.signBuffer fun b =>
      Cryptix.CertiAkita.LinkDigest.blake
        (Cryptix.CertiAkita.LinkCoin.signPlace (Cryptix.CertiAkita.LinkDigest.toDigest d)
          (Cryptix.CertiAkita.LinkCoin.signIndex side i b))) =
    Cryptix.CertiAkita.LinkWire.signBytes d side.toNat ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.sign_blake

/--
info: Cryptix.CertiAkita.QuadPath.signs_blake : Cryptix.CertiAkita.QuadPath.signFrom Cryptix.CertiAkita.LinkDigest.blake =
  Cryptix.CertiAkita.QuadWire.concrete.signs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.signs_blake

/--
info: Cryptix.CertiAkita.QuadPath.bind_blake : Cryptix.CertiAkita.QuadPath.bindFrom Cryptix.CertiAkita.LinkDigest.blake =
  Cryptix.CertiAkita.QuadWire.concrete.bind
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.bind_blake

/--
info: Cryptix.CertiAkita.QuadPath.step_blake : Cryptix.CertiAkita.QuadPath.stepFrom Cryptix.CertiAkita.LinkDigest.blake =
  Cryptix.CertiAkita.QuadWire.concrete.step
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.step_blake

/--
info: Cryptix.CertiAkita.QuadPath.draw_blake : ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : ℕ),
  Cryptix.CertiAkita.LinkDigest.blake
      (Cryptix.CertiAkita.QuadPath.drawPlace (Cryptix.CertiAkita.LinkDigest.toDigest d) i) =
    Cryptix.CertiAkita.QuadWire.concrete.draw d i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.draw_blake

/--
info: Cryptix.CertiAkita.QuadPath.session_blake : ∀ (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (Cryptix.CertiAkita.LinkDigest.blake (Cryptix.CertiAkita.QuadPath.sessionPlace r d)) =
    Cryptix.CertiAkita.QuadWire.concrete.session r d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.session_blake

/--
info: Cryptix.CertiAkita.QuadPath.channel_blake : Cryptix.CertiAkita.QuadPath.channel Cryptix.CertiAkita.LinkDigest.blake =
  Cryptix.CertiAkita.QuadWire.concrete
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.channel_blake

/--
info: Cryptix.CertiAkita.QuadPath.channel_seed : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (ctx : ByteArray)
  (root : Cryptix.CertiFRI.P3.Digest64) (air : ByteArray) (nonce : ℕ) (hc : ctx.size = 280) (ha : air.size ≤ 2 ^ 20)
  (hn : nonce < 16),
  (Cryptix.CertiAkita.QuadPath.channel H).seed ctx root air nonce =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (H
        (Cryptix.CertiAkita.QuadPath.parent
          (Cryptix.CertiAkita.QuadPath.Key.start
            { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air, nonce := ⟨nonce, hn⟩,
              ctxSize := hc, airBound := ha })))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.channel_seed

/--
info: Cryptix.CertiAkita.QuadPath.channel_gold : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash),
  (Cryptix.CertiAkita.QuadPath.channel H).gold = (Cryptix.CertiAkita.LinkCoin.fields H).gold
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.channel_gold

/--
info: Cryptix.CertiAkita.QuadPath.channel_sign : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64)
  (side : Bool) (i : Fin 65536),
  (Cryptix.CertiAkita.QuadPath.channel H).signs d side.toNat ↑i =
    Cryptix.CertiAkita.LinkCoin.signBuffer fun b =>
      H
        (Cryptix.CertiAkita.LinkCoin.signPlace (Cryptix.CertiAkita.LinkDigest.toDigest d)
          (Cryptix.CertiAkita.LinkCoin.signIndex side i b))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.channel_sign

/--
info: Cryptix.CertiAkita.QuadPath.channel_bind : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64)
  (bytes : ByteArray) (len : bytes.size = 17908),
  (Cryptix.CertiAkita.QuadPath.channel H).bind d bytes =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (H
        (Cryptix.CertiAkita.QuadPath.parent
          (Cryptix.CertiAkita.QuadPath.Key.bind
            { seed := Cryptix.CertiAkita.LinkDigest.toDigest d, reports := bytes, size := len })))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.channel_bind

/--
info: Cryptix.CertiAkita.QuadPath.channel_step : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64)
  (i : ℕ) (bytes : ByteArray) (hi : i < 32) (len : bytes.size = 68),
  (Cryptix.CertiAkita.QuadPath.channel H).step d i bytes =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (H
        (Cryptix.CertiAkita.QuadPath.parent
          (Cryptix.CertiAkita.QuadPath.Key.step
            { prev := Cryptix.CertiAkita.LinkDigest.toDigest d, index := ⟨i, hi⟩, body := bytes, size := len })))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.channel_step

/--
info: Cryptix.CertiAkita.QuadPath.channel_draw : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (d : Cryptix.CertiFRI.P3.Digest64)
  (i : ℕ),
  (Cryptix.CertiAkita.QuadPath.channel H).draw d i =
    H (Cryptix.CertiAkita.QuadPath.drawPlace (Cryptix.CertiAkita.LinkDigest.toDigest d) i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.channel_draw

/--
info: Cryptix.CertiAkita.QuadPath.channel_session : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  (r d : Cryptix.CertiFRI.P3.Digest64),
  (Cryptix.CertiAkita.QuadPath.channel H).session r d =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H (Cryptix.CertiAkita.QuadPath.sessionPlace r d))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.channel_session

/--
info: Cryptix.CertiAkita.QuadPath.bind_size : ∀ (b : Cryptix.CertiAkita.QuadPath.Bind),
  (Cryptix.CertiAkita.QuadPath.bindInput b).size = 17988
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.bind_size

/--
info: Cryptix.CertiAkita.QuadPath.step_size : ∀ (m : Cryptix.CertiAkita.QuadPath.Message),
  (Cryptix.CertiAkita.QuadPath.stepInput m).size = 160
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.step_size

/--
info: Cryptix.CertiAkita.QuadPath.bind_injective : Function.Injective Cryptix.CertiAkita.QuadPath.bindInput
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.bind_injective

/--
info: Cryptix.CertiAkita.QuadPath.step_injective : Function.Injective Cryptix.CertiAkita.QuadPath.stepInput
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.step_injective

/--
info: Cryptix.CertiAkita.QuadPath.parent_code : ∀ (a : Cryptix.CertiAkita.QuadPath.Key),
  Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.QuadPath.parent a) = Cryptix.CertiAkita.QuadPath.marker a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.parent_code

/--
info: Cryptix.CertiAkita.QuadPath.draw_code : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : ℕ),
  Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.QuadPath.drawPlace d i) = 250
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.draw_code

/--
info: Cryptix.CertiAkita.QuadPath.session_code : ∀ (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.LinkCoin.tagCode (Cryptix.CertiAkita.QuadPath.sessionPlace r d) = 270
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.session_code

/--
info: Cryptix.CertiAkita.QuadPath.bind_message : ∀ (b : Cryptix.CertiAkita.QuadPath.Bind),
  (Cryptix.CertiAkita.QuadPath.parent (Cryptix.CertiAkita.QuadPath.Key.bind b)).message =
    Cryptix.CertiAkita.QuadPath.bindInput b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.bind_message

/--
info: Cryptix.CertiAkita.QuadPath.step_message : ∀ (m : Cryptix.CertiAkita.QuadPath.Message),
  (Cryptix.CertiAkita.QuadPath.parent (Cryptix.CertiAkita.QuadPath.Key.step m)).message =
    Cryptix.CertiAkita.QuadPath.stepInput m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.step_message

/--
info: Cryptix.CertiAkita.QuadPath.draw_message : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : ℕ),
  (Cryptix.CertiAkita.QuadPath.drawPlace d i).message = Cryptix.CertiAkita.LinkCoin.counter d i 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.draw_message

/--
info: Cryptix.CertiAkita.QuadPath.parent_injective : Function.Injective Cryptix.CertiAkita.QuadPath.parent
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.parent_injective

/--
info: @Cryptix.CertiAkita.QuadPath.draw_injective : ∀ {d e : Cryptix.CertiBlake2b.Digest64} {i j : Fin 32},
  Cryptix.CertiAkita.QuadPath.drawPlace d ↑i = Cryptix.CertiAkita.QuadPath.drawPlace e ↑j → d = e ∧ i = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.draw_injective

/--
info: Cryptix.CertiAkita.QuadPath.draw_ne_parent : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : ℕ)
  (a : Cryptix.CertiAkita.QuadPath.Key),
  Cryptix.CertiAkita.QuadPath.drawPlace d i ≠ Cryptix.CertiAkita.QuadPath.parent a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.draw_ne_parent

/--
info: Cryptix.CertiAkita.QuadPath.place_parent : ∀ (a : Cryptix.CertiAkita.QuadPath.Key),
  Cryptix.CertiAkita.QuadPath.place (Sum.inl a) = Cryptix.CertiAkita.QuadPath.parent a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.place_parent

/--
info: Cryptix.CertiAkita.QuadPath.post_parent : ∀ (a : Cryptix.CertiAkita.QuadPath.Key),
  Cryptix.CertiAkita.QuadPath.postPlace (Sum.inl a) = Cryptix.CertiAkita.QuadPath.parent a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_parent

/--
info: Cryptix.CertiAkita.QuadPath.place_draw : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 1),
  Cryptix.CertiAkita.QuadPath.place (Sum.inr (((), d), i)) = Cryptix.CertiAkita.QuadPath.drawPlace d 3
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.place_draw

/--
info: Cryptix.CertiAkita.QuadPath.post_draw : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 3),
  Cryptix.CertiAkita.QuadPath.postPlace (Sum.inr (((), d), i)) = Cryptix.CertiAkita.QuadPath.drawPlace d ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_draw

/--
info: Cryptix.CertiAkita.QuadPath.post_ne_draw : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 3)
  (e : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.QuadPath.drawPlace d ↑i ≠ Cryptix.CertiAkita.QuadPath.drawPlace e 3
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.post_ne_draw

/--
info: Cryptix.CertiAkita.QuadPath.off_post : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 3),
  Cryptix.CertiAkita.QuadPath.drawPlace d ↑i ∉ Set.range ⇑Cryptix.CertiAkita.QuadPath.place
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.off_post

/--
info: Cryptix.CertiAkita.QuadPath.draw_off_post : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.QuadPath.drawPlace d 3 ∉ Set.range ⇑Cryptix.CertiAkita.QuadPath.postPlace
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.draw_off_post

/--
info: Cryptix.CertiAkita.QuadPath.off_gold : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 80),
  Cryptix.CertiAkita.LinkCoin.goldPlace d i ∉ Set.range ⇑Cryptix.CertiAkita.QuadPath.place
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.off_gold

/--
info: Cryptix.CertiAkita.QuadPath.off_sign : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 262144),
  Cryptix.CertiAkita.LinkCoin.signPlace d i ∉ Set.range ⇑Cryptix.CertiAkita.QuadPath.place
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.off_sign

/--
info: Cryptix.CertiAkita.QuadPath.off_session : ∀ (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.QuadPath.sessionPlace r d ∉ Set.range ⇑Cryptix.CertiAkita.QuadPath.place
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.off_session

/--
info: Cryptix.CertiAkita.QuadPath.gold_off_post : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 80),
  Cryptix.CertiAkita.LinkCoin.goldPlace d i ∉ Set.range ⇑Cryptix.CertiAkita.QuadPath.postPlace
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.gold_off_post

/--
info: Cryptix.CertiAkita.QuadPath.sign_off_post : ∀ (d : Cryptix.CertiBlake2b.Digest64) (i : Fin 262144),
  Cryptix.CertiAkita.LinkCoin.signPlace d i ∉ Set.range ⇑Cryptix.CertiAkita.QuadPath.postPlace
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.sign_off_post

/--
info: Cryptix.CertiAkita.QuadPath.session_off_post : ∀ (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.QuadPath.sessionPlace r d ∉ Set.range ⇑Cryptix.CertiAkita.QuadPath.postPlace
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.session_off_post

/--
info: @Cryptix.CertiAkita.QuadPath.session_injective : ∀ {r d r' d' : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.QuadPath.sessionPlace r d = Cryptix.CertiAkita.QuadPath.sessionPlace r' d' → r = r' ∧ d = d'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.session_injective

/--
info: Cryptix.CertiAkita.QuadPath.density_pos : 0 < Cryptix.CertiAkita.QuadPath.density
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.density_pos

/--
info: Cryptix.CertiAkita.QuadPath.checkRow_rate : ∀ (t : Cryptix.CertiAkita.QuadRound.Target)
  (s : Cryptix.CertiAkita.QuadRound.Cursor) (m : Cryptix.CertiAkita.QuadPath.Message),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadPath.checkRow t s m) Cryptix.CertiAkita.QuadPath.density
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.checkRow_rate

/--
info: Cryptix.CertiAkita.QuadPath.test_rate : ∀ (L : Cryptix.CertiAkita.QuadPath.Policy)
  (get : Cryptix.CertiAkita.QuadPath.Rows) (ms : List Cryptix.CertiAkita.QuadPath.Key),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadPath.test L get ms) Cryptix.CertiAkita.QuadPath.density
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.test_rate

/--
info: @Cryptix.CertiAkita.QuadPath.starting : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {h : Cryptix.CertiAkita.QuadWire.Header}
  (ok : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire h) {L : Cryptix.CertiAkita.QuadPath.Policy}
  {t : Cryptix.CertiAkita.QuadRound.Target},
  L ok.startKey ok.bindKey (Cryptix.CertiAkita.LinkDigest.toDigest h.state) = some t →
    Cryptix.CertiAkita.QuadPath.Before L (Cryptix.CertiAkita.QuadPath.chosen ok)
      (H ∘ ⇑Cryptix.CertiAkita.QuadPath.place) 0 t (Cryptix.CertiAkita.QuadRound.beginAt t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.starting

/--
info: @Cryptix.CertiAkita.QuadPath.Before.advance : ∀ {L : Cryptix.CertiAkita.QuadPath.Policy}
  {t : Cryptix.CertiAkita.QuadRound.Target} {p : Cryptix.CertiAkita.QuadPath.Input}
  {G : Cryptix.CertiAkita.QuadPath.Full} {j : ℕ} {s : Cryptix.CertiAkita.QuadRound.Cursor}
  {a b r : Cryptix.CertiAkita.QuadField.E},
  Cryptix.CertiAkita.QuadPath.Before L p G j t s →
    Cryptix.CertiAkita.QuadPath.parse
          (Cryptix.CertiAkita.QuadPath.message p j (Cryptix.CertiAkita.QuadPath.state p G j)) =
        some (a, b) →
      Cryptix.CertiAkita.QuadDraw.draw?
            (Cryptix.CertiAkita.QuadPath.rows G (Cryptix.CertiAkita.QuadPath.state p G (j + 1)) 0) =
          some r →
        Cryptix.CertiAkita.QuadPath.Before L p G (j + 1) t (Cryptix.CertiAkita.QuadRound.step s a b r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.Before.advance

/--
info: @Cryptix.CertiAkita.QuadPath.state_step : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {h : Cryptix.CertiAkita.QuadWire.Header}
  (ok : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire h) {j : ℕ},
  j < nv →
    ∀ (d : Cryptix.CertiFRI.P3.Digest64),
      Cryptix.CertiAkita.QuadPath.state (Cryptix.CertiAkita.QuadPath.chosen ok) (H ∘ ⇑Cryptix.CertiAkita.QuadPath.place)
            j =
          Cryptix.CertiAkita.LinkDigest.toDigest d →
        Cryptix.CertiAkita.QuadPath.state (Cryptix.CertiAkita.QuadPath.chosen ok)
            (H ∘ ⇑Cryptix.CertiAkita.QuadPath.place) (j + 1) =
          Cryptix.CertiAkita.LinkDigest.toDigest (Cryptix.CertiAkita.QuadPath.next H wire j d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.state_step

/--
info: @Cryptix.CertiAkita.QuadPath.prefix_succ : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {wire : ByteArray}
  {h : Cryptix.CertiAkita.QuadWire.Header} {j : ℕ} (u : Cryptix.CertiAkita.QuadWire.Progress),
  Cryptix.CertiAkita.QuadPath.prefix? H wire h (j + 1) = some u →
    ∃ v a b r,
      Cryptix.CertiAkita.QuadPath.prefix? H wire h j = some v ∧
        Cryptix.CertiAkita.QuadField.read? wire (Cryptix.CertiAkita.QuadWire.offset j) = some a ∧
          Cryptix.CertiAkita.QuadField.read? wire (Cryptix.CertiAkita.QuadWire.offset j + 32) = some b ∧
            Cryptix.CertiAkita.QuadDraw.draw?
                  ((Cryptix.CertiAkita.QuadPath.channel H).draw (Cryptix.CertiAkita.QuadPath.next H wire j v.state) 3) =
                some r ∧
              u =
                { state := Cryptix.CertiAkita.QuadPath.next H wire j v.state, point := v.point.push r,
                  claim := Cryptix.CertiAkita.QuadWire.update v.claim a b r }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadPath.prefix_succ

/--
info: Cryptix.CertiAkita.QuadRound.eval : ∀ (s : Cryptix.CertiAkita.QuadRound.Cursor)
  (a b r : Cryptix.CertiAkita.QuadField.E),
  Polynomial.eval (Cryptix.CertiAkita.QuadField.model r) (Cryptix.CertiAkita.QuadRound.poly s a b) =
    Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadRound.step s a b r).value
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRound.eval

/--
info: Cryptix.CertiAkita.QuadRound.ends : ∀ (s : Cryptix.CertiAkita.QuadRound.Cursor) (a b : Cryptix.CertiAkita.QuadField.E),
  Polynomial.eval 0 (Cryptix.CertiAkita.QuadRound.poly s a b) +
      Polynomial.eval 1 (Cryptix.CertiAkita.QuadRound.poly s a b) =
    Cryptix.CertiAkita.QuadField.model s.value
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRound.ends

/--
info: Cryptix.CertiAkita.QuadRound.degree : ∀ (s : Cryptix.CertiAkita.QuadRound.Cursor)
  (a b : Cryptix.CertiAkita.QuadField.E), (Cryptix.CertiAkita.QuadRound.poly s a b).natDegree ≤ 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRound.degree

/--
info: Cryptix.CertiAkita.QuadRound.hit_rate : ∀ (t : Cryptix.CertiAkita.QuadRound.Target)
  (s : Cryptix.CertiAkita.QuadRound.Cursor) (a b : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun d => ∃ r, Cryptix.CertiAkita.QuadDraw.draw? d = some r ∧ Cryptix.CertiAkita.QuadRound.Hit t s a b r)
    (2 / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadRound.hit_rate

/--
info: 'Cryptix.CertiAkita.QuadPath.recover_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.recover_step

/--
info: 'Cryptix.CertiAkita.QuadPath.recover_frozen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.recover_frozen

/--
info: 'Cryptix.CertiAkita.QuadPath.event_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.event_iff

/--
info: 'Cryptix.CertiAkita.QuadPath.separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.separated

/--
info: 'Cryptix.CertiAkita.QuadPath.steps_size' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.steps_size

/--
info: 'Cryptix.CertiAkita.QuadPath.layout' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.layout

/--
info: 'Cryptix.CertiAkita.QuadPath.path_eq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.path_eq

/--
info: 'Cryptix.CertiAkita.QuadPath.overlay_keys' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.overlay_keys

/--
info: 'Cryptix.CertiAkita.QuadPath.prior_length' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.prior_length

/--
info: 'Cryptix.CertiAkita.QuadPath.prior_mem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.prior_mem

/--
info: 'Cryptix.CertiAkita.QuadPath.prior_overlay' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.prior_overlay

/--
info: 'Cryptix.CertiAkita.QuadPath.first_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.first_bound

/--
info: 'Cryptix.CertiAkita.QuadPath.Recorded.uncons' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.Recorded.uncons

/--
info: 'Cryptix.CertiAkita.QuadPath.Recorded.take' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.Recorded.take

/--
info: 'Cryptix.CertiAkita.QuadPath.Recorded.fresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.Recorded.fresh

/--
info: 'Cryptix.CertiAkita.QuadPath.good_plenty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.good_plenty

/--
info: 'Cryptix.CertiAkita.QuadPath.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.live

/--
info: 'Cryptix.CertiAkita.QuadPath.found' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.found

/--
info: 'Cryptix.CertiAkita.QuadPath.select_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.select_eq

/--
info: 'Cryptix.CertiAkita.QuadPath.chosen_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.chosen_seed

/--
info: 'Cryptix.CertiAkita.QuadPath.chosen_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.chosen_key

/--
info: 'Cryptix.CertiAkita.QuadPath.chosen_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.chosen_state

/--
info: 'Cryptix.CertiAkita.QuadPath.slice_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.slice_size

/--
info: 'Cryptix.CertiAkita.QuadPath.message_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.message_body

/--
info: 'Cryptix.CertiAkita.QuadPath.read_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.read_slice

/--
info: 'Cryptix.CertiAkita.QuadPath.parse_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.parse_body

/--
info: 'Cryptix.CertiAkita.QuadPath.fixed_gold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.fixed_gold

/--
info: 'Cryptix.CertiAkita.QuadPath.fixed_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.fixed_signs

/--
info: 'Cryptix.CertiAkita.QuadPath.fixed_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.fixed_post

/--
info: 'Cryptix.CertiAkita.QuadPath.fixed_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.fixed_kernel

/--
info: 'Cryptix.CertiAkita.QuadPath.root_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.root_eq

/--
info: 'Cryptix.CertiAkita.QuadPath.policy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.policy_eq

/--
info: 'Cryptix.CertiAkita.QuadPath.second_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.second_bound

/--
info: 'Cryptix.CertiAkita.QuadPath.d0_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.d0_parent

/--
info: 'Cryptix.CertiAkita.QuadPath.d1_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.d1_parent

/--
info: 'Cryptix.CertiAkita.QuadPath.post_prior_splice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_prior_splice

/--
info: 'Cryptix.CertiAkita.QuadPath.post_view_splice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_view_splice

/--
info: 'Cryptix.CertiAkita.QuadPath.post_parent_splice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_parent_splice

/--
info: 'Cryptix.CertiAkita.QuadPath.channel_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.channel_post

/--
info: 'Cryptix.CertiAkita.QuadPath.channel_post_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.channel_post_row

/--
info: 'Cryptix.CertiAkita.QuadPath.post_gold_view' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_gold_view

/--
info: 'Cryptix.CertiAkita.QuadPath.post_sign_view' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_sign_view

/--
info: 'Cryptix.CertiAkita.QuadPath.post_gold_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_gold_fixed

/--
info: 'Cryptix.CertiAkita.QuadPath.post_sign_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_sign_fixed

/--
info: 'Cryptix.CertiAkita.QuadPath.post_session_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_session_fixed

/--
info: 'Cryptix.CertiAkita.QuadPath.post_draw_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_draw_fixed

/--
info: 'Cryptix.CertiAkita.QuadPath.fixed_price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.fixed_price

/--
info: 'Cryptix.CertiAkita.QuadPath.round_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.round_bound

/--
info: 'Cryptix.CertiAkita.QuadPath.marked_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.marked_bound

/--
info: 'Cryptix.CertiAkita.QuadPath.seed_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.seed_blake

/--
info: 'Cryptix.CertiAkita.QuadPath.sign_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.sign_blake

/--
info: 'Cryptix.CertiAkita.QuadPath.signs_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.signs_blake

/--
info: 'Cryptix.CertiAkita.QuadPath.bind_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.bind_blake

/--
info: 'Cryptix.CertiAkita.QuadPath.step_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.step_blake

/--
info: 'Cryptix.CertiAkita.QuadPath.draw_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.draw_blake

/--
info: 'Cryptix.CertiAkita.QuadPath.session_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.session_blake

/--
info: 'Cryptix.CertiAkita.QuadPath.channel_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.channel_blake

/--
info: 'Cryptix.CertiAkita.QuadPath.channel_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.channel_seed

/--
info: 'Cryptix.CertiAkita.QuadPath.channel_gold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.channel_gold

/--
info: 'Cryptix.CertiAkita.QuadPath.channel_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.channel_sign

/--
info: 'Cryptix.CertiAkita.QuadPath.channel_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.channel_bind

/--
info: 'Cryptix.CertiAkita.QuadPath.channel_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.channel_step

/--
info: 'Cryptix.CertiAkita.QuadPath.channel_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.channel_draw

/--
info: 'Cryptix.CertiAkita.QuadPath.channel_session' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.channel_session

/--
info: 'Cryptix.CertiAkita.QuadPath.bind_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.bind_size

/--
info: 'Cryptix.CertiAkita.QuadPath.step_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.step_size

/--
info: 'Cryptix.CertiAkita.QuadPath.bind_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.bind_injective

/--
info: 'Cryptix.CertiAkita.QuadPath.step_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.step_injective

/--
info: 'Cryptix.CertiAkita.QuadPath.parent_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.parent_code

/--
info: 'Cryptix.CertiAkita.QuadPath.draw_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.draw_code

/--
info: 'Cryptix.CertiAkita.QuadPath.session_code' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.session_code

/--
info: 'Cryptix.CertiAkita.QuadPath.bind_message' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.bind_message

/--
info: 'Cryptix.CertiAkita.QuadPath.step_message' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.step_message

/--
info: 'Cryptix.CertiAkita.QuadPath.draw_message' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.draw_message

/--
info: 'Cryptix.CertiAkita.QuadPath.parent_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.parent_injective

/--
info: 'Cryptix.CertiAkita.QuadPath.draw_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.draw_injective

/--
info: 'Cryptix.CertiAkita.QuadPath.draw_ne_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.draw_ne_parent

/--
info: 'Cryptix.CertiAkita.QuadPath.place_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.place_parent

/--
info: 'Cryptix.CertiAkita.QuadPath.post_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_parent

/--
info: 'Cryptix.CertiAkita.QuadPath.place_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.place_draw

/--
info: 'Cryptix.CertiAkita.QuadPath.post_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_draw

/--
info: 'Cryptix.CertiAkita.QuadPath.post_ne_draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.post_ne_draw

/--
info: 'Cryptix.CertiAkita.QuadPath.off_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.off_post

/--
info: 'Cryptix.CertiAkita.QuadPath.draw_off_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.draw_off_post

/--
info: 'Cryptix.CertiAkita.QuadPath.off_gold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.off_gold

/--
info: 'Cryptix.CertiAkita.QuadPath.off_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.off_sign

/--
info: 'Cryptix.CertiAkita.QuadPath.off_session' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.off_session

/--
info: 'Cryptix.CertiAkita.QuadPath.gold_off_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.gold_off_post

/--
info: 'Cryptix.CertiAkita.QuadPath.sign_off_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.sign_off_post

/--
info: 'Cryptix.CertiAkita.QuadPath.session_off_post' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.session_off_post

/--
info: 'Cryptix.CertiAkita.QuadPath.session_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.session_injective

/--
info: 'Cryptix.CertiAkita.QuadPath.density_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.density_pos

/--
info: 'Cryptix.CertiAkita.QuadPath.checkRow_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.checkRow_rate

/--
info: 'Cryptix.CertiAkita.QuadPath.test_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.test_rate

/--
info: 'Cryptix.CertiAkita.QuadPath.starting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.starting

/--
info: 'Cryptix.CertiAkita.QuadPath.Before.advance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.Before.advance

/--
info: 'Cryptix.CertiAkita.QuadPath.state_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.state_step

/--
info: 'Cryptix.CertiAkita.QuadPath.prefix_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadPath.prefix_succ

/--
info: 'Cryptix.CertiAkita.QuadRound.eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRound.eval

/--
info: 'Cryptix.CertiAkita.QuadRound.ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRound.ends

/--
info: 'Cryptix.CertiAkita.QuadRound.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRound.degree

/--
info: 'Cryptix.CertiAkita.QuadRound.hit_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadRound.hit_rate
