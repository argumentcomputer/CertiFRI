import CryptixProofs.CertiAkita.LinkResult
import CryptixProofs.CertiAkita.LinkPathSecurity

/-! Ideal parser, concrete specialization and reconstructed header. -/

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.LinkGame.Receipt (H : Cryptix.CertiAkita.LinkDigest.Full) (nv : ℕ) (ctx : ByteArray)
  (root : Cryptix.CertiFRI.P3.Digest64) (air wire : ByteArray) (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (coins : Cryptix.CertiAkita.LinkGame.Fields := Cryptix.CertiAkita.LinkGame.nativeFields) : Prop
number of parameters: 8
fields:
  Cryptix.CertiAkita.LinkGame.Receipt.selected : nv = 30 ∨ nv = 32
  Cryptix.CertiAkita.LinkGame.Receipt.nv_eq : t.nv = nv
  Cryptix.CertiAkita.LinkGame.Receipt.ctxSize : ctx.size = 280
  Cryptix.CertiAkita.LinkGame.Receipt.context : ctx.extract 0 16 = Cryptix.CertiAkita.LinkWire.contextTag
  Cryptix.CertiAkita.LinkGame.Receipt.nonempty : air.size ≠ 0
  Cryptix.CertiAkita.LinkGame.Receipt.airBound : air.size ≤ 2 ^ 20
  Cryptix.CertiAkita.LinkGame.Receipt.length : wire.size = Cryptix.CertiAkita.LinkWire.wireSize nv
  Cryptix.CertiAkita.LinkGame.Receipt.nonce : Cryptix.CertiAkita.LinkWire.unsigned? wire 0 4 = some t.nonce
  Cryptix.CertiAkita.LinkGame.Receipt.work : t.nonce < 16
  Cryptix.CertiAkita.LinkGame.Receipt.seed : Cryptix.CertiAkita.LinkDigest.toDigest t.seed =
      H
        (Sum.inl
          (Cryptix.CertiAkita.LinkDigest.Key.start
            { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air, nonce := ⟨t.nonce, ⋯⟩,
              ctxSize := ⋯, airBound := ⋯ }))
  Cryptix.CertiAkita.LinkGame.Receipt.bindSize : (wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart).size = 17904
  Cryptix.CertiAkita.LinkGame.Receipt.initial : Cryptix.CertiAkita.LinkDigest.toDigest t.state0 =
      H
        (Sum.inl
          (Cryptix.CertiAkita.LinkDigest.Key.bind
            { seed := Cryptix.CertiAkita.LinkDigest.toDigest t.seed,
              reports := wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart, size := ⋯ }))
  Cryptix.CertiAkita.LinkGame.Receipt.gold : List.mapM (coins.gold t.seed)
        (List.range Cryptix.CertiAkita.LinkWire.componentCount) =
      some t.gold.toList
  Cryptix.CertiAkita.LinkGame.Receipt.reports : List.mapM (Cryptix.CertiAkita.LinkWire.report? wire)
        (List.range Cryptix.CertiAkita.LinkWire.reportCount) =
      some t.reports.toList
  Cryptix.CertiAkita.LinkGame.Receipt.moments : List.mapM (Cryptix.CertiAkita.LinkWire.moment? wire)
        (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount)) =
      some t.moments.toList
  Cryptix.CertiAkita.LinkGame.Receipt.r : coins.draw t.state0 0 = some t.r
  Cryptix.CertiAkita.LinkGame.Receipt.s : coins.draw t.state0 1 = some t.s
  Cryptix.CertiAkita.LinkGame.Receipt.w : coins.draw t.state0 2 = some t.w
  Cryptix.CertiAkita.LinkGame.Receipt.rounds : Cryptix.CertiAkita.LinkGame.Ordered H wire
      (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) nv
      { state := t.finalState, bodies := t.bodies, point := t.point }
  Cryptix.CertiAkita.LinkGame.Receipt.session : t.session = coins.session root t.finalState
constructor:
  Cryptix.CertiAkita.LinkGame.Receipt.mk {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx : ByteArray}
    {root : Cryptix.CertiFRI.P3.Digest64} {air wire : ByteArray} {t : Cryptix.CertiAkita.LinkWire.Transcript}
    {coins : optParam Cryptix.CertiAkita.LinkGame.Fields Cryptix.CertiAkita.LinkGame.nativeFields}
    (selected : nv = 30 ∨ nv = 32) (nv_eq : t.nv = nv) (ctxSize : ctx.size = 280)
    (context : ctx.extract 0 16 = Cryptix.CertiAkita.LinkWire.contextTag) (nonempty : air.size ≠ 0)
    (airBound : air.size ≤ 2 ^ 20) (length : wire.size = Cryptix.CertiAkita.LinkWire.wireSize nv)
    (nonce : Cryptix.CertiAkita.LinkWire.unsigned? wire 0 4 = some t.nonce) (work : t.nonce < 16)
    (seed :
      Cryptix.CertiAkita.LinkDigest.toDigest t.seed =
        H
          (Sum.inl
            (Cryptix.CertiAkita.LinkDigest.Key.start
              { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air, nonce := ⟨t.nonce, work⟩,
                ctxSize := ctxSize, airBound := airBound })))
    (bindSize : (wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart).size = 17904)
    (initial :
      Cryptix.CertiAkita.LinkDigest.toDigest t.state0 =
        H
          (Sum.inl
            (Cryptix.CertiAkita.LinkDigest.Key.bind
              { seed := Cryptix.CertiAkita.LinkDigest.toDigest t.seed,
                reports := wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart, size := bindSize })))
    (gold : List.mapM (coins.gold t.seed) (List.range Cryptix.CertiAkita.LinkWire.componentCount) = some t.gold.toList)
    (reports :
      List.mapM (Cryptix.CertiAkita.LinkWire.report? wire) (List.range Cryptix.CertiAkita.LinkWire.reportCount) =
        some t.reports.toList)
    (moments :
      List.mapM (Cryptix.CertiAkita.LinkWire.moment? wire)
          (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount)) =
        some t.moments.toList)
    (r : coins.draw t.state0 0 = some t.r) (s : coins.draw t.state0 1 = some t.s) (w : coins.draw t.state0 2 = some t.w)
    (rounds :
      Cryptix.CertiAkita.LinkGame.Ordered H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) nv
        { state := t.finalState, bodies := t.bodies, point := t.point })
    (session : t.session = coins.session root t.finalState) :
    Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.Receipt

/--
info: def Cryptix.CertiAkita.LinkGame.row : Cryptix.CertiAkita.LinkDigest.Full →
  Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkDigest.Row :=
fun H d j => H (Sum.inr (((), d), j))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.row

/--
info: def Cryptix.CertiAkita.LinkGame.seed? : Cryptix.CertiAkita.LinkDigest.Full →
  ByteArray → Cryptix.CertiFRI.P3.Digest64 → ByteArray → ℕ → Option Cryptix.CertiFRI.P3.Digest64 :=
fun H ctx root air nonce =>
  if h : ctx.size = 280 ∧ air.size ≤ 2 ^ 20 ∧ nonce < 16 then
    some
      (Cryptix.CertiBlake2b.P3Bridge.toP3Digest
        (H
          (Sum.inl
            (Cryptix.CertiAkita.LinkDigest.Key.start
              { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air,
                nonce := ⟨nonce, Cryptix.CertiAkita.LinkGame.seed?._proof_1 ctx air nonce h⟩,
                ctxSize := Cryptix.CertiAkita.LinkGame.seed?._proof_2 ctx air nonce h,
                airBound := Cryptix.CertiAkita.LinkGame.seed?._proof_3 ctx air nonce h }))))
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.seed?

/--
info: def Cryptix.CertiAkita.LinkGame.bind? : Cryptix.CertiAkita.LinkDigest.Full →
  Cryptix.CertiFRI.P3.Digest64 → ByteArray → Option Cryptix.CertiFRI.P3.Digest64 :=
fun H seed wire =>
  if h : (wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart).size = 17904 then
    some
      (Cryptix.CertiBlake2b.P3Bridge.toP3Digest
        (H
          (Sum.inl
            (Cryptix.CertiAkita.LinkDigest.Key.bind
              { seed := Cryptix.CertiAkita.LinkDigest.toDigest seed,
                reports := wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart, size := h }))))
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.bind?

/--
info: def Cryptix.CertiAkita.LinkGame.start : ℕ → ℕ :=
fun i => Cryptix.CertiAkita.LinkWire.roundsStart + 32 * i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.start

/--
info: def Cryptix.CertiAkita.LinkGame.round? : Cryptix.CertiAkita.LinkDigest.Full →
  ByteArray → Cryptix.CertiAkita.LinkWire.Rounds → ℕ → Option Cryptix.CertiAkita.LinkWire.Rounds :=
fun H wire t i => do
  let c0 ← Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkGame.start i)
  let c2 ← Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkGame.start i + 16)
  if hi : i < 32 then
      have d :=
        H
          (Sum.inl
            (Cryptix.CertiAkita.LinkDigest.Key.step
              { prev := Cryptix.CertiAkita.LinkDigest.toDigest t.state, index := ⟨i, hi⟩, c0 := c0, c2 := c2 }));
      do
      let x ← Cryptix.CertiAkita.LinkDigest.read (Cryptix.CertiAkita.LinkGame.row H d)
      pure
          { state := Cryptix.CertiBlake2b.P3Bridge.toP3Digest d, bodies := t.bodies.push #[c0, c2],
            point := t.point.push x }
    else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.round?

/--
info: structure Cryptix.CertiAkita.LinkGame.Fields : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkGame.Fields.gold : Cryptix.CertiFRI.P3.Digest64 → ℕ → Option Cryptix.CertiFRI.P3.Goldilocks
  Cryptix.CertiAkita.LinkGame.Fields.draw : Cryptix.CertiFRI.P3.Digest64 → ℕ → Option Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.LinkGame.Fields.session : Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Digest64
constructor:
  Cryptix.CertiAkita.LinkGame.Fields.mk
    (gold : Cryptix.CertiFRI.P3.Digest64 → ℕ → Option Cryptix.CertiFRI.P3.Goldilocks)
    (draw : Cryptix.CertiFRI.P3.Digest64 → ℕ → Option Cryptix.CertiAkita.Fp128.F)
    (session : Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Digest64) :
    Cryptix.CertiAkita.LinkGame.Fields
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.Fields

/--
info: def Cryptix.CertiAkita.LinkGame.nativeFields : Cryptix.CertiAkita.LinkGame.Fields :=
{ gold := Cryptix.CertiAkita.LinkWire.gold?, draw := Cryptix.CertiAkita.LinkWire.draw?,
  session := Cryptix.CertiAkita.LinkWire.sessionHash }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.nativeFields

/--
info: def Cryptix.CertiAkita.LinkGame.replay? : Cryptix.CertiAkita.LinkDigest.Full →
  ℕ →
    ByteArray →
      Cryptix.CertiFRI.P3.Digest64 →
        ByteArray →
          ByteArray →
            optParam Cryptix.CertiAkita.LinkGame.Fields Cryptix.CertiAkita.LinkGame.nativeFields →
              Option Cryptix.CertiAkita.LinkWire.Transcript :=
fun H nv ctx root air wire coins => do
  guard (nv = 30 ∨ nv = 32)
  guard
      ((Cryptix.CertiAkita.LinkWire.validContext ctx && air.size != 0 &&
          wire.size == Cryptix.CertiAkita.LinkWire.wireSize nv) =
        true)
  let nonce ← Cryptix.CertiAkita.LinkWire.unsigned? wire 0 4
  guard (nonce < 16)
  let seed ← Cryptix.CertiAkita.LinkGame.seed? H ctx root air nonce
  let gold ← List.mapM (coins.gold seed) (List.range Cryptix.CertiAkita.LinkWire.componentCount)
  let reports ←
    List.mapM (Cryptix.CertiAkita.LinkWire.report? wire) (List.range Cryptix.CertiAkita.LinkWire.reportCount)
  let moments ←
    List.mapM (Cryptix.CertiAkita.LinkWire.moment? wire)
        (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount))
  let state0 ← Cryptix.CertiAkita.LinkGame.bind? H seed wire
  let r ← coins.draw state0 0
  let s ← coins.draw state0 1
  let w ← coins.draw state0 2
  let rounds ←
    List.foldlM (Cryptix.CertiAkita.LinkGame.round? H wire) { state := state0, bodies := #[], point := #[] }
        (List.range nv)
  pure
      { nv := nv, nonce := nonce, reports := reports.toArray, moments := moments.toArray, seed := seed,
        gold := gold.toArray, state0 := state0, r := r, s := s, w := w, bodies := rounds.bodies, point := rounds.point,
        finalState := rounds.state, session := coins.session root rounds.state }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.replay?

/--
info: def Cryptix.CertiAkita.LinkGame.coeffs : ByteArray → ℕ → Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.Fp128.F :=
fun wire i =>
  ((Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkGame.start i)).getD 0,
    (Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkGame.start i + 16)).getD 0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.coeffs

/--
info: def Cryptix.CertiAkita.LinkGame.stateAt : Cryptix.CertiAkita.LinkDigest.Full →
  ByteArray → Cryptix.CertiBlake2b.Digest64 → ℕ → Cryptix.CertiBlake2b.Digest64 :=
fun H wire initial x => Nat.brecOn x (Cryptix.CertiAkita.LinkGame.stateAt._f H wire initial)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.stateAt

/--
info: def Cryptix.CertiAkita.LinkGame.AtRound : Cryptix.CertiAkita.LinkDigest.Full →
  ByteArray →
    Cryptix.CertiBlake2b.Digest64 →
      ℕ → Option (Array Cryptix.CertiAkita.Fp128.F) → Option Cryptix.CertiAkita.Fp128.F → Prop :=
fun H wire initial i values point =>
  ∃ (hi : i < 32),
    ∃ c0 c2 x,
      values = some #[c0, c2] ∧
        point = some x ∧
          Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkGame.start i) = some c0 ∧
            Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkGame.start i + 16) = some c2 ∧
              Cryptix.CertiAkita.LinkGame.coeffs wire i = (c0, c2) ∧
                Cryptix.CertiAkita.LinkWire.body wire i =
                    Cryptix.CertiAkita.Fp128.le 16 ↑c0 ++ Cryptix.CertiAkita.Fp128.le 16 ↑c2 ∧
                  Cryptix.CertiAkita.LinkGame.stateAt H wire initial (i + 1) =
                      H
                        (Sum.inl
                          (Cryptix.CertiAkita.LinkDigest.Key.step
                            { prev := Cryptix.CertiAkita.LinkGame.stateAt H wire initial i, index := ⟨i, hi⟩, c0 := c0,
                              c2 := c2 })) ∧
                    Cryptix.CertiAkita.LinkDigest.read
                        (Cryptix.CertiAkita.LinkGame.row H
                          (Cryptix.CertiAkita.LinkGame.stateAt H wire initial (i + 1))) =
                      some x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.AtRound

/--
info: structure Cryptix.CertiAkita.LinkGame.Ordered (H : Cryptix.CertiAkita.LinkDigest.Full) (wire : ByteArray)
  (initial : Cryptix.CertiBlake2b.Digest64) (n : ℕ) (out : Cryptix.CertiAkita.LinkWire.Rounds) : Prop
number of parameters: 5
fields:
  Cryptix.CertiAkita.LinkGame.Ordered.last : Cryptix.CertiAkita.LinkDigest.toDigest out.state =
      Cryptix.CertiAkita.LinkGame.stateAt H wire initial n
  Cryptix.CertiAkita.LinkGame.Ordered.bodies : out.bodies.size = n
  Cryptix.CertiAkita.LinkGame.Ordered.point : out.point.size = n
  Cryptix.CertiAkita.LinkGame.Ordered.round : ∀ i < n,
      Cryptix.CertiAkita.LinkGame.AtRound H wire initial i out.bodies[i]? out.point[i]?
constructor:
  Cryptix.CertiAkita.LinkGame.Ordered.mk {H : Cryptix.CertiAkita.LinkDigest.Full} {wire : ByteArray}
    {initial : Cryptix.CertiBlake2b.Digest64} {n : ℕ} {out : Cryptix.CertiAkita.LinkWire.Rounds}
    (last : Cryptix.CertiAkita.LinkDigest.toDigest out.state = Cryptix.CertiAkita.LinkGame.stateAt H wire initial n)
    (bodies : out.bodies.size = n) (point : out.point.size = n)
    (round : ∀ i < n, Cryptix.CertiAkita.LinkGame.AtRound H wire initial i out.bodies[i]? out.point[i]?) :
    Cryptix.CertiAkita.LinkGame.Ordered H wire initial n out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkGame.Ordered

/--
info: def Cryptix.CertiAkita.LinkHeader.truncate : Cryptix.CertiAkita.LinkWire.Transcript →
  Cryptix.CertiAkita.LinkWire.Transcript :=
fun t =>
  { nv := t.nv, nonce := t.nonce, reports := t.reports, moments := t.moments, seed := t.seed, gold := t.gold,
    state0 := t.state0, r := t.r, s := t.s, w := t.w, bodies := #[], point := #[], finalState := t.state0,
    session := t.state0 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkHeader.truncate

/--
info: def Cryptix.CertiAkita.LinkHeader.header : Cryptix.CertiAkita.LinkDigest.Seed →
  Cryptix.CertiAkita.LinkDigest.Bind → ByteArray :=
fun s b => Cryptix.CertiAkita.Fp128.le 4 ↑s.nonce ++ b.reports
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkHeader.header

/--
info: def Cryptix.CertiAkita.LinkHeader.parse? : ℕ →
  Cryptix.CertiAkita.LinkDigest.Seed →
    Cryptix.CertiAkita.LinkDigest.Bind →
      Cryptix.CertiBlake2b.Digest64 →
        optParam Cryptix.CertiAkita.LinkGame.Fields Cryptix.CertiAkita.LinkGame.nativeFields →
          Option Cryptix.CertiAkita.LinkWire.Transcript :=
fun nv s b d coins =>
  have wire := Cryptix.CertiAkita.LinkHeader.header s b;
  have seed := Cryptix.CertiBlake2b.P3Bridge.toP3Digest b.seed;
  have state0 := Cryptix.CertiBlake2b.P3Bridge.toP3Digest d;
  do
  let gold ← List.mapM (coins.gold seed) (List.range Cryptix.CertiAkita.LinkWire.componentCount)
  let reports ←
    List.mapM (Cryptix.CertiAkita.LinkWire.report? wire) (List.range Cryptix.CertiAkita.LinkWire.reportCount)
  let moments ←
    List.mapM (Cryptix.CertiAkita.LinkWire.moment? wire)
        (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount))
  let r ← coins.draw state0 0
  let t ← coins.draw state0 1
  let w ← coins.draw state0 2
  pure
      { nv := nv, nonce := ↑s.nonce, reports := reports.toArray, moments := moments.toArray, seed := seed,
        gold := gold.toArray, state0 := state0, r := r, s := t, w := w, bodies := #[], point := #[],
        finalState := state0, session := state0 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkHeader.parse?

/--
info: def Cryptix.CertiAkita.LinkHeader.Agrees : ByteArray → ByteArray → Prop :=
fun x y => ∀ (i : ℕ), 4 ≤ i → i < Cryptix.CertiAkita.LinkWire.roundsStart → x[i]? = y[i]?
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkHeader.Agrees

/--
info: @Cryptix.CertiAkita.LinkGame.Receipt.sizes : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    t.reports.size = 704 ∧ t.moments.size = 5 * 127 ∧ t.gold.size = 5 ∧ t.bodies.size = nv ∧ t.point.size = nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.Receipt.sizes

/--
info: @Cryptix.CertiAkita.LinkGame.Receipt.report_bound : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    ∀ (i : Fin 704), (t.reports.getD (↑i) 0).natAbs ≤ 2 ^ 83
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.Receipt.report_bound

/--
info: @Cryptix.CertiAkita.LinkGame.Receipt.moments_bounded : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.LinkLift.unflatten t.moments)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.Receipt.moments_bounded

/--
info: @Cryptix.CertiAkita.LinkGame.Receipt.round_at : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    ∀ (i : Fin nv),
      Cryptix.CertiAkita.LinkGame.AtRound H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) (↑i) t.bodies[↑i]?
        t.point[↑i]?
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.Receipt.round_at

/--
info: @Cryptix.CertiAkita.LinkGame.Receipt.last : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    Cryptix.CertiAkita.LinkDigest.toDigest t.finalState =
      Cryptix.CertiAkita.LinkGame.stateAt H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.Receipt.last

/--
info: @Cryptix.CertiAkita.LinkGame.Receipt.read_at : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    ∀ (i : Fin nv),
      Cryptix.CertiAkita.LinkDigest.read
          (Cryptix.CertiAkita.LinkGame.row H
            (Cryptix.CertiAkita.LinkGame.stateAt H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) (↑i + 1))) =
        t.point[↑i]?
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.Receipt.read_at

/--
info: @Cryptix.CertiAkita.LinkGame.Receipt.coeffs_at : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins →
    ∀ (i : Fin nv),
      t.bodies[↑i]? =
        some #[(Cryptix.CertiAkita.LinkGame.coeffs wire ↑i).1, (Cryptix.CertiAkita.LinkGame.coeffs wire ↑i).2]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.Receipt.coeffs_at

/--
info: @Cryptix.CertiAkita.LinkGame.concrete_receipt : ∀ {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript},
  air.size ≤ 2 ^ 20 →
    Cryptix.CertiAkita.LinkWire.replay? nv ctx root air wire = some t →
      Cryptix.CertiAkita.LinkGame.Receipt Cryptix.CertiAkita.LinkDigest.fullHash nv ctx root air wire t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.concrete_receipt

/--
info: @Cryptix.CertiAkita.LinkGame.bind_concrete : ∀ {wire : ByteArray} (seed : Cryptix.CertiFRI.P3.Digest64),
  (wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart).size = 17904 →
    Cryptix.CertiAkita.LinkGame.bind? Cryptix.CertiAkita.LinkDigest.fullHash seed wire =
      some (Cryptix.CertiAkita.LinkWire.bodyHash seed wire)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.bind_concrete

/--
info: Cryptix.CertiAkita.LinkGame.replay_concrete : ∀ (nv : ℕ) (ctx : ByteArray) (root : Cryptix.CertiFRI.P3.Digest64)
  (air wire : ByteArray),
  air.size ≤ 2 ^ 20 →
    Cryptix.CertiAkita.LinkGame.replay? Cryptix.CertiAkita.LinkDigest.fullHash nv ctx root air wire =
      Cryptix.CertiAkita.LinkWire.replay? nv ctx root air wire
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.replay_concrete

/--
info: Cryptix.CertiAkita.LinkGame.read_concrete : ∀ (d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.LinkDigest.read
      (Cryptix.CertiAkita.LinkGame.row Cryptix.CertiAkita.LinkDigest.fullHash
        (Cryptix.CertiAkita.LinkDigest.toDigest d)) =
    Cryptix.CertiAkita.LinkWire.draw? d 3
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.read_concrete

/--
info: @Cryptix.CertiAkita.LinkGame.seed_read : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {ctx air : ByteArray}
  {root d : Cryptix.CertiFRI.P3.Digest64} {nonce : ℕ},
  Cryptix.CertiAkita.LinkGame.seed? H ctx root air nonce = some d →
    ∃ (hc : ctx.size = 280) (ha : air.size ≤ 2 ^ 20) (hn : nonce < 16),
      Cryptix.CertiAkita.LinkDigest.toDigest d =
        H
          (Sum.inl
            (Cryptix.CertiAkita.LinkDigest.Key.start
              { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air, nonce := ⟨nonce, hn⟩,
                ctxSize := hc, airBound := ha }))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.seed_read

/--
info: @Cryptix.CertiAkita.LinkGame.bind_read : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {wire : ByteArray}
  {d seed : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.LinkGame.bind? H seed wire = some d →
    ∃ (hs : (wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart).size = 17904),
      Cryptix.CertiAkita.LinkDigest.toDigest d =
        H
          (Sum.inl
            (Cryptix.CertiAkita.LinkDigest.Key.bind
              { seed := Cryptix.CertiAkita.LinkDigest.toDigest seed,
                reports := wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart, size := hs }))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.bind_read

/--
info: @Cryptix.CertiAkita.LinkGame.replay_receipt : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {coins : Cryptix.CertiAkita.LinkGame.Fields},
  Cryptix.CertiAkita.LinkGame.replay? H nv ctx root air wire coins = some t →
    Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.replay_receipt

/--
info: @Cryptix.CertiAkita.LinkGame.bind_size : ∀ {nv : ℕ} {wire : ByteArray},
  wire.size = Cryptix.CertiAkita.LinkWire.wireSize nv →
    (wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart).size = 17904
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.bind_size

/--
info: Cryptix.CertiAkita.LinkGame.round_concrete : ∀ (wire : ByteArray) (t : Cryptix.CertiAkita.LinkWire.Rounds),
  ∀ i < 32,
    Cryptix.CertiAkita.LinkGame.round? Cryptix.CertiAkita.LinkDigest.fullHash wire t i =
      Cryptix.CertiAkita.LinkWire.round? wire t i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.round_concrete

/--
info: @Cryptix.CertiAkita.LinkGame.coefficients : ∀ {wire : ByteArray} {n : ℕ} {c0 c2 : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkGame.start n) = some c0 →
    Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkGame.start n + 16) = some c2 →
      Cryptix.CertiAkita.LinkGame.coeffs wire n = (c0, c2)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.coefficients

/--
info: @Cryptix.CertiAkita.LinkGame.transition : ∀ {wire : ByteArray} {n : ℕ} {c0 c2 : Cryptix.CertiAkita.Fp128.F}
  (H : Cryptix.CertiAkita.LinkDigest.Full) (initial : Cryptix.CertiBlake2b.Digest64) (hi : n < 32),
  Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkGame.start n) = some c0 →
    Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkGame.start n + 16) = some c2 →
      Cryptix.CertiAkita.LinkGame.stateAt H wire initial (n + 1) =
        H
          (Sum.inl
            (Cryptix.CertiAkita.LinkDigest.Key.step
              { prev := Cryptix.CertiAkita.LinkGame.stateAt H wire initial n, index := ⟨n, hi⟩, c0 := c0, c2 := c2 }))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.transition

/--
info: @Cryptix.CertiAkita.LinkGame.Ordered.step : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {wire : ByteArray}
  {initial : Cryptix.CertiBlake2b.Digest64} {n : ℕ} {prev out : Cryptix.CertiAkita.LinkWire.Rounds},
  Cryptix.CertiAkita.LinkGame.Ordered H wire initial n prev →
    Cryptix.CertiAkita.LinkGame.round? H wire prev n = some out →
      Cryptix.CertiAkita.LinkGame.Ordered H wire initial (n + 1) out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.Ordered.step

/--
info: @Cryptix.CertiAkita.LinkGame.ordered : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {wire : ByteArray} {n : ℕ}
  {out : Cryptix.CertiAkita.LinkWire.Rounds} {first : Cryptix.CertiFRI.P3.Digest64},
  List.foldlM (Cryptix.CertiAkita.LinkGame.round? H wire) { state := first, bodies := #[], point := #[] }
        (List.range n) =
      some out →
    Cryptix.CertiAkita.LinkGame.Ordered H wire (Cryptix.CertiAkita.LinkDigest.toDigest first) n out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.ordered

/--
info: @Cryptix.CertiAkita.LinkGame.seed_concrete : ∀ {ctx air : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {nonce : ℕ},
  ctx.size = 280 →
    air.size ≤ 2 ^ 20 →
      nonce < 16 →
        Cryptix.CertiAkita.LinkGame.seed? Cryptix.CertiAkita.LinkDigest.fullHash ctx root air nonce =
          some (Cryptix.CertiAkita.LinkWire.seedHash ctx root air nonce)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.seed_concrete

/--
info: Cryptix.CertiAkita.LinkGame.rounds_concrete : ∀ (wire : ByteArray) (t : Cryptix.CertiAkita.LinkWire.Rounds),
  ∀ nv ≤ 32,
    List.foldlM (Cryptix.CertiAkita.LinkGame.round? Cryptix.CertiAkita.LinkDigest.fullHash wire) t (List.range nv) =
      List.foldlM (Cryptix.CertiAkita.LinkWire.round? wire) t (List.range nv)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkGame.rounds_concrete

/--
info: @Cryptix.CertiAkita.LinkHeader.parsed : ∀ {coins : Cryptix.CertiAkita.LinkGame.Fields}
  {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} (h : Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins),
  Cryptix.CertiAkita.LinkHeader.parse? nv
      { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air, nonce := ⟨t.nonce, h.work⟩,
        ctxSize := h.ctxSize, airBound := h.airBound }
      { seed := Cryptix.CertiAkita.LinkDigest.toDigest t.seed,
        reports := wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart, size := h.bindSize }
      (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) coins =
    some (Cryptix.CertiAkita.LinkHeader.truncate t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkHeader.parsed

/--
info: Cryptix.CertiAkita.LinkHeader.header_size : ∀ (s : Cryptix.CertiAkita.LinkDigest.Seed)
  (b : Cryptix.CertiAkita.LinkDigest.Bind),
  (Cryptix.CertiAkita.LinkHeader.header s b).size = Cryptix.CertiAkita.LinkWire.roundsStart
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkHeader.header_size

/--
info: Cryptix.CertiAkita.LinkHeader.truncate_idem : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  Cryptix.CertiAkita.LinkHeader.truncate (Cryptix.CertiAkita.LinkHeader.truncate t) =
    Cryptix.CertiAkita.LinkHeader.truncate t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkHeader.truncate_idem

/--
info: Cryptix.CertiAkita.LinkHeader.header_agrees : ∀ (s : Cryptix.CertiAkita.LinkDigest.Seed)
  (b : Cryptix.CertiAkita.LinkDigest.Bind) (wire : ByteArray),
  b.reports = wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart →
    Cryptix.CertiAkita.LinkHeader.Agrees (Cryptix.CertiAkita.LinkHeader.header s b) wire
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkHeader.header_agrees

/--
info: @Cryptix.CertiAkita.LinkHeader.Agrees.unsigned : ∀ {x y : ByteArray},
  Cryptix.CertiAkita.LinkHeader.Agrees x y →
    ∀ (start width : ℕ),
      4 ≤ start →
        start + width ≤ Cryptix.CertiAkita.LinkWire.roundsStart →
          Cryptix.CertiAkita.LinkWire.unsigned? x start width = Cryptix.CertiAkita.LinkWire.unsigned? y start width
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkHeader.Agrees.unsigned

/--
info: @Cryptix.CertiAkita.LinkHeader.Agrees.report : ∀ {x y : ByteArray},
  Cryptix.CertiAkita.LinkHeader.Agrees x y →
    ∀ {i : ℕ},
      i < Cryptix.CertiAkita.LinkWire.reportCount →
        Cryptix.CertiAkita.LinkWire.report? x i = Cryptix.CertiAkita.LinkWire.report? y i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkHeader.Agrees.report

/--
info: @Cryptix.CertiAkita.LinkHeader.Agrees.moment : ∀ {x y : ByteArray},
  Cryptix.CertiAkita.LinkHeader.Agrees x y →
    ∀ {i : ℕ},
      i < Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount →
        Cryptix.CertiAkita.LinkWire.moment? x i = Cryptix.CertiAkita.LinkWire.moment? y i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkHeader.Agrees.moment

/--
info: @Cryptix.CertiAkita.LinkHeader.Agrees.reports : ∀ {x y : ByteArray},
  Cryptix.CertiAkita.LinkHeader.Agrees x y →
    List.mapM (Cryptix.CertiAkita.LinkWire.report? x) (List.range Cryptix.CertiAkita.LinkWire.reportCount) =
      List.mapM (Cryptix.CertiAkita.LinkWire.report? y) (List.range Cryptix.CertiAkita.LinkWire.reportCount)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkHeader.Agrees.reports

/--
info: @Cryptix.CertiAkita.LinkHeader.Agrees.moments : ∀ {x y : ByteArray},
  Cryptix.CertiAkita.LinkHeader.Agrees x y →
    List.mapM (Cryptix.CertiAkita.LinkWire.moment? x)
        (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount)) =
      List.mapM (Cryptix.CertiAkita.LinkWire.moment? y)
        (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkHeader.Agrees.moments

/--
info: 'Cryptix.CertiAkita.LinkGame.Receipt.sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.Receipt.sizes

/--
info: 'Cryptix.CertiAkita.LinkGame.Receipt.report_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.Receipt.report_bound

/--
info: 'Cryptix.CertiAkita.LinkGame.Receipt.moments_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.Receipt.moments_bounded

/--
info: 'Cryptix.CertiAkita.LinkGame.Receipt.round_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.Receipt.round_at

/--
info: 'Cryptix.CertiAkita.LinkGame.Receipt.last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.Receipt.last

/--
info: 'Cryptix.CertiAkita.LinkGame.Receipt.read_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.Receipt.read_at

/--
info: 'Cryptix.CertiAkita.LinkGame.Receipt.coeffs_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.Receipt.coeffs_at

/--
info: 'Cryptix.CertiAkita.LinkGame.concrete_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.concrete_receipt

/--
info: 'Cryptix.CertiAkita.LinkGame.bind_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.bind_concrete

/--
info: 'Cryptix.CertiAkita.LinkGame.replay_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.replay_concrete

/--
info: 'Cryptix.CertiAkita.LinkGame.read_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.read_concrete

/--
info: 'Cryptix.CertiAkita.LinkGame.seed_read' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.seed_read

/--
info: 'Cryptix.CertiAkita.LinkGame.bind_read' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.bind_read

/--
info: 'Cryptix.CertiAkita.LinkGame.replay_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.replay_receipt

/--
info: 'Cryptix.CertiAkita.LinkGame.bind_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.bind_size

/--
info: 'Cryptix.CertiAkita.LinkGame.round_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.round_concrete

/--
info: 'Cryptix.CertiAkita.LinkGame.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.coefficients

/--
info: 'Cryptix.CertiAkita.LinkGame.transition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.transition

/--
info: 'Cryptix.CertiAkita.LinkGame.Ordered.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.Ordered.step

/--
info: 'Cryptix.CertiAkita.LinkGame.ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.ordered

/--
info: 'Cryptix.CertiAkita.LinkGame.seed_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.seed_concrete

/--
info: 'Cryptix.CertiAkita.LinkGame.rounds_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkGame.rounds_concrete

/--
info: 'Cryptix.CertiAkita.LinkHeader.parsed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkHeader.parsed

/--
info: 'Cryptix.CertiAkita.LinkHeader.header_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkHeader.header_size

/--
info: 'Cryptix.CertiAkita.LinkHeader.truncate_idem' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkHeader.truncate_idem

/--
info: 'Cryptix.CertiAkita.LinkHeader.header_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkHeader.header_agrees

/--
info: 'Cryptix.CertiAkita.LinkHeader.Agrees.unsigned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkHeader.Agrees.unsigned

/--
info: 'Cryptix.CertiAkita.LinkHeader.Agrees.report' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkHeader.Agrees.report

/--
info: 'Cryptix.CertiAkita.LinkHeader.Agrees.moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkHeader.Agrees.moment

/--
info: 'Cryptix.CertiAkita.LinkHeader.Agrees.reports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkHeader.Agrees.reports

/--
info: 'Cryptix.CertiAkita.LinkHeader.Agrees.moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkHeader.Agrees.moments
