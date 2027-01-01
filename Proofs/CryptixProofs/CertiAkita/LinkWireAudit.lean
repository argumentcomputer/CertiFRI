import CryptixProofs.CertiAkita.LinkResult

/-! Challenge stream, fixed-width reports and canonical messages. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.LinkWire.reportCount : ℕ :=
704
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.reportCount

/--
info: def Cryptix.CertiAkita.LinkWire.reportBound : ℕ :=
2 ^ 83
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.reportBound

/--
info: def Cryptix.CertiAkita.LinkWire.componentCount : ℕ :=
5
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.componentCount

/--
info: def Cryptix.CertiAkita.LinkWire.momentCount : ℕ :=
127
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.momentCount

/--
info: def Cryptix.CertiAkita.LinkWire.momentBound : ℕ :=
2 ^ 85 * 2 ^ 32 * 13 * 64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.momentBound

/--
info: def Cryptix.CertiAkita.LinkWire.momentsStart : ℕ :=
4 + Cryptix.CertiAkita.LinkWire.reportCount * 11
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.momentsStart

/--
info: def Cryptix.CertiAkita.LinkWire.roundsStart : ℕ :=
Cryptix.CertiAkita.LinkWire.momentsStart +
  Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount * 16
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.roundsStart

/--
info: def Cryptix.CertiAkita.LinkWire.wireSize : ℕ → ℕ :=
fun nv => Cryptix.CertiAkita.LinkWire.roundsStart + nv * 32
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.wireSize

/--
info: def Cryptix.CertiAkita.LinkWire.contextTag : ByteArray :=
"IX.Akita.Link.v1".toUTF8
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.contextTag

/--
info: def Cryptix.CertiAkita.LinkWire.validContext : ByteArray → Bool :=
fun ctx => ctx.size == 280 && decide (ctx.extract 0 16 = Cryptix.CertiAkita.LinkWire.contextTag)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.validContext

/--
info: def Cryptix.CertiAkita.LinkWire.unsigned? : ByteArray → ℕ → ℕ → Option ℕ :=
fun bs start width =>
  List.foldlM (fun n i => (fun b => n + b.toNat <<< (8 * i)) <$> bs[start + i]?) 0 (List.range width)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.unsigned?

/--
info: def Cryptix.CertiAkita.LinkWire.report? : ByteArray → ℕ → Option ℤ :=
fun wire i => do
  let raw ← Cryptix.CertiAkita.LinkWire.unsigned? wire (4 + 11 * i) 11
  have x : ℤ := ↑raw - ↑Cryptix.CertiAkita.LinkWire.reportBound
  if x.natAbs ≤ Cryptix.CertiAkita.LinkWire.reportBound then some x else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.report?

/--
info: def Cryptix.CertiAkita.LinkWire.signed128 : ℕ → ℤ :=
fun raw => if raw < 2 ^ 127 then ↑raw else ↑raw - 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.signed128

/--
info: def Cryptix.CertiAkita.LinkWire.moment? : ByteArray → ℕ → Option ℤ :=
fun wire i => do
  let raw ← Cryptix.CertiAkita.LinkWire.unsigned? wire (Cryptix.CertiAkita.LinkWire.momentsStart + 16 * i) 16
  have x : ℤ := Cryptix.CertiAkita.LinkWire.signed128 raw
  if x.natAbs ≤ Cryptix.CertiAkita.LinkWire.momentBound then some x else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.moment?

/--
info: def Cryptix.CertiAkita.LinkWire.seedHash : ByteArray →
  Cryptix.CertiFRI.P3.Digest64 → ByteArray → ℕ → Cryptix.CertiFRI.P3.Digest64 :=
fun ctx root air nonce =>
  Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LSeed01" [ctx, root.toBytes, air, Cryptix.CertiAkita.Fp128.le 4 nonce]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.seedHash

/--
info: def Cryptix.CertiAkita.LinkWire.gold? : Cryptix.CertiFRI.P3.Digest64 → ℕ → Option Cryptix.CertiFRI.P3.Goldilocks :=
fun seed idx =>
  List.findSome?
    (fun trial =>
      have d :=
        Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LGold01"
          [seed.toBytes, Cryptix.CertiAkita.Fp128.le 4 idx, Cryptix.CertiAkita.Fp128.le 4 trial];
      Cryptix.CertiFRI.P3.Goldilocks.ofCanonical? d.w0)
    (List.range 16)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.gold?

/--
info: def Cryptix.CertiAkita.LinkWire.draw? : Cryptix.CertiFRI.P3.Digest64 → ℕ → Option Cryptix.CertiAkita.Fp128.F :=
fun state idx =>
  List.findSome?
    (fun trial =>
      have d :=
        Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LDraw01"
          [state.toBytes, Cryptix.CertiAkita.Fp128.le 4 idx, Cryptix.CertiAkita.Fp128.le 4 trial];
      Cryptix.CertiAkita.Fp128.readScalar? d.toBytes 0)
    (List.range 16)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.draw?

/--
info: def Cryptix.CertiAkita.LinkWire.signBytes : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → ByteArray :=
fun seed side index =>
  if side < 2 ∧ index < 2 ^ 32 then
    have block := fun j =>
      (Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LSign01"
          [seed.toBytes, Cryptix.CertiAkita.Fp128.le 1 side, Cryptix.CertiAkita.Fp128.le 4 index,
            Cryptix.CertiAkita.Fp128.le 4 j]).toBytes;
    block 0 ++ (block 1).extract 0 24
  else ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.signBytes

/--
info: def Cryptix.CertiAkita.LinkWire.sign? : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → ℕ → Option Bool :=
fun seed side index probe => do
  let b ← (Cryptix.CertiAkita.LinkWire.signBytes seed side index)[probe / 8]?
  pure (b.toNat.testBit (probe % 8))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.sign?

/--
info: def Cryptix.CertiAkita.LinkWire.bodyHash : Cryptix.CertiFRI.P3.Digest64 → ByteArray → Cryptix.CertiFRI.P3.Digest64 :=
fun seed wire =>
  Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LBody01"
    [seed.toBytes, wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.bodyHash

/--
info: def Cryptix.CertiAkita.LinkWire.stepHash : Cryptix.CertiFRI.P3.Digest64 →
  ℕ → ByteArray → Cryptix.CertiFRI.P3.Digest64 :=
fun state i body =>
  Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LStep01" [state.toBytes, Cryptix.CertiAkita.Fp128.le 4 i, body]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.stepHash

/--
info: def Cryptix.CertiAkita.LinkWire.sessionHash : Cryptix.CertiFRI.P3.Digest64 →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Digest64 :=
fun root finalState => Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LOpen01" [root.toBytes, finalState.toBytes]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.sessionHash

/--
info: structure Cryptix.CertiAkita.LinkWire.Rounds : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkWire.Rounds.state : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.LinkWire.Rounds.bodies : Array (Array Cryptix.CertiAkita.Fp128.F)
  Cryptix.CertiAkita.LinkWire.Rounds.point : Array Cryptix.CertiAkita.Fp128.F
constructor:
  Cryptix.CertiAkita.LinkWire.Rounds.mk (state : Cryptix.CertiFRI.P3.Digest64)
    (bodies : Array (Array Cryptix.CertiAkita.Fp128.F)) (point : Array Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.LinkWire.Rounds
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.Rounds

/--
info: def Cryptix.CertiAkita.LinkWire.round? : ByteArray →
  Cryptix.CertiAkita.LinkWire.Rounds → ℕ → Option Cryptix.CertiAkita.LinkWire.Rounds :=
fun wire t i =>
  have start := Cryptix.CertiAkita.LinkWire.roundsStart + 32 * i;
  do
  let c0 ← Cryptix.CertiAkita.Fp128.readScalar? wire start
  let c2 ← Cryptix.CertiAkita.Fp128.readScalar? wire (start + 16)
  have state : Cryptix.CertiFRI.P3.Digest64 :=
    Cryptix.CertiAkita.LinkWire.stepHash t.state i (wire.extract start (start + 32))
  let x ← Cryptix.CertiAkita.LinkWire.draw? state 3
  pure { state := state, bodies := t.bodies.push #[c0, c2], point := t.point.push x }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.round?

/--
info: structure Cryptix.CertiAkita.LinkWire.Transcript : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkWire.Transcript.nv : ℕ
  Cryptix.CertiAkita.LinkWire.Transcript.nonce : ℕ
  Cryptix.CertiAkita.LinkWire.Transcript.reports : Array ℤ
  Cryptix.CertiAkita.LinkWire.Transcript.moments : Array ℤ
  Cryptix.CertiAkita.LinkWire.Transcript.seed : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.LinkWire.Transcript.gold : Array Cryptix.CertiFRI.P3.Goldilocks
  Cryptix.CertiAkita.LinkWire.Transcript.state0 : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.LinkWire.Transcript.r : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.LinkWire.Transcript.s : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.LinkWire.Transcript.w : Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.LinkWire.Transcript.bodies : Array (Array Cryptix.CertiAkita.Fp128.F)
  Cryptix.CertiAkita.LinkWire.Transcript.point : Array Cryptix.CertiAkita.Fp128.F
  Cryptix.CertiAkita.LinkWire.Transcript.finalState : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.LinkWire.Transcript.session : Cryptix.CertiFRI.P3.Digest64
constructor:
  Cryptix.CertiAkita.LinkWire.Transcript.mk (nv nonce : ℕ) (reports moments : Array ℤ)
    (seed : Cryptix.CertiFRI.P3.Digest64) (gold : Array Cryptix.CertiFRI.P3.Goldilocks)
    (state0 : Cryptix.CertiFRI.P3.Digest64) (r s w : Cryptix.CertiAkita.Fp128.F)
    (bodies : Array (Array Cryptix.CertiAkita.Fp128.F)) (point : Array Cryptix.CertiAkita.Fp128.F)
    (finalState session : Cryptix.CertiFRI.P3.Digest64) : Cryptix.CertiAkita.LinkWire.Transcript
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.Transcript

/--
info: def Cryptix.CertiAkita.LinkWire.Transcript.moment? : Cryptix.CertiAkita.LinkWire.Transcript → ℕ → ℕ → Option ℤ :=
fun t component power =>
  if component < Cryptix.CertiAkita.LinkWire.componentCount ∧ power < Cryptix.CertiAkita.LinkWire.momentCount then
    t.moments[component * Cryptix.CertiAkita.LinkWire.momentCount + power]?
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.Transcript.moment?

/--
info: def Cryptix.CertiAkita.LinkWire.replay? : ℕ →
  ByteArray → Cryptix.CertiFRI.P3.Digest64 → ByteArray → ByteArray → Option Cryptix.CertiAkita.LinkWire.Transcript :=
fun nv ctx root air wire => do
  guard (nv = 30 ∨ nv = 32)
  guard
      ((Cryptix.CertiAkita.LinkWire.validContext ctx && air.size != 0 &&
          wire.size == Cryptix.CertiAkita.LinkWire.wireSize nv) =
        true)
  let nonce ← Cryptix.CertiAkita.LinkWire.unsigned? wire 0 4
  guard (nonce < 16)
  have seed : Cryptix.CertiFRI.P3.Digest64 := Cryptix.CertiAkita.LinkWire.seedHash ctx root air nonce
  let gold ← List.mapM (Cryptix.CertiAkita.LinkWire.gold? seed) (List.range Cryptix.CertiAkita.LinkWire.componentCount)
  let reports ←
    List.mapM (Cryptix.CertiAkita.LinkWire.report? wire) (List.range Cryptix.CertiAkita.LinkWire.reportCount)
  let moments ←
    List.mapM (Cryptix.CertiAkita.LinkWire.moment? wire)
        (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount))
  have state0 : Cryptix.CertiFRI.P3.Digest64 := Cryptix.CertiAkita.LinkWire.bodyHash seed wire
  let r ← Cryptix.CertiAkita.LinkWire.draw? state0 0
  let s ← Cryptix.CertiAkita.LinkWire.draw? state0 1
  let w ← Cryptix.CertiAkita.LinkWire.draw? state0 2
  let rounds ←
    List.foldlM (Cryptix.CertiAkita.LinkWire.round? wire) { state := state0, bodies := #[], point := #[] }
        (List.range nv)
  pure
      { nv := nv, nonce := nonce, reports := reports.toArray, moments := moments.toArray, seed := seed,
        gold := gold.toArray, state0 := state0, r := r, s := s, w := w, bodies := rounds.bodies, point := rounds.point,
        finalState := rounds.state, session := Cryptix.CertiAkita.LinkWire.sessionHash root rounds.state }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.replay?

/--
info: def Cryptix.CertiAkita.LinkWire.parse? : ℕ →
  ByteArray → ByteArray → ByteArray → ByteArray → Option Cryptix.CertiAkita.LinkWire.Transcript :=
fun nv ctx root air wire => do
  let digest ← Cryptix.CertiFRI.P3.Digest64.ofBytes? root
  Cryptix.CertiAkita.LinkWire.replay? nv ctx digest air wire
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.parse?

/--
info: def Cryptix.CertiAkita.LinkWire.Earliest : {A : Type} → (ℕ → Option A) → A → Prop :=
fun {A} f v => ∃ trial < 16, f trial = some v ∧ ∀ k < trial, f k = none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.Earliest

/--
info: def Cryptix.CertiAkita.LinkWire.goldTrial : Cryptix.CertiFRI.P3.Digest64 →
  ℕ → ℕ → Option Cryptix.CertiFRI.P3.Goldilocks :=
fun seed idx trial =>
  have d :=
    Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LGold01"
      [seed.toBytes, Cryptix.CertiAkita.Fp128.le 4 idx, Cryptix.CertiAkita.Fp128.le 4 trial];
  Cryptix.CertiFRI.P3.Goldilocks.ofCanonical? d.w0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.goldTrial

/--
info: def Cryptix.CertiAkita.LinkWire.fieldTrial : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Option Cryptix.CertiAkita.Fp128.F :=
fun state idx trial =>
  have d :=
    Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LDraw01"
      [state.toBytes, Cryptix.CertiAkita.Fp128.le 4 idx, Cryptix.CertiAkita.Fp128.le 4 trial];
  Cryptix.CertiAkita.Fp128.readScalar? d.toBytes 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.fieldTrial

/--
info: structure Cryptix.CertiAkita.LinkWire.Reads {A : Type} (n : ℕ) (f : ℕ → Option A) (out : Array A) : Prop
number of parameters: 4
fields:
  Cryptix.CertiAkita.LinkWire.Reads.size : out.size = n
  Cryptix.CertiAkita.LinkWire.Reads.get : ∀ i < n, f i = out[i]?
constructor:
  Cryptix.CertiAkita.LinkWire.Reads.mk {A : Type} {n : ℕ} {f : ℕ → Option A} {out : Array A} (size : out.size = n)
    (get : ∀ i < n, f i = out[i]?) : Cryptix.CertiAkita.LinkWire.Reads n f out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.Reads

/--
info: structure Cryptix.CertiAkita.LinkWire.Receipt (nv : ℕ) (ctx root air wire : ByteArray)
  (t : Cryptix.CertiAkita.LinkWire.Transcript) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.LinkWire.Receipt.selected : nv = 30 ∨ nv = 32
  Cryptix.CertiAkita.LinkWire.Receipt.nv_eq : t.nv = nv
  Cryptix.CertiAkita.LinkWire.Receipt.context : ctx.size = 280 ∧
      ctx.extract 0 16 = Cryptix.CertiAkita.LinkWire.contextTag
  Cryptix.CertiAkita.LinkWire.Receipt.rootSize : root.size = 64
  Cryptix.CertiAkita.LinkWire.Receipt.nonempty : air.size ≠ 0
  Cryptix.CertiAkita.LinkWire.Receipt.length : wire.size = Cryptix.CertiAkita.LinkWire.wireSize nv
  Cryptix.CertiAkita.LinkWire.Receipt.nonce : Cryptix.CertiAkita.LinkWire.unsigned? wire 0 4 = some t.nonce
  Cryptix.CertiAkita.LinkWire.Receipt.work : t.nonce < 16
  Cryptix.CertiAkita.LinkWire.Receipt.seed : t.seed =
      Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LSeed01" [ctx, root, air, Cryptix.CertiAkita.Fp128.le 4 t.nonce]
  Cryptix.CertiAkita.LinkWire.Receipt.gold : Cryptix.CertiAkita.LinkWire.Reads
      Cryptix.CertiAkita.LinkWire.componentCount (Cryptix.CertiAkita.LinkWire.gold? t.seed) t.gold
  Cryptix.CertiAkita.LinkWire.Receipt.reports : Cryptix.CertiAkita.LinkWire.Reads
      Cryptix.CertiAkita.LinkWire.reportCount (Cryptix.CertiAkita.LinkWire.report? wire) t.reports
  Cryptix.CertiAkita.LinkWire.Receipt.moments : Cryptix.CertiAkita.LinkWire.Reads
      (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount)
      (Cryptix.CertiAkita.LinkWire.moment? wire) t.moments
  Cryptix.CertiAkita.LinkWire.Receipt.initial : t.state0 = Cryptix.CertiAkita.LinkWire.bodyHash t.seed wire
  Cryptix.CertiAkita.LinkWire.Receipt.r : Cryptix.CertiAkita.LinkWire.Earliest
      (Cryptix.CertiAkita.LinkWire.fieldTrial t.state0 0) t.r
  Cryptix.CertiAkita.LinkWire.Receipt.s : Cryptix.CertiAkita.LinkWire.Earliest
      (Cryptix.CertiAkita.LinkWire.fieldTrial t.state0 1) t.s
  Cryptix.CertiAkita.LinkWire.Receipt.w : Cryptix.CertiAkita.LinkWire.Earliest
      (Cryptix.CertiAkita.LinkWire.fieldTrial t.state0 2) t.w
  Cryptix.CertiAkita.LinkWire.Receipt.rounds : Cryptix.CertiAkita.LinkWire.Ordered wire t.state0 nv
      { state := t.finalState, bodies := t.bodies, point := t.point }
  Cryptix.CertiAkita.LinkWire.Receipt.session : t.session =
      Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LOpen01" [root, t.finalState.toBytes]
constructor:
  Cryptix.CertiAkita.LinkWire.Receipt.mk {nv : ℕ} {ctx root air wire : ByteArray}
    {t : Cryptix.CertiAkita.LinkWire.Transcript} (selected : nv = 30 ∨ nv = 32) (nv_eq : t.nv = nv)
    (context : ctx.size = 280 ∧ ctx.extract 0 16 = Cryptix.CertiAkita.LinkWire.contextTag) (rootSize : root.size = 64)
    (nonempty : air.size ≠ 0) (length : wire.size = Cryptix.CertiAkita.LinkWire.wireSize nv)
    (nonce : Cryptix.CertiAkita.LinkWire.unsigned? wire 0 4 = some t.nonce) (work : t.nonce < 16)
    (seed :
      t.seed =
        Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LSeed01" [ctx, root, air, Cryptix.CertiAkita.Fp128.le 4 t.nonce])
    (gold :
      Cryptix.CertiAkita.LinkWire.Reads Cryptix.CertiAkita.LinkWire.componentCount
        (Cryptix.CertiAkita.LinkWire.gold? t.seed) t.gold)
    (reports :
      Cryptix.CertiAkita.LinkWire.Reads Cryptix.CertiAkita.LinkWire.reportCount
        (Cryptix.CertiAkita.LinkWire.report? wire) t.reports)
    (moments :
      Cryptix.CertiAkita.LinkWire.Reads
        (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount)
        (Cryptix.CertiAkita.LinkWire.moment? wire) t.moments)
    (initial : t.state0 = Cryptix.CertiAkita.LinkWire.bodyHash t.seed wire)
    (r : Cryptix.CertiAkita.LinkWire.Earliest (Cryptix.CertiAkita.LinkWire.fieldTrial t.state0 0) t.r)
    (s : Cryptix.CertiAkita.LinkWire.Earliest (Cryptix.CertiAkita.LinkWire.fieldTrial t.state0 1) t.s)
    (w : Cryptix.CertiAkita.LinkWire.Earliest (Cryptix.CertiAkita.LinkWire.fieldTrial t.state0 2) t.w)
    (rounds :
      Cryptix.CertiAkita.LinkWire.Ordered wire t.state0 nv
        { state := t.finalState, bodies := t.bodies, point := t.point })
    (session : t.session = Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LOpen01" [root, t.finalState.toBytes]) :
    Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.Receipt

/--
info: def Cryptix.CertiAkita.LinkWire.body : ByteArray → ℕ → ByteArray :=
fun wire i =>
  wire.extract (Cryptix.CertiAkita.LinkWire.roundsStart + 32 * i)
    (Cryptix.CertiAkita.LinkWire.roundsStart + 32 * i + 32)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.body

/--
info: def Cryptix.CertiAkita.LinkWire.stateAt : ByteArray → Cryptix.CertiFRI.P3.Digest64 → ℕ → Cryptix.CertiFRI.P3.Digest64 :=
fun wire initial x => Nat.brecOn x (Cryptix.CertiAkita.LinkWire.stateAt._f wire initial)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.stateAt

/--
info: def Cryptix.CertiAkita.LinkWire.AtRound : ByteArray →
  Cryptix.CertiFRI.P3.Digest64 →
    ℕ → Option (Array Cryptix.CertiAkita.Fp128.F) → Option Cryptix.CertiAkita.Fp128.F → Prop :=
fun wire initial i coeffs point =>
  ∃ c0 c2 x,
    coeffs = some #[c0, c2] ∧
      point = some x ∧
        Cryptix.CertiAkita.LinkWire.body wire i =
            Cryptix.CertiAkita.Fp128.le 16 ↑c0 ++ Cryptix.CertiAkita.Fp128.le 16 ↑c2 ∧
          Cryptix.CertiAkita.LinkWire.draw? (Cryptix.CertiAkita.LinkWire.stateAt wire initial (i + 1)) 3 = some x ∧
            Cryptix.CertiAkita.LinkWire.Earliest
              (Cryptix.CertiAkita.LinkWire.fieldTrial (Cryptix.CertiAkita.LinkWire.stateAt wire initial (i + 1)) 3) x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.AtRound

/--
info: structure Cryptix.CertiAkita.LinkWire.Ordered (wire : ByteArray) (initial : Cryptix.CertiFRI.P3.Digest64) (n : ℕ)
  (out : Cryptix.CertiAkita.LinkWire.Rounds) : Prop
number of parameters: 4
fields:
  Cryptix.CertiAkita.LinkWire.Ordered.last : out.state = Cryptix.CertiAkita.LinkWire.stateAt wire initial n
  Cryptix.CertiAkita.LinkWire.Ordered.bodies : out.bodies.size = n
  Cryptix.CertiAkita.LinkWire.Ordered.point : out.point.size = n
  Cryptix.CertiAkita.LinkWire.Ordered.round : ∀ i < n,
      Cryptix.CertiAkita.LinkWire.AtRound wire initial i out.bodies[i]? out.point[i]?
constructor:
  Cryptix.CertiAkita.LinkWire.Ordered.mk {wire : ByteArray} {initial : Cryptix.CertiFRI.P3.Digest64} {n : ℕ}
    {out : Cryptix.CertiAkita.LinkWire.Rounds} (last : out.state = Cryptix.CertiAkita.LinkWire.stateAt wire initial n)
    (bodies : out.bodies.size = n) (point : out.point.size = n)
    (round : ∀ i < n, Cryptix.CertiAkita.LinkWire.AtRound wire initial i out.bodies[i]? out.point[i]?) :
    Cryptix.CertiAkita.LinkWire.Ordered wire initial n out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkWire.Ordered

/--
info: @Cryptix.CertiAkita.LinkWire.Receipt.sizes : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    t.reports.size = 704 ∧ t.moments.size = 5 * 127 ∧ t.gold.size = 5 ∧ t.bodies.size = nv ∧ t.point.size = nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.Receipt.sizes

/--
info: @Cryptix.CertiAkita.LinkWire.Receipt.reports_bounded : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t → ∀ x ∈ t.reports, x.natAbs ≤ 2 ^ 83
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.Receipt.reports_bounded

/--
info: @Cryptix.CertiAkita.LinkWire.Receipt.report_bound : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t → ∀ (i : Fin 704), (t.reports.getD (↑i) 0).natAbs ≤ 2 ^ 83
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.Receipt.report_bound

/--
info: @Cryptix.CertiAkita.LinkWire.Receipt.moments_bounded : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.LinkLift.unflatten t.moments)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.Receipt.moments_bounded

/--
info: @Cryptix.CertiAkita.LinkWire.Receipt.moment_at : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (k : Fin 5) (j : Fin 127),
      t.moment? ↑k ↑j = some (Cryptix.CertiAkita.LinkLift.unflatten t.moments k j) ∧
        Cryptix.CertiAkita.LinkWire.moment? wire (↑k * 127 + ↑j) =
          some (Cryptix.CertiAkita.LinkLift.unflatten t.moments k j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.Receipt.moment_at

/--
info: @Cryptix.CertiAkita.LinkWire.Receipt.gold_at : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} (h : Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t)
  (k : Fin 5), Cryptix.CertiAkita.LinkWire.Earliest (Cryptix.CertiAkita.LinkWire.goldTrial t.seed ↑k) t.gold[↑k]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.Receipt.gold_at

/--
info: @Cryptix.CertiAkita.LinkWire.Receipt.round_at : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (i : Fin nv), Cryptix.CertiAkita.LinkWire.AtRound wire t.state0 (↑i) t.bodies[↑i]? t.point[↑i]?
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.Receipt.round_at

/--
info: @Cryptix.CertiAkita.LinkWire.Receipt.session_at : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    t.session =
      Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LOpen01"
        [root, (Cryptix.CertiAkita.LinkWire.stateAt wire (Cryptix.CertiAkita.LinkWire.bodyHash t.seed wire) nv).toBytes]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.Receipt.session_at

/--
info: @Cryptix.CertiAkita.LinkWire.parse_bounds : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.parse? nv ctx root air wire = some t →
    (∀ (i : Fin 704), (t.reports.getD (↑i) 0).natAbs ≤ 2 ^ 83) ∧
      Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.LinkLift.unflatten t.moments) ∧
        ∀ (i : Fin nv), Cryptix.CertiAkita.LinkWire.AtRound wire t.state0 (↑i) t.bodies[↑i]? t.point[↑i]?
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.parse_bounds

/--
info: @Cryptix.CertiAkita.LinkWire.earliest : ∀ {A : Type} {f : ℕ → Option A} {v : A},
  List.findSome? f (List.range 16) = some v → Cryptix.CertiAkita.LinkWire.Earliest f v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.earliest

/--
info: @Cryptix.CertiAkita.LinkWire.gold_first : ∀ {seed : Cryptix.CertiFRI.P3.Digest64} {idx : ℕ}
  {v : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.LinkWire.gold? seed idx = some v →
    Cryptix.CertiAkita.LinkWire.Earliest (Cryptix.CertiAkita.LinkWire.goldTrial seed idx) v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.gold_first

/--
info: @Cryptix.CertiAkita.LinkWire.draw_first : ∀ {state : Cryptix.CertiFRI.P3.Digest64} {idx : ℕ}
  {v : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkWire.draw? state idx = some v →
    Cryptix.CertiAkita.LinkWire.Earliest (Cryptix.CertiAkita.LinkWire.fieldTrial state idx) v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.draw_first

/--
info: Cryptix.CertiAkita.LinkWire.signBytes_size : ∀ (seed : Cryptix.CertiFRI.P3.Digest64) {side index : ℕ},
  side < 2 ∧ index < 2 ^ 32 → (Cryptix.CertiAkita.LinkWire.signBytes seed side index).size = 88
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.signBytes_size

/--
info: Cryptix.CertiAkita.LinkWire.sign_at : ∀ (seed : Cryptix.CertiFRI.P3.Digest64) {side index probe : ℕ}
  (valid : side < 2 ∧ index < 2 ^ 32) (hi : probe < 704),
  Cryptix.CertiAkita.LinkWire.sign? seed side index probe =
    some ((Cryptix.CertiAkita.LinkWire.signBytes seed side index)[probe / 8].toNat.testBit (probe % 8))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.sign_at

/--
info: @Cryptix.CertiAkita.LinkWire.mapped : ∀ {A : Type} {n : ℕ} {f : ℕ → Option A} {xs : List A},
  List.mapM f (List.range n) = some xs → Cryptix.CertiAkita.LinkWire.Reads n f xs.toArray
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.mapped

/--
info: @Cryptix.CertiAkita.LinkWire.Reads.at_index : ∀ {A : Type} {n : ℕ} {f : ℕ → Option A} {xs : Array A}
  (h : Cryptix.CertiAkita.LinkWire.Reads n f xs) (i : ℕ) (hi : i < n), f i = some xs[i]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.Reads.at_index

/--
info: @Cryptix.CertiAkita.LinkWire.Reads.forall_mem : ∀ {A : Type} {n : ℕ} {f : ℕ → Option A} {xs : Array A},
  Cryptix.CertiAkita.LinkWire.Reads n f xs → ∀ {P : A → Prop}, (∀ (i : ℕ) (x : A), f i = some x → P x) → ∀ x ∈ xs, P x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.Reads.forall_mem

/--
info: @Cryptix.CertiAkita.LinkWire.report_read : ∀ {wire : ByteArray} {i : ℕ} {x : ℤ},
  Cryptix.CertiAkita.LinkWire.report? wire i = some x →
    x.natAbs ≤ Cryptix.CertiAkita.LinkWire.reportBound ∧
      ∃ raw,
        Cryptix.CertiAkita.LinkWire.unsigned? wire (4 + 11 * i) 11 = some raw ∧
          x = ↑raw - ↑Cryptix.CertiAkita.LinkWire.reportBound
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.report_read

/--
info: @Cryptix.CertiAkita.LinkWire.moment_read : ∀ {wire : ByteArray} {i : ℕ} {x : ℤ},
  Cryptix.CertiAkita.LinkWire.moment? wire i = some x →
    x.natAbs ≤ Cryptix.CertiAkita.LinkWire.momentBound ∧
      ∃ raw,
        Cryptix.CertiAkita.LinkWire.unsigned? wire (Cryptix.CertiAkita.LinkWire.momentsStart + 16 * i) 16 = some raw ∧
          x = Cryptix.CertiAkita.LinkWire.signed128 raw
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.moment_read

/--
info: @Cryptix.CertiAkita.LinkWire.bounded_moments : ∀ {wire : ByteArray} {xs : Array ℤ},
  Cryptix.CertiAkita.LinkWire.Reads
      (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount)
      (Cryptix.CertiAkita.LinkWire.moment? wire) xs →
    Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.LinkLift.unflatten xs)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.bounded_moments

/--
info: @Cryptix.CertiAkita.LinkWire.replay_receipt : ∀ {nv : ℕ} {ctx air wire : ByteArray}
  {digest : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.replay? nv ctx digest air wire = some t →
    Cryptix.CertiAkita.LinkWire.Receipt nv ctx digest.toBytes air wire t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.replay_receipt

/--
info: @Cryptix.CertiAkita.LinkWire.root_bytes : ∀ {root : ByteArray} {digest : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiFRI.P3.Digest64.ofBytes? root = some digest → digest.toBytes = root
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.root_bytes

/--
info: @Cryptix.CertiAkita.LinkWire.parse_receipt : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.parse? nv ctx root air wire = some t →
    Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.parse_receipt

/--
info: @Cryptix.CertiAkita.LinkWire.body_canonical : ∀ {wire : ByteArray} {i : ℕ} {c0 c2 : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkWire.roundsStart + 32 * i) = some c0 →
    Cryptix.CertiAkita.Fp128.readScalar? wire (Cryptix.CertiAkita.LinkWire.roundsStart + 32 * i + 16) = some c2 →
      Cryptix.CertiAkita.LinkWire.body wire i = Cryptix.CertiAkita.Fp128.le 16 ↑c0 ++ Cryptix.CertiAkita.Fp128.le 16 ↑c2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.body_canonical

/--
info: @Cryptix.CertiAkita.LinkWire.Ordered.step : ∀ {wire : ByteArray} {initial : Cryptix.CertiFRI.P3.Digest64} {n : ℕ}
  {prev out : Cryptix.CertiAkita.LinkWire.Rounds},
  Cryptix.CertiAkita.LinkWire.Ordered wire initial n prev →
    Cryptix.CertiAkita.LinkWire.round? wire prev n = some out →
      Cryptix.CertiAkita.LinkWire.Ordered wire initial (n + 1) out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.Ordered.step

/--
info: @Cryptix.CertiAkita.LinkWire.ordered : ∀ {wire : ByteArray} {initial : Cryptix.CertiFRI.P3.Digest64} {n : ℕ}
  {out : Cryptix.CertiAkita.LinkWire.Rounds},
  List.foldlM (Cryptix.CertiAkita.LinkWire.round? wire) { state := initial, bodies := #[], point := #[] }
        (List.range n) =
      some out →
    Cryptix.CertiAkita.LinkWire.Ordered wire initial n out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkWire.ordered

/--
info: 'Cryptix.CertiAkita.LinkWire.Receipt.sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.Receipt.sizes

/--
info: 'Cryptix.CertiAkita.LinkWire.Receipt.reports_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.Receipt.reports_bounded

/--
info: 'Cryptix.CertiAkita.LinkWire.Receipt.report_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.Receipt.report_bound

/--
info: 'Cryptix.CertiAkita.LinkWire.Receipt.moments_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.Receipt.moments_bounded

/--
info: 'Cryptix.CertiAkita.LinkWire.Receipt.moment_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.Receipt.moment_at

/--
info: 'Cryptix.CertiAkita.LinkWire.Receipt.gold_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.Receipt.gold_at

/--
info: 'Cryptix.CertiAkita.LinkWire.Receipt.round_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.Receipt.round_at

/--
info: 'Cryptix.CertiAkita.LinkWire.Receipt.session_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.Receipt.session_at

/--
info: 'Cryptix.CertiAkita.LinkWire.parse_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.parse_bounds

/--
info: 'Cryptix.CertiAkita.LinkWire.earliest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.earliest

/--
info: 'Cryptix.CertiAkita.LinkWire.gold_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.gold_first

/--
info: 'Cryptix.CertiAkita.LinkWire.draw_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.draw_first

/--
info: 'Cryptix.CertiAkita.LinkWire.signBytes_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.signBytes_size

/--
info: 'Cryptix.CertiAkita.LinkWire.sign_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.sign_at

/--
info: 'Cryptix.CertiAkita.LinkWire.mapped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.mapped

/--
info: 'Cryptix.CertiAkita.LinkWire.Reads.at_index' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.Reads.at_index

/--
info: 'Cryptix.CertiAkita.LinkWire.Reads.forall_mem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.Reads.forall_mem

/--
info: 'Cryptix.CertiAkita.LinkWire.report_read' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.report_read

/--
info: 'Cryptix.CertiAkita.LinkWire.moment_read' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.moment_read

/--
info: 'Cryptix.CertiAkita.LinkWire.bounded_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.bounded_moments

/--
info: 'Cryptix.CertiAkita.LinkWire.replay_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.replay_receipt

/--
info: 'Cryptix.CertiAkita.LinkWire.root_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.root_bytes

/--
info: 'Cryptix.CertiAkita.LinkWire.parse_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.parse_receipt

/--
info: 'Cryptix.CertiAkita.LinkWire.body_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.body_canonical

/--
info: 'Cryptix.CertiAkita.LinkWire.Ordered.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.Ordered.step

/--
info: 'Cryptix.CertiAkita.LinkWire.ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkWire.ordered
