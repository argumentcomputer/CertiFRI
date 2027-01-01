import CryptixProofs.CertiAkita.QuadSecurity
import CryptixProofs.CertiAkita.QuadWidths

/-! Quadratic link bytes and the pinned opening request. -/

set_option pp.proofs true

/--
info: structure Cryptix.CertiAkita.QuadCheck.Packet : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadCheck.Packet.ctx : ByteArray
  Cryptix.CertiAkita.QuadCheck.Packet.air : ByteArray
  Cryptix.CertiAkita.QuadCheck.Packet.quad : ByteArray
  Cryptix.CertiAkita.QuadCheck.Packet.value : ByteArray
constructor:
  Cryptix.CertiAkita.QuadCheck.Packet.mk (ctx air quad value : ByteArray) : Cryptix.CertiAkita.QuadCheck.Packet
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCheck.Packet

/--
info: def Cryptix.CertiAkita.QuadCheck.prepareWith : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public →
    Cryptix.CertiAkita.QuadCheck.Packet → Option Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult :=
fun A x b => do
  guard
      ((Cryptix.CertiAkita.LinkWire.validContext b.ctx && decide (b.air.size > 0) && decide (b.air.size ≤ 2 ^ 20)) =
        true)
  let root ← Cryptix.CertiFRI.P3.Digest64.ofBytes? (b.air.extract 4 68)
  Cryptix.CertiAkita.WideAir.requestWith A x (b.ctx.extract 16 280) root b.air
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCheck.prepareWith

/--
info: def Cryptix.CertiAkita.QuadCheck.value? : ByteArray → Option Cryptix.CertiAkita.QuadField.E :=
fun bytes => do
  guard ((bytes.size == 32) = true)
  Cryptix.CertiAkita.QuadField.read? bytes 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCheck.value?

/--
info: def Cryptix.CertiAkita.QuadCheck.reduceWith : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.QuadWire.Channel →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.QuadCheck.Packet →
        Option (Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult × Cryptix.CertiAkita.QuadKernel.Checked) :=
fun A H x b => do
  let v ← Cryptix.CertiAkita.QuadCheck.value? b.value
  let o ← Cryptix.CertiAkita.QuadCheck.prepareWith A x b
  let c ← Cryptix.CertiAkita.QuadKernel.reduce? H b.ctx b.air b.quad o v
  pure (o, c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCheck.reduceWith

/--
info: def Cryptix.CertiAkita.QuadCheck.request? : Cryptix.CertiAkita.WideAir.Public →
  Cryptix.CertiAkita.QuadCheck.Packet → Option Cryptix.CertiAkita.QuadWire.Request :=
fun x b =>
  Option.map (fun out => out.2.request)
    (Cryptix.CertiAkita.QuadCheck.reduceWith Cryptix.CertiWHIR.blake2bWhirOracle Cryptix.CertiAkita.QuadWire.concrete x
      b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCheck.request?

/--
info: def Cryptix.CertiAkita.QuadKernel.axes? : Cryptix.CertiAkita.QuadWire.Header →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Option Cryptix.CertiAkita.LinkAxis.Axes :=
fun h o => do
  guard (Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some h.nv)
  guard
      ((o.targets.size == 20 && h.gold.size == 5 && decide (h.nonce < 16) && h.moments.size == 635 &&
          h.reports.size == Cryptix.CertiAkita.LinkWire.reportCount) =
        true)
  have powers : Array Cryptix.CertiFRI.P3.GoldilocksExt5 :=
    Cryptix.CertiWHIR.powersExt5 (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis h.gold) 20
  guard (Cryptix.CertiAkita.LinkAxis.momentValue h.moments = Cryptix.CertiAkita.LinkAxis.fourTarget o.targets powers)
  pure (Cryptix.CertiAkita.LinkAxis.factors (h.nv / 2) o.zWhir powers)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.axes?

/--
info: def Cryptix.CertiAkita.QuadKernel.expand : Array Cryptix.CertiAkita.QuadField.E →
  Cryptix.CertiAkita.QuadField.E → Array Cryptix.CertiAkita.QuadField.E :=
fun v x => Array.map (fun x_1 => x_1 * (1 - x)) v ++ Array.map (fun x_1 => x_1 * x) v
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.expand

/--
info: def Cryptix.CertiAkita.QuadKernel.eqs : Array Cryptix.CertiAkita.QuadField.E → Array Cryptix.CertiAkita.QuadField.E :=
fun p => Array.foldl Cryptix.CertiAkita.QuadKernel.expand #[1] p
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.eqs

/--
info: def Cryptix.CertiAkita.QuadKernel.powers : Cryptix.CertiAkita.QuadField.E → ℕ → Array Cryptix.CertiAkita.QuadField.E :=
fun x n => List.foldl (fun a i => a.push (a.getD i 0 * x)) #[1] (List.range n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.powers

/--
info: def Cryptix.CertiAkita.QuadKernel.byteValue : Array Cryptix.CertiAkita.QuadField.E →
  ℕ → ℕ → Cryptix.CertiAkita.QuadField.E :=
fun p j b => List.foldl (fun x i => if b.testBit i = true then x + p.getD (8 * j + i) 0 else x) 0 (List.range 8)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.byteValue

/--
info: def Cryptix.CertiAkita.QuadKernel.table : Cryptix.CertiAkita.QuadField.E → Array Cryptix.CertiAkita.QuadField.E :=
fun r =>
  have p := Cryptix.CertiAkita.QuadKernel.powers r 63;
  Array.ofFn fun i => Cryptix.CertiAkita.QuadKernel.byteValue p (↑i / 256) (↑i % 256)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.table

/--
info: def Cryptix.CertiAkita.QuadKernel.bits : Array Cryptix.CertiAkita.QuadField.E → ℕ → Cryptix.CertiAkita.QuadField.E :=
fun tab v => List.foldl (fun x i => x + tab.getD (i * 256 + v >>> (8 * i) % 256) 0) 0 (List.range 8)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.bits

/--
info: def Cryptix.CertiAkita.QuadKernel.selected : Array Cryptix.CertiAkita.QuadField.E →
  ℕ → Cryptix.CertiAkita.QuadField.E :=
fun counts j =>
  List.foldl (fun x i => if i.testBit (j % 8) = true then x + counts.getD (256 * (j / 8) + i) 0 else x) 0
    (List.range 256)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.selected

/--
info: structure Cryptix.CertiAkita.QuadKernel.Marginal : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadKernel.Marginal.limbs : Array Cryptix.CertiAkita.QuadField.E
  Cryptix.CertiAkita.QuadKernel.Marginal.signs : Array Cryptix.CertiAkita.QuadField.E
constructor:
  Cryptix.CertiAkita.QuadKernel.Marginal.mk (limbs signs : Array Cryptix.CertiAkita.QuadField.E) :
    Cryptix.CertiAkita.QuadKernel.Marginal
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.Marginal

/--
info: def Cryptix.CertiAkita.QuadKernel.marginal : Cryptix.CertiAkita.QuadWire.Channel →
  Cryptix.CertiFRI.P3.Digest64 →
    ℕ →
      Array Cryptix.CertiAkita.QuadField.E →
        Array Cryptix.CertiAkita.QuadField.E →
          Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiAkita.QuadKernel.Marginal :=
fun H seed side tab ws axis =>
  (have counts := Array.replicate (256 * 88) 0;
    have limbs := Array.replicate 5 0;
    have total := 0;
    do
    let __s ←
      forIn [:axis.size] (counts, limbs, total) fun i __s =>
          have counts := __s.1;
          have __s := __s.2;
          have limbs := __s.1;
          have total := __s.2;
          have w := ws.getD i 0;
          have row := (axis.getD i Cryptix.CertiFRI.P3.GoldilocksExt5.zero).toBasis;
          do
          let __s ←
            forIn [:5] limbs fun j __s =>
                have limbs := __s;
                have u := Cryptix.CertiAkita.QuadKernel.bits tab (row.getD j Cryptix.CertiFRI.P3.Goldilocks.zero).toNat;
                have limbs := limbs.modify j fun x => x + w * u;
                pure (ForInStep.yield limbs)
          have limbs : Array Cryptix.CertiAkita.QuadField.E := __s
          have signs : ByteArray := H.signs seed side i
          let __s ←
            forIn [:88] counts fun j __s =>
                have counts := __s;
                have counts := counts.modify (256 * j + (signs[j]?.getD 0).toNat) fun x => x + w;
                pure (ForInStep.yield counts)
          have counts : Array Cryptix.CertiAkita.QuadField.E := __s
          have total : Cryptix.CertiAkita.QuadField.E := total + w
          pure (ForInStep.yield (counts, limbs, total))
    have counts : Array Cryptix.CertiAkita.QuadField.E := __s.1
    have __s : Array Cryptix.CertiAkita.QuadField.E × Cryptix.CertiAkita.QuadField.E := __s.2
    have limbs : Array Cryptix.CertiAkita.QuadField.E := __s.1
    have total : Cryptix.CertiAkita.QuadField.E := __s.2
    have values : Array Cryptix.CertiAkita.QuadField.E :=
      Array.ofFn fun k =>
        have v := Cryptix.CertiAkita.QuadKernel.selected counts ↑k;
        v + v - total
    pure { limbs := limbs, signs := values }).run
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.marginal

/--
info: def Cryptix.CertiAkita.QuadKernel.weight : Cryptix.CertiAkita.QuadField.E →
  Cryptix.CertiAkita.QuadField.E →
    Cryptix.CertiAkita.QuadKernel.Marginal → Cryptix.CertiAkita.QuadKernel.Marginal → Cryptix.CertiAkita.QuadField.E :=
fun s w l h =>
  have z := Cryptix.CertiAkita.QuadKernel.powers s 4;
  have term := fun i j =>
    have f := if 5 ≤ i + j then Cryptix.CertiAkita.QuadField.embed 3 else Cryptix.CertiAkita.QuadField.embed 1;
    f * (l.limbs.getD i 0 * h.limbs.getD j 0) * z.getD ((i + j) % 5) 0;
  have product := List.foldl (fun x i => List.foldl (fun y j => y + term i j) x (List.range 5)) 0 (List.range 5);
  have signs :=
    List.foldr (fun j y => (l.signs.getD j 0 * h.signs.getD j 0 + y) * w) 0
      (List.range Cryptix.CertiAkita.LinkWire.reportCount);
  Cryptix.CertiAkita.QuadField.embed 4 * product + signs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.weight

/--
info: def Cryptix.CertiAkita.QuadKernel.factor? : Cryptix.CertiAkita.QuadWire.Channel →
  Cryptix.CertiAkita.QuadWire.Header →
    Cryptix.CertiAkita.LinkAxis.Axes → Array Cryptix.CertiAkita.QuadField.E → Option Cryptix.CertiAkita.QuadField.E :=
fun H h axes point => do
  guard ((point.size == h.nv && (h.nv == 30 || h.nv == 32)) = true)
  have k : ℕ := h.nv / 2
  guard ((axes.a.size == 2 ^ k && axes.b.size == 2 ^ k) = true)
  have tab : Array Cryptix.CertiAkita.QuadField.E := Cryptix.CertiAkita.QuadKernel.table h.r
  have lo : Cryptix.CertiAkita.QuadKernel.Marginal :=
    Cryptix.CertiAkita.QuadKernel.marginal H h.seed 0 tab (Cryptix.CertiAkita.QuadKernel.eqs (point.extract 0 k)) axes.a
  have hi : Cryptix.CertiAkita.QuadKernel.Marginal :=
    Cryptix.CertiAkita.QuadKernel.marginal H h.seed 1 tab (Cryptix.CertiAkita.QuadKernel.eqs (point.extract k h.nv))
      axes.b
  pure (Cryptix.CertiAkita.QuadKernel.weight h.s h.w lo hi)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.factor?

/--
info: structure Cryptix.CertiAkita.QuadKernel.Checked : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadKernel.Checked.header : Cryptix.CertiAkita.QuadWire.Header
  Cryptix.CertiAkita.QuadKernel.Checked.endState : Cryptix.CertiAkita.QuadWire.Progress
  Cryptix.CertiAkita.QuadKernel.Checked.factor : Cryptix.CertiAkita.QuadField.E
  Cryptix.CertiAkita.QuadKernel.Checked.request : Cryptix.CertiAkita.QuadWire.Request
constructor:
  Cryptix.CertiAkita.QuadKernel.Checked.mk (header : Cryptix.CertiAkita.QuadWire.Header)
    (endState : Cryptix.CertiAkita.QuadWire.Progress) (factor : Cryptix.CertiAkita.QuadField.E)
    (request : Cryptix.CertiAkita.QuadWire.Request) : Cryptix.CertiAkita.QuadKernel.Checked
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.Checked

/--
info: def Cryptix.CertiAkita.QuadKernel.reduce? : Cryptix.CertiAkita.QuadWire.Channel →
  ByteArray →
    ByteArray →
      ByteArray →
        Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult →
          Cryptix.CertiAkita.QuadField.E → Option Cryptix.CertiAkita.QuadKernel.Checked :=
fun H ctx air wire o value => do
  let n ← Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size
  let h ← Cryptix.CertiAkita.QuadWire.header? H n ctx o.root0 air wire
  let final ← Cryptix.CertiAkita.QuadWire.rounds? H h wire
  let axes ← Cryptix.CertiAkita.QuadKernel.axes? h o
  let k ← Cryptix.CertiAkita.QuadKernel.factor? H h axes final.point
  guard (final.claim = value * k)
  pure
      { header := h, endState := final, factor := k,
        request := { point := final.point, session := H.session o.root0 final.state, value := value } }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadKernel.reduce?

/--
info: def Cryptix.CertiAkita.QuadWire.first : ℕ :=
Cryptix.CertiAkita.LinkWire.roundsStart + 4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.first

/--
info: def Cryptix.CertiAkita.QuadWire.roundBytes : ℕ :=
68
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.roundBytes

/--
info: def Cryptix.CertiAkita.QuadWire.size : ℕ → ℕ :=
fun nv => Cryptix.CertiAkita.QuadWire.first + nv * Cryptix.CertiAkita.QuadWire.roundBytes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.size

/--
info: structure Cryptix.CertiAkita.QuadWire.Channel : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadWire.Channel.seed : ByteArray →
      Cryptix.CertiFRI.P3.Digest64 → ByteArray → ℕ → Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.QuadWire.Channel.gold : Cryptix.CertiFRI.P3.Digest64 → ℕ → Option Cryptix.CertiFRI.P3.Goldilocks
  Cryptix.CertiAkita.QuadWire.Channel.signs : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → ByteArray
  Cryptix.CertiAkita.QuadWire.Channel.bind : Cryptix.CertiFRI.P3.Digest64 → ByteArray → Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.QuadWire.Channel.step : Cryptix.CertiFRI.P3.Digest64 → ℕ → ByteArray → Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.QuadWire.Channel.draw : Cryptix.CertiFRI.P3.Digest64 → ℕ → Cryptix.CertiBlake2b.Digest64
  Cryptix.CertiAkita.QuadWire.Channel.session : Cryptix.CertiFRI.P3.Digest64 →
      Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Digest64
constructor:
  Cryptix.CertiAkita.QuadWire.Channel.mk
    (seed : ByteArray → Cryptix.CertiFRI.P3.Digest64 → ByteArray → ℕ → Cryptix.CertiFRI.P3.Digest64)
    (gold : Cryptix.CertiFRI.P3.Digest64 → ℕ → Option Cryptix.CertiFRI.P3.Goldilocks)
    (signs : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → ByteArray)
    (bind : Cryptix.CertiFRI.P3.Digest64 → ByteArray → Cryptix.CertiFRI.P3.Digest64)
    (step : Cryptix.CertiFRI.P3.Digest64 → ℕ → ByteArray → Cryptix.CertiFRI.P3.Digest64)
    (draw : Cryptix.CertiFRI.P3.Digest64 → ℕ → Cryptix.CertiBlake2b.Digest64)
    (session : Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.Digest64) :
    Cryptix.CertiAkita.QuadWire.Channel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.Channel

/--
info: def Cryptix.CertiAkita.QuadWire.concrete : Cryptix.CertiAkita.QuadWire.Channel :=
{ seed := Cryptix.CertiAkita.LinkWire.seedHash, gold := Cryptix.CertiAkita.LinkWire.gold?,
  signs := Cryptix.CertiAkita.LinkWire.signBytes,
  bind := fun seed bytes => Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.QBody01" [seed.toBytes, bytes],
  step := fun d i bytes =>
    Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.QStep01" [d.toBytes, Cryptix.CertiAkita.Fp128.le 4 i, bytes],
  draw := fun d i =>
    Cryptix.CertiBlake2b.P3Bridge.ofP3Digest
      (Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.QDraw01"
        [d.toBytes, Cryptix.CertiAkita.Fp128.le 4 i, Cryptix.CertiAkita.Fp128.le 4 0]),
  session := fun root state => Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.QOpen01" [root.toBytes, state.toBytes] }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.concrete

/--
info: structure Cryptix.CertiAkita.QuadWire.Header : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadWire.Header.nv : ℕ
  Cryptix.CertiAkita.QuadWire.Header.nonce : ℕ
  Cryptix.CertiAkita.QuadWire.Header.seed : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.QuadWire.Header.gold : Array Cryptix.CertiFRI.P3.Goldilocks
  Cryptix.CertiAkita.QuadWire.Header.reports : Array ℤ
  Cryptix.CertiAkita.QuadWire.Header.moments : Array ℤ
  Cryptix.CertiAkita.QuadWire.Header.state : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.QuadWire.Header.r : Cryptix.CertiAkita.QuadField.E
  Cryptix.CertiAkita.QuadWire.Header.s : Cryptix.CertiAkita.QuadField.E
  Cryptix.CertiAkita.QuadWire.Header.w : Cryptix.CertiAkita.QuadField.E
constructor:
  Cryptix.CertiAkita.QuadWire.Header.mk (nv nonce : ℕ) (seed : Cryptix.CertiFRI.P3.Digest64)
    (gold : Array Cryptix.CertiFRI.P3.Goldilocks) (reports moments : Array ℤ) (state : Cryptix.CertiFRI.P3.Digest64)
    (r s w : Cryptix.CertiAkita.QuadField.E) : Cryptix.CertiAkita.QuadWire.Header
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.Header

/--
info: def Cryptix.CertiAkita.QuadWire.header? : Cryptix.CertiAkita.QuadWire.Channel →
  ℕ → ByteArray → Cryptix.CertiFRI.P3.Digest64 → ByteArray → ByteArray → Option Cryptix.CertiAkita.QuadWire.Header :=
fun H nv ctx root air wire => do
  guard (nv = 30 ∨ nv = 32)
  guard
      ((Cryptix.CertiAkita.LinkWire.validContext ctx && air.size != 0 && decide (air.size ≤ 2 ^ 20) &&
          wire.size == Cryptix.CertiAkita.QuadWire.size nv) =
        true)
  let nonce ← Cryptix.CertiAkita.LinkWire.unsigned? wire 0 4
  guard (nonce < 16)
  have seed : Cryptix.CertiFRI.P3.Digest64 := H.seed ctx root air nonce
  let gold ← List.mapM (H.gold seed) (List.range Cryptix.CertiAkita.LinkWire.componentCount)
  let reports ←
    List.mapM (Cryptix.CertiAkita.LinkWire.report? wire) (List.range Cryptix.CertiAkita.LinkWire.reportCount)
  let moments ←
    List.mapM (Cryptix.CertiAkita.LinkWire.moment? wire)
        (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount))
  have state : Cryptix.CertiFRI.P3.Digest64 := H.bind seed (wire.extract 4 Cryptix.CertiAkita.QuadWire.first)
  let __x ← Cryptix.CertiAkita.QuadDraw.post? fun i => H.draw state ↑i
  match __x with
    | (r, s, w) =>
      pure
        { nv := nv, nonce := nonce, seed := seed, gold := gold.toArray, reports := reports.toArray,
          moments := moments.toArray, state := state, r := r, s := s, w := w }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.header?

/--
info: def Cryptix.CertiAkita.QuadWire.signed : ℤ → Cryptix.CertiAkita.QuadField.E :=
fun x =>
  match x with
  | Int.ofNat x => Cryptix.CertiAkita.QuadField.embed (Fin.ofNat Cryptix.CertiAkita.QuadField.p x)
  | Int.negSucc x => -Cryptix.CertiAkita.QuadField.embed (Fin.ofNat Cryptix.CertiAkita.QuadField.p (x + 1))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.signed

/--
info: def Cryptix.CertiAkita.QuadWire.horner : Cryptix.CertiAkita.QuadField.E → Array ℤ → Cryptix.CertiAkita.QuadField.E :=
fun r values => Array.foldr (fun v acc => Cryptix.CertiAkita.QuadWire.signed v + r * acc) 0 values
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.horner

/--
info: def Cryptix.CertiAkita.QuadWire.initial : Cryptix.CertiAkita.QuadWire.Header → Cryptix.CertiAkita.QuadField.E :=
fun h =>
  have rows :=
    Array.ofFn fun k =>
      Cryptix.CertiAkita.QuadWire.horner h.r
        (h.moments.extract (↑k * Cryptix.CertiAkita.LinkWire.momentCount)
          ((↑k + 1) * Cryptix.CertiAkita.LinkWire.momentCount));
  Array.foldr (fun v acc => v + h.s * acc) 0 rows + h.w * Cryptix.CertiAkita.QuadWire.horner h.w h.reports
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.initial

/--
info: structure Cryptix.CertiAkita.QuadWire.Progress : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadWire.Progress.state : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.QuadWire.Progress.point : Array Cryptix.CertiAkita.QuadField.E
  Cryptix.CertiAkita.QuadWire.Progress.claim : Cryptix.CertiAkita.QuadField.E
constructor:
  Cryptix.CertiAkita.QuadWire.Progress.mk (state : Cryptix.CertiFRI.P3.Digest64)
    (point : Array Cryptix.CertiAkita.QuadField.E) (claim : Cryptix.CertiAkita.QuadField.E) :
    Cryptix.CertiAkita.QuadWire.Progress
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.Progress

/--
info: def Cryptix.CertiAkita.QuadWire.update : Cryptix.CertiAkita.QuadField.E →
  Cryptix.CertiAkita.QuadField.E →
    Cryptix.CertiAkita.QuadField.E → Cryptix.CertiAkita.QuadField.E → Cryptix.CertiAkita.QuadField.E :=
fun claim c0 c2 r => c0 + r * (claim - c0 - c0 - c2 + r * c2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.update

/--
info: def Cryptix.CertiAkita.QuadWire.offset : ℕ → ℕ :=
fun i => Cryptix.CertiAkita.QuadWire.first + i * Cryptix.CertiAkita.QuadWire.roundBytes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.offset

/--
info: def Cryptix.CertiAkita.QuadWire.round? : Cryptix.CertiAkita.QuadWire.Channel →
  ByteArray → Cryptix.CertiAkita.QuadWire.Progress → ℕ → Option Cryptix.CertiAkita.QuadWire.Progress :=
fun H wire a i => do
  let c0 ← Cryptix.CertiAkita.QuadField.read? wire (Cryptix.CertiAkita.QuadWire.offset i)
  let c2 ← Cryptix.CertiAkita.QuadField.read? wire (Cryptix.CertiAkita.QuadWire.offset i + 32)
  have state : Cryptix.CertiFRI.P3.Digest64 :=
    H.step a.state i (wire.extract (Cryptix.CertiAkita.QuadWire.offset i) (Cryptix.CertiAkita.QuadWire.offset (i + 1)))
  let x ← Cryptix.CertiAkita.QuadDraw.draw? (H.draw state 3)
  pure { state := state, point := a.point.push x, claim := Cryptix.CertiAkita.QuadWire.update a.claim c0 c2 x }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.round?

/--
info: def Cryptix.CertiAkita.QuadWire.start : Cryptix.CertiAkita.QuadWire.Header → Cryptix.CertiAkita.QuadWire.Progress :=
fun h => { state := h.state, point := #[], claim := Cryptix.CertiAkita.QuadWire.initial h }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.start

/--
info: def Cryptix.CertiAkita.QuadWire.rounds? : Cryptix.CertiAkita.QuadWire.Channel →
  Cryptix.CertiAkita.QuadWire.Header → ByteArray → Option Cryptix.CertiAkita.QuadWire.Progress :=
fun H h wire =>
  List.foldlM (Cryptix.CertiAkita.QuadWire.round? H wire) (Cryptix.CertiAkita.QuadWire.start h) (List.range h.nv)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.rounds?

/--
info: structure Cryptix.CertiAkita.QuadWire.Request : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadWire.Request.point : Array Cryptix.CertiAkita.QuadField.E
  Cryptix.CertiAkita.QuadWire.Request.session : Cryptix.CertiFRI.P3.Digest64
  Cryptix.CertiAkita.QuadWire.Request.value : Cryptix.CertiAkita.QuadField.E
constructor:
  Cryptix.CertiAkita.QuadWire.Request.mk (point : Array Cryptix.CertiAkita.QuadField.E)
    (session : Cryptix.CertiFRI.P3.Digest64) (value : Cryptix.CertiAkita.QuadField.E) :
    Cryptix.CertiAkita.QuadWire.Request
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.Request

/--
info: def Cryptix.CertiAkita.QuadWire.Request.bytes : Cryptix.CertiAkita.QuadWire.Request → ByteArray :=
fun q =>
  Array.foldl (fun acc x => acc ++ Cryptix.CertiAkita.QuadField.encode x) ByteArray.empty q.point ++
      q.session.toBytes ++
    Cryptix.CertiAkita.QuadField.encode q.value
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadWire.Request.bytes

/--
info: def Cryptix.CertiAkita.QuadHeader.reports : Cryptix.CertiAkita.QuadWire.Header → Cryptix.CertiAkita.QuadBatch.Reports :=
fun h i => h.reports.getD (↑i) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadHeader.reports

/--
info: def Cryptix.CertiAkita.QuadHeader.diagonals : Cryptix.CertiAkita.QuadWire.Header →
  Cryptix.CertiAkita.LinkLift.Diagonals :=
fun h => Cryptix.CertiAkita.LinkLift.unflatten h.moments
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadHeader.diagonals

/--
info: structure Cryptix.CertiAkita.QuadHeader.Checked (h : Cryptix.CertiAkita.QuadWire.Header) : Prop
number of parameters: 1
fields:
  Cryptix.CertiAkita.QuadHeader.Checked.goldSize : h.gold.size = 5
  Cryptix.CertiAkita.QuadHeader.Checked.reportsSize : h.reports.size = 704
  Cryptix.CertiAkita.QuadHeader.Checked.momentsSize : h.moments.size = 5 * 127
  Cryptix.CertiAkita.QuadHeader.Checked.reportBound : ∀ (i : Fin 704),
      (Cryptix.CertiAkita.QuadHeader.reports h i).natAbs ≤ 2 ^ 83
  Cryptix.CertiAkita.QuadHeader.Checked.momentsBound : Cryptix.CertiAkita.LinkLift.Bounded
      (Cryptix.CertiAkita.QuadHeader.diagonals h)
constructor:
  Cryptix.CertiAkita.QuadHeader.Checked.mk {h : Cryptix.CertiAkita.QuadWire.Header} (goldSize : h.gold.size = 5)
    (reportsSize : h.reports.size = 704) (momentsSize : h.moments.size = 5 * 127)
    (reportBound : ∀ (i : Fin 704), (Cryptix.CertiAkita.QuadHeader.reports h i).natAbs ≤ 2 ^ 83)
    (momentsBound : Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.QuadHeader.diagonals h)) :
    Cryptix.CertiAkita.QuadHeader.Checked h
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadHeader.Checked

/--
info: @[reducible] def Cryptix.CertiAkita.QuadHeader.Gold : Type :=
Cryptix.CertiFRI.P3.Digest64 → ℕ → Option Cryptix.CertiFRI.P3.Goldilocks
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadHeader.Gold

/--
info: structure Cryptix.CertiAkita.QuadHeader.Receipt (H : Cryptix.CertiAkita.LinkPath.Hash) (nv : ℕ) (ctx : ByteArray)
  (root : Cryptix.CertiFRI.P3.Digest64) (air wire : ByteArray) (t : Cryptix.CertiAkita.QuadWire.Header) : Prop
number of parameters: 7
fields:
  Cryptix.CertiAkita.QuadHeader.Receipt.selected : nv = 30 ∨ nv = 32
  Cryptix.CertiAkita.QuadHeader.Receipt.nv_eq : t.nv = nv
  Cryptix.CertiAkita.QuadHeader.Receipt.ctxSize : ctx.size = 280
  Cryptix.CertiAkita.QuadHeader.Receipt.context : ctx.extract 0 16 = Cryptix.CertiAkita.LinkWire.contextTag
  Cryptix.CertiAkita.QuadHeader.Receipt.nonempty : air.size ≠ 0
  Cryptix.CertiAkita.QuadHeader.Receipt.airBound : air.size ≤ 2 ^ 20
  Cryptix.CertiAkita.QuadHeader.Receipt.length : wire.size = Cryptix.CertiAkita.QuadWire.size nv
  Cryptix.CertiAkita.QuadHeader.Receipt.nonce : Cryptix.CertiAkita.LinkWire.unsigned? wire 0 4 = some t.nonce
  Cryptix.CertiAkita.QuadHeader.Receipt.work : t.nonce < 16
  Cryptix.CertiAkita.QuadHeader.Receipt.seedCall : t.seed =
      (Cryptix.CertiAkita.QuadPath.channel H).seed ctx root air t.nonce
  Cryptix.CertiAkita.QuadHeader.Receipt.bindSize : (wire.extract 4 Cryptix.CertiAkita.QuadWire.first).size = 17908
  Cryptix.CertiAkita.QuadHeader.Receipt.bindCall : t.state =
      (Cryptix.CertiAkita.QuadPath.channel H).bind t.seed (wire.extract 4 Cryptix.CertiAkita.QuadWire.first)
  Cryptix.CertiAkita.QuadHeader.Receipt.gold : List.mapM ((Cryptix.CertiAkita.QuadPath.channel H).gold t.seed)
        (List.range Cryptix.CertiAkita.LinkWire.componentCount) =
      some t.gold.toList
  Cryptix.CertiAkita.QuadHeader.Receipt.reports : List.mapM (Cryptix.CertiAkita.LinkWire.report? wire)
        (List.range Cryptix.CertiAkita.LinkWire.reportCount) =
      some t.reports.toList
  Cryptix.CertiAkita.QuadHeader.Receipt.moments : List.mapM (Cryptix.CertiAkita.LinkWire.moment? wire)
        (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount)) =
      some t.moments.toList
  Cryptix.CertiAkita.QuadHeader.Receipt.post : Cryptix.CertiAkita.QuadDraw.post?
        (Cryptix.CertiAkita.QuadPath.postView H (Cryptix.CertiAkita.LinkDigest.toDigest t.state)) =
      some (t.r, t.s, t.w)
constructor:
  Cryptix.CertiAkita.QuadHeader.Receipt.mk {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx : ByteArray}
    {root : Cryptix.CertiFRI.P3.Digest64} {air wire : ByteArray} {t : Cryptix.CertiAkita.QuadWire.Header}
    (selected : nv = 30 ∨ nv = 32) (nv_eq : t.nv = nv) (ctxSize : ctx.size = 280)
    (context : ctx.extract 0 16 = Cryptix.CertiAkita.LinkWire.contextTag) (nonempty : air.size ≠ 0)
    (airBound : air.size ≤ 2 ^ 20) (length : wire.size = Cryptix.CertiAkita.QuadWire.size nv)
    (nonce : Cryptix.CertiAkita.LinkWire.unsigned? wire 0 4 = some t.nonce) (work : t.nonce < 16)
    (seedCall : t.seed = (Cryptix.CertiAkita.QuadPath.channel H).seed ctx root air t.nonce)
    (bindSize : (wire.extract 4 Cryptix.CertiAkita.QuadWire.first).size = 17908)
    (bindCall :
      t.state = (Cryptix.CertiAkita.QuadPath.channel H).bind t.seed (wire.extract 4 Cryptix.CertiAkita.QuadWire.first))
    (gold :
      List.mapM ((Cryptix.CertiAkita.QuadPath.channel H).gold t.seed)
          (List.range Cryptix.CertiAkita.LinkWire.componentCount) =
        some t.gold.toList)
    (reports :
      List.mapM (Cryptix.CertiAkita.LinkWire.report? wire) (List.range Cryptix.CertiAkita.LinkWire.reportCount) =
        some t.reports.toList)
    (moments :
      List.mapM (Cryptix.CertiAkita.LinkWire.moment? wire)
          (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount)) =
        some t.moments.toList)
    (post :
      Cryptix.CertiAkita.QuadDraw.post?
          (Cryptix.CertiAkita.QuadPath.postView H (Cryptix.CertiAkita.LinkDigest.toDigest t.state)) =
        some (t.r, t.s, t.w)) :
    Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadHeader.Receipt

/--
info: def Cryptix.CertiAkita.QuadHeader.Receipt.startKey : {H : Cryptix.CertiAkita.LinkPath.Hash} →
  {nv : ℕ} →
    {ctx air wire : ByteArray} →
      {root : Cryptix.CertiFRI.P3.Digest64} →
        {t : Cryptix.CertiAkita.QuadWire.Header} →
          Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t → Cryptix.CertiAkita.LinkDigest.Seed :=
fun {H} {nv} {ctx air wire} {root} {t} h =>
  { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air, nonce := ⟨t.nonce, h.work⟩,
    ctxSize := h.ctxSize, airBound := h.airBound }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadHeader.Receipt.startKey

/--
info: def Cryptix.CertiAkita.QuadHeader.Receipt.bindKey : {H : Cryptix.CertiAkita.LinkPath.Hash} →
  {nv : ℕ} →
    {ctx air wire : ByteArray} →
      {root : Cryptix.CertiFRI.P3.Digest64} →
        {t : Cryptix.CertiAkita.QuadWire.Header} →
          Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t → Cryptix.CertiAkita.QuadPath.Bind :=
fun {H} {nv} {ctx air wire} {root} {t} h =>
  { seed := Cryptix.CertiAkita.LinkDigest.toDigest t.seed, reports := wire.extract 4 Cryptix.CertiAkita.QuadWire.first,
    size := h.bindSize }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadHeader.Receipt.bindKey

/--
info: def Cryptix.CertiAkita.QuadHeader.header : Cryptix.CertiAkita.LinkDigest.Seed →
  Cryptix.CertiAkita.QuadPath.Bind → ByteArray :=
fun a b => Cryptix.CertiAkita.Fp128.le 4 ↑a.nonce ++ b.reports
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadHeader.header

/--
info: def Cryptix.CertiAkita.QuadHeader.erase : Cryptix.CertiAkita.QuadWire.Header → Cryptix.CertiAkita.QuadWire.Header :=
fun t =>
  { nv := t.nv, nonce := t.nonce, seed := t.seed, gold := t.gold, reports := t.reports, moments := t.moments,
    state := t.seed, r := 0, s := 0, w := 0 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadHeader.erase

/--
info: def Cryptix.CertiAkita.QuadHeader.before? : ℕ →
  Cryptix.CertiAkita.LinkDigest.Seed →
    Cryptix.CertiAkita.QuadPath.Bind → Cryptix.CertiAkita.QuadHeader.Gold → Option Cryptix.CertiAkita.QuadWire.Header :=
fun nv a b gold =>
  have bytes := Cryptix.CertiAkita.QuadHeader.header a b;
  have seed := Cryptix.CertiBlake2b.P3Bridge.toP3Digest b.seed;
  do
  let mixer ← List.mapM (gold seed) (List.range Cryptix.CertiAkita.LinkWire.componentCount)
  let reports ←
    List.mapM (Cryptix.CertiAkita.LinkWire.report? bytes) (List.range Cryptix.CertiAkita.LinkWire.reportCount)
  let moments ←
    List.mapM (Cryptix.CertiAkita.LinkWire.moment? bytes)
        (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount))
  pure
      { nv := nv, nonce := ↑a.nonce, seed := seed, gold := mixer.toArray, reports := reports.toArray,
        moments := moments.toArray, state := seed, r := 0, s := 0, w := 0 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadHeader.before?

/--
info: def Cryptix.CertiAkita.QuadHeader.parse? : ℕ →
  Cryptix.CertiAkita.LinkDigest.Seed →
    Cryptix.CertiAkita.QuadPath.Bind →
      Cryptix.CertiBlake2b.Digest64 →
        Cryptix.CertiAkita.QuadHeader.Gold →
          (Fin 3 → Cryptix.CertiBlake2b.Digest64) → Option Cryptix.CertiAkita.QuadWire.Header :=
fun nv a b d gold row => do
  let pre ← Cryptix.CertiAkita.QuadHeader.before? nv a b gold
  let __x ← Cryptix.CertiAkita.QuadDraw.post? row
  match __x with
    | (r, s, w) =>
      pure
        { nv := pre.nv, nonce := pre.nonce, seed := pre.seed, gold := pre.gold, reports := pre.reports,
          moments := pre.moments, state := Cryptix.CertiBlake2b.P3Bridge.toP3Digest d, r := r, s := s, w := w }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadHeader.parse?

/--
info: Cryptix.CertiAkita.QuadCheck.value_iff : ∀ (bytes : ByteArray) (v : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadCheck.value? bytes = some v ↔ bytes = Cryptix.CertiAkita.QuadField.encode v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCheck.value_iff

/--
info: Cryptix.CertiAkita.QuadCheck.reduce_iff : ∀ (A : Cryptix.CertiWHIR.WhirHashOracle)
  (H : Cryptix.CertiAkita.QuadWire.Channel) (x : Cryptix.CertiAkita.WideAir.Public)
  (b : Cryptix.CertiAkita.QuadCheck.Packet) (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult)
  (c : Cryptix.CertiAkita.QuadKernel.Checked),
  Cryptix.CertiAkita.QuadCheck.reduceWith A H x b = some (o, c) ↔
    ∃ v,
      b.value = Cryptix.CertiAkita.QuadField.encode v ∧
        Cryptix.CertiAkita.QuadCheck.prepareWith A x b = some o ∧
          Cryptix.CertiAkita.QuadKernel.reduce? H b.ctx b.air b.quad o v = some c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCheck.reduce_iff

/--
info: @Cryptix.CertiAkita.QuadHeader.Checked.bounded : ∀ {t : Cryptix.CertiAkita.QuadWire.Header},
  Cryptix.CertiAkita.QuadHeader.Checked t →
    Cryptix.CertiAkita.QuadBatch.Bounded (Cryptix.CertiAkita.QuadHeader.reports t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.Checked.bounded

/--
info: @Cryptix.CertiAkita.QuadHeader.Checked.initial : ∀ {t : Cryptix.CertiAkita.QuadWire.Header},
  Cryptix.CertiAkita.QuadHeader.Checked t →
    Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadWire.initial t) =
      Cryptix.CertiAkita.QuadBatch.eval (Cryptix.CertiAkita.QuadHeader.diagonals t)
        (Cryptix.CertiAkita.QuadHeader.reports t) (Cryptix.CertiAkita.QuadField.model t.r)
        (Cryptix.CertiAkita.QuadField.model t.s) (Cryptix.CertiAkita.QuadField.model t.w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.Checked.initial

/--
info: @Cryptix.CertiAkita.QuadHeader.Checked.erased : ∀ {t : Cryptix.CertiAkita.QuadWire.Header},
  Cryptix.CertiAkita.QuadHeader.Checked t →
    Cryptix.CertiAkita.QuadHeader.Checked (Cryptix.CertiAkita.QuadHeader.erase t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.Checked.erased

/--
info: @Cryptix.CertiAkita.QuadHeader.Receipt.checked : ∀ {t : Cryptix.CertiAkita.QuadWire.Header}
  {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t → Cryptix.CertiAkita.QuadHeader.Checked t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.Receipt.checked

/--
info: @Cryptix.CertiAkita.QuadHeader.before_checked : ∀ {t : Cryptix.CertiAkita.QuadWire.Header} {nv : ℕ}
  {a : Cryptix.CertiAkita.LinkDigest.Seed} {b : Cryptix.CertiAkita.QuadPath.Bind}
  {gold : Cryptix.CertiAkita.QuadHeader.Gold},
  Cryptix.CertiAkita.QuadHeader.before? nv a b gold = some t → Cryptix.CertiAkita.QuadHeader.Checked t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.before_checked

/--
info: @Cryptix.CertiAkita.QuadHeader.parse_checked : ∀ {t : Cryptix.CertiAkita.QuadWire.Header} {nv : ℕ}
  {a : Cryptix.CertiAkita.LinkDigest.Seed} {b : Cryptix.CertiAkita.QuadPath.Bind} {d : Cryptix.CertiBlake2b.Digest64}
  {gold : Cryptix.CertiAkita.QuadHeader.Gold} {row : Fin 3 → Cryptix.CertiBlake2b.Digest64},
  Cryptix.CertiAkita.QuadHeader.parse? nv a b d gold row = some t → Cryptix.CertiAkita.QuadHeader.Checked t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.parse_checked

/--
info: @Cryptix.CertiAkita.QuadHeader.Receipt.seed : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.LinkDigest.toDigest t.seed =
    H (Cryptix.CertiAkita.QuadPath.parent (Cryptix.CertiAkita.QuadPath.Key.start h.startKey))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.Receipt.seed

/--
info: @Cryptix.CertiAkita.QuadHeader.Receipt.state : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.LinkDigest.toDigest t.state =
    H (Cryptix.CertiAkita.QuadPath.parent (Cryptix.CertiAkita.QuadPath.Key.bind h.bindKey))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.Receipt.state

/--
info: @Cryptix.CertiAkita.QuadHeader.bind_size : ∀ {nv : ℕ} {wire : ByteArray},
  wire.size = Cryptix.CertiAkita.QuadWire.size nv → (wire.extract 4 Cryptix.CertiAkita.QuadWire.first).size = 17908
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.bind_size

/--
info: @Cryptix.CertiAkita.QuadHeader.receipt : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header},
  Cryptix.CertiAkita.QuadWire.header? (Cryptix.CertiAkita.QuadPath.channel H) nv ctx root air wire = some t →
    Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.receipt

/--
info: Cryptix.CertiAkita.QuadHeader.header_size : ∀ (a : Cryptix.CertiAkita.LinkDigest.Seed)
  (b : Cryptix.CertiAkita.QuadPath.Bind),
  (Cryptix.CertiAkita.QuadHeader.header a b).size = Cryptix.CertiAkita.QuadWire.first
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.header_size

/--
info: Cryptix.CertiAkita.QuadHeader.header_agrees : ∀ (a : Cryptix.CertiAkita.LinkDigest.Seed)
  (b : Cryptix.CertiAkita.QuadPath.Bind) (wire : ByteArray),
  b.reports = wire.extract 4 Cryptix.CertiAkita.QuadWire.first →
    Cryptix.CertiAkita.LinkHeader.Agrees (Cryptix.CertiAkita.QuadHeader.header a b) wire
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.header_agrees

/--
info: @Cryptix.CertiAkita.QuadHeader.before_parsed : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.QuadHeader.before? nv h.startKey h.bindKey (Cryptix.CertiAkita.QuadPath.channel H).gold =
    some (Cryptix.CertiAkita.QuadHeader.erase t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.before_parsed

/--
info: @Cryptix.CertiAkita.QuadHeader.before_fixed : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.QuadHeader.before? nv h.startKey h.bindKey
      (Cryptix.CertiAkita.QuadPath.channel
          (Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.QuadPath.postPlace
            (Cryptix.CertiAkita.QuadPath.postPrior H))).gold =
    some (Cryptix.CertiAkita.QuadHeader.erase t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.before_fixed

/--
info: @Cryptix.CertiAkita.QuadHeader.parsed : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.QuadHeader.parse? nv h.startKey h.bindKey (Cryptix.CertiAkita.LinkDigest.toDigest t.state)
      (Cryptix.CertiAkita.QuadPath.channel H).gold
      (Cryptix.CertiAkita.QuadPath.postView H (Cryptix.CertiAkita.LinkDigest.toDigest t.state)) =
    some t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadHeader.parsed

/--
info: 'Cryptix.CertiAkita.QuadCheck.value_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCheck.value_iff

/--
info: 'Cryptix.CertiAkita.QuadCheck.reduce_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCheck.reduce_iff

/--
info: 'Cryptix.CertiAkita.QuadHeader.Checked.bounded' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.Checked.bounded

/--
info: 'Cryptix.CertiAkita.QuadHeader.Checked.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.Checked.initial

/--
info: 'Cryptix.CertiAkita.QuadHeader.Checked.erased' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.Checked.erased

/--
info: 'Cryptix.CertiAkita.QuadHeader.Receipt.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.Receipt.checked

/--
info: 'Cryptix.CertiAkita.QuadHeader.before_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.before_checked

/--
info: 'Cryptix.CertiAkita.QuadHeader.parse_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.parse_checked

/--
info: 'Cryptix.CertiAkita.QuadHeader.Receipt.seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.Receipt.seed

/--
info: 'Cryptix.CertiAkita.QuadHeader.Receipt.state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.Receipt.state

/--
info: 'Cryptix.CertiAkita.QuadHeader.bind_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.bind_size

/--
info: 'Cryptix.CertiAkita.QuadHeader.receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.receipt

/--
info: 'Cryptix.CertiAkita.QuadHeader.header_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.header_size

/--
info: 'Cryptix.CertiAkita.QuadHeader.header_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.header_agrees

/--
info: 'Cryptix.CertiAkita.QuadHeader.before_parsed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.before_parsed

/--
info: 'Cryptix.CertiAkita.QuadHeader.before_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.before_fixed

/--
info: 'Cryptix.CertiAkita.QuadHeader.parsed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadHeader.parsed
