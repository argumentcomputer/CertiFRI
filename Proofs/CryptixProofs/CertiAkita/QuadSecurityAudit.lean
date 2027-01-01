import CryptixProofs.CertiAkita.QuadSecurity
import CryptixProofs.CertiAkita.QuadWidths

/-! Executable reduction, request widths and the conditional channel budget. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.QuadGame.pick : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadCheck.Packet → Cryptix.CertiAkita.QuadPath.Input :=
fun A x b =>
  match Cryptix.CertiAkita.QuadCheck.prepareWith A x b with
  | some o => Cryptix.CertiAkita.QuadPath.select b.ctx o.root0 b.air b.quad
  | none => Cryptix.CertiAkita.QuadPath.fallback
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadGame.pick

/--
info: structure Cryptix.CertiAkita.QuadGame.Run (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (b : Cryptix.CertiAkita.QuadCheck.Packet) (H : Cryptix.CertiAkita.LinkPath.Hash)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) (c : Cryptix.CertiAkita.QuadKernel.Checked)
  (a : Cryptix.CertiAkita.LinkAxis.Axes) : Prop
number of parameters: 7
fields:
  Cryptix.CertiAkita.QuadGame.Run.value : b.value = Cryptix.CertiAkita.QuadField.encode c.request.value
  Cryptix.CertiAkita.QuadGame.Run.prepared : Cryptix.CertiAkita.QuadCheck.prepareWith A x b = some o
  Cryptix.CertiAkita.QuadGame.Run.dim : Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some c.header.nv
  Cryptix.CertiAkita.QuadGame.Run.header : Cryptix.CertiAkita.QuadHeader.Receipt H c.header.nv b.ctx o.root0 b.air
      b.quad c.header
  Cryptix.CertiAkita.QuadGame.Run.rounds : Cryptix.CertiAkita.QuadWire.rounds? (Cryptix.CertiAkita.QuadPath.channel H)
        c.header b.quad =
      some c.endState
  Cryptix.CertiAkita.QuadGame.Run.axes : Cryptix.CertiAkita.QuadKernel.axes? c.header o = some a
  Cryptix.CertiAkita.QuadGame.Run.factor : Cryptix.CertiAkita.QuadKernel.factor? (Cryptix.CertiAkita.QuadPath.channel H)
        c.header a c.endState.point =
      some c.factor
  Cryptix.CertiAkita.QuadGame.Run.point : c.request.point = c.endState.point
  Cryptix.CertiAkita.QuadGame.Run.session : c.request.session =
      (Cryptix.CertiAkita.QuadPath.channel H).session o.root0 c.endState.state
  Cryptix.CertiAkita.QuadGame.Run.endEq : c.endState.claim = c.request.value * c.factor
constructor:
  Cryptix.CertiAkita.QuadGame.Run.mk {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
    {b : Cryptix.CertiAkita.QuadCheck.Packet} {H : Cryptix.CertiAkita.LinkPath.Hash}
    {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked}
    {a : Cryptix.CertiAkita.LinkAxis.Axes} (value : b.value = Cryptix.CertiAkita.QuadField.encode c.request.value)
    (prepared : Cryptix.CertiAkita.QuadCheck.prepareWith A x b = some o)
    (dim : Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some c.header.nv)
    (header : Cryptix.CertiAkita.QuadHeader.Receipt H c.header.nv b.ctx o.root0 b.air b.quad c.header)
    (rounds :
      Cryptix.CertiAkita.QuadWire.rounds? (Cryptix.CertiAkita.QuadPath.channel H) c.header b.quad = some c.endState)
    (axes : Cryptix.CertiAkita.QuadKernel.axes? c.header o = some a)
    (factor :
      Cryptix.CertiAkita.QuadKernel.factor? (Cryptix.CertiAkita.QuadPath.channel H) c.header a c.endState.point =
        some c.factor)
    (point : c.request.point = c.endState.point)
    (session : c.request.session = (Cryptix.CertiAkita.QuadPath.channel H).session o.root0 c.endState.state)
    (endEq : c.endState.claim = c.request.value * c.factor) : Cryptix.CertiAkita.QuadGame.Run A x b H o c a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadGame.Run

/--
info: def Cryptix.CertiAkita.QuadGame.Matches : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Cryptix.CertiAkita.QuadKernel.Checked → Prop :=
fun X o c =>
  Cryptix.CertiAkita.QuadField.model c.request.value =
    Cryptix.CertiAkita.QuadCube.evaluate c.header.nv
      (Cryptix.CertiAkita.QuadDot.embedded (Cryptix.CertiAkita.QuadColumn.matrix X o.root0 c.header.nv))
      (List.map Cryptix.CertiAkita.QuadField.model c.request.point.toList)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadGame.Matches

/--
info: def Cryptix.CertiAkita.QuadGame.Initial : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiAkita.LinkPath.Hash →
    Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult →
      Cryptix.CertiAkita.QuadKernel.Checked → Cryptix.CertiAkita.LinkAxis.Axes → Prop :=
fun X H o c a =>
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadWire.initial c.header) =
    Cryptix.CertiAkita.QuadCube.dot c.header.nv
      (Cryptix.CertiAkita.QuadDot.embedded (Cryptix.CertiAkita.QuadColumn.matrix X o.root0 c.header.nv))
      (Cryptix.CertiAkita.QuadWeight.kernel (Cryptix.CertiAkita.QuadPath.channel H) c.header a)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadGame.Initial

/--
info: def Cryptix.CertiAkita.QuadGame.Correct : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Cryptix.CertiAkita.QuadKernel.Checked → Prop :=
fun X o c =>
  ¬Cryptix.CertiAkita.QuadSign.Bad (Cryptix.CertiAkita.QuadColumn.matrix X o.root0 c.header.nv) ∧
    ∀ (i : Fin 20),
      Cryptix.CertiAkita.LinkAxis.targets o i = Cryptix.CertiAkita.QuadColumn.values X o.root0 c.header.nv o i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadGame.Correct

/--
info: def Cryptix.CertiAkita.QuadGame.ReportError : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadPath.Input → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x p H =>
  Cryptix.CertiAkita.QuadFault.PostBad X A x (Cryptix.CertiAkita.QuadPath.postPrior H) p.seed
    (Cryptix.CertiAkita.QuadPath.boundKey H p)
    (Cryptix.CertiAkita.QuadPath.postView H (Cryptix.CertiAkita.QuadPath.d1 H p))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadGame.ReportError

/--
info: def Cryptix.CertiAkita.QuadGame.GoldError : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadPath.Input → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x p H =>
  Cryptix.CertiAkita.QuadColumn.MixerBad X A x p.seed
    (Cryptix.CertiAkita.LinkCoin.goldStream.view H (Cryptix.CertiAkita.QuadPath.d0 H p))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadGame.GoldError

/--
info: def Cryptix.CertiAkita.QuadGame.SignError : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadPath.Input → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x p H =>
  Cryptix.CertiAkita.QuadSign.SignBad X A x p.seed
    (Cryptix.CertiAkita.LinkCoin.signStream.view H (Cryptix.CertiAkita.QuadPath.d0 H p))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadGame.SignError

/--
info: def Cryptix.CertiAkita.QuadGame.RoundError : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadPath.Input → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x p H =>
  Cryptix.CertiAkita.QuadPath.Marked (Cryptix.CertiAkita.QuadPath.policy X A x (Cryptix.CertiAkita.QuadPath.outside H))
    p (H ∘ ⇑Cryptix.CertiAkita.QuadPath.place)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadGame.RoundError

/--
info: def Cryptix.CertiAkita.QuadGame.Failure : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x b H =>
  ∃ o c,
    Cryptix.CertiAkita.QuadCheck.reduceWith A (Cryptix.CertiAkita.QuadPath.channel H) x b = some (o, c) ∧
      ¬Cryptix.CertiAkita.QuadGame.Correct X o c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadGame.Failure

/--
info: def Cryptix.CertiAkita.QuadGame.OpeningError : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiAkita.QuadCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun X A x b H =>
  ∃ o c,
    Cryptix.CertiAkita.QuadCheck.reduceWith A (Cryptix.CertiAkita.QuadPath.channel H) x b = some (o, c) ∧
      ¬Cryptix.CertiAkita.QuadGame.Matches X o c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadGame.OpeningError

/--
info: @Cryptix.CertiAkita.QuadGame.run : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadCheck.Packet} {H : Cryptix.CertiAkita.LinkPath.Hash}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked},
  Cryptix.CertiAkita.QuadCheck.reduceWith A (Cryptix.CertiAkita.QuadPath.channel H) x b = some (o, c) →
    ∃ a, Cryptix.CertiAkita.QuadGame.Run A x b H o c a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.run

/--
info: @Cryptix.CertiAkita.QuadGame.Run.chosen : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadCheck.Packet}
  {H : Cryptix.CertiAkita.LinkPath.Hash} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {c : Cryptix.CertiAkita.QuadKernel.Checked} {a : Cryptix.CertiAkita.LinkAxis.Axes}
  (r : Cryptix.CertiAkita.QuadGame.Run A x b H o c a),
  Cryptix.CertiAkita.QuadGame.pick A x b = Cryptix.CertiAkita.QuadPath.chosen r.header
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.Run.chosen

/--
info: @Cryptix.CertiAkita.QuadGame.Run.air : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadCheck.Packet} {H : Cryptix.CertiAkita.LinkPath.Hash}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} (r : Cryptix.CertiAkita.QuadGame.Run A x b H o c a),
  Cryptix.CertiAkita.LinkCoin.air? A x r.header.startKey = some o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.Run.air

/--
info: @Cryptix.CertiAkita.QuadGame.Run.final : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadCheck.Packet}
  {H : Cryptix.CertiAkita.LinkPath.Hash} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {c : Cryptix.CertiAkita.QuadKernel.Checked} {a : Cryptix.CertiAkita.LinkAxis.Axes}
  {X : Cryptix.CertiAkita.QuadColumn.Source},
  Cryptix.CertiAkita.QuadGame.Run A x b H o c a →
    Cryptix.CertiAkita.QuadGame.Matches X o c →
      Cryptix.CertiAkita.QuadField.model c.endState.claim =
        (Cryptix.CertiAkita.QuadPath.target X o.root0 H c.header a).table
          (List.map Cryptix.CertiAkita.QuadField.model c.endState.point.toList)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.Run.final

/--
info: @Cryptix.CertiAkita.QuadGame.field_gold : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash}
  {t : Cryptix.CertiAkita.QuadWire.Header} {nv : ℕ} {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx root air wire t →
    Cryptix.CertiAkita.LinkCoin.golds
        (Cryptix.CertiAkita.LinkCoin.goldStream.view H (Cryptix.CertiAkita.LinkDigest.toDigest t.seed)) =
      some t.gold
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.field_gold

/--
info: @Cryptix.CertiAkita.QuadGame.Run.cases : ∀ {X : Cryptix.CertiAkita.QuadColumn.Source}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadCheck.Packet} {H : Cryptix.CertiAkita.LinkPath.Hash}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadGame.Run A x b H o c a →
    Cryptix.CertiAkita.QuadGame.Initial X H o c a →
      ¬Cryptix.CertiAkita.QuadGame.Correct X o c →
        Cryptix.CertiAkita.QuadGame.ReportError X A x (Cryptix.CertiAkita.QuadGame.pick A x b) H ∨
          Cryptix.CertiAkita.QuadGame.GoldError X A x (Cryptix.CertiAkita.QuadGame.pick A x b) H ∨
            Cryptix.CertiAkita.QuadGame.SignError X A x (Cryptix.CertiAkita.QuadGame.pick A x b) H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.Run.cases

/--
info: @Cryptix.CertiAkita.QuadGame.Run.round_error : ∀ {X : Cryptix.CertiAkita.QuadColumn.Source}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadCheck.Packet} {H : Cryptix.CertiAkita.LinkPath.Hash}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {c : Cryptix.CertiAkita.QuadKernel.Checked}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadGame.Run A x b H o c a →
    Cryptix.CertiAkita.QuadGame.Matches X o c →
      ¬Cryptix.CertiAkita.QuadGame.Initial X H o c a →
        Cryptix.CertiAkita.QuadGame.RoundError X A x (Cryptix.CertiAkita.QuadGame.pick A x b) H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.Run.round_error

/--
info: @Cryptix.CertiAkita.QuadGame.round_bound : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.QuadColumn.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (choose : W → Cryptix.CertiAkita.QuadPath.Input)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
      Cryptix.CertiAkita.QuadGame.RoundError X A x (choose w)) ≤
    Cryptix.CertiAkita.QuadPath.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.round_bound

/--
info: @Cryptix.CertiAkita.QuadGame.failure_cases : ∀ {X : Cryptix.CertiAkita.QuadColumn.Source}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {b : Cryptix.CertiAkita.QuadCheck.Packet} {H : Cryptix.CertiAkita.LinkPath.Hash},
  Cryptix.CertiAkita.QuadGame.Failure X A x b H →
    Cryptix.CertiAkita.QuadGame.OpeningError X A x b H ∨
      ((Cryptix.CertiAkita.QuadGame.ReportError X A x (Cryptix.CertiAkita.QuadGame.pick A x b) H ∨
            Cryptix.CertiAkita.QuadGame.RoundError X A x (Cryptix.CertiAkita.QuadGame.pick A x b) H) ∨
          Cryptix.CertiAkita.QuadGame.GoldError X A x (Cryptix.CertiAkita.QuadGame.pick A x b) H) ∨
        Cryptix.CertiAkita.QuadGame.SignError X A x (Cryptix.CertiAkita.QuadGame.pick A x b) H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.failure_cases

/--
info: @Cryptix.CertiAkita.QuadGame.gold_bound : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.QuadColumn.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (choose : W → Cryptix.CertiAkita.QuadPath.Input),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
      Cryptix.CertiAkita.QuadGame.GoldError X A x (choose w)) ≤
    Cryptix.CertiAkita.Qrom.Chain.price Q 2 (19 / 2 ^ 300)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.gold_bound

/--
info: @Cryptix.CertiAkita.QuadGame.reduction : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.QuadColumn.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (bytes : W → Cryptix.CertiAkita.QuadCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
      Cryptix.CertiAkita.QuadGame.Failure X A x (bytes w)) ≤
    (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
        Cryptix.CertiAkita.QuadGame.OpeningError X A x (bytes w)) +
      Cryptix.CertiAkita.QuadDraw.cost Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.reduction

/--
info: @Cryptix.CertiAkita.QuadGame.explicit_reduction : ∀ {W : Type} [inst : Fintype W]
  (X : Cryptix.CertiAkita.QuadColumn.Source) (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (bytes : W → Cryptix.CertiAkita.QuadCheck.Packet)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Q + 36 ≤ 2 ^ 64 →
    (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
        Cryptix.CertiAkita.QuadGame.Failure X A x (bytes w)) ≤
      (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
          Cryptix.CertiAkita.QuadGame.OpeningError X A x (bytes w)) +
        (↑(Q + 36) / 2 ^ 128) ^ 2 / 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.explicit_reduction

/--
info: Cryptix.CertiAkita.QuadGame.request_size : ∀ (q : Cryptix.CertiAkita.QuadWire.Request),
  q.bytes.size = q.point.size * 32 + 64 + 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.request_size

/--
info: @Cryptix.CertiAkita.QuadGame.Run.widths : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {b : Cryptix.CertiAkita.QuadCheck.Packet}
  {H : Cryptix.CertiAkita.LinkPath.Hash} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {c : Cryptix.CertiAkita.QuadKernel.Checked} {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.QuadGame.Run A x b H o c a →
    b.value.size = 32 ∧
      c.request.session.toBytes.size = 64 ∧
        o.root0.toBytes.size = 64 ∧
          c.request.point.size = c.header.nv ∧
            (c.header.nv = 30 ∧ b.quad.size = 19952 ∧ c.request.bytes.size = 1056 ∨
              c.header.nv = 32 ∧ b.quad.size = 20088 ∧ c.request.bytes.size = 1120)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadGame.Run.widths

/--
info: 'Cryptix.CertiAkita.QuadGame.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.run

/--
info: 'Cryptix.CertiAkita.QuadGame.Run.chosen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.Run.chosen

/--
info: 'Cryptix.CertiAkita.QuadGame.Run.air' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.Run.air

/--
info: 'Cryptix.CertiAkita.QuadGame.Run.final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.Run.final

/--
info: 'Cryptix.CertiAkita.QuadGame.field_gold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.field_gold

/--
info: 'Cryptix.CertiAkita.QuadGame.Run.cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.Run.cases

/--
info: 'Cryptix.CertiAkita.QuadGame.Run.round_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.Run.round_error

/--
info: 'Cryptix.CertiAkita.QuadGame.round_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.round_bound

/--
info: 'Cryptix.CertiAkita.QuadGame.failure_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.failure_cases

/--
info: 'Cryptix.CertiAkita.QuadGame.gold_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.gold_bound

/--
info: 'Cryptix.CertiAkita.QuadGame.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.reduction

/--
info: 'Cryptix.CertiAkita.QuadGame.explicit_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.explicit_reduction

/--
info: 'Cryptix.CertiAkita.QuadGame.request_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.request_size

/--
info: 'Cryptix.CertiAkita.QuadGame.Run.widths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadGame.Run.widths
