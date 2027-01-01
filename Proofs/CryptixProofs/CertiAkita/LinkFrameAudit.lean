import CryptixProofs.CertiAkita.LinkResult

/-! Canonical linked frame, public replay, matrix and conditional memory receipt. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.LinkCheck.header : ℕ → ℕ → ByteArray → ByteArray :=
fun m n profile => "IxAkPCS1".toUTF8.push n.toUInt8 ++ Cryptix.CertiAkita.Fp128.le 8 (20 * 2 ^ m) ++ profile
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.header

/--
info: def Cryptix.CertiAkita.LinkCheck.frame? : Cryptix.CertiAkita.WideAir.Shape →
  ByteArray → ByteArray → Option Cryptix.CertiAkita.WideAir.Frame :=
fun s ctx pcs => do
  let n ← Cryptix.CertiAkita.LinkAxis.nv? s.logN
  let profile ← Cryptix.CertiAkita.WideAir.profile? n
  guard ((decide (pcs.size > 576) && decide (pcs.size ≤ 2 ^ 20)) = true)
  guard (decide (pcs.extract 0 300 = Cryptix.CertiAkita.LinkCheck.header s.logN n profile) = true)
  guard (decide (pcs.extract 572 576 = Cryptix.CertiAkita.Fp128.le 4 (pcs.size - 576)) = true)
  have group : Array Cryptix.CertiAkita.Fp128.F := #[]
  let __s ←
    forIn [:16] group fun i __s =>
        have group := __s;
        do
        let x ← Cryptix.CertiAkita.Fp128.readScalar? pcs (300 + 16 * i)
        have group : Array Cryptix.CertiAkita.Fp128.F := group.push x
        pure (ForInStep.yield group)
  have group : Array Cryptix.CertiAkita.Fp128.F := __s
  let value ← Cryptix.CertiAkita.Fp128.readScalar? pcs 556
  pure
      { nv := n, root := Cryptix.CertiAkita.WideAir.groupRoot ctx (pcs.extract 0 556), group := group, value := value,
        proof := pcs.extract 576 pcs.size }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.frame?

/--
info: def Cryptix.CertiAkita.LinkCheck.prepareWith : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public →
    ByteArray → ByteArray → ByteArray → Option Cryptix.CertiAkita.WideAir.Obligations :=
fun H x ctx pcs air => do
  guard ((Cryptix.CertiAkita.LinkWire.validContext ctx && decide (air.size > 0) && decide (air.size ≤ 2 ^ 20)) = true)
  let s ← Cryptix.CertiAkita.WideAir.shape? x (ctx.extract 16 280)
  let p ← Cryptix.CertiAkita.LinkCheck.frame? s ctx pcs
  let a ← Option.filter (Cryptix.CertiAkita.WideAir.bound s p.root) (Cryptix.CertiAkita.WideAir.replay H x s air)
  pure { shape := s, pcs := p, air := a }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.prepareWith

/--
info: def Cryptix.CertiAkita.LinkCheck.replayAt? : Cryptix.CertiAkita.WideAir.Frame →
  Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiFRI.P3.Digest64 → Option Cryptix.CertiAkita.Book.Obligations :=
fun f point session => do
  let p ← Cryptix.CertiAkita.BookWire.Profile.ofNv? f.nv
  let state ← Cryptix.CertiAkita.Book.startAt? p f point session
  let frame ← Cryptix.CertiAkita.BookWire.parse p f.proof
  have start : Cryptix.CertiAkita.Book.Carry :=
    { input := { cm := f.group, point := point, value := f.value },
      cursor := { state := state, frames := frame.messages.toList } }
  let __x ← Cryptix.CertiAkita.Book.loop? p (List.range (Cryptix.CertiAkita.Book.formats p).size) start
  match __x with
    | (eqs, last) => do
      let top ← eqs.getLast?
      let terminal ← Cryptix.CertiAkita.Book.terminal? frame top last
      pure { profile := p, frame := frame, equations := eqs, terminal := terminal }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.replayAt?

/--
info: def Cryptix.CertiAkita.LinkCheck.checkpoint? : Cryptix.CertiAkita.WideAir.Frame →
  Cryptix.CertiAkita.LinkWire.Transcript → Option Cryptix.CertiAkita.Book.Checked :=
fun f t => do
  let o ← Cryptix.CertiAkita.LinkCheck.replayAt? f t.point t.session
  let pending ← Cryptix.CertiAkita.Book.resolveAll? o.profile o.equations
  let cs ← Cryptix.CertiAkita.BookTerminal.challenges? o.profile o.terminal
  let last ← Cryptix.CertiAkita.BookTerminal.checked? o.terminal cs
  pure { transcript := o, pending := pending, terminal := cs, recovered := last }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.checkpoint?

/--
info: def Cryptix.CertiAkita.LinkCheck.verifyAt? : Cryptix.CertiAkita.WideAir.Frame →
  Cryptix.CertiAkita.LinkWire.Transcript → Option Cryptix.CertiAkita.Book.Checked :=
fun f t => Option.filter Cryptix.CertiAkita.Book.close (Cryptix.CertiAkita.LinkCheck.checkpoint? f t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.verifyAt?

/--
info: def Cryptix.CertiAkita.LinkCheck.link? : Cryptix.CertiAkita.WideAir.Obligations →
  ByteArray → ByteArray → ByteArray → Option Cryptix.CertiAkita.LinkWire.Transcript :=
fun o ctx air link => do
  let t ← Cryptix.CertiAkita.LinkWire.replay? o.pcs.nv ctx o.pcs.root air link
  let axes ← Cryptix.CertiAkita.LinkAxis.axes? t o.air
  guard (Cryptix.CertiAkita.LinkKernel.check t axes o.pcs.value = true)
  pure t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.link?

/--
info: def Cryptix.CertiAkita.LinkCheck.reduceWith : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public →
    ByteArray →
      ByteArray →
        ByteArray →
          ByteArray →
            Option
              (Cryptix.CertiAkita.WideAir.Obligations ×
                Cryptix.CertiAkita.LinkWire.Transcript × Cryptix.CertiAkita.Book.Checked) :=
fun H x ctx pcs air link => do
  let o ← Cryptix.CertiAkita.LinkCheck.prepareWith H x ctx pcs air
  let t ← Cryptix.CertiAkita.LinkCheck.link? o ctx air link
  let c ← Cryptix.CertiAkita.LinkCheck.verifyAt? o.pcs t
  pure (o, t, c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.reduceWith

/--
info: def Cryptix.CertiAkita.LinkCheck.check : Cryptix.CertiAkita.WideAir.Public →
  ByteArray → ByteArray → ByteArray → ByteArray → Bool :=
fun x ctx pcs air link =>
  (Cryptix.CertiAkita.LinkCheck.reduceWith Cryptix.CertiWHIR.blake2bWhirOracle x ctx pcs air link).isSome
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.check

/--
info: structure Cryptix.CertiAkita.LinkCheck.Packet : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.LinkCheck.Packet.ctx : ByteArray
  Cryptix.CertiAkita.LinkCheck.Packet.pcs : ByteArray
  Cryptix.CertiAkita.LinkCheck.Packet.air : ByteArray
  Cryptix.CertiAkita.LinkCheck.Packet.link : ByteArray
constructor:
  Cryptix.CertiAkita.LinkCheck.Packet.mk (ctx pcs air link : ByteArray) : Cryptix.CertiAkita.LinkCheck.Packet
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Packet

/--
info: def Cryptix.CertiAkita.LinkCheck.Packet.inner : Cryptix.CertiAkita.LinkCheck.Packet → ByteArray :=
fun b => b.ctx.extract 16 280
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Packet.inner

/--
info: def Cryptix.CertiAkita.LinkCheck.Packet.bytes : Cryptix.CertiAkita.LinkCheck.Packet →
  Cryptix.CertiAkita.WideBalance.Packet :=
fun b => { ctx := b.inner, pcs := b.pcs, air := b.air }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Packet.bytes

/--
info: def Cryptix.CertiAkita.LinkCheck.Packet.run : Cryptix.CertiAkita.LinkCheck.Packet →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Option
        (Cryptix.CertiAkita.WideAir.Obligations ×
          Cryptix.CertiAkita.LinkWire.Transcript × Cryptix.CertiAkita.Book.Checked) :=
fun b H x => Cryptix.CertiAkita.LinkCheck.reduceWith H x b.ctx b.pcs b.air b.link
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Packet.run

/--
info: structure Cryptix.CertiAkita.LinkCheck.Prepared (H : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (ctx pcs air : ByteArray) (o : Cryptix.CertiAkita.WideAir.Obligations) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.LinkCheck.Prepared.header : Cryptix.CertiAkita.LinkWire.validContext ctx = true
  Cryptix.CertiAkita.LinkCheck.Prepared.limit : 0 < air.size ∧ air.size ≤ 2 ^ 20
  Cryptix.CertiAkita.LinkCheck.Prepared.shape : Cryptix.CertiAkita.WideAir.shape? x (ctx.extract 16 280) = some o.shape
  Cryptix.CertiAkita.LinkCheck.Prepared.frame : Cryptix.CertiAkita.LinkCheck.frame? o.shape ctx pcs = some o.pcs
  Cryptix.CertiAkita.LinkCheck.Prepared.replay : Cryptix.CertiAkita.WideAir.replay H x o.shape air = some o.air
  Cryptix.CertiAkita.LinkCheck.Prepared.root : o.air.root0 = o.pcs.root
  Cryptix.CertiAkita.LinkCheck.Prepared.dimension : o.air.zWhir.size = o.shape.logN
  Cryptix.CertiAkita.LinkCheck.Prepared.targets : o.air.targets.size = 20
constructor:
  Cryptix.CertiAkita.LinkCheck.Prepared.mk {H : Cryptix.CertiWHIR.WhirHashOracle}
    {x : Cryptix.CertiAkita.WideAir.Public} {ctx pcs air : ByteArray} {o : Cryptix.CertiAkita.WideAir.Obligations}
    (header : Cryptix.CertiAkita.LinkWire.validContext ctx = true) (limit : 0 < air.size ∧ air.size ≤ 2 ^ 20)
    (shape : Cryptix.CertiAkita.WideAir.shape? x (ctx.extract 16 280) = some o.shape)
    (frame : Cryptix.CertiAkita.LinkCheck.frame? o.shape ctx pcs = some o.pcs)
    (replay : Cryptix.CertiAkita.WideAir.replay H x o.shape air = some o.air) (root : o.air.root0 = o.pcs.root)
    (dimension : o.air.zWhir.size = o.shape.logN) (targets : o.air.targets.size = 20) :
    Cryptix.CertiAkita.LinkCheck.Prepared H x ctx pcs air o
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Prepared

/--
info: def Cryptix.CertiAkita.LinkCheck.Packet.recorder : Cryptix.CertiAkita.LinkCheck.Packet →
  Cryptix.CertiAkita.WideAir.Public → Cryptix.CertiWHIR.Qrom.WhirComp Unit :=
fun b x =>
  match Cryptix.CertiAkita.WideAir.shape? x b.inner with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
  | some s =>
    match Cryptix.CertiAkita.LinkCheck.frame? s b.ctx b.pcs with
    | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
    | some f => Cryptix.CertiAkita.WideBalance.record s b.inner f.root
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Packet.recorder

/--
info: def Cryptix.CertiAkita.LinkCheck.comp.{u_1} : {W : Type u_1} →
  Cryptix.CertiAkita.WideAir.Public →
    (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.LinkCheck.Packet) →
      Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiWHIR.Qrom.WhirComp Unit :=
fun {W} x input a => (input a).recorder x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.comp

/--
info: def Cryptix.CertiAkita.LinkCheck.Failure.{u_1} : {W : Type u_1} →
  Cryptix.CertiAkita.WideBalance.Policy →
    Cryptix.CertiAkita.WideAir.Public →
      (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.LinkCheck.Packet) →
        Cryptix.CertiAkita.BlindedHop.Weighted.Outcome W 3 → Prop :=
fun {W} p x input st =>
  have bytes := input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  ∃ o t c,
    bytes.run (Cryptix.CertiAkita.WideBalance.db st.2) x = some (o, t, c) ∧
      ¬∃ u,
          Cryptix.CertiAkita.WideBalance.Decoded (Cryptix.CertiAkita.WideBalance.db st.2) x bytes.bytes o u ∧
            Cryptix.CertiAkita.WideBalance.Memory p x o u
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Failure

/--
info: structure Cryptix.CertiAkita.LinkCheck.Verified (f : Cryptix.CertiAkita.WideAir.Frame)
  (t : Cryptix.CertiAkita.LinkWire.Transcript) (c : Cryptix.CertiAkita.Book.Checked) : Prop
number of parameters: 3
fields:
  Cryptix.CertiAkita.LinkCheck.Verified.replay : Cryptix.CertiAkita.LinkCheck.Full f t.point t.session c.transcript
  Cryptix.CertiAkita.LinkCheck.Verified.paired : List.map Cryptix.CertiAkita.Book.Residual.equation c.pending =
      c.transcript.equations
  Cryptix.CertiAkita.LinkCheck.Verified.sparse : ∀ r ∈ c.pending, Cryptix.CertiAkita.Book.Sampled c.transcript.profile r
  Cryptix.CertiAkita.LinkCheck.Verified.terminalDraw : Cryptix.CertiAkita.BookTerminal.Draw c.transcript.terminal
      c.terminal
  Cryptix.CertiAkita.LinkCheck.Verified.terminal : Cryptix.CertiAkita.BookTerminal.Receipt c.transcript.terminal
      c.terminal c.recovered
  Cryptix.CertiAkita.LinkCheck.Verified.matrix : ∃ setup prefixKey,
      Cryptix.CertiAkita.Book.Closed c.transcript.profile c.transcript.equations setup prefixKey
constructor:
  Cryptix.CertiAkita.LinkCheck.Verified.mk {f : Cryptix.CertiAkita.WideAir.Frame}
    {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
    (replay : Cryptix.CertiAkita.LinkCheck.Full f t.point t.session c.transcript)
    (paired : List.map Cryptix.CertiAkita.Book.Residual.equation c.pending = c.transcript.equations)
    (sparse : ∀ r ∈ c.pending, Cryptix.CertiAkita.Book.Sampled c.transcript.profile r)
    (terminalDraw : Cryptix.CertiAkita.BookTerminal.Draw c.transcript.terminal c.terminal)
    (terminal : Cryptix.CertiAkita.BookTerminal.Receipt c.transcript.terminal c.terminal c.recovered)
    (matrix :
      ∃ setup prefixKey, Cryptix.CertiAkita.Book.Closed c.transcript.profile c.transcript.equations setup prefixKey) :
    Cryptix.CertiAkita.LinkCheck.Verified f t c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Verified

/--
info: def Cryptix.CertiAkita.LinkCheck.commitment : ByteArray → Array Cryptix.CertiAkita.Fp128.F → ByteArray :=
fun catalog group =>
  have canonical := catalog.extract 68 283 ++ Cryptix.CertiAkita.Book.encode group;
  have tag := "akita-pcs/commitment-digest/v8".toUTF8 ++ Cryptix.CertiAkita.Fp128.le 2 0;
  Cryptix.Sha3.sha3_256 (tag ++ canonical)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.commitment

/--
info: def Cryptix.CertiAkita.LinkCheck.initial : Cryptix.CertiAkita.BookWire.Profile →
  Cryptix.CertiAkita.WideAir.Frame →
    Array Cryptix.CertiAkita.Fp128.F → Cryptix.CertiFRI.P3.Digest64 → ByteArray → Cryptix.CertiAkita.BookSponge.State :=
fun p f point session catalog =>
  Cryptix.CertiAkita.BookSponge.absorb (Cryptix.CertiAkita.BookSponge.init session.toBytes)
    (Cryptix.CertiAkita.Book.protocol p ++ Cryptix.CertiAkita.LinkCheck.commitment catalog f.group ++
        Cryptix.CertiAkita.Book.encode point ++
      Cryptix.CertiAkita.Fp128.le 16 ↑f.value)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.initial

/--
info: structure Cryptix.CertiAkita.LinkCheck.Start (f : Cryptix.CertiAkita.WideAir.Frame)
  (point : Array Cryptix.CertiAkita.Fp128.F) (session : Cryptix.CertiFRI.P3.Digest64)
  (o : Cryptix.CertiAkita.Book.Obligations) (x : Cryptix.CertiAkita.Book.Carry) : Prop
number of parameters: 5
fields:
  Cryptix.CertiAkita.LinkCheck.Start.width : point.size = f.nv
  Cryptix.CertiAkita.LinkCheck.Start.count : f.group.size = 16
  Cryptix.CertiAkita.LinkCheck.Start.claim : x.input = { cm := f.group, point := point, value := f.value }
  Cryptix.CertiAkita.LinkCheck.Start.frames : x.cursor.frames = o.frame.messages.toList
  Cryptix.CertiAkita.LinkCheck.Start.state : ∃ catalog,
      Cryptix.CertiAkita.WideAir.profile? o.profile.nv = some catalog ∧
        Cryptix.CertiAkita.LinkCheck.initial o.profile f point session catalog = x.cursor.state
constructor:
  Cryptix.CertiAkita.LinkCheck.Start.mk {f : Cryptix.CertiAkita.WideAir.Frame}
    {point : Array Cryptix.CertiAkita.Fp128.F} {session : Cryptix.CertiFRI.P3.Digest64}
    {o : Cryptix.CertiAkita.Book.Obligations} {x : Cryptix.CertiAkita.Book.Carry} (width : point.size = f.nv)
    (count : f.group.size = 16) (claim : x.input = { cm := f.group, point := point, value := f.value })
    (frames : x.cursor.frames = o.frame.messages.toList)
    (state :
      ∃ catalog,
        Cryptix.CertiAkita.WideAir.profile? o.profile.nv = some catalog ∧
          Cryptix.CertiAkita.LinkCheck.initial o.profile f point session catalog = x.cursor.state) :
    Cryptix.CertiAkita.LinkCheck.Start f point session o x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Start

/--
info: structure Cryptix.CertiAkita.LinkCheck.Full (f : Cryptix.CertiAkita.WideAir.Frame)
  (point : Array Cryptix.CertiAkita.Fp128.F) (session : Cryptix.CertiFRI.P3.Digest64)
  (o : Cryptix.CertiAkita.Book.Obligations) : Prop
number of parameters: 4
fields:
  Cryptix.CertiAkita.LinkCheck.Full.wire : Cryptix.CertiAkita.BookTerminal.Wire f o
  Cryptix.CertiAkita.LinkCheck.Full.order : List.map Cryptix.CertiAkita.Book.Equation.index o.equations =
      List.range (Cryptix.CertiAkita.Book.formats o.profile).size
  Cryptix.CertiAkita.LinkCheck.Full.start : ∃ x y,
      Cryptix.CertiAkita.LinkCheck.Start f point session o x ∧
        Cryptix.CertiAkita.Book.History o.profile (List.range (Cryptix.CertiAkita.Book.formats o.profile).size) x
            o.equations y ∧
          Cryptix.CertiAkita.Book.Finish o y
constructor:
  Cryptix.CertiAkita.LinkCheck.Full.mk {f : Cryptix.CertiAkita.WideAir.Frame} {point : Array Cryptix.CertiAkita.Fp128.F}
    {session : Cryptix.CertiFRI.P3.Digest64} {o : Cryptix.CertiAkita.Book.Obligations}
    (wire : Cryptix.CertiAkita.BookTerminal.Wire f o)
    (order :
      List.map Cryptix.CertiAkita.Book.Equation.index o.equations =
        List.range (Cryptix.CertiAkita.Book.formats o.profile).size)
    (start :
      ∃ x y,
        Cryptix.CertiAkita.LinkCheck.Start f point session o x ∧
          Cryptix.CertiAkita.Book.History o.profile (List.range (Cryptix.CertiAkita.Book.formats o.profile).size) x
              o.equations y ∧
            Cryptix.CertiAkita.Book.Finish o y) :
    Cryptix.CertiAkita.LinkCheck.Full f point session o
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Full

/--
info: structure Cryptix.CertiAkita.LinkCheck.FrameSpec (s : Cryptix.CertiAkita.WideAir.Shape) (ctx pcs : ByteArray)
  (f : Cryptix.CertiAkita.WideAir.Frame) : Prop
number of parameters: 4
fields:
  Cryptix.CertiAkita.LinkCheck.FrameSpec.dimension : Cryptix.CertiAkita.LinkAxis.nv? s.logN = some f.nv
  Cryptix.CertiAkita.LinkCheck.FrameSpec.size : 576 < pcs.size ∧ pcs.size ≤ 2 ^ 20
  Cryptix.CertiAkita.LinkCheck.FrameSpec.catalog : ∃ p,
      Cryptix.CertiAkita.WideAir.profile? f.nv = some p ∧
        pcs.extract 0 300 = Cryptix.CertiAkita.LinkCheck.header s.logN f.nv p
  Cryptix.CertiAkita.LinkCheck.FrameSpec.count : f.group.size = 16
  Cryptix.CertiAkita.LinkCheck.FrameSpec.windows : Cryptix.CertiAkita.LinkCheck.Windows pcs f.group
  Cryptix.CertiAkita.LinkCheck.FrameSpec.value : pcs.extract 556 572 = Cryptix.CertiAkita.Fp128.le 16 ↑f.value
  Cryptix.CertiAkita.LinkCheck.FrameSpec.length : pcs.extract 572 576 = Cryptix.CertiAkita.Fp128.le 4 (pcs.size - 576)
  Cryptix.CertiAkita.LinkCheck.FrameSpec.root : f.root = Cryptix.CertiAkita.WideAir.groupRoot ctx (pcs.extract 0 556)
  Cryptix.CertiAkita.LinkCheck.FrameSpec.proof : f.proof = pcs.extract 576 pcs.size
constructor:
  Cryptix.CertiAkita.LinkCheck.FrameSpec.mk {s : Cryptix.CertiAkita.WideAir.Shape} {ctx pcs : ByteArray}
    {f : Cryptix.CertiAkita.WideAir.Frame} (dimension : Cryptix.CertiAkita.LinkAxis.nv? s.logN = some f.nv)
    (size : 576 < pcs.size ∧ pcs.size ≤ 2 ^ 20)
    (catalog :
      ∃ p,
        Cryptix.CertiAkita.WideAir.profile? f.nv = some p ∧
          pcs.extract 0 300 = Cryptix.CertiAkita.LinkCheck.header s.logN f.nv p)
    (count : f.group.size = 16) (windows : Cryptix.CertiAkita.LinkCheck.Windows pcs f.group)
    (value : pcs.extract 556 572 = Cryptix.CertiAkita.Fp128.le 16 ↑f.value)
    (length : pcs.extract 572 576 = Cryptix.CertiAkita.Fp128.le 4 (pcs.size - 576))
    (root : f.root = Cryptix.CertiAkita.WideAir.groupRoot ctx (pcs.extract 0 556))
    (proof : f.proof = pcs.extract 576 pcs.size) : Cryptix.CertiAkita.LinkCheck.FrameSpec s ctx pcs f
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.FrameSpec

/--
info: def Cryptix.CertiAkita.LinkCheck.encodeFrame : Cryptix.CertiAkita.WideAir.Shape →
  ByteArray → Cryptix.CertiAkita.WideAir.Frame → ByteArray :=
fun s p f =>
  Cryptix.CertiAkita.LinkCheck.header s.logN f.nv p ++ Cryptix.CertiAkita.Book.encode f.group ++
        Cryptix.CertiAkita.Fp128.le 16 ↑f.value ++
      Cryptix.CertiAkita.Fp128.le 4 f.proof.size ++
    f.proof
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.encodeFrame

/--
info: def Cryptix.CertiAkita.LinkCheck.Windows : ByteArray → Array Cryptix.CertiAkita.Fp128.F → Prop :=
fun bs xs =>
  ∀ (i : ℕ) (hi : i < xs.size), bs.extract (300 + 16 * i) (300 + 16 * i + 16) = Cryptix.CertiAkita.Fp128.le 16 ↑xs[i]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Windows

/--
info: def Cryptix.CertiAkita.LinkCheck.groupLoop : ByteArray → ℕ → Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun bs n =>
  forIn [:n] #[] fun i xs => do
    let x ← Cryptix.CertiAkita.Fp128.readScalar? bs (300 + 16 * i)
    pure (ForInStep.yield (xs.push x))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.groupLoop

/--
info: structure Cryptix.CertiAkita.LinkCheck.Bridge (b : Cryptix.CertiAkita.LinkCheck.Packet)
  (o : Cryptix.CertiAkita.WideAir.Obligations) (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (axes : Cryptix.CertiAkita.LinkAxis.Axes) : Prop
number of parameters: 4
fields:
  Cryptix.CertiAkita.LinkCheck.Bridge.wire : Cryptix.CertiAkita.LinkWire.Receipt o.pcs.nv b.ctx o.pcs.root.toBytes b.air
      b.link t
  Cryptix.CertiAkita.LinkCheck.Bridge.factors : Cryptix.CertiAkita.LinkAxis.Receipt t o.air axes
  Cryptix.CertiAkita.LinkCheck.Bridge.endpoint : Cryptix.CertiAkita.LinkKernel.check t axes o.pcs.value = true
  Cryptix.CertiAkita.LinkCheck.Bridge.history : ∃ y,
      Cryptix.CertiAkita.LinkKernel.Replay o.pcs.nv t y ∧
        Cryptix.CertiAkita.Fp128.Ext.scalar y =
          Cryptix.CertiAkita.Fp128.Ext.scalar o.pcs.value *
            Cryptix.CertiAkita.LinkCombined.mle t
              (Cryptix.CertiAkita.LinkCombined.atWeight t axes (Cryptix.CertiAkita.LinkCombined.sampleSigns t))
  Cryptix.CertiAkita.LinkCheck.Bridge.kernel : Cryptix.CertiAkita.LinkCombined.WeightExact t axes
      (Cryptix.CertiAkita.LinkCombined.sampleSigns t)
constructor:
  Cryptix.CertiAkita.LinkCheck.Bridge.mk {b : Cryptix.CertiAkita.LinkCheck.Packet}
    {o : Cryptix.CertiAkita.WideAir.Obligations} {t : Cryptix.CertiAkita.LinkWire.Transcript}
    {axes : Cryptix.CertiAkita.LinkAxis.Axes}
    (wire : Cryptix.CertiAkita.LinkWire.Receipt o.pcs.nv b.ctx o.pcs.root.toBytes b.air b.link t)
    (factors : Cryptix.CertiAkita.LinkAxis.Receipt t o.air axes)
    (endpoint : Cryptix.CertiAkita.LinkKernel.check t axes o.pcs.value = true)
    (history :
      ∃ y,
        Cryptix.CertiAkita.LinkKernel.Replay o.pcs.nv t y ∧
          Cryptix.CertiAkita.Fp128.Ext.scalar y =
            Cryptix.CertiAkita.Fp128.Ext.scalar o.pcs.value *
              Cryptix.CertiAkita.LinkCombined.mle t
                (Cryptix.CertiAkita.LinkCombined.atWeight t axes (Cryptix.CertiAkita.LinkCombined.sampleSigns t)))
    (kernel : Cryptix.CertiAkita.LinkCombined.WeightExact t axes (Cryptix.CertiAkita.LinkCombined.sampleSigns t)) :
    Cryptix.CertiAkita.LinkCheck.Bridge b o t axes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Bridge

/--
info: def Cryptix.CertiAkita.LinkCheck.ColumnConclusion : (o : Cryptix.CertiAkita.WideAir.Obligations) →
  (t : Cryptix.CertiAkita.LinkWire.Transcript) →
    (axes : Cryptix.CertiAkita.LinkAxis.Axes) → Cryptix.CertiAkita.LinkAxis.Receipt t o.air axes → Prop :=
fun o t axes h =>
  ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (c : Cryptix.CertiAkita.LinkCombined.Strategy t),
    Cryptix.CertiFRI.Oracle.FractionLE
        (Cryptix.CertiAkita.LinkCombined.Fault (Cryptix.CertiAkita.LinkCheck.ColumnConclusion._proof_2 o t axes h) X c)
        Cryptix.CertiAkita.LinkCombined.price ∧
      (Cryptix.CertiAkita.LinkCombined.Matches t axes (c (Cryptix.CertiAkita.LinkAxis.mixer t)) →
        Cryptix.CertiAkita.LinkCombined.Outcome h o.pcs.value X c)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.ColumnConclusion

/--
info: structure Cryptix.CertiAkita.LinkCheck.Receipt (H : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (b : Cryptix.CertiAkita.LinkCheck.Packet)
  (o : Cryptix.CertiAkita.WideAir.Obligations) (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (c : Cryptix.CertiAkita.Book.Checked) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.LinkCheck.Receipt.publicAir : Cryptix.CertiAkita.LinkCheck.Prepared H x b.ctx b.pcs b.air o
  Cryptix.CertiAkita.LinkCheck.Receipt.canonical : Cryptix.CertiAkita.LinkCheck.FrameSpec o.shape b.ctx b.pcs o.pcs
  Cryptix.CertiAkita.LinkCheck.Receipt.air : ∃ u, Cryptix.CertiAkita.WideBalance.Decoded H x b.bytes o u
  Cryptix.CertiAkita.LinkCheck.Receipt.linked : ∃ axes,
      ∃ (h : Cryptix.CertiAkita.LinkCheck.Bridge b o t axes), Cryptix.CertiAkita.LinkCheck.ColumnConclusion o t axes ⋯
  Cryptix.CertiAkita.LinkCheck.Receipt.opened : Cryptix.CertiAkita.LinkCheck.Verified o.pcs t c
constructor:
  Cryptix.CertiAkita.LinkCheck.Receipt.mk {H : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
    {b : Cryptix.CertiAkita.LinkCheck.Packet} {o : Cryptix.CertiAkita.WideAir.Obligations}
    {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
    (publicAir : Cryptix.CertiAkita.LinkCheck.Prepared H x b.ctx b.pcs b.air o)
    (canonical : Cryptix.CertiAkita.LinkCheck.FrameSpec o.shape b.ctx b.pcs o.pcs)
    (air : ∃ u, Cryptix.CertiAkita.WideBalance.Decoded H x b.bytes o u)
    (linked :
      ∃ axes,
        ∃ (h : Cryptix.CertiAkita.LinkCheck.Bridge b o t axes),
          Cryptix.CertiAkita.LinkCheck.ColumnConclusion o t axes ⋯)
    (opened : Cryptix.CertiAkita.LinkCheck.Verified o.pcs t c) : Cryptix.CertiAkita.LinkCheck.Receipt H x b o t c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCheck.Receipt

/--
info: Cryptix.CertiAkita.LinkCheck.reduce_iff : ∀ (H : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (ctx pcs air link : ByteArray) (o : Cryptix.CertiAkita.WideAir.Obligations)
  (t : Cryptix.CertiAkita.LinkWire.Transcript) (c : Cryptix.CertiAkita.Book.Checked),
  Cryptix.CertiAkita.LinkCheck.reduceWith H x ctx pcs air link = some (o, t, c) ↔
    Cryptix.CertiAkita.LinkCheck.prepareWith H x ctx pcs air = some o ∧
      Cryptix.CertiAkita.LinkCheck.link? o ctx air link = some t ∧
        Cryptix.CertiAkita.LinkCheck.verifyAt? o.pcs t = some c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.reduce_iff

/--
info: @Cryptix.CertiAkita.LinkCheck.prepared : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {o : Cryptix.CertiAkita.WideAir.Obligations} {ctx pcs air : ByteArray},
  Cryptix.CertiAkita.LinkCheck.prepareWith H x ctx pcs air = some o →
    Cryptix.CertiAkita.LinkCheck.Prepared H x ctx pcs air o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.prepared

/--
info: @Cryptix.CertiAkita.LinkCheck.decoded : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {o : Cryptix.CertiAkita.WideAir.Obligations} {b : Cryptix.CertiAkita.LinkCheck.Packet},
  Cryptix.CertiAkita.LinkCheck.Prepared H x b.ctx b.pcs b.air o →
    ∃ u, Cryptix.CertiAkita.WideBalance.Decoded H x b.bytes o u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.decoded

/--
info: Cryptix.CertiAkita.LinkCheck.Packet.bound : ∀ (b : Cryptix.CertiAkita.LinkCheck.Packet)
  (x : Cryptix.CertiAkita.WideAir.Public), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (b.recorder x) 3
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.Packet.bound

/--
info: @Cryptix.CertiAkita.LinkCheck.addresses : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {o : Cryptix.CertiAkita.WideAir.Obligations}
  {b : Cryptix.CertiAkita.LinkCheck.Packet},
  Cryptix.CertiAkita.LinkCheck.Prepared H x b.ctx b.pcs b.air o →
    b.recorder x = Cryptix.CertiAkita.WideBalance.record o.shape b.inner o.pcs.root
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.addresses

/--
info: @Cryptix.CertiAkita.LinkCheck.failure_cases : ∀ {W : Type u_1} (p : Cryptix.CertiAkita.WideBalance.Policy)
  (x : Cryptix.CertiAkita.WideAir.Public)
  (input : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.LinkCheck.Packet)
  (st : Cryptix.CertiAkita.BlindedHop.Weighted.Outcome W 3),
  Cryptix.CertiAkita.LinkCheck.Failure p x input st →
    Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (Cryptix.CertiAkita.WideBalance.mark p) st.2 ∨
      Cryptix.CertiAkita.BlindedHop.Weighted.Missing (Cryptix.CertiAkita.LinkCheck.comp x input) 3 st
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.failure_cases

/--
info: @Cryptix.CertiAkita.LinkCheck.memory_bound : ∀ {W : Type u_1} (p : Cryptix.CertiAkita.WideBalance.Policy)
  (x : Cryptix.CertiAkita.WideAir.Public)
  (input : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.LinkCheck.Packet) [inst : Fintype W]
  {advU :
    ℕ →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (unitary : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k))
  {ψ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (init : Cryptix.CertiFRI.Qrom.IsUnitState ψ) (q : ℕ),
  q + 3 ≤ 2 ^ 64 →
    Cryptix.CertiFRI.Qrom.measProb (Cryptix.CertiAkita.LinkCheck.Failure p x input)
        (Cryptix.CertiAkita.BlindedHop.Weighted.experiment (Cryptix.CertiAkita.LinkCheck.comp x input) unitary init q
          3) ≤
      Cryptix.CertiAkita.WideBalance.budget (q + 3)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.memory_bound

/--
info: Cryptix.CertiAkita.LinkCheck.checkpoint_iff : ∀ (f : Cryptix.CertiAkita.WideAir.Frame)
  (t : Cryptix.CertiAkita.LinkWire.Transcript) (c : Cryptix.CertiAkita.Book.Checked),
  Cryptix.CertiAkita.LinkCheck.checkpoint? f t = some c ↔
    Cryptix.CertiAkita.LinkCheck.replayAt? f t.point t.session = some c.transcript ∧
      Cryptix.CertiAkita.Book.resolveAll? c.transcript.profile c.transcript.equations = some c.pending ∧
        Cryptix.CertiAkita.BookTerminal.challenges? c.transcript.profile c.transcript.terminal = some c.terminal ∧
          Cryptix.CertiAkita.BookTerminal.checked? c.transcript.terminal c.terminal = some c.recovered
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.checkpoint_iff

/--
info: Cryptix.CertiAkita.LinkCheck.verifyAt_iff : ∀ (f : Cryptix.CertiAkita.WideAir.Frame)
  (t : Cryptix.CertiAkita.LinkWire.Transcript) (c : Cryptix.CertiAkita.Book.Checked),
  Cryptix.CertiAkita.LinkCheck.verifyAt? f t = some c ↔
    Cryptix.CertiAkita.LinkCheck.checkpoint? f t = some c ∧ Cryptix.CertiAkita.Book.close c = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.verifyAt_iff

/--
info: @Cryptix.CertiAkita.LinkCheck.verified : ∀ {f : Cryptix.CertiAkita.WideAir.Frame}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked},
  Cryptix.CertiAkita.LinkCheck.verifyAt? f t = some c → Cryptix.CertiAkita.LinkCheck.Verified f t c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.verified

/--
info: @Cryptix.CertiAkita.LinkCheck.Verified.width : ∀ {f : Cryptix.CertiAkita.WideAir.Frame}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked},
  Cryptix.CertiAkita.LinkCheck.Verified f t c → t.point.size = f.nv ∧ f.nv = c.transcript.profile.nv ∧ f.group.size = 16
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.Verified.width

/--
info: @Cryptix.CertiAkita.LinkCheck.Verified.shared : ∀ {f : Cryptix.CertiAkita.WideAir.Frame}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {c : Cryptix.CertiAkita.Book.Checked}
  (h : Cryptix.CertiAkita.LinkCheck.Verified f t c),
  ∃ setup key,
    Cryptix.CertiAkita.Book.Closed c.transcript.profile c.transcript.equations setup key ∧
      Cryptix.CertiAkita.BookMatrix.IsProduct key (Vector.mk c.transcript.terminal.data.z h.terminal.zSize)
          c.recovered.matrix ∧
        ∀ r ∈ c.pending,
          ∃ plan w, Cryptix.CertiAkita.BookScan.Evaluated c.transcript.profile setup key r.equation plan r.challenges w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.Verified.shared

/--
info: Cryptix.CertiAkita.LinkCheck.digest_iff : ∀ (p : Cryptix.CertiAkita.BookWire.Profile)
  (group : Array Cryptix.CertiAkita.Fp128.F) (digest : ByteArray),
  Cryptix.CertiAkita.Book.groupDigest? p group = some digest ↔
    group.size = 16 ∧
      ∃ catalog,
        Cryptix.CertiAkita.WideAir.profile? p.nv = some catalog ∧
          Cryptix.CertiAkita.LinkCheck.commitment catalog group = digest
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.digest_iff

/--
info: Cryptix.CertiAkita.LinkCheck.startAt_iff : ∀ (p : Cryptix.CertiAkita.BookWire.Profile)
  (f : Cryptix.CertiAkita.WideAir.Frame) (point : Array Cryptix.CertiAkita.Fp128.F)
  (session : Cryptix.CertiFRI.P3.Digest64) (s : Cryptix.CertiAkita.BookSponge.State),
  Cryptix.CertiAkita.Book.startAt? p f point session = some s ↔
    f.nv = p.nv ∧
      point.size = f.nv ∧
        f.group.size = 16 ∧
          ∃ catalog,
            Cryptix.CertiAkita.WideAir.profile? p.nv = some catalog ∧
              Cryptix.CertiAkita.LinkCheck.initial p f point session catalog = s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.startAt_iff

/--
info: @Cryptix.CertiAkita.LinkCheck.full : ∀ {f : Cryptix.CertiAkita.WideAir.Frame} {point : Array Cryptix.CertiAkita.Fp128.F}
  {session : Cryptix.CertiFRI.P3.Digest64} {o : Cryptix.CertiAkita.Book.Obligations},
  Cryptix.CertiAkita.LinkCheck.replayAt? f point session = some o → Cryptix.CertiAkita.LinkCheck.Full f point session o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.full

/--
info: @Cryptix.CertiAkita.LinkCheck.Full.first : ∀ {f : Cryptix.CertiAkita.WideAir.Frame}
  {point : Array Cryptix.CertiAkita.Fp128.F} {session : Cryptix.CertiFRI.P3.Digest64}
  {o : Cryptix.CertiAkita.Book.Obligations},
  Cryptix.CertiAkita.LinkCheck.Full f point session o →
    ∃ catalog e es,
      Cryptix.CertiAkita.WideAir.profile? o.profile.nv = some catalog ∧
        o.equations = e :: es ∧
          e.index = 0 ∧
            e.input = { cm := f.group, point := point, value := f.value } ∧
              Cryptix.CertiAkita.Book.FirstReceipt o.profile 0
                { state := Cryptix.CertiAkita.LinkCheck.initial o.profile f point session catalog,
                  frames := o.frame.messages.toList }
                e.stage
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.Full.first

/--
info: Cryptix.CertiAkita.LinkCheck.frame_iff : ∀ (s : Cryptix.CertiAkita.WideAir.Shape) (ctx pcs : ByteArray)
  (f : Cryptix.CertiAkita.WideAir.Frame),
  Cryptix.CertiAkita.LinkCheck.frame? s ctx pcs = some f ↔ Cryptix.CertiAkita.LinkCheck.FrameSpec s ctx pcs f
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.frame_iff

/--
info: @Cryptix.CertiAkita.LinkCheck.FrameSpec.modes : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx pcs : ByteArray}
  {f : Cryptix.CertiAkita.WideAir.Frame},
  Cryptix.CertiAkita.LinkCheck.FrameSpec s ctx pcs f → s.logN = 24 ∧ f.nv = 30 ∨ s.logN = 27 ∧ f.nv = 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.FrameSpec.modes

/--
info: @Cryptix.CertiAkita.LinkCheck.FrameSpec.group : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx pcs : ByteArray}
  {f : Cryptix.CertiAkita.WideAir.Frame},
  Cryptix.CertiAkita.LinkCheck.FrameSpec s ctx pcs f → pcs.extract 300 556 = Cryptix.CertiAkita.Book.encode f.group
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.FrameSpec.group

/--
info: @Cryptix.CertiAkita.LinkCheck.FrameSpec.header_bytes : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx pcs : ByteArray}
  {f : Cryptix.CertiAkita.WideAir.Frame},
  Cryptix.CertiAkita.LinkCheck.FrameSpec s ctx pcs f →
    pcs.extract 0 9 = "IxAkPCS1".toUTF8.push f.nv.toUInt8 ∧
      pcs.extract 9 17 = Cryptix.CertiAkita.Fp128.le 8 (20 * 2 ^ s.logN) ∧
        Cryptix.CertiAkita.WideAir.profile? f.nv = some (pcs.extract 17 300)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.FrameSpec.header_bytes

/--
info: @Cryptix.CertiAkita.LinkCheck.FrameSpec.words : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx pcs : ByteArray}
  {f : Cryptix.CertiAkita.WideAir.Frame},
  Cryptix.CertiAkita.LinkCheck.FrameSpec s ctx pcs f →
    s.logN = 24 ∧ f.nv = 30 ∧ pcs.extract 9 17 = Cryptix.CertiAkita.Fp128.le 8 335544320 ∨
      s.logN = 27 ∧ f.nv = 32 ∧ pcs.extract 9 17 = Cryptix.CertiAkita.Fp128.le 8 2684354560
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.FrameSpec.words

/--
info: @Cryptix.CertiAkita.LinkCheck.FrameSpec.root_bytes : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx pcs : ByteArray}
  {f : Cryptix.CertiAkita.WideAir.Frame},
  Cryptix.CertiAkita.LinkCheck.FrameSpec s ctx pcs f →
    f.root.toBytes.size = 64 ∧
      (pcs.extract 0 556).size = 556 ∧ f.root = Cryptix.CertiAkita.WideAir.groupRoot ctx (pcs.extract 0 556)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.FrameSpec.root_bytes

/--
info: @Cryptix.CertiAkita.LinkCheck.FrameSpec.body_size : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx pcs : ByteArray}
  {f : Cryptix.CertiAkita.WideAir.Frame},
  Cryptix.CertiAkita.LinkCheck.FrameSpec s ctx pcs f →
    pcs.size = 576 + f.proof.size ∧
      0 < f.proof.size ∧ f.proof.size ≤ 2 ^ 20 - 576 ∧ pcs.extract 572 576 = Cryptix.CertiAkita.Fp128.le 4 f.proof.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.FrameSpec.body_size

/--
info: @Cryptix.CertiAkita.LinkCheck.FrameSpec.prefix_bytes : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx pcs : ByteArray}
  {f : Cryptix.CertiAkita.WideAir.Frame},
  Cryptix.CertiAkita.LinkCheck.FrameSpec s ctx pcs f →
    ∃ p,
      Cryptix.CertiAkita.WideAir.profile? f.nv = some p ∧
        pcs.extract 0 556 = Cryptix.CertiAkita.LinkCheck.header s.logN f.nv p ++ Cryptix.CertiAkita.Book.encode f.group
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.FrameSpec.prefix_bytes

/--
info: @Cryptix.CertiAkita.LinkCheck.FrameSpec.canonical : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx pcs : ByteArray}
  {f : Cryptix.CertiAkita.WideAir.Frame},
  Cryptix.CertiAkita.LinkCheck.FrameSpec s ctx pcs f →
    ∃ p,
      Cryptix.CertiAkita.WideAir.profile? f.nv = some p ∧
        pcs = Cryptix.CertiAkita.LinkCheck.encodeFrame s p f ∧
          f.root =
            Cryptix.CertiAkita.WideAir.groupRoot ctx
              (Cryptix.CertiAkita.LinkCheck.header s.logN f.nv p ++ Cryptix.CertiAkita.Book.encode f.group)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.FrameSpec.canonical

/--
info: @Cryptix.CertiAkita.LinkCheck.frame_injective : ∀ {s : Cryptix.CertiAkita.WideAir.Shape} {ctx : ByteArray}
  {f : Cryptix.CertiAkita.WideAir.Frame} {xs ys : ByteArray},
  Cryptix.CertiAkita.LinkCheck.frame? s ctx xs = some f →
    Cryptix.CertiAkita.LinkCheck.frame? s ctx ys = some f → xs = ys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.frame_injective

/--
info: Cryptix.CertiAkita.LinkCheck.windows_push : ∀ (bs : ByteArray) (xs : Array Cryptix.CertiAkita.Fp128.F)
  (x : Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.LinkCheck.Windows bs (xs.push x) ↔
    Cryptix.CertiAkita.LinkCheck.Windows bs xs ∧
      bs.extract (300 + 16 * xs.size) (300 + 16 * xs.size + 16) = Cryptix.CertiAkita.Fp128.le 16 ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.windows_push

/--
info: @Cryptix.CertiAkita.LinkCheck.Windows.bytes : ∀ {bs : ByteArray} {xs : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkCheck.Windows bs xs →
    ∀ {n : ℕ}, xs.size = n → bs.extract 300 (300 + 16 * n) = Cryptix.CertiAkita.Book.encode xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.Windows.bytes

/--
info: Cryptix.CertiAkita.LinkCheck.group_iff : ∀ (bs : ByteArray) (n : ℕ) (xs : Array Cryptix.CertiAkita.Fp128.F),
  Cryptix.CertiAkita.LinkCheck.groupLoop bs n = some xs ↔ xs.size = n ∧ Cryptix.CertiAkita.LinkCheck.Windows bs xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.group_iff

/--
info: @Cryptix.CertiAkita.LinkCheck.bridge : ∀ {b : Cryptix.CertiAkita.LinkCheck.Packet}
  {o : Cryptix.CertiAkita.WideAir.Obligations} {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkCheck.link? o b.ctx b.air b.link = some t → ∃ a, Cryptix.CertiAkita.LinkCheck.Bridge b o t a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.bridge

/--
info: @Cryptix.CertiAkita.LinkCheck.Bridge.columns : ∀ {b : Cryptix.CertiAkita.LinkCheck.Packet}
  {o : Cryptix.CertiAkita.WideAir.Obligations} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {axes : Cryptix.CertiAkita.LinkAxis.Axes} (h : Cryptix.CertiAkita.LinkCheck.Bridge b o t axes),
  Cryptix.CertiAkita.LinkCheck.ColumnConclusion o t axes h.factors
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.Bridge.columns

/--
info: @Cryptix.CertiAkita.LinkCheck.receipt : ∀ {b : Cryptix.CertiAkita.LinkCheck.Packet}
  {o : Cryptix.CertiAkita.WideAir.Obligations} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {H : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public} {c : Cryptix.CertiAkita.Book.Checked},
  b.run H x = some (o, t, c) → Cryptix.CertiAkita.LinkCheck.Receipt H x b o t c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCheck.receipt

/--
info: 'Cryptix.CertiAkita.LinkCheck.reduce_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.reduce_iff

/--
info: 'Cryptix.CertiAkita.LinkCheck.prepared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.prepared

/--
info: 'Cryptix.CertiAkita.LinkCheck.decoded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.decoded

/--
info: 'Cryptix.CertiAkita.LinkCheck.Packet.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.Packet.bound

/--
info: 'Cryptix.CertiAkita.LinkCheck.addresses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.addresses

/--
info: 'Cryptix.CertiAkita.LinkCheck.failure_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.failure_cases

/--
info: 'Cryptix.CertiAkita.LinkCheck.memory_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.memory_bound

/--
info: 'Cryptix.CertiAkita.LinkCheck.checkpoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.checkpoint_iff

/--
info: 'Cryptix.CertiAkita.LinkCheck.verifyAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.verifyAt_iff

/--
info: 'Cryptix.CertiAkita.LinkCheck.verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.verified

/--
info: 'Cryptix.CertiAkita.LinkCheck.Verified.width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.Verified.width

/--
info: 'Cryptix.CertiAkita.LinkCheck.Verified.shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.Verified.shared

/--
info: 'Cryptix.CertiAkita.LinkCheck.digest_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.digest_iff

/--
info: 'Cryptix.CertiAkita.LinkCheck.startAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.startAt_iff

/--
info: 'Cryptix.CertiAkita.LinkCheck.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.full

/--
info: 'Cryptix.CertiAkita.LinkCheck.Full.first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.Full.first

/--
info: 'Cryptix.CertiAkita.LinkCheck.frame_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.frame_iff

/--
info: 'Cryptix.CertiAkita.LinkCheck.FrameSpec.modes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.FrameSpec.modes

/--
info: 'Cryptix.CertiAkita.LinkCheck.FrameSpec.group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.FrameSpec.group

/--
info: 'Cryptix.CertiAkita.LinkCheck.FrameSpec.header_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.FrameSpec.header_bytes

/--
info: 'Cryptix.CertiAkita.LinkCheck.FrameSpec.words' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.FrameSpec.words

/--
info: 'Cryptix.CertiAkita.LinkCheck.FrameSpec.root_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.FrameSpec.root_bytes

/--
info: 'Cryptix.CertiAkita.LinkCheck.FrameSpec.body_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.FrameSpec.body_size

/--
info: 'Cryptix.CertiAkita.LinkCheck.FrameSpec.prefix_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.FrameSpec.prefix_bytes

/--
info: 'Cryptix.CertiAkita.LinkCheck.FrameSpec.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.FrameSpec.canonical

/--
info: 'Cryptix.CertiAkita.LinkCheck.frame_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.frame_injective

/--
info: 'Cryptix.CertiAkita.LinkCheck.windows_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.windows_push

/--
info: 'Cryptix.CertiAkita.LinkCheck.Windows.bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.Windows.bytes

/--
info: 'Cryptix.CertiAkita.LinkCheck.group_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.group_iff

/--
info: 'Cryptix.CertiAkita.LinkCheck.bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.bridge

/--
info: 'Cryptix.CertiAkita.LinkCheck.Bridge.columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.Bridge.columns

/--
info: 'Cryptix.CertiAkita.LinkCheck.receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCheck.receipt
