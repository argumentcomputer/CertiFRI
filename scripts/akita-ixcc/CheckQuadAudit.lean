import CheckQuadCertificate

/-! The Ix request target and its conditional channel theorem. -/

set_option autoImplicit false
set_option pp.proofs true

/--
info: def Ix.Cert.Akita.Wide.quadWith : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.QuadWire.Channel →
    Ix.Cert.Akita.Wide.Machine →
      ByteArray →
        ByteArray →
          ByteArray →
            ByteArray →
              ByteArray →
                ByteArray →
                  Option
                    (Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult × Cryptix.CertiAkita.QuadKernel.Checked) :=
fun A H m key d ctx air quad value => do
  let x ← Ix.Cert.Akita.Wide.statement? m key d
  Cryptix.CertiAkita.QuadCheck.reduceWith A H x { ctx := ctx, air := air, quad := quad, value := value }
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.quadWith

/--
info: def Ix.Cert.Akita.Wide.checkQuadRequest : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Bool :=
fun m key d ctx air quad value =>
  (Ix.Cert.Akita.Wide.quadWith Cryptix.CertiWHIR.blake2bWhirOracle Cryptix.CertiAkita.QuadWire.concrete m key d ctx air
      quad value).isSome
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.checkQuadRequest

/--
info: structure Ix.Cert.Akita.Wide.QuadCertificate.Input : Type
number of parameters: 0
fields:
  Ix.Cert.Akita.Wide.QuadCertificate.Input.outputDigest : ByteArray
  Ix.Cert.Akita.Wide.QuadCertificate.Input.bytes : Cryptix.CertiAkita.QuadCheck.Packet
constructor:
  Ix.Cert.Akita.Wide.QuadCertificate.Input.mk (outputDigest : ByteArray) (bytes : Cryptix.CertiAkita.QuadCheck.Packet) :
    Ix.Cert.Akita.Wide.QuadCertificate.Input
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.QuadCertificate.Input

/--
info: def Ix.Cert.Akita.Wide.QuadCertificate.request : Ix.Cert.Akita.Wide.Machine →
  ByteArray →
    ByteArray →
      Cryptix.CertiAkita.QuadCheck.Packet →
        Cryptix.CertiAkita.LinkPath.Hash →
          Option (Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult × Cryptix.CertiAkita.QuadKernel.Checked) :=
fun m key d b H =>
  Ix.Cert.Akita.Wide.quadWith Cryptix.CertiWHIR.blake2bWhirOracle (Cryptix.CertiAkita.QuadPath.channel H) m key d b.ctx
    b.air b.quad b.value
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.QuadCertificate.request

/--
info: def Ix.Cert.Akita.Wide.QuadCertificate.BadColumns : Ix.Cert.Akita.Wide.Machine →
  ByteArray →
    ByteArray →
      Cryptix.CertiAkita.QuadColumn.Source →
        Cryptix.CertiAkita.QuadCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun m key d X b H =>
  ∃ o c,
    Ix.Cert.Akita.Wide.QuadCertificate.request m key d b H = some (o, c) ∧ ¬Cryptix.CertiAkita.QuadGame.Correct X o c
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.QuadCertificate.BadColumns

/--
info: def Ix.Cert.Akita.Wide.QuadCertificate.BadOpening : Ix.Cert.Akita.Wide.Machine →
  ByteArray →
    ByteArray →
      Cryptix.CertiAkita.QuadColumn.Source →
        Cryptix.CertiAkita.QuadCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun m key d X b H =>
  ∃ o c,
    Ix.Cert.Akita.Wide.QuadCertificate.request m key d b H = some (o, c) ∧ ¬Cryptix.CertiAkita.QuadGame.Matches X o c
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.QuadCertificate.BadOpening

/--
info: def Ix.Cert.Akita.Wide.QuadCertificate.ChannelBound : Ix.Cert.Akita.Wide.Machine → ByteArray → ByteArray → Prop :=
fun m key d =>
  (∀ (b : Cryptix.CertiAkita.QuadCheck.Packet),
      Ix.Cert.Akita.Wide.checkQuadRequest m key d b.ctx b.air b.quad b.value = true ↔
        (Ix.Cert.Akita.Wide.QuadCertificate.request m key d b Cryptix.CertiAkita.LinkDigest.blake).isSome = true) ∧
    ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.QuadColumn.Source)
      (pick : W → Cryptix.CertiAkita.QuadCheck.Packet)
      (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
      Q + 36 ≤ 2 ^ 64 →
        (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
            Ix.Cert.Akita.Wide.QuadCertificate.BadColumns m key d X (pick w)) ≤
          (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
              Ix.Cert.Akita.Wide.QuadCertificate.BadOpening m key d X (pick w)) +
            (↑(Q + 36) / 2 ^ 128) ^ 2 / 32
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.QuadCertificate.ChannelBound

/--
info: Ix.Cert.Akita.Wide.quad_request_iff : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key d ctx air quad value : ByteArray),
  Ix.Cert.Akita.Wide.checkQuadRequest m key d ctx air quad value = true ↔
    ∃ o c x,
      Ix.Cert.Akita.Wide.statement? m key d = some x ∧
        Cryptix.CertiAkita.QuadCheck.reduceWith Cryptix.CertiWHIR.blake2bWhirOracle Cryptix.CertiAkita.QuadWire.concrete
            x { ctx := ctx, air := air, quad := quad, value := value } =
          some (o, c)
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.quad_request_iff

/--
info: @Ix.Cert.Akita.Wide.QuadCertificate.channel_bound : ∀ {m : Ix.Cert.Akita.Wide.Machine} {key d : ByteArray}
  {x : Cryptix.CertiAkita.WideAir.Public},
  Ix.Cert.Akita.Wide.statement? m key d = some x → Ix.Cert.Akita.Wide.QuadCertificate.ChannelBound m key d
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.QuadCertificate.channel_bound

/--
info: Ix.Cert.Akita.Wide.QuadCertificate.request_receipt : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key : ByteArray)
  (i : Ix.Cert.Akita.Wide.QuadCertificate.Input),
  Ix.Cert.Akita.Wide.checkQuadRequest m key i.outputDigest i.bytes.ctx i.bytes.air i.bytes.quad i.bytes.value = true →
    ∃ x o c a,
      Ix.Cert.Akita.Wide.statement? m key i.outputDigest = some x ∧
        Ix.Cert.Akita.Wide.Certificate.Pinned m key i.outputDigest x ∧
          Ix.Cert.Akita.Wide.QuadCertificate.request m key i.outputDigest i.bytes Cryptix.CertiAkita.LinkDigest.blake =
              some (o, c) ∧
            Cryptix.CertiAkita.QuadGame.Run Cryptix.CertiWHIR.blake2bWhirOracle x i.bytes
                Cryptix.CertiAkita.LinkDigest.blake o c a ∧
              Cryptix.CertiAkita.QuadCalls.Supported Cryptix.CertiAkita.LinkDigest.blake
                  Cryptix.CertiWHIR.blake2bWhirOracle x i.bytes o c ∧
                i.bytes.value.size = 32 ∧
                  c.request.session.toBytes.size = 64 ∧
                    o.root0.toBytes.size = 64 ∧
                      c.request.point.size = c.header.nv ∧
                        (c.header.nv = 30 ∧ i.bytes.quad.size = 19952 ∧ c.request.bytes.size = 1056 ∨
                            c.header.nv = 32 ∧ i.bytes.quad.size = 20088 ∧ c.request.bytes.size = 1120) ∧
                          Ix.Cert.Akita.Wide.QuadCertificate.ChannelBound m key i.outputDigest
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.QuadCertificate.request_receipt

/--
info: 'Ix.Cert.Akita.Wide.quad_request_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.quad_request_iff

/--
info: 'Ix.Cert.Akita.Wide.QuadCertificate.channel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.QuadCertificate.channel_bound

/--
info: 'Ix.Cert.Akita.Wide.QuadCertificate.request_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.QuadCertificate.request_receipt
