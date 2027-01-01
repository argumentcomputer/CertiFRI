import CheckMatrixCertificate

/-! Pinned Ix first-fold target, oracle reduction and residual obligations. -/

set_option autoImplicit false
set_option pp.proofs true

/--
info: def Ix.Cert.Akita.Wide.matrixWith : Cryptix.CertiWHIR.WhirHashOracle →
  (Cryptix.CertiAkita.QuadRoot.Key → Cryptix.CertiFRI.P3.Digest64) →
    Cryptix.CertiAkita.QuadWire.Channel →
      (Cryptix.CertiAkita.QuadFold.Statement → Cryptix.CertiFRI.P3.Digest64) →
        Ix.Cert.Akita.Wide.Machine →
          ByteArray →
            ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Option Cryptix.CertiAkita.QuadFold.Issue :=
fun A R H S m key d ctx cm air tail => do
  let x ← Ix.Cert.Akita.Wide.statement? m key d
  Cryptix.CertiAkita.QuadFold.issueWith A R H S x { ctx := ctx, cm := cm, air := air, tail := tail }
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.matrixWith

/--
info: def Ix.Cert.Akita.Wide.firstChallenge? : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Option Cryptix.CertiAkita.QuadFold.Issue :=
fun m key d ctx cm air tail =>
  Ix.Cert.Akita.Wide.matrixWith Cryptix.CertiWHIR.blake2bWhirOracle Cryptix.CertiAkita.QuadRoot.hash
    Cryptix.CertiAkita.QuadWire.concrete Cryptix.CertiAkita.QuadFold.seed m key d ctx cm air tail
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.firstChallenge?

/--
info: def Ix.Cert.Akita.Wide.checkMatrixRequest : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Bool :=
fun m key d ctx cm air tail => (Ix.Cert.Akita.Wide.firstChallenge? m key d ctx cm air tail).isSome
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.checkMatrixRequest

/--
info: structure Ix.Cert.Akita.Wide.MatrixCertificate.Input : Type
number of parameters: 0
fields:
  Ix.Cert.Akita.Wide.MatrixCertificate.Input.outputDigest : ByteArray
  Ix.Cert.Akita.Wide.MatrixCertificate.Input.bytes : Cryptix.CertiAkita.QuadRoot.Packet
constructor:
  Ix.Cert.Akita.Wide.MatrixCertificate.Input.mk (outputDigest : ByteArray)
    (bytes : Cryptix.CertiAkita.QuadRoot.Packet) : Ix.Cert.Akita.Wide.MatrixCertificate.Input
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.MatrixCertificate.Input

/--
info: def Ix.Cert.Akita.Wide.MatrixCertificate.request : Ix.Cert.Akita.Wide.Machine →
  ByteArray →
    ByteArray →
      Cryptix.CertiAkita.QuadRoot.Packet →
        Cryptix.CertiAkita.LinkPath.Hash → Option Cryptix.CertiAkita.QuadFold.Issue :=
fun m key d b H =>
  Ix.Cert.Akita.Wide.matrixWith Cryptix.CertiWHIR.blake2bWhirOracle (Cryptix.CertiAkita.QuadRoot.oracle H)
    (Cryptix.CertiAkita.QuadPath.channel H) (Cryptix.CertiAkita.QuadFold.oracle H) m key d b.ctx b.cm b.air b.tail
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.MatrixCertificate.request

/--
info: def Ix.Cert.Akita.Wide.MatrixCertificate.Incorrect : Ix.Cert.Akita.Wide.Machine →
  ByteArray →
    ByteArray →
      Cryptix.CertiAkita.QuadFold.Policy →
        Cryptix.CertiAkita.QuadRoot.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun m key d P b H =>
  ∃ out,
    Ix.Cert.Akita.Wide.MatrixCertificate.request m key d b H = some out ∧
      ¬Cryptix.CertiAkita.QuadGame.Correct (P.source (Cryptix.CertiAkita.QuadRootSplit.roots H)) out.air out.checked
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.MatrixCertificate.Incorrect

/--
info: def Ix.Cert.Akita.Wide.MatrixCertificate.Unresolved : {W : Type} →
  Ix.Cert.Akita.Wide.Machine →
    ByteArray →
      ByteArray →
        Cryptix.CertiAkita.QuadFold.Policy →
          Cryptix.CertiAkita.QuadFold.Reader W →
            W → Cryptix.CertiAkita.QuadRoot.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun {W} m key d P read w b H =>
  ∃ out k,
    Ix.Cert.Akita.Wide.MatrixCertificate.request m key d b H = some out ∧
      (Cryptix.CertiAkita.QuadFold.base b).key? = some k ∧
        ((¬∃ s, Cryptix.CertiAkita.QuadFold.Ready P read w H k out s) ∨
          ∃ s,
            Cryptix.CertiAkita.QuadFold.Ready P read w H k out s ∧
              Cryptix.CertiAkita.QuadFold.Conflict P read w H k out s)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.MatrixCertificate.Unresolved

/--
info: def Ix.Cert.Akita.Wide.MatrixCertificate.Bound : Ix.Cert.Akita.Wide.Machine → ByteArray → ByteArray → Prop :=
fun m key d =>
  (∀ (b : Cryptix.CertiAkita.QuadRoot.Packet),
      Ix.Cert.Akita.Wide.MatrixCertificate.request m key d b Cryptix.CertiAkita.LinkDigest.blake =
        Ix.Cert.Akita.Wide.firstChallenge? m key d b.ctx b.cm b.air b.tail) ∧
    ∀ {W : Type} [inst : Fintype W] (P : Cryptix.CertiAkita.QuadFold.Policy)
      (read : Cryptix.CertiAkita.QuadFold.Reader W) (pick : W → Cryptix.CertiAkita.QuadRoot.Packet)
      (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
      Q + 36 ≤ 2 ^ 64 →
        (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
            Ix.Cert.Akita.Wide.MatrixCertificate.Incorrect m key d P (pick w)) ≤
          (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
              Ix.Cert.Akita.Wide.MatrixCertificate.Unresolved m key d P read w (pick w)) +
            5 / 128 * (↑(Q + 36) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.MatrixCertificate.Bound

/--
info: Ix.Cert.Akita.Wide.matrix_iff : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key d ctx cm air tail : ByteArray),
  Ix.Cert.Akita.Wide.checkMatrixRequest m key d ctx cm air tail = true ↔
    ∃ out x,
      Ix.Cert.Akita.Wide.statement? m key d = some x ∧
        Cryptix.CertiAkita.QuadFold.issueWith Cryptix.CertiWHIR.blake2bWhirOracle Cryptix.CertiAkita.QuadRoot.hash
            Cryptix.CertiAkita.QuadWire.concrete Cryptix.CertiAkita.QuadFold.seed x
            { ctx := ctx, cm := cm, air := air, tail := tail } =
          some out
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.matrix_iff

/--
info: @Ix.Cert.Akita.Wide.MatrixCertificate.channel_bound : ∀ {m : Ix.Cert.Akita.Wide.Machine} {key d : ByteArray}
  {x : Cryptix.CertiAkita.WideAir.Public},
  Ix.Cert.Akita.Wide.statement? m key d = some x → Ix.Cert.Akita.Wide.MatrixCertificate.Bound m key d
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.MatrixCertificate.channel_bound

/--
info: Ix.Cert.Akita.Wide.MatrixCertificate.request_receipt : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key : ByteArray)
  (i : Ix.Cert.Akita.Wide.MatrixCertificate.Input),
  Ix.Cert.Akita.Wide.checkMatrixRequest m key i.outputDigest i.bytes.ctx i.bytes.cm i.bytes.air i.bytes.tail = true →
    ∃ x out k a,
      Ix.Cert.Akita.Wide.statement? m key i.outputDigest = some x ∧
        Ix.Cert.Akita.Wide.Certificate.Pinned m key i.outputDigest x ∧
          Ix.Cert.Akita.Wide.MatrixCertificate.request m key i.outputDigest i.bytes
                Cryptix.CertiAkita.LinkDigest.blake =
              some out ∧
            Cryptix.CertiAkita.QuadFold.Run Cryptix.CertiWHIR.blake2bWhirOracle x i.bytes
                Cryptix.CertiAkita.LinkDigest.blake out k a ∧
              Cryptix.CertiAkita.QuadFold.Supported Cryptix.CertiAkita.LinkDigest.blake
                  Cryptix.CertiWHIR.blake2bWhirOracle x i.bytes out ∧
                Cryptix.CertiAkita.QuadFold.Honest out k Cryptix.CertiAkita.LinkDigest.blake ∧
                  i.bytes.size < 100000 ∧
                    i.bytes.cm = Cryptix.CertiAkita.QuadProduct.encodeRow k.row ∧
                      i.bytes.tail.size = Cryptix.CertiAkita.QuadWire.size k.profile.nv + 32 + 256 ∧
                        out.air.root0 = Cryptix.CertiAkita.QuadRoot.hash k ∧
                          out.challenge = Cryptix.CertiAkita.QuadFold.seed out.statement ∧
                            (∀ (j : Fin 2048),
                                Cryptix.CertiAkita.QuadLane.draw Cryptix.CertiAkita.LinkDigest.blake out.challenge j =
                                  Cryptix.CertiAkita.QuadFold.lane out.challenge j) ∧
                              Ix.Cert.Akita.Wide.MatrixCertificate.Bound m key i.outputDigest
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.MatrixCertificate.request_receipt

/--
info: 'Ix.Cert.Akita.Wide.matrix_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.matrix_iff

/--
info: 'Ix.Cert.Akita.Wide.MatrixCertificate.channel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.MatrixCertificate.channel_bound

/--
info: 'Ix.Cert.Akita.Wide.MatrixCertificate.request_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.MatrixCertificate.request_receipt
