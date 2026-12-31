import CheckV7Certificate
import CheckV7OneOpening

/-!
# Audit of the exact Route A conditional certificate

The numerical theorem is about a finite indexed sponge oracle.
The pointwise transfer retains the deployed duplex mismatch.
Neither statement removes the separate inner proof body.
-/

open Ix.Cert.Akita.Binding Ix.Cert.Akita.Binding.Direct
open Ix.Cert.Akita.Binding.Direct.Game

set_option pp.proofs true

/--
info: def Ix.Cert.Akita.Binding.Admission.permits : Route →
  Cryptix.CertiFRI.Stark.BatchBounds → ByteArray → ByteArray → Bool :=
fun r b vk envelope =>
  Option.any
    (fun raw =>
      Option.any
        (fun k =>
          Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b &&
            Cryptix.CertiAkita.V7.Prefix.check k.sys b raw)
        (Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk))
    (Admission.payload? r envelope)
-/
#guard_msgs (whitespace := lax) in
#print Admission.permits

/--
info: def Ix.Cert.Akita.Binding.Admission.verify : Policy →
  Cryptix.CertiFRI.Stark.BatchBounds → ByteArray → ByteArray → ByteArray → ByteArray → Bool :=
fun p b vk claims envelope packet =>
  if packet.size ≥ 100000 then false
  else Admission.permits p.route b vk envelope && verifyLinked p vk claims envelope packet
-/
#guard_msgs (whitespace := lax) in
#print Admission.verify

/--
info: def Ix.Cert.Akita.Binding.Direct.body : Form → ByteArray → ByteArray :=
fun x =>
  match (motive := Form → ByteArray → ByteArray) x with
  | Form.raw => id
  | Form.transparent => V7Envelope.body
-/
#guard_msgs (whitespace := lax) in
#print Direct.body

/--
info: def Ix.Cert.Akita.Binding.Direct.scope : Policy → Cryptix.CertiAkita.OuterAir.Paired.Public.Statement :=
fun p =>
  { claim := Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 (words p)),
    cm := p.cm }
-/
#guard_msgs (whitespace := lax) in
#print Direct.scope

/--
info: def Ix.Cert.Akita.Binding.Direct.Host : Policy → QromBridge.Issue → Root → Form → Pins → Prop :=
fun p i r f pin => p.route = Form.route r f ∧ KeyBinding r pin i.vk ∧ allowed? r pin = some p.allowed
-/
#guard_msgs (whitespace := lax) in
#print Direct.Host

/--
info: def Ix.Cert.Akita.Binding.Direct.constraints : Policy →
  QromBridge.Issue →
    Form →
      Pins →
        Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
          QromBridge.ClaimWire.Advice → List Cryptix.CertiAkita.Fp128.F :=
fun p i f pin k w => QromBridge.ClaimWire.constraints p i w ++ envelope p i f pin k ++ masks i f k
-/
#guard_msgs (whitespace := lax) in
#print Direct.constraints

/--
info: def Ix.Cert.Akita.Binding.Direct.Witness : Policy →
  QromBridge.Issue →
    Root →
      Form →
        Pins →
          Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
            Cryptix.CertiFRI.Stark.BatchBounds → QromBridge.ClaimWire.Advice → V7Raw.Body → Prop :=
fun p i r f pin k b advice pb =>
  Host p i r f pin ∧
    (∀ z ∈ constraints p i f pin k advice, z = 0) ∧
      V7Raw.bodyDecoder.run (body f i.envelope) = some pb ∧
        Cryptix.CertiAkita.V7.Profile.verify k.sys b k.vkDigest64 (words p) pb = true
-/
#guard_msgs (whitespace := lax) in
#print Direct.Witness

/--
info: def Ix.Cert.Akita.Binding.Direct.Admitted : Policy →
  QromBridge.Issue →
    Root → Form → Pins → Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key → Cryptix.CertiFRI.Stark.BatchBounds → Prop :=
fun p i r f pin k b =>
  Target p i r f pin k ∧
    ∃ pb, V7Raw.bodyDecoder.run (body f i.envelope) = some pb ∧ Cryptix.CertiAkita.V7.Profile.within k.sys b pb = true
-/
#guard_msgs (whitespace := lax) in
#print Direct.Admitted

/--
info: def Ix.Cert.Akita.Binding.Direct.native : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key → V7Raw.Body → Prop :=
fun k pb =>
  Cryptix.CertiFRI.Stark.verifyBatchPinned true Cryptix.Merkle.Blake2b8Way.v7InputMmcs
      Cryptix.Merkle.Blake2b8Way.v7FriMmcs Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger
      (Cryptix.CertiAkita.V7Duplex.start (Cryptix.CertiAkita.V7.Profile.capped k.sys) k.vkDigest64)
      (Cryptix.CertiAkita.V7.Profile.capped k.sys) pb =
    true
-/
#guard_msgs (whitespace := lax) in
#print Direct.native

/--
info: def Ix.Cert.Akita.Binding.Direct.keep : Policy →
  Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key → Cryptix.CertiFRI.Stark.BatchBounds → V7Raw.Body → Prop :=
fun p k b pb =>
  Cryptix.CertiAkita.V7.Profile.within k.sys b pb = true ∧
    pb.batch.preamble.headers.size = 1 ∧
      Cryptix.CertiWHIR.Hop3Air.v7BatchClaims pb = words p ∧
        Cryptix.CertiFRI.Stark.Admissible.fixedActiveOk k.sys pb.batch.preamble = true ∧
          Cryptix.CertiWHIR.Hop3Air.v7PowWitnessesCanonical k.sys.fri pb = true
-/
#guard_msgs (whitespace := lax) in
#print Direct.keep

/--
info: def Ix.Cert.Akita.Binding.Direct.resolves : Policy →
  QromBridge.Issue →
    Root →
      Form →
        Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
          Cryptix.CertiFRI.Stark.BatchBounds →
            Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
              (V7Raw.Body → Prop) → Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → Prop :=
fun p i r f k b s inner H =>
  i.packet.size < 100000 ∧
    Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some k ∧
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true ∧
        Cryptix.CertiFRI.Oracle.OracleComp.run H
              (Cryptix.CertiAkita.OuterAir.Paired.Public.real (allow p) s p.context i.packet) =
            true ∧
          ∃ pin a pb,
            Host p i r f pin ∧
              (∀ z ∈ constraints p i f pin k a, z = 0) ∧
                V7Raw.bodyDecoder.run (body f i.envelope) = some pb ∧ keep p k b pb ∧ inner pb
-/
#guard_msgs (whitespace := lax) in
#print Direct.resolves

/--
info: def Ix.Cert.Akita.Binding.Direct.Game.body? : Form → QromBridge.Issue → Option Cryptix.CertiAkita.V7.Sponge.Attempt :=
fun f i => V7Raw.bodyDecoder.run (body f i.envelope)
-/
#guard_msgs (whitespace := lax) in
#print Game.body?

/--
info: def Ix.Cert.Akita.Binding.Direct.Game.verifier : Policy →
  Root →
    Form →
      (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
        (b : Cryptix.CertiFRI.Stark.BatchBounds) →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            Cryptix.CertiFRI.P3.Digest64 → QromBridge.Issue → Hash k b → Prop :=
fun p r f k b s init i H =>
  resolves p i r f k b s
    (fun pb =>
      Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
          (Cryptix.CertiAkita.V7.Profile.capped k.sys) true (Cryptix.CertiAkita.V7.Checked.oracle k.sys b (H ∘ Sum.inr))
          pb =
        true)
    (H ∘ Sum.inl)
-/
#guard_msgs (whitespace := lax) in
#print Game.verifier

/--
info: def Ix.Cert.Akita.Binding.Direct.Game.valid : Policy →
  Form →
    Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
      Cryptix.CertiAkita.OuterAir.FirstFold.Setup → QromBridge.Issue → Prop :=
fun p f k s i =>
  (∃ a, body? f i = some a ∧ Cryptix.CertiAkita.V7.Checked.Good k.sys a) ∧
    ∃ g,
      Cryptix.CertiAkita.OuterAir.Paired.Public.Relation s p.context
        (Cryptix.CertiAkita.OuterAir.Paired.Public.label i.packet) g
-/
#guard_msgs (whitespace := lax) in
#print Game.valid

/--
info: def Ix.Cert.Akita.Binding.Direct.Game.failure : Policy →
  Root →
    Form →
      (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
        (b : Cryptix.CertiFRI.Stark.BatchBounds) →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            Cryptix.CertiFRI.P3.Digest64 → {W : Type} → (W → QromBridge.Issue) → W → Hash k b → Prop :=
fun p r f k b s init {W} issue w H => verifier p r f k b s init (issue w) H ∧ ¬valid p f k s (issue w)
-/
#guard_msgs (whitespace := lax) in
#print Game.failure

/--
info: def Ix.Cert.Akita.Binding.Direct.Game.matrix : Policy →
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
    (b : Cryptix.CertiFRI.Stark.BatchBounds) →
      Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
        {W : Type} →
          (W → QromBridge.Issue) → Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver → W → Hash k b → Prop :=
fun p k b s {W} issue table w H =>
  Cryptix.CertiAkita.OuterAir.Paired.Public.found s p.context table (fun u => (issue u).packet) w (H ∘ Sum.inl)
-/
#guard_msgs (whitespace := lax) in
#print Game.matrix

/--
info: def Ix.Cert.Akita.Binding.Direct.Game.Information : Policy →
  Root →
    Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Cryptix.CertiFRI.P3.Digest64 → Prop :=
fun p r f k b s init =>
  ∀ (W : Type) [inst : Fintype W] (issue : W → QromBridge.Issue)
    (A : Cryptix.CertiAkita.Qrom.Prover (Domain k b) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
    (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver),
    Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned (allow p) s table →
      Cryptix.CertiAkita.V7.Combined.total k.sys b Q ≤ 2 ^ 128 →
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Game.failure p r f k b s init issue) ≤
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (matrix p k b s issue table) +
            215 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b Q
-/
#guard_msgs (whitespace := lax) in
#print Game.Information

/--
info: def Ix.Cert.Akita.Binding.Direct.Game.Conditional : Policy →
  Root →
    Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Cryptix.CertiFRI.P3.Digest64 → Prop :=
fun p r f k b s init =>
  ∀ (n : ℕ) (issue : Cryptix.CertiAkita.Meter.Word n → QromBridge.Issue)
    (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (port : portGame k b n)
    (A : Cryptix.CertiAkita.Meter.Circuit (Domain k b) Cryptix.CertiBlake2b.Digest64 (Cryptix.CertiAkita.Meter.Word n))
    (M :
      Cryptix.CertiAkita.Meter.Realization port (fun w => (issue w).packet)
        (Cryptix.CertiAkita.V7.Combined.extractor k.sys b s p.context table) 100)
    (cap : Cryptix.CertiAkita.Meter.Cost),
    Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned (allow p) s table →
      (M.cost A).Fits cap →
        (M.cost A).calls + Cryptix.CertiAkita.V7.Checked.usage k.sys b + 1 ≤ 2 ^ 64 →
          Cryptix.CertiAkita.Meter.Matrix.Limit port s cap
              (41 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b A.calls) →
            A.probability Cryptix.CertiAkita.Qrom.xor (Game.failure p r f k b s init issue) ≤
                Cryptix.CertiAkita.V7.Combined.share k.sys b A.calls ∧
              Cryptix.CertiAkita.V7.Combined.share k.sys b A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print Game.Conditional

/--
info: def Ix.Cert.Akita.Binding.Direct.Game.Align : Policy →
  Root →
    Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Cryptix.CertiFRI.P3.Digest64 → QromBridge.Issue → Prop :=
fun p r f k b s init i =>
  ∀ (slots : ℕ) (challenge : Cryptix.CertiAkita.V7Duplex.Challenge slots),
    (∃ a,
        body? f i = some a ∧
          Cryptix.CertiAkita.V7Duplex.Mismatch init challenge (Cryptix.CertiAkita.V7.Profile.capped k.sys) k.vkDigest64
            a) ∨
      resolves p i r f k b s
        (fun pb =>
          Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
              (Cryptix.CertiAkita.V7.Profile.capped k.sys) true (Cryptix.CertiAkita.V7Duplex.oracle challenge) pb =
            true)
        Cryptix.CertiAkita.OuterAir.Paired.Family.concrete
-/
#guard_msgs (whitespace := lax) in
#print Game.Align

/--
info: V7Raw.raw_iff : ∀ (vk claims proof : ByteArray),
  Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vk claims proof = true ↔
    ∃ k expected pb,
      Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k ∧
        Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some expected ∧
          V7Raw.bodyDecoder.run proof = some pb ∧
            Ix.Cert.V7.validBatchShards Ix.Cert.V7.ExtDegree.fp5 pb.batch.preamble.headers.size = true ∧
              V7Raw.orderedClaims pb = expected ∧ V7Raw.canonical k.sys.fri pb = true ∧ V7Raw.typed k pb = true
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.raw_iff

/--
info: @V7Raw.raw_one : ∀ {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key} {pb : V7Raw.Body}
  {expected : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {vk claims proof : ByteArray},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some expected →
      V7Raw.bodyDecoder.run proof = some pb →
        pb.batch.preamble.headers.size = 1 →
          (Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vk claims proof = true ↔
            V7Raw.canonical k.sys.fri pb = true ∧ ∃ h shard pins, V7Raw.Single k expected pb h shard pins)
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.raw_one

/--
info: @V7Raw.Single.multi : ∀ {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key} {pb : V7Raw.Body} {shard : V7Raw.Shard}
  {pins : V7Raw.PinRows} {expected : Array (Array Cryptix.CertiFRI.P3.Goldilocks)} {h : V7Raw.Header},
  V7Raw.Single k expected pb h shard pins →
    1 < k.sys.fri.maxLogArity →
      have os := V7Raw.openings k pb shard pins;
      have f := k.sys.fri;
      have geometry := Cryptix.CertiFRI.Fri.claimShape os;
      have schedule := Cryptix.CertiFRI.Fri.scheduleOfShape f geometry;
      have ch :=
        Cryptix.CertiFRI.Fri.transcriptFromTensorMulti V7Raw.challenger (V7Raw.challenges k pb shard).state f geometry
          schedule (Cryptix.CertiFRI.Fri.claimValues os) shard.openingProof;
      Cryptix.CertiFRI.Fri.widthsUniform os = true ∧
        Cryptix.CertiFRI.Fri.shapeOkMultiArity schedule f geometry (Array.map (fun x => x.commitment) os)
              (Cryptix.CertiFRI.Fri.claimPoints os) (Cryptix.CertiFRI.Fri.claimValues os) shard.openingProof =
            true ∧
          Cryptix.CertiFRI.Fri.verifyWithTensorMulti Cryptix.Merkle.Blake2b8Way.v7InputMmcs
              Cryptix.Merkle.Blake2b8Way.v7FriMmcs f geometry schedule (Array.map (fun x => x.commitment) os)
              (Cryptix.CertiFRI.Fri.claimPoints os) (Cryptix.CertiFRI.Fri.claimValues os) shard.openingProof ch =
            true
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.Single.multi

/--
info: @V7Raw.prefix_iff : ∀ {vk claims raw : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key}
  {pb : V7Raw.Body},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    V7Raw.bodyDecoder.run raw = some pb →
      Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vk claims raw = true →
        ∀ (bounds : Cryptix.CertiFRI.Stark.BatchBounds),
          Cryptix.CertiAkita.V7.Prefix.check k.sys bounds raw = true ↔
            Cryptix.CertiAkita.V7Guard.eligible k.sys raw = true ∧
              Cryptix.CertiAkita.V7.Profile.within k.sys bounds pb = true
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.prefix_iff

/--
info: @V7Raw.eligible_iff : ∀ {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key} {vk raw claims : ByteArray}
  {pb : V7Raw.Body} {expected : Array (Array Cryptix.CertiFRI.P3.Goldilocks)},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some expected →
      V7Raw.bodyDecoder.run raw = some pb →
        (Cryptix.CertiAkita.V7Guard.eligible k.sys raw = true ∧
            Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vk claims raw = true ↔
          pb.batch.preamble.headers.size = 1 ∧
            V7Raw.orderedClaims pb = expected ∧
              Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core k.sys k.vkDigest64
                  (Cryptix.CertiWHIR.Hop3Air.v7ClaimDigest64 expected) pb =
                true)
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.eligible_iff

/--
info: @V7Raw.Fixed.excludes_legacy : ∀ {vk : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    k.sys.fri ≠ Cryptix.CertiFRI.P3.GoldilocksExt5.v7Ep1FriParams ∧
      ¬k.sys.maxLogDegree ≤ 23 ∧
        (V7Raw.Fixed.capped k).fri ≠ Cryptix.CertiFRI.P3.GoldilocksExt5.v7Ep1FriParams ∧
          ¬(V7Raw.Fixed.capped k).maxLogDegree ≤ 23
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.Fixed.excludes_legacy

/--
info: @V7Raw.Fixed.core_guard_iff : ∀ {vk : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key} {pb : V7Raw.Body}
  {h : V7Raw.Header},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    pb.batch.preamble.headers = #[h] →
      ∀ (claim : Cryptix.CertiFRI.P3.Digest64),
        Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core (V7Raw.Fixed.capped k) k.vkDigest64 claim pb = true ↔
          Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core k.sys k.vkDigest64 claim pb = true ∧
            (k.sys.fri.numQueries = 136 → Cryptix.CertiAkita.V7Degree.headerDegree k.sys h ≤ 27)
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.Fixed.core_guard_iff

/--
info: V7Envelope.transparent_iff : ∀ (pins : Pins) (claim : Cryptix.CertiBlake2b.Digest64) (vk claims e : ByteArray),
  checkTransparent pins claim vk claims e = true ↔
    V7Envelope.Authorized pins claim vk claims e ∧
      Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vk claims (V7Envelope.body e) = true
-/
#guard_msgs (whitespace := lax) in
#check @V7Envelope.transparent_iff

/--
info: @V7Envelope.HeaderGates.transparent_iff : ∀ {vk claims : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key}
  {words : V7Envelope.HeaderGates.Claims},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some words →
      ∀ (pins : Pins) (claim : Cryptix.CertiBlake2b.Digest64) (e : ByteArray),
        checkTransparent pins claim vk claims e = true ↔
          (∀ z ∈ V7Envelope.HeaderGates.withPins pins claim (V7Envelope.HeaderGates.input k words e), z = 0) ∧
            Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vk claims (V7Envelope.body e) = true
-/
#guard_msgs (whitespace := lax) in
#check @V7Envelope.HeaderGates.transparent_iff

/--
info: @V7Raw.ActivityGates.single_iff : ∀ {raw vk claims : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key}
  {pb : V7Raw.Body} {expected : Array (Array Cryptix.CertiFRI.P3.Goldilocks)},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    Cryptix.CertiFRI.P3.Wire.decodeClaims claims = some expected →
      V7Raw.bodyDecoder.run raw = some pb →
        ((∀ z ∈ V7Raw.ActivityGates.gates (V7Raw.ActivityGates.input k raw), z = 0) ∧
            Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vk claims raw = true ↔
          V7Raw.canonical k.sys.fri pb = true ∧
            ∃ h shard pins,
              V7Raw.Single k expected pb h shard pins ∧
                Cryptix.CertiAkita.V7Guard.Layout raw h.active ∧
                  h.active.size = k.sys.circuits.size ∧
                    ∀ i < k.sys.circuits.size,
                      raw.data[16 + i]? = some (Cryptix.CertiAkita.V7Guard.flag (shard.active.getD i false)) ∧
                        (Cryptix.CertiFRI.Stark.Admissible.hasFixed k.sys i = true → shard.active.getD i false = true))
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.ActivityGates.single_iff

/--
info: count : ∀ (p : Policy) (i : QromBridge.Issue) (f : Form) (pin : Pins)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (w : QromBridge.ClaimWire.Advice),
  (constraints p i f pin k w).length = 105882 + headerCount f + 2 * k.sys.circuits.size
-/
#guard_msgs (whitespace := lax) in
#check @Direct.count

/--
info: gates_iff : ∀ (p : Policy) {i : QromBridge.Issue} (r : Root) (f : Form) (pin : Pins)
  {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key} (w : QromBridge.ClaimWire.Advice),
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some k →
    (Host p i r f pin ∧ (∀ z ∈ constraints p i f pin k w, z = 0) ∧ Raw i f ↔
      Target p i r f pin k ∧ w = QromBridge.ClaimWire.honest p i)
-/
#guard_msgs (whitespace := lax) in
#check @Direct.gates_iff

/--
info: target_iff : ∀ (p : Policy) {i : QromBridge.Issue} (r : Root) (f : Form) (pin : Pins)
  {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some k →
    (Target p i r f pin k ↔
      Host p i r f pin ∧
        p.expects i.claims = true ∧
          Header p i f pin ∧ (scope p).claim.toBytes = QromBridge.ClaimTrace.claimed i ∧ ∃ pb, Core p i f k pb)
-/
#guard_msgs (whitespace := lax) in
#check @Direct.target_iff

/--
info: witness_iff : ∀ (p : Policy) {i : QromBridge.Issue} (r : Root) (f : Form) (pin : Pins)
  {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key} (b : Cryptix.CertiFRI.Stark.BatchBounds),
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some k →
    ∀ (a : QromBridge.ClaimWire.Advice) (pb : V7Raw.Body),
      Witness p i r f pin k b a pb ↔
        Admitted p i r f pin k b ∧
          a = QromBridge.ClaimWire.honest p i ∧ V7Raw.bodyDecoder.run (body f i.envelope) = some pb
-/
#guard_msgs (whitespace := lax) in
#check @Direct.witness_iff

/--
info: unique : ∀ (p : Policy) {i : QromBridge.Issue} (r : Root) (f : Form) (pin : Pins)
  {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key} (b : Cryptix.CertiFRI.Stark.BatchBounds),
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some k →
    (Admitted p i r f pin k b ↔ ∃! pair, Witness p i r f pin k b pair.1 pair.2)
-/
#guard_msgs (whitespace := lax) in
#check @Direct.unique

/--
info: relation : ∀ (p : Policy) (i : QromBridge.Issue) (r : Root) (f : Form) (b : Cryptix.CertiFRI.Stark.BatchBounds),
  p.route = Form.route r f →
    (Accepted p i b ↔
      Outer p i ∧
        ∃ pin k,
          Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some k ∧
            Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true ∧
              ∃! pair, Witness p i r f pin k b pair.1 pair.2)
-/
#guard_msgs (whitespace := lax) in
#check @Direct.relation

/--
info: receipt : ∀ (p : Policy) (i : QromBridge.Issue) (r : Root) (f : Form) (b : Cryptix.CertiFRI.Stark.BatchBounds),
  p.route = Form.route r f →
    Accepted p i b →
      Outer p i ∧
        ∃ pin k a pb,
          Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some k ∧
            Host p i r f pin ∧
              Ix.Cert.Akita.V7Key.Facts i.vk k ∧
                Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true ∧
                  Identity r pin p.allowed ∧
                    (Address.b2m16 i.vk).hash = pin.whole.toBytes ∧
                      V7Raw.bodyDecoder.run (body f i.envelope) = some pb ∧
                        (constraints p i f pin k a).length = 105882 + headerCount f + 2 * k.sys.circuits.size ∧
                          (∀ z ∈ constraints p i f pin k a, z = 0) ∧
                            Cryptix.CertiAkita.V7.Profile.Receipt k.sys b k.vkDigest64 (words p) pb
-/
#guard_msgs (whitespace := lax) in
#check @Direct.receipt

/--
info: executed : ∀ (p : Policy) (i : QromBridge.Issue) (b : Cryptix.CertiFRI.Stark.BatchBounds),
  Admission.verify p b i.vk i.claims i.envelope i.packet = true ↔
    ∃ r f k s,
      p.route = Form.route r f ∧
        Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
          resolves p i r f k b s (native k) Cryptix.CertiAkita.OuterAir.Paired.Family.concrete
-/
#guard_msgs (whitespace := lax) in
#check @Direct.executed

/--
info: reduction : ∀ (p : Policy) (r : Root) (f : Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (init : Cryptix.CertiFRI.P3.Digest64) {W : Type} (issue : W → QromBridge.Issue)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Domain k b) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned (allow p) s table →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.Combined.total k.sys b Q ≤ 2 ^ 128 →
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Game.failure p r f k b s init issue) ≤
            Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (matrix p k b s issue table) +
              215 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b Q
-/
#guard_msgs (whitespace := lax) in
#check @Game.reduction

/--
info: at_64 : ∀ (p : Policy) (r : Root) (f : Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (init : Cryptix.CertiFRI.P3.Digest64) {W : Type} (issue : W → QromBridge.Issue)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Domain k b) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned (allow p) s table →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.Combined.total k.sys b Q ≤ 2 ^ 64 →
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (matrix p k b s issue table) ≤
              41 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b Q →
            Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (Game.failure p r f k b s init issue) ≤
                Cryptix.CertiAkita.V7.Combined.share k.sys b Q ∧
              Cryptix.CertiAkita.V7.Combined.share k.sys b Q ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Game.at_64

/--
info: estimates : ∀ (p : Policy) (r : Root) (f : Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (init : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
      Information p r f k b s init ∧ Conditional p r f k b s init
-/
#guard_msgs (whitespace := lax) in
#check @Game.estimates

/--
info: alignment : ∀ (p : Policy) (r : Root) (f : Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (init : Cryptix.CertiFRI.P3.Digest64) (i : QromBridge.Issue),
  resolves p i r f k b s (native k) Cryptix.CertiAkita.OuterAir.Paired.Family.concrete → Align p r f k b s init i
-/
#guard_msgs (whitespace := lax) in
#check @Game.alignment

/--
info: accepted : ∀ (p : Policy) (b : Cryptix.CertiFRI.Stark.BatchBounds) (i : QromBridge.Issue),
  Admission.verify p b i.vk i.claims i.envelope i.packet = true →
    ∃ root form key setup pin pb,
      p.route = Form.route root form ∧
        Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some key ∧
          Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some setup ∧
            Host p i root form pin ∧
              body? form i = some pb ∧
                Cryptix.CertiAkita.V7.Profile.Receipt key.sys b key.vkDigest64 (words p) pb ∧
                  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped key.sys) b = true ∧
                    resolves p i root form key b setup (native key) Cryptix.CertiAkita.OuterAir.Paired.Family.concrete ∧
                      ∀ (initial : Cryptix.CertiFRI.P3.Digest64),
                        Align p root form key b setup initial i ∧
                          Information p root form key b setup initial ∧ Conditional p root form key b setup initial
-/
#guard_msgs (whitespace := lax) in
#check @Game.accepted

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.raw_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.raw_iff

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.raw_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.raw_one

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.Single.multi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.Single.multi

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.prefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.prefix_iff

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.eligible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.eligible_iff

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.Fixed.excludes_legacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.Fixed.excludes_legacy

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.Fixed.core_guard_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.Fixed.core_guard_iff

/--
info: 'Ix.Cert.Akita.Binding.V7Envelope.transparent_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Envelope.transparent_iff

/--
info: 'Ix.Cert.Akita.Binding.V7Envelope.HeaderGates.transparent_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Envelope.HeaderGates.transparent_iff

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.ActivityGates.single_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.ActivityGates.single_iff

/--
info: 'Ix.Cert.Akita.Binding.Direct.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Direct.count

/--
info: 'Ix.Cert.Akita.Binding.Direct.gates_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Direct.gates_iff

/--
info: 'Ix.Cert.Akita.Binding.Direct.target_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Direct.target_iff

/--
info: 'Ix.Cert.Akita.Binding.Direct.witness_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Direct.witness_iff

/--
info: 'Ix.Cert.Akita.Binding.Direct.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Direct.unique

/--
info: 'Ix.Cert.Akita.Binding.Direct.relation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Direct.relation

/--
info: 'Ix.Cert.Akita.Binding.Direct.receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Direct.receipt

/--
info: 'Ix.Cert.Akita.Binding.Direct.executed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Direct.executed

/--
info: 'Ix.Cert.Akita.Binding.Direct.Game.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Game.reduction

/--
info: 'Ix.Cert.Akita.Binding.Direct.Game.at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Game.at_64

/--
info: 'Ix.Cert.Akita.Binding.Direct.Game.estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Game.estimates

/--
info: 'Ix.Cert.Akita.Binding.Direct.Game.alignment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Game.alignment

/--
info: 'Ix.Cert.Akita.Binding.Direct.Game.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Game.accepted
