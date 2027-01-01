import CheckLinkedCertificate

/-! Ix statement, linked CPU verifier, and the exact scope of the linked receipt. -/

set_option autoImplicit false
set_option pp.proofs true

/--
info: def Ix.Cert.Akita.Wide.linkedWith : Cryptix.CertiWHIR.WhirHashOracle →
  Ix.Cert.Akita.Wide.Machine →
    ByteArray →
      ByteArray →
        ByteArray →
          ByteArray →
            ByteArray →
              ByteArray →
                Option
                  (Cryptix.CertiAkita.WideAir.Obligations ×
                    Cryptix.CertiAkita.LinkWire.Transcript × Cryptix.CertiAkita.Book.Checked) :=
fun H m key d ctx pcs air link => do
  let x ← Ix.Cert.Akita.Wide.statement? m key d
  Cryptix.CertiAkita.LinkCheck.reduceWith H x ctx pcs air link
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.linkedWith

/--
info: def Ix.Cert.Akita.Wide.checkLinked : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Bool :=
fun m key d ctx pcs air link =>
  (Ix.Cert.Akita.Wide.linkedWith Cryptix.CertiWHIR.blake2bWhirOracle m key d ctx pcs air link).isSome
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.checkLinked

/--
info: def Ix.Cert.Akita.Wide.checkClaimLinked : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Bool :=
fun m key outClaim ctx pcs air link =>
  Ix.Cert.Akita.Wide.checkLinked m key (Ix.Cert.Akita.Wide.outputDigest outClaim) ctx pcs air link
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.checkClaimLinked

/--
info: structure Ix.Cert.Akita.Wide.LinkedCertificate.Input : Type
number of parameters: 0
fields:
  Ix.Cert.Akita.Wide.LinkedCertificate.Input.outputDigest : ByteArray
  Ix.Cert.Akita.Wide.LinkedCertificate.Input.bytes : Cryptix.CertiAkita.LinkCheck.Packet
constructor:
  Ix.Cert.Akita.Wide.LinkedCertificate.Input.mk (outputDigest : ByteArray)
    (bytes : Cryptix.CertiAkita.LinkCheck.Packet) : Ix.Cert.Akita.Wide.LinkedCertificate.Input
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.LinkedCertificate.Input

/--
info: def Ix.Cert.Akita.Wide.LinkedCertificate.Fault : {W : Type} →
  Ix.Cert.Akita.Wide.Machine →
    ByteArray →
      ByteArray →
        Cryptix.CertiAkita.WideBalance.Policy →
          Cryptix.CertiAkita.WideAir.Public →
            (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.LinkCheck.Packet) →
              Cryptix.CertiAkita.BlindedHop.Weighted.Outcome W 3 → Prop :=
fun {W} m key d p x pick st =>
  have b := pick (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  have H := Cryptix.CertiAkita.WideBalance.db st.2;
  ∃ o t c,
    Ix.Cert.Akita.Wide.linkedWith H m key d b.ctx b.pcs b.air b.link = some (o, t, c) ∧
      ¬∃ u, Cryptix.CertiAkita.WideBalance.Decoded H x b.bytes o u ∧ Cryptix.CertiAkita.WideBalance.Memory p x o u
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.LinkedCertificate.Fault

/--
info: def Ix.Cert.Akita.Wide.LinkedCertificate.PrefixBound : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → Cryptix.CertiAkita.WideAir.Public → Prop :=
fun m key d x =>
  ∀ {W : Type} [inst : Fintype W] (p : Cryptix.CertiAkita.WideBalance.Policy)
    (pick : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.LinkCheck.Packet)
    {adv :
      ℕ →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W) →
          Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
    (unitary : ∀ (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (adv j))
    {ψ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
    (initial : Cryptix.CertiFRI.Qrom.IsUnitState ψ) (q : ℕ),
    q + 3 ≤ 2 ^ 64 →
      Cryptix.CertiFRI.Qrom.measProb (Ix.Cert.Akita.Wide.LinkedCertificate.Fault m key d p x pick)
          (Cryptix.CertiAkita.BlindedHop.Weighted.experiment (Cryptix.CertiAkita.LinkCheck.comp x pick) unitary initial
            q 3) ≤
        1 / 65536 * (↑(q + 3) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.LinkedCertificate.PrefixBound

/--
info: def Ix.Cert.Akita.Wide.LinkedCertificate.ideal : Cryptix.CertiAkita.LinkPath.Hash →
  Ix.Cert.Akita.Wide.Machine →
    ByteArray →
      ByteArray →
        Cryptix.CertiAkita.LinkCheck.Packet →
          Option
            (Cryptix.CertiAkita.WideAir.Obligations ×
              Cryptix.CertiAkita.LinkWire.Transcript × Cryptix.CertiAkita.Book.Checked) :=
fun H m key d b => do
  let x ← Ix.Cert.Akita.Wide.statement? m key d
  Cryptix.CertiAkita.LinkPath.run H Cryptix.CertiWHIR.blake2bWhirOracle x b
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.LinkedCertificate.ideal

/--
info: def Ix.Cert.Akita.Wide.LinkedCertificate.BadColumns : Ix.Cert.Akita.Wide.Machine →
  ByteArray →
    ByteArray →
      Cryptix.CertiAkita.LinkPath.Source →
        Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun m key d X b H =>
  ∃ o t c,
    Ix.Cert.Akita.Wide.LinkedCertificate.ideal H m key d b = some (o, t, c) ∧ ¬Cryptix.CertiAkita.LinkPath.Correct X o t
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.LinkedCertificate.BadColumns

/--
info: def Ix.Cert.Akita.Wide.LinkedCertificate.Unpriced : Ix.Cert.Akita.Wide.Machine →
  ByteArray →
    ByteArray →
      Cryptix.CertiAkita.LinkPath.Source →
        Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun m key d X b H =>
  ∃ o t c,
    Ix.Cert.Akita.Wide.LinkedCertificate.ideal H m key d b = some (o, t, c) ∧
      (Cryptix.CertiAkita.LinkPath.OpeningError X o t ∨ Cryptix.CertiAkita.LinkPath.SampleError X o t)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.LinkedCertificate.Unpriced

/--
info: def Ix.Cert.Akita.Wide.LinkedCertificate.SumcheckBound : Ix.Cert.Akita.Wide.Machine → ByteArray → ByteArray → Prop :=
fun m key d =>
  (∀ (b : Cryptix.CertiAkita.LinkCheck.Packet),
      (Ix.Cert.Akita.Wide.LinkedCertificate.ideal Cryptix.CertiAkita.LinkDigest.blake m key d b).isSome =
        Ix.Cert.Akita.Wide.checkLinked m key d b.ctx b.pcs b.air b.link) ∧
    ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.LinkPath.Source)
      (pick : W → Cryptix.CertiAkita.LinkCheck.Packet)
      (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
      Q + 36 ≤ 2 ^ 64 →
        (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
            Ix.Cert.Akita.Wide.LinkedCertificate.BadColumns m key d X (pick w)) ≤
          (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
              Ix.Cert.Akita.Wide.LinkedCertificate.Unpriced m key d X (pick w)) +
            (↑(Q + 36) ^ 2 / 2 ^ 108 + 286720 / 2 ^ 512)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.LinkedCertificate.SumcheckBound

/--
info: def Ix.Cert.Akita.Wide.LinkedCertificate.channel : Cryptix.CertiAkita.LinkPath.Hash →
  Ix.Cert.Akita.Wide.Machine →
    ByteArray →
      ByteArray →
        Cryptix.CertiAkita.LinkCheck.Packet →
          Cryptix.CertiAkita.WideAir.Obligations →
            Cryptix.CertiAkita.LinkWire.Transcript → Cryptix.CertiAkita.Book.Checked → Prop :=
fun H m key d b o t c =>
  ∃ x,
    Ix.Cert.Akita.Wide.statement? m key d = some x ∧
      Cryptix.CertiAkita.LinkCoin.Accept H Cryptix.CertiWHIR.blake2bWhirOracle x b o t c
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.LinkedCertificate.channel

/--
info: def Ix.Cert.Akita.Wide.LinkedCertificate.channel_failure : Ix.Cert.Akita.Wide.Machine →
  ByteArray →
    ByteArray →
      Cryptix.CertiAkita.LinkPath.Source →
        Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun m key d X b H =>
  ∃ o t c, Ix.Cert.Akita.Wide.LinkedCertificate.channel H m key d b o t c ∧ ¬Cryptix.CertiAkita.LinkPath.Correct X o t
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.LinkedCertificate.channel_failure

/--
info: def Ix.Cert.Akita.Wide.LinkedCertificate.channel_opening : Ix.Cert.Akita.Wide.Machine →
  ByteArray →
    ByteArray →
      Cryptix.CertiAkita.LinkPath.Source →
        Cryptix.CertiAkita.LinkCheck.Packet → Cryptix.CertiAkita.LinkPath.Hash → Prop :=
fun m key d X b H =>
  ∃ o t c,
    Ix.Cert.Akita.Wide.LinkedCertificate.channel H m key d b o t c ∧ Cryptix.CertiAkita.LinkPath.OpeningError X o t
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.LinkedCertificate.channel_opening

/--
info: def Ix.Cert.Akita.Wide.LinkedCertificate.ChannelBound : Ix.Cert.Akita.Wide.Machine → ByteArray → ByteArray → Prop :=
fun m key d =>
  (∀ (b : Cryptix.CertiAkita.LinkCheck.Packet) (o : Cryptix.CertiAkita.WideAir.Obligations)
      (t : Cryptix.CertiAkita.LinkWire.Transcript) (c : Cryptix.CertiAkita.Book.Checked),
      Ix.Cert.Akita.Wide.LinkedCertificate.channel Cryptix.CertiAkita.LinkDigest.blake m key d b o t c ↔
        Ix.Cert.Akita.Wide.linkedWith Cryptix.CertiWHIR.blake2bWhirOracle m key d b.ctx b.pcs b.air b.link =
          some (o, t, c)) ∧
    ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.LinkPath.Source)
      (pick : W → Cryptix.CertiAkita.LinkCheck.Packet)
      (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
      (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
            Ix.Cert.Akita.Wide.LinkedCertificate.channel_failure m key d X (pick w)) ≤
          (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w =>
              Ix.Cert.Akita.Wide.LinkedCertificate.channel_opening m key d X (pick w)) +
            Cryptix.CertiAkita.LinkCoin.cost Q ∧
        (Q + 36 ≤ 2 ^ 64 → Cryptix.CertiAkita.LinkCoin.cost Q ≤ ↑(Q + 36) ^ 2 / 2 ^ 107) ∧
          (Q + 36 = 2 ^ 64 → 1 < Cryptix.CertiAkita.LinkCoin.cost Q)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.LinkedCertificate.ChannelBound

/--
info: Ix.Cert.Akita.Wide.linked_iff : ∀ (H : Cryptix.CertiWHIR.WhirHashOracle) (m : Ix.Cert.Akita.Wide.Machine)
  (key d ctx pcs air link : ByteArray) (o : Cryptix.CertiAkita.WideAir.Obligations)
  (t : Cryptix.CertiAkita.LinkWire.Transcript) (c : Cryptix.CertiAkita.Book.Checked),
  Ix.Cert.Akita.Wide.linkedWith H m key d ctx pcs air link = some (o, t, c) ↔
    ∃ x,
      Ix.Cert.Akita.Wide.statement? m key d = some x ∧
        Cryptix.CertiAkita.LinkCheck.prepareWith H x ctx pcs air = some o ∧
          Cryptix.CertiAkita.LinkCheck.link? o ctx air link = some t ∧
            Cryptix.CertiAkita.LinkCheck.verifyAt? o.pcs t = some c
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.linked_iff

/--
info: Ix.Cert.Akita.Wide.linked_checked : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key d ctx pcs air link : ByteArray),
  Ix.Cert.Akita.Wide.checkLinked m key d ctx pcs air link = true ↔
    ∃ o t c x,
      Ix.Cert.Akita.Wide.statement? m key d = some x ∧
        Cryptix.CertiAkita.LinkCheck.prepareWith Cryptix.CertiWHIR.blake2bWhirOracle x ctx pcs air = some o ∧
          Cryptix.CertiAkita.LinkCheck.link? o ctx air link = some t ∧
            Cryptix.CertiAkita.LinkCheck.verifyAt? o.pcs t = some c
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.linked_checked

/--
info: @Ix.Cert.Akita.Wide.LinkedCertificate.prefix_bound : ∀ {m : Ix.Cert.Akita.Wide.Machine} {key d : ByteArray}
  {x : Cryptix.CertiAkita.WideAir.Public},
  Ix.Cert.Akita.Wide.statement? m key d = some x → Ix.Cert.Akita.Wide.LinkedCertificate.PrefixBound m key d x
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.LinkedCertificate.prefix_bound

/--
info: Ix.Cert.Akita.Wide.LinkedCertificate.specialize : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key d : ByteArray)
  (b : Cryptix.CertiAkita.LinkCheck.Packet),
  Ix.Cert.Akita.Wide.LinkedCertificate.ideal Cryptix.CertiAkita.LinkDigest.blake m key d b =
    Ix.Cert.Akita.Wide.linkedWith Cryptix.CertiWHIR.blake2bWhirOracle m key d b.ctx b.pcs b.air b.link
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.LinkedCertificate.specialize

/--
info: @Ix.Cert.Akita.Wide.LinkedCertificate.sumcheck_bound : ∀ {m : Ix.Cert.Akita.Wide.Machine} {key d : ByteArray}
  {x : Cryptix.CertiAkita.WideAir.Public},
  Ix.Cert.Akita.Wide.statement? m key d = some x → Ix.Cert.Akita.Wide.LinkedCertificate.SumcheckBound m key d
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.LinkedCertificate.sumcheck_bound

/--
info: Ix.Cert.Akita.Wide.LinkedCertificate.specialize_channel : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key d : ByteArray)
  (b : Cryptix.CertiAkita.LinkCheck.Packet) (o : Cryptix.CertiAkita.WideAir.Obligations)
  (t : Cryptix.CertiAkita.LinkWire.Transcript) (c : Cryptix.CertiAkita.Book.Checked),
  Ix.Cert.Akita.Wide.LinkedCertificate.channel Cryptix.CertiAkita.LinkDigest.blake m key d b o t c ↔
    Ix.Cert.Akita.Wide.linkedWith Cryptix.CertiWHIR.blake2bWhirOracle m key d b.ctx b.pcs b.air b.link = some (o, t, c)
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.LinkedCertificate.specialize_channel

/--
info: @Ix.Cert.Akita.Wide.LinkedCertificate.channel_bound : ∀ {m : Ix.Cert.Akita.Wide.Machine} {key d : ByteArray}
  {x : Cryptix.CertiAkita.WideAir.Public},
  Ix.Cert.Akita.Wide.statement? m key d = some x → Ix.Cert.Akita.Wide.LinkedCertificate.ChannelBound m key d
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.LinkedCertificate.channel_bound

/--
info: Ix.Cert.Akita.Wide.LinkedCertificate.linked_receipt : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key : ByteArray)
  (i : Ix.Cert.Akita.Wide.LinkedCertificate.Input),
  Ix.Cert.Akita.Wide.checkLinked m key i.outputDigest i.bytes.ctx i.bytes.pcs i.bytes.air i.bytes.link = true →
    ∃ x o t c,
      Ix.Cert.Akita.Wide.statement? m key i.outputDigest = some x ∧
        Ix.Cert.Akita.Wide.Certificate.Pinned m key i.outputDigest x ∧
          Ix.Cert.Akita.Wide.linkedWith Cryptix.CertiWHIR.blake2bWhirOracle m key i.outputDigest i.bytes.ctx i.bytes.pcs
                i.bytes.air i.bytes.link =
              some (o, t, c) ∧
            Cryptix.CertiAkita.LinkCheck.Receipt Cryptix.CertiWHIR.blake2bWhirOracle x i.bytes o t c ∧
              Cryptix.CertiAkita.LinkCoin.Supported Cryptix.CertiAkita.LinkDigest.blake
                  Cryptix.CertiWHIR.blake2bWhirOracle x i.bytes o t c ∧
                Ix.Cert.Akita.Wide.LinkedCertificate.PrefixBound m key i.outputDigest x ∧
                  Ix.Cert.Akita.Wide.LinkedCertificate.SumcheckBound m key i.outputDigest ∧
                    Ix.Cert.Akita.Wide.LinkedCertificate.ChannelBound m key i.outputDigest
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.LinkedCertificate.linked_receipt

/--
info: 'Ix.Cert.Akita.Wide.linked_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.linked_iff

/--
info: 'Ix.Cert.Akita.Wide.linked_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.linked_checked

/--
info: 'Ix.Cert.Akita.Wide.LinkedCertificate.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.LinkedCertificate.prefix_bound

/--
info: 'Ix.Cert.Akita.Wide.LinkedCertificate.specialize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.LinkedCertificate.specialize

/--
info: 'Ix.Cert.Akita.Wide.LinkedCertificate.sumcheck_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.LinkedCertificate.sumcheck_bound

/--
info: 'Ix.Cert.Akita.Wide.LinkedCertificate.specialize_channel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.LinkedCertificate.specialize_channel

/--
info: 'Ix.Cert.Akita.Wide.LinkedCertificate.channel_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.LinkedCertificate.channel_bound

/--
info: 'Ix.Cert.Akita.Wide.LinkedCertificate.linked_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.LinkedCertificate.linked_receipt
