import CheckBookCertificate

/-! Pinned Ix AIR replay and checked direct opening with the explicit memory-game price. -/

set_option autoImplicit false
set_option pp.proofs true

/--
info: def Ix.Cert.Akita.Wide.reduceWith : Cryptix.CertiWHIR.WhirHashOracle →
  Ix.Cert.Akita.Wide.Machine →
    ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Option Cryptix.CertiAkita.WideAir.Obligations :=
fun H m key d ctx pcs air => do
  let x ← Ix.Cert.Akita.Wide.statement? m key d
  Cryptix.CertiAkita.Book.reduceWith H x ctx pcs air
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.reduceWith

/--
info: def Ix.Cert.Akita.Wide.checkOpeningAndAir : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Bool :=
fun m key d ctx pcs air =>
  (Ix.Cert.Akita.Wide.reduceWith Cryptix.CertiWHIR.blake2bWhirOracle m key d ctx pcs air).isSome
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.checkOpeningAndAir

/--
info: def Ix.Cert.Akita.Wide.checkClaimOpeningAndAir : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Bool :=
fun m key outClaim ctx pcs air =>
  Ix.Cert.Akita.Wide.checkOpeningAndAir m key (Ix.Cert.Akita.Wide.outputDigest outClaim) ctx pcs air
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.checkClaimOpeningAndAir

/--
info: def Ix.Cert.Akita.Wide.Certificate.JointFault : {W : Type} →
  Ix.Cert.Akita.Wide.Machine →
    ByteArray →
      ByteArray →
        Cryptix.CertiAkita.WideBalance.Policy →
          Cryptix.CertiAkita.WideAir.Public →
            (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.WideBalance.Packet) →
              Cryptix.CertiAkita.BlindedHop.Weighted.Outcome W 3 → Prop :=
fun {W} m key d policy x pick st =>
  have b := pick (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  have H := Cryptix.CertiAkita.WideBalance.db st.2;
  ∃ o,
    Ix.Cert.Akita.Wide.reduceWith H m key d b.ctx b.pcs b.air = some o ∧
      ¬∃ t c,
          Cryptix.CertiAkita.WideBalance.Decoded H x b o t ∧
            Cryptix.CertiAkita.Book.Verified o.pcs c ∧ Cryptix.CertiAkita.WideBalance.Memory policy x o t
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.Certificate.JointFault

/--
info: def Ix.Cert.Akita.Wide.Certificate.JointBound : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → Cryptix.CertiAkita.WideAir.Public → Prop :=
fun m key d x =>
  ∀ {W : Type} [inst : Fintype W] (policy : Cryptix.CertiAkita.WideBalance.Policy)
    (pick : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.WideBalance.Packet)
    {adv :
      ℕ →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W) →
          Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
    (unitary : ∀ (j : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (adv j))
    {ψ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
    (initial : Cryptix.CertiFRI.Qrom.IsUnitState ψ) (q : ℕ),
    q + 3 ≤ 2 ^ 64 →
      Cryptix.CertiFRI.Qrom.measProb (Ix.Cert.Akita.Wide.Certificate.JointFault m key d policy x pick)
          (Cryptix.CertiAkita.BlindedHop.Weighted.experiment (Cryptix.CertiAkita.WideBalance.comp x pick) unitary
            initial q 3) ≤
        1 / 65536 * (↑(q + 3) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.Certificate.JointBound

/--
info: Ix.Cert.Akita.Wide.reduce_iff : ∀ (H : Cryptix.CertiWHIR.WhirHashOracle) (m : Ix.Cert.Akita.Wide.Machine)
  (key d ctx pcs air : ByteArray) (o : Cryptix.CertiAkita.WideAir.Obligations),
  Ix.Cert.Akita.Wide.reduceWith H m key d ctx pcs air = some o ↔
    Ix.Cert.Akita.Wide.requestWith H m key d ctx pcs air = some o ∧
      ∃ c, Cryptix.CertiAkita.Book.verifyFrame? o.pcs = some c
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.reduce_iff

/--
info: Ix.Cert.Akita.Wide.checked_both : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key d ctx pcs air : ByteArray),
  Ix.Cert.Akita.Wide.checkOpeningAndAir m key d ctx pcs air = true ↔
    ∃ o,
      Ix.Cert.Akita.Wide.requestWith Cryptix.CertiWHIR.blake2bWhirOracle m key d ctx pcs air = some o ∧
        ∃ c, Cryptix.CertiAkita.Book.verifyFrame? o.pcs = some c
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.checked_both

/--
info: @Ix.Cert.Akita.Wide.checked_request : ∀ {m : Ix.Cert.Akita.Wide.Machine} {key d ctx pcs air : ByteArray},
  Ix.Cert.Akita.Wide.checkOpeningAndAir m key d ctx pcs air = true →
    Ix.Cert.Akita.Wide.checkOpeningRequest m key d ctx pcs air = true
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.checked_request

/--
info: @Ix.Cert.Akita.Wide.Certificate.fault_imp : ∀ {W : Type} {m : Ix.Cert.Akita.Wide.Machine} {key d : ByteArray}
  {p : Cryptix.CertiAkita.WideBalance.Policy} {x : Cryptix.CertiAkita.WideAir.Public}
  {pick : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.WideBalance.Packet}
  (st : Cryptix.CertiAkita.BlindedHop.Weighted.Outcome W 3),
  Ix.Cert.Akita.Wide.Certificate.JointFault m key d p x pick st →
    Ix.Cert.Akita.Wide.Certificate.Fault m key d p x pick st
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.Certificate.fault_imp

/--
info: @Ix.Cert.Akita.Wide.Certificate.jointBound : ∀ {m : Ix.Cert.Akita.Wide.Machine} {key d : ByteArray}
  {x : Cryptix.CertiAkita.WideAir.Public},
  Ix.Cert.Akita.Wide.Certificate.Bound m key d x → Ix.Cert.Akita.Wide.Certificate.JointBound m key d x
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.Certificate.jointBound

/--
info: Ix.Cert.Akita.Wide.Certificate.opening_receipt : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key : ByteArray)
  (i : Ix.Cert.Akita.Wide.Certificate.Input),
  Ix.Cert.Akita.Wide.checkOpeningAndAir m key i.outputDigest i.bytes.ctx i.bytes.pcs i.bytes.air = true →
    ∃ x o t c,
      Ix.Cert.Akita.Wide.statement? m key i.outputDigest = some x ∧
        Ix.Cert.Akita.Wide.Certificate.Pinned m key i.outputDigest x ∧
          Ix.Cert.Akita.Wide.reduceWith Cryptix.CertiWHIR.blake2bWhirOracle m key i.outputDigest i.bytes.ctx i.bytes.pcs
                i.bytes.air =
              some o ∧
            o.shape.valid = true ∧
              Cryptix.CertiAkita.WideAir.context x o.shape = i.bytes.ctx ∧
                Cryptix.CertiAkita.WideAir.readFrame? o.shape i.bytes.ctx i.bytes.pcs = some o.pcs ∧
                  o.air.root0 = o.pcs.root ∧
                    o.air.zWhir.size = o.shape.logN ∧
                      o.air.targets.size = 20 ∧
                        Cryptix.CertiAkita.Book.verifyOpening x i.bytes.ctx i.bytes.pcs = true ∧
                          Cryptix.CertiAkita.Book.Verified o.pcs c ∧
                            Cryptix.CertiAkita.WideBalance.Decoded Cryptix.CertiWHIR.blake2bWhirOracle x i.bytes o t ∧
                              Ix.Cert.Akita.Wide.Certificate.JointBound m key i.outputDigest x
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.Certificate.opening_receipt

/--
info: 'Ix.Cert.Akita.Wide.reduce_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.reduce_iff

/--
info: 'Ix.Cert.Akita.Wide.checked_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.checked_both

/--
info: 'Ix.Cert.Akita.Wide.checked_request' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.checked_request

/--
info: 'Ix.Cert.Akita.Wide.Certificate.fault_imp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.Certificate.fault_imp

/--
info: 'Ix.Cert.Akita.Wide.Certificate.jointBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.Certificate.jointBound

/--
info: 'Ix.Cert.Akita.Wide.Certificate.opening_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.Certificate.opening_receipt
