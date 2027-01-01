import CheckWideCertificate

/-! Pinned Ix statement, ordered proof sections and explicit RAM hypotheses. -/

set_option autoImplicit false
set_option pp.proofs true

/--
info: inductive Ix.Cert.Akita.Wide.Machine : Type
number of parameters: 0
constructors:
Ix.Cert.Akita.Wide.Machine.fixedA : Ix.Cert.Akita.Wide.Machine
Ix.Cert.Akita.Wide.Machine.fixedC : Ix.Cert.Akita.Wide.Machine
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.Machine

/--
info: def Ix.Cert.Akita.Wide.Machine.route : Ix.Cert.Akita.Wide.Machine → Ix.Cert.Akita.Binding.Route :=
fun x =>
  match x with
  | Ix.Cert.Akita.Wide.Machine.fixedA => Ix.Cert.Akita.Binding.Route.narrowA
  | Ix.Cert.Akita.Wide.Machine.fixedC => Ix.Cert.Akita.Binding.Route.narrowC
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.Machine.route

/--
info: def Ix.Cert.Akita.Wide.Machine.vm : Ix.Cert.Akita.Wide.Machine → String :=
fun x =>
  match x with
  | Ix.Cert.Akita.Wide.Machine.fixedA => "ixvm-a"
  | Ix.Cert.Akita.Wide.Machine.fixedC => "ixvm-c"
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.Machine.vm

/--
info: def Ix.Cert.Akita.Wide.allowed? : Ix.Cert.Akita.Wide.Machine → Ix.Cert.Akita.Binding.Pins → Option ByteArray :=
fun m p => do
  let keys ← (Ix.Cli.FormalKeys.parse Ix.FormalAiurKeys.text).toOption
  let vm ← Array.find? (fun x => x.program == m.vm) keys
  let index ← vm.entry
  let hash ← vm.keyB2m16
  let d ← Cryptix.CertiBlake2b.Digest64.ofHex? hash
  pure (Aggr.allowedOfDigests d.toBytes index p.whole.toBytes 0)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.allowed?

/--
info: def Ix.Cert.Akita.Wide.limbs : ByteArray → ByteArray :=
fun b =>
  (have out := ByteArray.empty;
    do
    let __s ←
      forIn [:8] out fun j __s =>
          have out := __s;
          have out := out ++ b.extract (4 * j) (4 * j + 4) ++ Cryptix.CertiAkita.Fp128.le 4 0;
          pure (ForInStep.yield out)
    have out : ByteArray := __s
    pure out).run
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.limbs

/--
info: def Ix.Cert.Akita.Wide.fields : ByteArray → ByteArray → ByteArray :=
fun allowed d =>
  have le := Cryptix.CertiAkita.Fp128.le 8;
  le 1 ++ le 18 ++ le 1 ++ le 0 ++ Ix.Cert.Akita.Wide.limbs (Cryptix.B2M16.root allowed).toBytes ++
    Ix.Cert.Akita.Wide.limbs d
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.fields

/--
info: def Ix.Cert.Akita.Wide.original? : Ix.Cert.Akita.Wide.Machine → ByteArray → ByteArray → Option ByteArray :=
fun m key d => do
  guard ((d.size == 32) = true)
  let p ← Ix.Cert.Akita.Binding.pins? m.route.root
  guard ((Ix.Cert.Akita.Binding.checkKey m.route.root p key && Ix.Cert.Akita.Binding.endorsed m.route.program) = true)
  let allowed ← Ix.Cert.Akita.Wide.allowed? m p
  guard ((allowed.size == 144) = true)
  pure (Ix.Cert.Akita.Wide.fields allowed d)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.original?

/--
info: def Ix.Cert.Akita.Wide.project? : Ix.Cert.Akita.Wide.Machine → ByteArray → Option Cryptix.CertiAkita.WideAir.Public :=
fun m bs => do
  let narrow ← (Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes 1 bs).toOption
  let claim ← (Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes narrow).toOption
  let auth ← Cryptix.CertiFRI.P3.Digest64.ofBytes? m.route.program.vkDigest64.toBytes
  let digest ← Cryptix.CertiFRI.P3.Digest64.ofBytes? claim
  pure { key := auth, claim := digest }
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.project?

/--
info: def Ix.Cert.Akita.Wide.statement? : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → Option Cryptix.CertiAkita.WideAir.Public :=
fun m key d => (Ix.Cert.Akita.Wide.original? m key d).bind (Ix.Cert.Akita.Wide.project? m)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.statement?

/--
info: def Ix.Cert.Akita.Wide.outputDigest : ByteArray → ByteArray :=
fun outClaim => (Cryptix.B2M16.root outClaim).toBytes.extract 0 32
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.outputDigest

/--
info: def Ix.Cert.Akita.Wide.requestWith : Cryptix.CertiWHIR.WhirHashOracle →
  Ix.Cert.Akita.Wide.Machine →
    ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Option Cryptix.CertiAkita.WideAir.Obligations :=
fun H m key d ctx pcs air => do
  let x ← Ix.Cert.Akita.Wide.statement? m key d
  Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.requestWith

/--
info: def Ix.Cert.Akita.Wide.requestClaim : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Option Cryptix.CertiAkita.WideAir.Obligations :=
fun m key outClaim ctx pcs air =>
  Ix.Cert.Akita.Wide.requestWith Cryptix.CertiWHIR.blake2bWhirOracle m key (Ix.Cert.Akita.Wide.outputDigest outClaim)
    ctx pcs air
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.requestClaim

/--
info: def Ix.Cert.Akita.Wide.checkOpeningRequest : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Bool :=
fun m key d ctx pcs air =>
  (Ix.Cert.Akita.Wide.requestWith Cryptix.CertiWHIR.blake2bWhirOracle m key d ctx pcs air).isSome
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.checkOpeningRequest

/--
info: structure Ix.Cert.Akita.Wide.Certificate.Input : Type
number of parameters: 0
fields:
  Ix.Cert.Akita.Wide.Certificate.Input.outputDigest : ByteArray
  Ix.Cert.Akita.Wide.Certificate.Input.bytes : Cryptix.CertiAkita.WideBalance.Packet
constructor:
  Ix.Cert.Akita.Wide.Certificate.Input.mk (outputDigest : ByteArray) (bytes : Cryptix.CertiAkita.WideBalance.Packet) :
    Ix.Cert.Akita.Wide.Certificate.Input
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.Certificate.Input

/--
info: def Ix.Cert.Akita.Wide.Certificate.Fault : {W : Type} →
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
    Ix.Cert.Akita.Wide.requestWith H m key d b.ctx b.pcs b.air = some o ∧
      ¬∃ t, Cryptix.CertiAkita.WideBalance.Decoded H x b o t ∧ Cryptix.CertiAkita.WideBalance.Memory policy x o t
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.Certificate.Fault

/--
info: def Ix.Cert.Akita.Wide.Certificate.Bound : Ix.Cert.Akita.Wide.Machine →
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
      Cryptix.CertiFRI.Qrom.measProb (Ix.Cert.Akita.Wide.Certificate.Fault m key d policy x pick)
          (Cryptix.CertiAkita.BlindedHop.Weighted.experiment (Cryptix.CertiAkita.WideBalance.comp x pick) unitary
            initial q 3) ≤
        1 / 65536 * (↑(q + 3) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.Certificate.Bound

/--
info: def Ix.Cert.Akita.Wide.Certificate.Pinned : Ix.Cert.Akita.Wide.Machine →
  ByteArray → ByteArray → Cryptix.CertiAkita.WideAir.Public → Prop :=
fun m key d x =>
  d.size = 32 ∧
    ∃ p a n c,
      Ix.Cert.Akita.Binding.pins? m.route.root = some p ∧
        Ix.Cert.Akita.Binding.checkKey m.route.root p key = true ∧
          Ix.Cert.Akita.Binding.endorsed m.route.program = true ∧
            Ix.Cert.Akita.Wide.allowed? m p = some a ∧
              a.size = 144 ∧
                Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes 1 (Ix.Cert.Akita.Wide.fields a d) = Except.ok n ∧
                  Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes n = Except.ok c ∧
                    Cryptix.CertiFRI.P3.Digest64.ofBytes? m.route.program.vkDigest64.toBytes = some x.key ∧
                      Cryptix.CertiFRI.P3.Digest64.ofBytes? c = some x.claim
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Wide.Certificate.Pinned

/--
info: Ix.Cert.Akita.Wide.original_iff : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key d bs : ByteArray),
  Ix.Cert.Akita.Wide.original? m key d = some bs ↔
    d.size = 32 ∧
      ∃ p a,
        Ix.Cert.Akita.Binding.pins? m.route.root = some p ∧
          Ix.Cert.Akita.Binding.checkKey m.route.root p key = true ∧
            Ix.Cert.Akita.Binding.endorsed m.route.program = true ∧
              Ix.Cert.Akita.Wide.allowed? m p = some a ∧ a.size = 144 ∧ Ix.Cert.Akita.Wide.fields a d = bs
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.original_iff

/--
info: Ix.Cert.Akita.Wide.projected_iff : ∀ (m : Ix.Cert.Akita.Wide.Machine) (bs : ByteArray)
  (x : Cryptix.CertiAkita.WideAir.Public),
  Ix.Cert.Akita.Wide.project? m bs = some x ↔
    ∃ narrow claim,
      Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes 1 bs = Except.ok narrow ∧
        Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes narrow = Except.ok claim ∧
          Cryptix.CertiFRI.P3.Digest64.ofBytes? m.route.program.vkDigest64.toBytes = some x.key ∧
            Cryptix.CertiFRI.P3.Digest64.ofBytes? claim = some x.claim
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.projected_iff

/--
info: Ix.Cert.Akita.Wide.request_iff : ∀ (H : Cryptix.CertiWHIR.WhirHashOracle) (m : Ix.Cert.Akita.Wide.Machine)
  (key d ctx pcs air : ByteArray) (o : Cryptix.CertiAkita.WideAir.Obligations),
  Ix.Cert.Akita.Wide.requestWith H m key d ctx pcs air = some o ↔
    ∃ x,
      Ix.Cert.Akita.Wide.statement? m key d = some x ∧ Cryptix.CertiAkita.WideAir.prepareWith H x ctx pcs air = some o
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.request_iff

/--
info: Ix.Cert.Akita.Wide.checked_iff : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key d ctx pcs air : ByteArray),
  Ix.Cert.Akita.Wide.checkOpeningRequest m key d ctx pcs air = true ↔
    ∃ o x,
      Ix.Cert.Akita.Wide.statement? m key d = some x ∧
        Cryptix.CertiAkita.WideAir.prepareWith Cryptix.CertiWHIR.blake2bWhirOracle x ctx pcs air = some o
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.checked_iff

/--
info: @Ix.Cert.Akita.Wide.Certificate.pinned : ∀ {m : Ix.Cert.Akita.Wide.Machine} {key d : ByteArray}
  {x : Cryptix.CertiAkita.WideAir.Public},
  Ix.Cert.Akita.Wide.statement? m key d = some x → Ix.Cert.Akita.Wide.Certificate.Pinned m key d x
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.Certificate.pinned

/--
info: @Ix.Cert.Akita.Wide.Certificate.bound : ∀ {m : Ix.Cert.Akita.Wide.Machine} {key d : ByteArray}
  {x : Cryptix.CertiAkita.WideAir.Public},
  Ix.Cert.Akita.Wide.statement? m key d = some x → Ix.Cert.Akita.Wide.Certificate.Bound m key d x
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.Certificate.bound

/--
info: Ix.Cert.Akita.Wide.Certificate.request_receipt : ∀ (m : Ix.Cert.Akita.Wide.Machine) (key : ByteArray)
  (i : Ix.Cert.Akita.Wide.Certificate.Input),
  Ix.Cert.Akita.Wide.checkOpeningRequest m key i.outputDigest i.bytes.ctx i.bytes.pcs i.bytes.air = true →
    ∃ x o t,
      Ix.Cert.Akita.Wide.statement? m key i.outputDigest = some x ∧
        Ix.Cert.Akita.Wide.Certificate.Pinned m key i.outputDigest x ∧
          Ix.Cert.Akita.Wide.requestWith Cryptix.CertiWHIR.blake2bWhirOracle m key i.outputDigest i.bytes.ctx
                i.bytes.pcs i.bytes.air =
              some o ∧
            o.shape.valid = true ∧
              Cryptix.CertiAkita.WideAir.context x o.shape = i.bytes.ctx ∧
                Cryptix.CertiAkita.WideAir.readFrame? o.shape i.bytes.ctx i.bytes.pcs = some o.pcs ∧
                  o.air.root0 = o.pcs.root ∧
                    o.air.zWhir.size = o.shape.logN ∧
                      o.air.targets.size = 20 ∧
                        Cryptix.CertiAkita.WideBalance.Decoded Cryptix.CertiWHIR.blake2bWhirOracle x i.bytes o t ∧
                          Ix.Cert.Akita.Wide.Certificate.Bound m key i.outputDigest x
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Wide.Certificate.request_receipt

/--
info: 'Ix.Cert.Akita.Wide.original_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.original_iff

/--
info: 'Ix.Cert.Akita.Wide.projected_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.projected_iff

/--
info: 'Ix.Cert.Akita.Wide.request_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.request_iff

/--
info: 'Ix.Cert.Akita.Wide.checked_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.checked_iff

/--
info: 'Ix.Cert.Akita.Wide.Certificate.pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.Certificate.pinned

/--
info: 'Ix.Cert.Akita.Wide.Certificate.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.Certificate.bound

/--
info: 'Ix.Cert.Akita.Wide.Certificate.request_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Wide.Certificate.request_receipt
