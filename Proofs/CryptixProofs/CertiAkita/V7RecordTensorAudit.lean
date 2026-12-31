import CryptixProofs.CertiAkita.V7RecordTensor

/-! Physical tensor sampling with all counters active. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Recovery.Wide.Keys : Cryptix.CertiAkita.V7.System5 → ℕ → Type :=
fun sys extra => Cryptix.CertiAkita.Qrom.Chain.Address (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) 1279
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Wide.Keys

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Recovery.Wide.Active : Cryptix.CertiAkita.V7.System5 → ℕ → Type :=
fun sys extra => Cryptix.CertiAkita.Qrom.Chain.Oracle (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra) 1279
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Wide.Active

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.label : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) → Cryptix.CertiAkita.V7.Recovery.Wide.Keys sys extra → Cryptix.CertiAkita.V7.Physical.Key :=
fun sys extra x =>
  match x with
  | Sum.inl m => Cryptix.CertiAkita.V7.PrefixChain.parent sys extra m
  | Sum.inr ((fst, d), i) =>
    Cryptix.CertiAkita.V7.Physical.Key.squeeze 6 (Cryptix.CertiBlake2b.P3Bridge.toP3Digest d) (↑i).toUInt64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Wide.label

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.embed : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) → Cryptix.CertiAkita.V7.Recovery.Wide.Keys sys extra ↪ Cryptix.CertiAkita.V7.WireHash.Right sys extra :=
fun sys extra =>
  {
    toFun := fun x =>
      Cryptix.CertiAkita.V7.WireHash.rest (Cryptix.CertiAkita.V7.Profile.capped sys) extra
        (Sum.inr (Cryptix.CertiAkita.V7.Recovery.Wide.label sys extra x))
        (Cryptix.CertiAkita.V7.Recovery.Wide.capacity sys extra x),
    inj' := Cryptix.CertiAkita.V7.Recovery.Wide.embed._proof_1 sys extra }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Wide.embed

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Recovery.Wide.Side : Cryptix.CertiAkita.V7.System5 → ℕ → Type :=
fun sys extra =>
  Cryptix.CertiAkita.Qrom.Restriction.Extra (Cryptix.CertiAkita.V7.Recovery.Wide.embed sys extra) →
    Cryptix.CertiAkita.V7.WireHash.Reply
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Wide.Side

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.seed : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) → Cryptix.CertiAkita.Qrom.Restriction.Extra (Cryptix.CertiAkita.V7.Recovery.Wide.embed sys extra) :=
fun sys extra =>
  let b := Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri;
  have ok := Cryptix.CertiAkita.V7.Recovery.Wide.seed._proof_1 sys extra;
  ⟨Cryptix.CertiAkita.V7.WireHash.rest (Cryptix.CertiAkita.V7.Profile.capped sys) extra
      (Sum.inr (Cryptix.CertiAkita.V7.Physical.initKey b)) ok,
    Cryptix.CertiAkita.V7.Recovery.Wide.seed._proof_2 sys extra ok⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Wide.seed

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.world : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra →
      Cryptix.CertiAkita.V7.Recovery.Wide.Active sys extra →
        Cryptix.CertiAkita.V7.WireHash.Right sys extra → Cryptix.CertiAkita.V7.WireHash.Reply :=
fun sys extra G F => Cryptix.CertiAkita.Qrom.Restriction.merge (Cryptix.CertiAkita.V7.Recovery.Wide.embed sys extra) G F
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Wide.world

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.transcript : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.WireHash.Table →
      Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra →
        Cryptix.CertiAkita.V7.Recovery.Wide.Active sys extra →
          Cryptix.CertiAkita.V7.Physical.Key → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun sys extra outside G F =>
  Cryptix.CertiAkita.V7.WireHash.feed sys extra outside (Cryptix.CertiAkita.V7.Recovery.Wide.world sys extra G F)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Wide.transcript

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.frozen : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.WireHash.Table →
      Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra →
        Cryptix.CertiAkita.V7.Physical.Key → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun sys extra outside G =>
  Cryptix.CertiAkita.V7.Recovery.Wide.transcript sys extra outside G fun x => Cryptix.CertiBlake2b.Digest64.zero
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Wide.frozen

/--
info: def Cryptix.CertiAkita.V7.Recovery.Wide.Witness.check : {sys : Cryptix.CertiAkita.V7.System5} →
  {extra : ℕ} →
    {b : Cryptix.CertiFRI.Stark.BatchBounds} →
      {vk : Cryptix.CertiFRI.P3.Digest64} →
        {outside : Cryptix.CertiAkita.V7.WireHash.Table} →
          {G : Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra} →
            Cryptix.CertiAkita.V7.Recovery.Wide.Witness sys extra b vk outside G →
              Cryptix.CertiAkita.V7.PrefixPrice.Interpret → Cryptix.CertiAkita.V7.RecoverTensor.Row → Prop :=
fun {sys} {extra} {b} {vk} {outside} {G} u policy =>
  Cryptix.CertiAkita.V7.TensorProjection.test (Cryptix.CertiAkita.V7.Profile.schedule sys) u.f
    (Cryptix.CertiAkita.V7.Recovery.Wide.Witness.shape u) (u.com policy)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.Wide.Witness.check

/--
info: def Cryptix.CertiAkita.V7.Recovery.tensorProgram : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 →
        Cryptix.CertiAkita.V7.WireHash.Table →
          Cryptix.CertiAkita.V7.PrefixPrice.Interpret →
            Cryptix.CertiAkita.V7.Recovery.Program sys extra 6 1279
              (Cryptix.CertiAkita.V7.Recovery.Wide.embed sys extra) :=
fun sys extra b vk outside policy =>
  { start := Cryptix.CertiAkita.V7.Recovery.Wide.seed sys extra,
    path := fun G x => Cryptix.CertiAkita.V7.Recovery.Wide.steps sys extra vk outside G x.1 x.2.2,
    copied := Cryptix.CertiAkita.V7.Recovery.tensorProgram._proof_1 sys extra vk outside,
    size := Cryptix.CertiAkita.V7.Recovery.tensorProgram._proof_2 sys extra vk outside,
    mark := fun G ms r => ∃ u, u.log = ms ∧ u.check policy r }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Recovery.tensorProgram

/--
info: Cryptix.CertiAkita.V7.Recovery.Wide.capacity : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (x : Cryptix.CertiAkita.V7.Recovery.Wide.Keys sys extra),
  (Cryptix.CertiAkita.V7.Physical.initialized (Cryptix.CertiAkita.V7.Recovery.Wide.label sys extra x)).2.size ≤
    Cryptix.CertiAkita.V7.WireHash.span sys extra
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Wide.capacity

/--
info: Cryptix.CertiAkita.V7.Recovery.Wide.label_inj : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ),
  Function.Injective (Cryptix.CertiAkita.V7.Recovery.Wide.label sys extra)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Wide.label_inj

/--
info: Cryptix.CertiAkita.V7.Recovery.Wide.on_image : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (G : Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra)
  (F : Cryptix.CertiAkita.V7.Recovery.Wide.Active sys extra) (x : Cryptix.CertiAkita.V7.Recovery.Wide.Keys sys extra),
  Cryptix.CertiAkita.V7.Recovery.Wide.transcript sys extra outside G F
      (Cryptix.CertiAkita.V7.Recovery.Wide.label sys extra x) =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest (F x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Wide.on_image

/--
info: Cryptix.CertiAkita.V7.Recovery.Wide.initial : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (G : Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra)
  (F : Cryptix.CertiAkita.V7.Recovery.Wide.Active sys extra),
  Cryptix.CertiAkita.V7.Recovery.Wide.transcript sys extra outside G F
      (Cryptix.CertiAkita.V7.Physical.initKey (Cryptix.CertiWHIR.Hop3Air.v7BatchSeedBytes 0 sys.fri)) =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest (G (Cryptix.CertiAkita.V7.Recovery.Wide.seed sys extra))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Wide.initial

/--
info: Cryptix.CertiAkita.V7.Recovery.Wide.other : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (G : Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra)
  (F : Cryptix.CertiAkita.V7.Recovery.Wide.Active sys extra) {t : UInt64},
  t ≠ 6 →
    ∀ (d : Cryptix.CertiFRI.P3.Digest64) (i : UInt64),
      Cryptix.CertiAkita.V7.Recovery.Wide.frozen sys extra outside G
          (Cryptix.CertiAkita.V7.Physical.Key.squeeze t d i) =
        Cryptix.CertiAkita.V7.Recovery.Wide.transcript sys extra outside G F
          (Cryptix.CertiAkita.V7.Physical.Key.squeeze t d i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Wide.other

/--
info: Cryptix.CertiAkita.V7.Recovery.Wide.tree_eq : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (T : Cryptix.CertiAkita.V7.PinDraw.World sys extra),
  Cryptix.CertiAkita.V7.PrefixPrice.frozen sys extra outside (Cryptix.CertiAkita.V7.Recovery.Wide.embed sys extra)
      (Cryptix.CertiAkita.Qrom.Restriction.outside (Cryptix.CertiAkita.V7.Recovery.Wide.embed sys extra) T) =
    Cryptix.CertiAkita.V7.PrefixPrice.tree sys extra outside T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Wide.tree_eq

/--
info: @Cryptix.CertiAkita.V7.Recovery.Wide.Witness.rate : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {G : Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra}
  (u : Cryptix.CertiAkita.V7.Recovery.Wide.Witness sys extra b vk outside G)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  Cryptix.CertiFRI.Oracle.FractionLE (u.check policy)
    (Cryptix.CertiAkita.V7.RecoverPrice.tensorRate (Cryptix.CertiAkita.V7.Profile.schedule sys))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Wide.Witness.rate

/--
info: @Cryptix.CertiAkita.V7.Recovery.Wide.Witness.same : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {G : Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra}
  (u : Cryptix.CertiAkita.V7.Recovery.Wide.Witness sys extra b vk outside G)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret)
  (v : Cryptix.CertiAkita.V7.Recovery.Wide.Witness sys extra b vk outside G),
  u.log = v.log → u.check policy = v.check policy
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Wide.Witness.same

/--
info: @Cryptix.CertiAkita.V7.Recovery.Wide.Witness.hit : ∀ {sys : Cryptix.CertiAkita.V7.System5} {extra : ℕ}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {vk : Cryptix.CertiFRI.P3.Digest64}
  {outside : Cryptix.CertiAkita.V7.WireHash.Table} {G : Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra}
  (u : Cryptix.CertiAkita.V7.Recovery.Wide.Witness sys extra b vk outside G)
  (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  Cryptix.CertiAkita.V7.PcsPart.located u.f (u.com policy) (Cryptix.CertiAkita.V7.Profile.schedule sys).physicalTheta
      Cryptix.CertiAkita.V7.PcsPart.Site.tensor →
    u.check policy fun i => u.F (Sum.inr (((), u.F (Sum.inl u.x6)), i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.Wide.Witness.hit

/--
info: Cryptix.CertiAkita.V7.Recovery.tensor_rare : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret)
  (G : Cryptix.CertiAkita.V7.Recovery.Wide.Side sys extra)
  (ms : List (Cryptix.CertiAkita.V7.PrefixChain.Parent sys extra)),
  Cryptix.CertiFRI.Oracle.FractionLE
    ((Cryptix.CertiAkita.V7.Recovery.tensorProgram sys extra b vk outside policy).mark G ms)
    (Cryptix.CertiAkita.V7.RecoverPrice.tensorRate (Cryptix.CertiAkita.V7.Profile.schedule sys))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.tensor_rare

/--
info: Cryptix.CertiAkita.V7.Recovery.tensor_raw : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) {W : Type}
  (read : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    ∀ [inst : Fintype W]
      (M :
        Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
          Cryptix.CertiAkita.V7.WireHash.Reply W)
      (Q : ℕ),
      Cryptix.CertiAkita.Qrom.probability M Cryptix.CertiAkita.Qrom.xor Q
          (Cryptix.CertiAkita.V7.PcsPart.part sys extra b vk outside policy read
            Cryptix.CertiAkita.V7.PcsPart.Site.tensor) ≤
        Cryptix.CertiAkita.Qrom.Chain.price Q 7
          (Cryptix.CertiAkita.V7.RecoverPrice.tensorRate (Cryptix.CertiAkita.V7.Profile.schedule sys))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.tensor_raw

/--
info: Cryptix.CertiAkita.V7.Recovery.tensor : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  Cryptix.CertiAkita.V7.Recovery.Conditions sys extra b →
    ∀ {Q N : ℕ},
      Q + 101 ≤ N →
        N ≤ 2 ^ 64 →
          Cryptix.CertiAkita.V7.PcsPart.Limit sys extra b vk outside policy Q Cryptix.CertiAkita.V7.PcsPart.Site.tensor
            (83 / 256 * Cryptix.CertiAkita.V7.WireHash.share N)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Recovery.tensor

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Wide.capacity

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.label_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Wide.label_inj

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.on_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Wide.on_image

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Wide.initial

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Wide.other

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.tree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Wide.tree_eq

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Wide.Witness.rate

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Wide.Witness.same

/--
info: 'Cryptix.CertiAkita.V7.Recovery.Wide.Witness.hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.Wide.Witness.hit

/--
info: 'Cryptix.CertiAkita.V7.Recovery.tensor_rare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.tensor_rare

/--
info: 'Cryptix.CertiAkita.V7.Recovery.tensor_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.tensor_raw

/--
info: 'Cryptix.CertiAkita.V7.Recovery.tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Recovery.tensor
