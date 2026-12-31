import CryptixProofs.CertiAkita.V7WireHybrid

/-! Typed challenger and shared physical hash labels. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.WireHash.label : Cryptix.CertiAkita.V7.WireHash.Key → Cryptix.CertiAkita.V7.WireHash.Label :=
fun x =>
  match x with
  | Sum.inl k =>
    (Cryptix.CertiFRI.P3.Blake2b.initState512 Cryptix.CertiAkita.OuterAir.Paired.Public.freshDomain,
      Cryptix.CertiAkita.OuterAir.Paired.Family.serialize k)
  | Sum.inr (Sum.inl k) => ((Cryptix.CertiAkita.V7.Merkle.domain k).initState, Cryptix.CertiAkita.V7.Merkle.payload k)
  | Sum.inr (Sum.inr k) => Cryptix.CertiAkita.V7.Physical.initialized k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.label

/--
info: def Cryptix.CertiAkita.V7.WireHash.concrete : Cryptix.CertiAkita.V7.WireHash.Label →
  Cryptix.CertiAkita.V7.WireHash.Reply :=
fun v => Cryptix.CertiBlake2b.P3Bridge.ofP3Digest (Cryptix.CertiFRI.P3.Blake2b.hashWithInit v.1 v.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.concrete

/--
info: def Cryptix.CertiAkita.V7.WireHash.publicPart : Cryptix.CertiAkita.V7.WireHash.Table →
  Cryptix.CertiAkita.OuterAir.Paired.Public.Hash :=
fun H a => H (Cryptix.CertiAkita.V7.WireHash.label (Sum.inl a))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.publicPart

/--
info: def Cryptix.CertiAkita.V7.WireHash.merklePart : Cryptix.CertiAkita.V7.WireHash.Table →
  Cryptix.CertiAkita.V7.Merkle.Query → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun H q => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H (Cryptix.CertiAkita.V7.WireHash.label (Sum.inr (Sum.inl q))))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.merklePart

/--
info: def Cryptix.CertiAkita.V7.WireHash.transcriptPart : Cryptix.CertiAkita.V7.WireHash.Table →
  Cryptix.CertiAkita.V7.Physical.Key → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun H k => Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H (Cryptix.CertiAkita.V7.WireHash.label (Sum.inr (Sum.inr k))))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.transcriptPart

/--
info: @[reducible] def Cryptix.CertiAkita.V7.WireHash.Box : ℕ → Type :=
fun cap => { a // a.2.size ≤ cap }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.Box

/--
info: def Cryptix.CertiAkita.V7.WireHash.code : (cap : ℕ) →
  Cryptix.CertiAkita.V7.WireHash.Box cap →
    Cryptix.CertiFRI.P3.Digest64 × Cryptix.CertiAkita.Meter.Word (Nat.clog 2 (cap + 1) + cap * 8) :=
fun cap v => ((↑v).1, Cryptix.CertiAkita.V7.Index.string cap (↑v).2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.code

/--
info: def Cryptix.CertiAkita.V7.WireHash.extend : {cap : ℕ} →
  Cryptix.CertiAkita.V7.WireHash.Table →
    (Cryptix.CertiAkita.V7.WireHash.Box cap → Cryptix.CertiAkita.V7.WireHash.Reply) →
      Cryptix.CertiAkita.V7.WireHash.Label → Cryptix.CertiAkita.V7.WireHash.Reply :=
fun {cap} outside H v => if h : v.2.size ≤ cap then H ⟨v, h⟩ else outside v
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.extend

/--
info: def Cryptix.CertiAkita.V7.WireHash.limit : Cryptix.CertiAkita.V7.System5 → ℕ → ℕ :=
fun sys extra => max 18037 (max (Cryptix.CertiAkita.V7.Index.rowCap (Cryptix.CertiAkita.V7.Sponge.rows sys)) extra)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.limit

/--
info: def Cryptix.CertiAkita.V7.WireHash.outer : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.Domain ↪
      Cryptix.CertiAkita.V7.WireHash.Box (Cryptix.CertiAkita.V7.WireHash.limit sys extra) :=
fun sys extra =>
  {
    toFun := fun x =>
      ⟨Cryptix.CertiAkita.V7.WireHash.label (Sum.inl x), Cryptix.CertiAkita.V7.WireHash.outer_size sys extra x⟩,
    inj' := Cryptix.CertiAkita.V7.WireHash.outer._proof_1 sys extra }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.outer

/--
info: def Cryptix.CertiAkita.V7.WireHash.select : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiAkita.V7.Combined.Domain sys b → Option Cryptix.CertiAkita.V7.WireHash.Key :=
fun sys b x =>
  match x with
  | Sum.inl a => some (Sum.inl a)
  | Sum.inr (⟨Cryptix.CertiFRI.Oracle.SpongeQuery.other q, property⟩, j) =>
    if j = 0 then some (Sum.inr (Sum.inl q)) else none
  | Sum.inr (⟨Cryptix.CertiFRI.Oracle.SpongeQuery.chal i prev m, property⟩, snd) => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.select

/--
info: @[reducible] def Cryptix.CertiAkita.V7.WireHash.Space : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.Stark.BatchBounds → ℕ → Type :=
fun sys b extra => Cryptix.CertiAkita.V7.WireHash.PhysicalBox sys extra ⊕ Cryptix.CertiAkita.V7.Combined.Domain sys b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.Space

/--
info: def Cryptix.CertiAkita.V7.WireHash.route : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (extra : ℕ) → Cryptix.CertiAkita.V7.Combined.Domain sys b → Cryptix.CertiAkita.V7.WireHash.Space sys b extra :=
fun sys b extra x =>
  match h : Cryptix.CertiAkita.V7.WireHash.select sys b x with
  | none => Sum.inr x
  | some k => Sum.inl ⟨Cryptix.CertiAkita.V7.WireHash.label k, Cryptix.CertiAkita.V7.WireHash.fits sys b extra h⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.route

/--
info: def Cryptix.CertiAkita.V7.WireHash.pulled : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (extra : ℕ) →
      (Cryptix.CertiAkita.V7.WireHash.Space sys b extra → Cryptix.CertiAkita.V7.WireHash.Reply) →
        Cryptix.CertiAkita.V7.Combined.Domain sys b → Cryptix.CertiAkita.V7.WireHash.Reply :=
fun sys b extra H => H ∘ ⇑(Cryptix.CertiAkita.V7.WireHash.embedding sys b extra)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.pulled

/--
info: @[reducible] def Cryptix.CertiAkita.V7.WireHash.samples : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (extra : ℕ) →
      (Cryptix.CertiAkita.V7.Sponge.X (Cryptix.CertiAkita.V7.Profile.capped sys) b → ℕ) →
        (Cryptix.CertiAkita.V7.WireHash.Space sys b extra → Cryptix.CertiAkita.V7.WireHash.Reply) →
          (q :
              Cryptix.CertiFRI.Oracle.SpongeQuery
                (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
                  Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64)
                Cryptix.CertiFRI.P3.Digest64
                (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)) →
            Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
              Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model 32
              ((Cryptix.CertiAkita.V7.Profile.capped sys).fri.numQueries + 1) 32 q :=
fun sys b extra counts H =>
  Cryptix.CertiAkita.V7Duplex.Pack.source counts
    (Cryptix.CertiBlake2b.P3Bridge.toP3Digest ∘ Cryptix.CertiAkita.V7.WireHash.pulled sys b extra H ∘ Sum.inr)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.samples

/--
info: def Cryptix.CertiAkita.V7.WireHash.mixed : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (extra : ℕ) →
      (Cryptix.CertiAkita.V7.Sponge.X (Cryptix.CertiAkita.V7.Profile.capped sys) b → ℕ) →
        Cryptix.CertiAkita.V7.WireHash.Table →
          (Cryptix.CertiAkita.V7.WireHash.Space sys b extra → Cryptix.CertiAkita.V7.WireHash.Reply) →
            Cryptix.CertiAkita.V7.WireHash.Oracle (Cryptix.CertiAkita.V7.Profile.capped sys) :=
fun sys b extra counts outside H x =>
  match x with
  | Cryptix.CertiFRI.Oracle.SpongeQuery.chal i d m =>
    Cryptix.CertiAkita.V7.WireHash.samples sys b extra counts H (Cryptix.CertiFRI.Oracle.SpongeQuery.chal i d m)
  | Cryptix.CertiFRI.Oracle.SpongeQuery.other q =>
    Cryptix.CertiAkita.V7.WireHash.merklePart (Cryptix.CertiAkita.V7.WireHash.bytes sys b extra outside H) q
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.mixed

/--
info: def Cryptix.CertiAkita.V7.WireHash.staged : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (extra : ℕ) →
      (Cryptix.CertiAkita.V7.Sponge.X (Cryptix.CertiAkita.V7.Profile.capped sys) b → ℕ) →
        Cryptix.CertiAkita.V7.WireHash.Table →
          (Cryptix.CertiAkita.V7.WireHash.Space sys b extra → Cryptix.CertiAkita.V7.WireHash.Reply) →
            Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7.Sponge.Attempt → Bool :=
fun sys b extra counts outside H init a =>
  Cryptix.CertiFRI.Stark.verifyBatchPinned true
    (Cryptix.CertiFRI.P3.prunedMmcs
      (Cryptix.CertiFRI.Exec.inputHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel
        (Cryptix.CertiAkita.V7.WireHash.trees (Cryptix.CertiAkita.V7.WireHash.bytes sys b extra outside H))))
    (Cryptix.CertiFRI.P3.prunedMmcs
      (Cryptix.CertiFRI.Exec.friHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel
        (Cryptix.CertiAkita.V7.WireHash.trees (Cryptix.CertiAkita.V7.WireHash.bytes sys b extra outside H))))
    (Cryptix.CertiFRI.Exec.Stark.uChallengerTensor
      (Cryptix.CertiFRI.Exec.Stark.spongeToFS init (Cryptix.CertiAkita.V7.WireHash.mixed sys b extra counts outside H))
      Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel)
    Cryptix.CertiFRI.Exec.Stark.UStateTensor.init (Cryptix.CertiAkita.V7.Profile.capped sys) a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.staged

/--
info: def Cryptix.CertiAkita.V7.WireHash.trees : Cryptix.CertiAkita.V7.WireHash.Table →
  Cryptix.CertiFRI.MerkleHasher Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64 :=
fun H =>
  { hashRows := fun xs => Cryptix.CertiAkita.V7.WireHash.merklePart H (Cryptix.CertiFRI.Oracle.HashQuery.rows xs),
    compress := fun a b => Cryptix.CertiAkita.V7.WireHash.merklePart H (Cryptix.CertiFRI.Oracle.HashQuery.node a b) }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.trees

/--
info: def Cryptix.CertiAkita.V7.WireHash.execute : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7.Sponge.Attempt → Cryptix.CertiAkita.V7.WireHash.Table → Bool :=
fun sys vk pb H =>
  Cryptix.CertiFRI.Stark.verifyBatchPinned true
    (Cryptix.CertiFRI.P3.prunedMmcs
      (Cryptix.CertiFRI.Exec.inputHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel
        (Cryptix.CertiAkita.V7.WireHash.trees H)))
    (Cryptix.CertiFRI.P3.prunedMmcs
      (Cryptix.CertiFRI.Exec.friHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel
        (Cryptix.CertiAkita.V7.WireHash.trees H)))
    (Cryptix.CertiAkita.V7.Physical.challenger (Cryptix.CertiAkita.V7.WireHash.transcriptPart H))
    (Cryptix.CertiAkita.V7.Physical.start (Cryptix.CertiAkita.V7.WireHash.transcriptPart H) sys vk) sys pb
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.execute

/--
info: Cryptix.CertiAkita.V7.WireHash.apart : ∀ (q : Cryptix.CertiAkita.V7.Merkle.Query)
  (t : Cryptix.CertiAkita.V7.Physical.Key),
  (Cryptix.CertiAkita.V7.Merkle.domain q).initState ≠ (Cryptix.CertiAkita.V7.Physical.domain t).initState
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.apart

/--
info: Cryptix.CertiAkita.V7.WireHash.apart_merkle : ∀ (q : Cryptix.CertiAkita.V7.Merkle.Query),
  Cryptix.CertiFRI.P3.Blake2b.initState512 Cryptix.CertiAkita.OuterAir.Paired.Public.freshDomain ≠
    (Cryptix.CertiAkita.V7.Merkle.domain q).initState
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.apart_merkle

/--
info: Cryptix.CertiAkita.V7.WireHash.apart_transcript : ∀ (k : Cryptix.CertiAkita.V7.Physical.Key),
  Cryptix.CertiFRI.P3.Blake2b.initState512 Cryptix.CertiAkita.OuterAir.Paired.Public.freshDomain ≠
    (Cryptix.CertiAkita.V7.Physical.domain k).initState
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.apart_transcript

/--
info: Cryptix.CertiAkita.V7.WireHash.injective : Function.Injective Cryptix.CertiAkita.V7.WireHash.label
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.injective

/--
info: Cryptix.CertiAkita.V7.WireHash.public_eq : Cryptix.CertiAkita.V7.WireHash.publicPart
    Cryptix.CertiAkita.V7.WireHash.concrete =
  Cryptix.CertiAkita.OuterAir.Paired.Family.concrete
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.public_eq

/--
info: Cryptix.CertiAkita.V7.WireHash.merkle_eq : Cryptix.CertiAkita.V7.WireHash.merklePart
    Cryptix.CertiAkita.V7.WireHash.concrete =
  Cryptix.CertiAkita.V7.Merkle.physical
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.merkle_eq

/--
info: Cryptix.CertiAkita.V7.WireHash.transcript_eq : Cryptix.CertiAkita.V7.WireHash.transcriptPart
    Cryptix.CertiAkita.V7.WireHash.concrete =
  Cryptix.CertiAkita.V7.Physical.concrete
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.transcript_eq

/--
info: Cryptix.CertiAkita.V7.WireHash.hash_certi : ∀ (x : Cryptix.CertiAkita.V7.WireHash.Label),
  Cryptix.CertiAkita.V7.WireHash.concrete x =
    Cryptix.CertiBlake2b.hashWithInit (Cryptix.CertiBlake2b.P3Bridge.ofP3Digest x.1) x.2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.hash_certi

/--
info: Cryptix.CertiAkita.V7.WireHash.code_injective : ∀ (cap : ℕ),
  Function.Injective (Cryptix.CertiAkita.V7.WireHash.code cap)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.code_injective

/--
info: @Cryptix.CertiAkita.V7.WireHash.extend_at : ∀ {cap : ℕ} (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (H : Cryptix.CertiAkita.V7.WireHash.Box cap → Cryptix.CertiAkita.V7.WireHash.Reply)
  (v : Cryptix.CertiAkita.V7.WireHash.Box cap), Cryptix.CertiAkita.V7.WireHash.extend outside H ↑v = H v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.extend_at

/--
info: Cryptix.CertiAkita.V7.WireHash.extend_concrete : ∀ (cap : ℕ),
  (Cryptix.CertiAkita.V7.WireHash.extend Cryptix.CertiAkita.V7.WireHash.concrete fun v =>
      Cryptix.CertiAkita.V7.WireHash.concrete ↑v) =
    Cryptix.CertiAkita.V7.WireHash.concrete
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.extend_concrete

/--
info: Cryptix.CertiAkita.V7.WireHash.enough : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ),
  18037 ≤ Cryptix.CertiAkita.V7.WireHash.limit sys extra
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.enough

/--
info: Cryptix.CertiAkita.V7.WireHash.outer_size : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (x : Cryptix.CertiAkita.OuterAir.Paired.Public.Domain),
  (Cryptix.CertiAkita.V7.WireHash.label (Sum.inl x)).2.size ≤ Cryptix.CertiAkita.V7.WireHash.limit sys extra
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.outer_size

/--
info: Cryptix.CertiAkita.V7.WireHash.squeeze_size : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ) (r : UInt64)
  (s : Cryptix.CertiFRI.P3.Digest64) (i : UInt64),
  (Cryptix.CertiAkita.V7.WireHash.label (Sum.inr (Sum.inr (Cryptix.CertiAkita.V7.Physical.Key.squeeze r s i)))).2.size ≤
    Cryptix.CertiAkita.V7.WireHash.limit sys extra
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.squeeze_size

/--
info: Cryptix.CertiAkita.V7.WireHash.absorb_size : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ) (r : UInt64)
  (d : Cryptix.CertiFRI.P3.Digest64) (bytes : ByteArray),
  (Cryptix.CertiAkita.V7.WireHash.label
            (Sum.inr (Sum.inr (Cryptix.CertiAkita.V7.Physical.Key.absorb r d bytes)))).2.size ≤
      Cryptix.CertiAkita.V7.WireHash.limit sys extra ↔
    72 + bytes.size ≤ Cryptix.CertiAkita.V7.WireHash.limit sys extra
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.absorb_size

/--
info: Cryptix.CertiAkita.V7.WireHash.tree_size : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (q : Cryptix.CertiAkita.V7.Merkle.Query),
  (match q with
    | Cryptix.CertiFRI.Oracle.HashQuery.rows xs => xs.size ≤ Cryptix.CertiAkita.V7.Sponge.rows sys
    | Cryptix.CertiFRI.Oracle.HashQuery.node a b => True) →
    (Cryptix.CertiAkita.V7.WireHash.label (Sum.inr (Sum.inl q))).2.size ≤ Cryptix.CertiAkita.V7.WireHash.limit sys extra
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.tree_size

/--
info: Cryptix.CertiAkita.V7.WireHash.outside_independent : ∀ (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (H :
    Cryptix.CertiAkita.V7.WireHash.Box (Cryptix.CertiAkita.V7.WireHash.limit sys extra) →
      Cryptix.CertiAkita.V7.WireHash.Reply),
  Cryptix.CertiAkita.V7.WireHash.publicPart (Cryptix.CertiAkita.V7.WireHash.extend outside H) =
    H ∘ ⇑(Cryptix.CertiAkita.V7.WireHash.outer sys extra)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.outside_independent

/--
info: Cryptix.CertiAkita.V7.WireHash.outer_iff : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (x : Cryptix.CertiAkita.V7.Combined.Domain sys b)
  (a : Cryptix.CertiAkita.OuterAir.Paired.Public.Domain),
  Cryptix.CertiAkita.V7.WireHash.select sys b x = some (Sum.inl a) ↔ x = Sum.inl a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.outer_iff

/--
info: Cryptix.CertiAkita.V7.WireHash.tree_iff : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (x : Cryptix.CertiAkita.V7.Combined.Domain sys b)
  (q : Cryptix.CertiAkita.V7.Merkle.Query),
  Cryptix.CertiAkita.V7.WireHash.select sys b x = some (Sum.inr (Sum.inl q)) ↔
    ∃ (h :
      Cryptix.CertiFRI.Qrom.InSpongeQueryBound (Cryptix.CertiAkita.V7.Sponge.steps b)
        (Cryptix.CertiAkita.V7.Sponge.chunks (Cryptix.CertiAkita.V7.Profile.capped sys) b)
        (Cryptix.CertiAkita.V7.Sponge.rows (Cryptix.CertiAkita.V7.Profile.capped sys))
        (Cryptix.CertiFRI.Oracle.SpongeQuery.other q)),
      x = Sum.inr (⟨Cryptix.CertiFRI.Oracle.SpongeQuery.other q, h⟩, 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.tree_iff

/--
info: Cryptix.CertiAkita.V7.WireHash.no_transcript : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (x : Cryptix.CertiAkita.V7.Combined.Domain sys b)
  (k : Cryptix.CertiAkita.V7.Physical.Key), Cryptix.CertiAkita.V7.WireHash.select sys b x ≠ some (Sum.inr (Sum.inr k))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.no_transcript

/--
info: Cryptix.CertiAkita.V7.WireHash.unique : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  {x y : Cryptix.CertiAkita.V7.Combined.Domain sys b} {k : Cryptix.CertiAkita.V7.WireHash.Key},
  Cryptix.CertiAkita.V7.WireHash.select sys b x = some k →
    Cryptix.CertiAkita.V7.WireHash.select sys b y = some k → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.unique

/--
info: Cryptix.CertiAkita.V7.WireHash.fits : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (extra : ℕ) {x : Cryptix.CertiAkita.V7.Combined.Domain sys b} {k : Cryptix.CertiAkita.V7.WireHash.Key},
  Cryptix.CertiAkita.V7.WireHash.select sys b x = some k →
    (Cryptix.CertiAkita.V7.WireHash.label k).2.size ≤
      Cryptix.CertiAkita.V7.WireHash.limit (Cryptix.CertiAkita.V7.Profile.capped sys) extra
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.fits

/--
info: Cryptix.CertiAkita.V7.WireHash.route_injective : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (extra : ℕ),
  Function.Injective (Cryptix.CertiAkita.V7.WireHash.route sys b extra)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.route_injective

/--
info: Cryptix.CertiAkita.V7.WireHash.on_public : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (extra : ℕ) (x : Cryptix.CertiAkita.OuterAir.Paired.Public.Domain),
  (Cryptix.CertiAkita.V7.WireHash.embedding sys b extra) (Sum.inl x) =
    Sum.inl ((Cryptix.CertiAkita.V7.WireHash.outer (Cryptix.CertiAkita.V7.Profile.capped sys) extra) x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.on_public

/--
info: Cryptix.CertiAkita.V7.WireHash.on_challenge : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (extra i : ℕ) (d : Cryptix.CertiFRI.P3.Digest64)
  (m :
    Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
      Cryptix.CertiFRI.P3.Digest64)
  (h :
    Cryptix.CertiFRI.Qrom.InSpongeQueryBound (Cryptix.CertiAkita.V7.Sponge.steps b)
      (Cryptix.CertiAkita.V7.Sponge.chunks (Cryptix.CertiAkita.V7.Profile.capped sys) b)
      (Cryptix.CertiAkita.V7.Sponge.rows (Cryptix.CertiAkita.V7.Profile.capped sys))
      (Cryptix.CertiFRI.Oracle.SpongeQuery.chal i d m))
  (j : Fin (Cryptix.CertiAkita.V7.Pool.length (Cryptix.CertiAkita.V7.Profile.capped sys).fri)),
  (Cryptix.CertiAkita.V7.WireHash.embedding sys b extra)
      (Sum.inr (⟨Cryptix.CertiFRI.Oracle.SpongeQuery.chal i d m, h⟩, j)) =
    Sum.inr (Sum.inr (⟨Cryptix.CertiFRI.Oracle.SpongeQuery.chal i d m, h⟩, j))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.on_challenge

/--
info: Cryptix.CertiAkita.V7.WireHash.actual_trees : Cryptix.CertiAkita.V7.WireHash.trees
    Cryptix.CertiAkita.V7.WireHash.concrete =
  Cryptix.CertiAkita.V7.Merkle.hasher
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.actual_trees

/--
info: Cryptix.CertiAkita.V7.WireHash.row_base : ∀ (H : Cryptix.CertiAkita.V7.WireHash.Table)
  (xs : Array Cryptix.CertiFRI.P3.Goldilocks),
  (Cryptix.CertiFRI.Exec.inputHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel
          (Cryptix.CertiAkita.V7.WireHash.trees H)).hashRows
      xs =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (H (Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7MerkleLeaf.initState, Cryptix.Merkle.Blake2b8Way.baseRowBytes xs))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.row_base

/--
info: Cryptix.CertiAkita.V7.WireHash.row_ext : ∀ (H : Cryptix.CertiAkita.V7.WireHash.Table)
  (xs : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  (Cryptix.CertiFRI.Exec.friHasher Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel.toFieldModel
          (Cryptix.CertiAkita.V7.WireHash.trees H)).hashRows
      xs =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (H (Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7MerkleLeaf.initState, Cryptix.Merkle.Blake2b8Way.ext5RowBytes xs))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.row_ext

/--
info: Cryptix.CertiAkita.V7.WireHash.node : ∀ (H : Cryptix.CertiAkita.V7.WireHash.Table) (l r : Cryptix.CertiFRI.P3.Digest64),
  (Cryptix.CertiAkita.V7.WireHash.trees H).compress l r =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest
      (H (Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7MerkleCompress.initState, l.toBytes ++ r.toBytes))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.node

/--
info: Cryptix.CertiAkita.V7.WireHash.execute_concrete : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (vk : Cryptix.CertiFRI.P3.Digest64) (pb : Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.WireHash.execute sys vk pb Cryptix.CertiAkita.V7.WireHash.concrete =
    Cryptix.CertiFRI.Stark.verifyBatchPinned true Cryptix.Merkle.Blake2b8Way.v7InputMmcs
      Cryptix.Merkle.Blake2b8Way.v7FriMmcs Cryptix.CertiWHIR.Hop3Air.v7BatchChallenger
      (Cryptix.CertiAkita.V7Duplex.start sys vk) sys pb
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.execute_concrete

/--
info: Cryptix.CertiAkita.V7.WireHash.transfer : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  (a : Cryptix.CertiAkita.V7.Sponge.Attempt) (f g : Cryptix.CertiAkita.V7.WireHash.Oracle sys),
  (∀
      (q :
        Cryptix.CertiFRI.Oracle.SpongeQuery
          (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
            Cryptix.CertiFRI.P3.Digest64)
          Cryptix.CertiFRI.P3.Digest64
          (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)),
      (Cryptix.CertiAkita.V7.Sponge.encode sys b q).isSome = true → f q = g q) →
    0 < sys.fri.maxLogArity →
      Cryptix.CertiFRI.Stark.System.FixedOk sys →
        (∀ c ∈ sys.circuits.toList, 0 < c.mainWidth) →
          Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned sys b.toBounds a →
            Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init
                  Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys true f a =
                true →
              Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init
                  Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel sys true g a =
                true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.transfer

/--
info: Cryptix.CertiAkita.V7.WireHash.public_pulled : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (H : Cryptix.CertiAkita.V7.WireHash.Space sys b extra → Cryptix.CertiAkita.V7.WireHash.Reply),
  Cryptix.CertiAkita.V7.WireHash.publicPart (Cryptix.CertiAkita.V7.WireHash.bytes sys b extra outside H) =
    Cryptix.CertiAkita.V7.WireHash.pulled sys b extra H ∘ Sum.inl
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.public_pulled

/--
info: Cryptix.CertiAkita.V7.WireHash.tree_label : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (H : Cryptix.CertiAkita.V7.WireHash.Space sys b extra → Cryptix.CertiAkita.V7.WireHash.Reply)
  (q : Cryptix.CertiAkita.V7.Merkle.Query)
  (hq :
    Cryptix.CertiFRI.Qrom.InSpongeQueryBound (Cryptix.CertiAkita.V7.Sponge.steps b)
      (Cryptix.CertiAkita.V7.Sponge.chunks (Cryptix.CertiAkita.V7.Profile.capped sys) b)
      (Cryptix.CertiAkita.V7.Sponge.rows (Cryptix.CertiAkita.V7.Profile.capped sys))
      (Cryptix.CertiFRI.Oracle.SpongeQuery.other q)),
  H
      ((Cryptix.CertiAkita.V7.WireHash.embedding sys b extra)
        (Sum.inr (⟨Cryptix.CertiFRI.Oracle.SpongeQuery.other q, hq⟩, 0))) =
    Cryptix.CertiAkita.V7.WireHash.bytes sys b extra outside H
      (Cryptix.CertiAkita.V7.WireHash.label (Sum.inr (Sum.inl q)))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.tree_label

/--
info: Cryptix.CertiAkita.V7.WireHash.agrees : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (extra : ℕ) (counts : Cryptix.CertiAkita.V7.Sponge.X (Cryptix.CertiAkita.V7.Profile.capped sys) b → ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (H : Cryptix.CertiAkita.V7.WireHash.Space sys b extra → Cryptix.CertiAkita.V7.WireHash.Reply)
  (q :
    Cryptix.CertiFRI.Oracle.SpongeQuery
      (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
        Cryptix.CertiFRI.P3.Digest64)
      Cryptix.CertiFRI.P3.Digest64
      (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)),
  (Cryptix.CertiAkita.V7.Sponge.encode (Cryptix.CertiAkita.V7.Profile.capped sys) b q).isSome = true →
    Cryptix.CertiAkita.V7.WireHash.samples sys b extra counts H q =
      Cryptix.CertiAkita.V7.WireHash.mixed sys b extra counts outside H q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.agrees

/--
info: Cryptix.CertiAkita.V7.WireHash.staged_eq : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (extra : ℕ)
  (counts : Cryptix.CertiAkita.V7.Sponge.X (Cryptix.CertiAkita.V7.Profile.capped sys) b → ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (H : Cryptix.CertiAkita.V7.WireHash.Space sys b extra → Cryptix.CertiAkita.V7.WireHash.Reply)
  (init : Cryptix.CertiFRI.P3.Digest64) (a : Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.WireHash.staged sys b extra counts outside H init a =
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
      (Cryptix.CertiAkita.V7.Profile.capped sys) true
      (Cryptix.CertiAkita.V7.WireHash.mixed sys b extra counts outside H) a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.staged_eq

/--
info: Cryptix.CertiAkita.V7.WireHash.staged_iff : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (extra : ℕ)
  (counts : Cryptix.CertiAkita.V7.Sponge.X (Cryptix.CertiAkita.V7.Profile.capped sys) b → ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (H : Cryptix.CertiAkita.V7.WireHash.Space sys b extra → Cryptix.CertiAkita.V7.WireHash.Reply)
  (init : Cryptix.CertiFRI.P3.Digest64) (a : Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      Cryptix.CertiAkita.V7.Profile.covered sys b a = true →
        (Cryptix.CertiAkita.V7.WireHash.staged sys b extra counts outside H init a = true ↔
          Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
              (Cryptix.CertiAkita.V7.Profile.capped sys) true
              (Cryptix.CertiAkita.V7.WireHash.samples sys b extra counts H) a =
            true)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.staged_iff

/--
info: 'Cryptix.CertiAkita.V7.WireHash.apart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.apart

/--
info: 'Cryptix.CertiAkita.V7.WireHash.apart_merkle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.apart_merkle

/--
info: 'Cryptix.CertiAkita.V7.WireHash.apart_transcript' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.apart_transcript

/--
info: 'Cryptix.CertiAkita.V7.WireHash.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.injective

/--
info: 'Cryptix.CertiAkita.V7.WireHash.public_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.public_eq

/--
info: 'Cryptix.CertiAkita.V7.WireHash.merkle_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.merkle_eq

/--
info: 'Cryptix.CertiAkita.V7.WireHash.transcript_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.transcript_eq

/--
info: 'Cryptix.CertiAkita.V7.WireHash.hash_certi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.hash_certi

/--
info: 'Cryptix.CertiAkita.V7.WireHash.code_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.code_injective

/--
info: 'Cryptix.CertiAkita.V7.WireHash.extend_at' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.extend_at

/--
info: 'Cryptix.CertiAkita.V7.WireHash.extend_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.extend_concrete

/--
info: 'Cryptix.CertiAkita.V7.WireHash.enough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.enough

/--
info: 'Cryptix.CertiAkita.V7.WireHash.outer_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.outer_size

/--
info: 'Cryptix.CertiAkita.V7.WireHash.squeeze_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.squeeze_size

/--
info: 'Cryptix.CertiAkita.V7.WireHash.absorb_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.absorb_size

/--
info: 'Cryptix.CertiAkita.V7.WireHash.tree_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.tree_size

/--
info: 'Cryptix.CertiAkita.V7.WireHash.outside_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.outside_independent

/--
info: 'Cryptix.CertiAkita.V7.WireHash.outer_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.outer_iff

/--
info: 'Cryptix.CertiAkita.V7.WireHash.tree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.tree_iff

/--
info: 'Cryptix.CertiAkita.V7.WireHash.no_transcript' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.no_transcript

/--
info: 'Cryptix.CertiAkita.V7.WireHash.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.unique

/--
info: 'Cryptix.CertiAkita.V7.WireHash.fits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.fits

/--
info: 'Cryptix.CertiAkita.V7.WireHash.route_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.route_injective

/--
info: 'Cryptix.CertiAkita.V7.WireHash.on_public' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.on_public

/--
info: 'Cryptix.CertiAkita.V7.WireHash.on_challenge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.on_challenge

/--
info: 'Cryptix.CertiAkita.V7.WireHash.actual_trees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.actual_trees

/--
info: 'Cryptix.CertiAkita.V7.WireHash.row_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.row_base

/--
info: 'Cryptix.CertiAkita.V7.WireHash.row_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.row_ext

/--
info: 'Cryptix.CertiAkita.V7.WireHash.node' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.node

/--
info: 'Cryptix.CertiAkita.V7.WireHash.execute_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.execute_concrete

/--
info: 'Cryptix.CertiAkita.V7.WireHash.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.transfer

/--
info: 'Cryptix.CertiAkita.V7.WireHash.public_pulled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.public_pulled

/--
info: 'Cryptix.CertiAkita.V7.WireHash.tree_label' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.tree_label

/--
info: 'Cryptix.CertiAkita.V7.WireHash.agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.agrees

/--
info: 'Cryptix.CertiAkita.V7.WireHash.staged_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.staged_eq

/--
info: 'Cryptix.CertiAkita.V7.WireHash.staged_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.staged_iff
