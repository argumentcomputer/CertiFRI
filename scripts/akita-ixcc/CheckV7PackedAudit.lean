import CheckV7PackedCertificate

/-! The contiguous v7 oracle, joint error and measured comparison. -/

set_option pp.proofs true
open Ix.Cert.Akita.Binding.Direct.Packed

/--
info: @[reducible] def Ix.Cert.Akita.Binding.Direct.Packed.Layout : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
  Cryptix.CertiFRI.Stark.BatchBounds → Type :=
fun k b => Cryptix.CertiAkita.V7.Sponge.X (Cryptix.CertiAkita.V7.Profile.capped k.sys) b → ℕ
-/
#guard_msgs (whitespace := lax) in
#print Layout

/--
info: def Ix.Cert.Akita.Binding.Direct.Packed.accepted : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Ix.Cert.Akita.Binding.Direct.Form →
      (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
        (b : Cryptix.CertiFRI.Stark.BatchBounds) →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            Cryptix.CertiFRI.P3.Digest64 →
              Layout k b →
                Ix.Cert.Akita.Binding.QromBridge.Issue →
                  Cryptix.CertiAkita.OuterAir.Paired.Public.Hash →
                    Cryptix.CertiAkita.V7.Combined.Inner k.sys b → Prop :=
fun p r f k b s init counts i H G =>
  Ix.Cert.Akita.Binding.Direct.resolves p i r f k b s
    (fun pb =>
      Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
          (Cryptix.CertiAkita.V7.Profile.capped k.sys) true
          (Cryptix.CertiAkita.V7Duplex.Pack.source counts (Cryptix.CertiBlake2b.P3Bridge.toP3Digest ∘ G)) pb =
        true)
    H
-/
#guard_msgs (whitespace := lax) in
#print accepted

/--
info: def Ix.Cert.Akita.Binding.Direct.Packed.failure : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Ix.Cert.Akita.Binding.Direct.Form →
      (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
        (b : Cryptix.CertiFRI.Stark.BatchBounds) →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            Cryptix.CertiFRI.P3.Digest64 →
              Layout k b →
                {W : Type} →
                  (W → Ix.Cert.Akita.Binding.QromBridge.Issue) →
                    W → Ix.Cert.Akita.Binding.Direct.Game.Hash k b → Prop :=
fun p r f k b s init counts {W} issue w H =>
  accepted p r f k b s init counts (issue w) (H ∘ Sum.inl) (H ∘ Sum.inr) ∧
    ¬Ix.Cert.Akita.Binding.Direct.Game.valid p f k s (issue w)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Packed.failure

/--
info: def Ix.Cert.Akita.Binding.Direct.Packed.missing : Ix.Cert.Akita.Binding.Direct.Form →
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
    (b : Cryptix.CertiFRI.Stark.BatchBounds) →
      Cryptix.CertiFRI.P3.Digest64 →
        Layout k b →
          {W : Type} →
            (W → Ix.Cert.Akita.Binding.QromBridge.Issue) → W → Cryptix.CertiAkita.V7.Combined.Inner k.sys b → Prop :=
fun f k b init counts {W} issue w G =>
  Cryptix.CertiAkita.V7.Sponge.forged (Cryptix.CertiAkita.V7.Profile.capped k.sys) b init
    ((Ix.Cert.Akita.Binding.Direct.Game.body? f (issue w)).getD Cryptix.CertiAkita.V7.Checked.empty)
    (Cryptix.CertiAkita.V7Duplex.Pack.blocks counts (Cryptix.CertiBlake2b.P3Bridge.toP3Digest ∘ G))
-/
#guard_msgs (whitespace := lax) in
#print missing

/--
info: def Ix.Cert.Akita.Binding.Direct.Packed.Bound : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Ix.Cert.Akita.Binding.Direct.Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Cryptix.CertiFRI.P3.Digest64 → Prop :=
fun p r f k b s init =>
  ∀ (counts : Layout k b) (z : ℕ)
    (inner : Cryptix.CertiAkita.V7.Checked.Index k.sys b ↪ Cryptix.CertiAkita.Meter.Word z)
    (issue : Cryptix.CertiAkita.V7.Port.OutputWord (z + 1) → Ix.Cert.Akita.Binding.QromBridge.Issue)
    (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
    (A : Cryptix.CertiAkita.V7.Port.Strategy (Cryptix.CertiAkita.V7.Checked.Index k.sys b) (z + 1))
    (cap : Cryptix.CertiAkita.Meter.Cost),
    Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
        (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
      p.cm = Cryptix.CertiAkita.Fp128.commit s (table (Ix.Cert.Akita.Binding.Direct.scope p)) →
        (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
          A.calls ≤ Ix.Cert.Akita.Binding.Direct.Workload.available k.sys b / 2 →
            Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.Port.format inner) s cap
                (41 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * A.calls)) →
              Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                    (Ix.Cert.Akita.Binding.Direct.Packed.failure p r f k b s init counts
                      (Ix.Cert.Akita.Binding.Direct.Metered.output issue)) ≤
                  Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * A.calls) ∧
                Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * A.calls) ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print Bound

/--
info: split : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Ix.Cert.Akita.Binding.Direct.Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64) (counts : Layout k b)
  {W : Type} (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue) (w : W)
  (H : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash) (G : Cryptix.CertiAkita.V7.Combined.Inner k.sys b),
  Ix.Cert.Akita.Binding.Direct.Packed.failure p r f k b s init counts issue w (Sum.elim H G) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.unsound (Ix.Cert.Akita.Binding.Direct.allow p) s p.context
        (fun x => (issue x).packet) w H ∨
      missing f k b init counts issue w G
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Packed.split

/--
info: individual : ∀ (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64) (counts : Layout k b) {W : Type}
  (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.Checked.Index k.sys b) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ),
  Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
      2 * Q + 1 + Cryptix.CertiAkita.V7.Checked.usage k.sys b ≤ 2 ^ 128 →
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (missing f k b init counts issue) ≤
          194 / 256 * (↑(2 * Q + Cryptix.CertiAkita.V7.Checked.usage k.sys b + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @individual

/--
info: price : ∀ (Q n : ℕ),
  21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target Q + 194 / 256 * (↑(2 * Q + n + 1) / 2 ^ 128) ^ 2 ≤
    215 / 256 * Cryptix.CertiAkita.V7.Combined.curve (2 * Q) n
-/
#guard_msgs (whitespace := lax) in
#check @price

/--
info: joint : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Ix.Cert.Akita.Binding.Direct.Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64) (counts : Layout k b)
  {W : Type} [inst : Fintype W] (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned (Ix.Cert.Akita.Binding.Direct.allow p) s table →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.Combined.total k.sys b (2 * Q) ≤ 2 ^ 128 →
          ∀
            (A :
              Cryptix.CertiAkita.Qrom.Joint Cryptix.CertiAkita.OuterAir.Paired.Public.Domain
                (Cryptix.CertiAkita.V7.Checked.Index k.sys b) Cryptix.CertiBlake2b.Digest64 W),
            (A.probability₂ Cryptix.CertiAkita.Qrom.xor Q fun w H G =>
                Ix.Cert.Akita.Binding.Direct.Packed.failure p r f k b s init counts issue w (Sum.elim H G)) ≤
              (A.probability₂ Cryptix.CertiAkita.Qrom.xor Q fun w H x =>
                  Cryptix.CertiAkita.OuterAir.Paired.Public.found s p.context table (fun x => (issue x).packet) w H) +
                215 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * Q)
-/
#guard_msgs (whitespace := lax) in
#check @joint

/--
info: reduction : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (init : Cryptix.CertiFRI.P3.Digest64) (counts : Layout k b) {W : Type} [inst : Fintype W]
  (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue) (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver)
  (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned (Ix.Cert.Akita.Binding.Direct.allow p) s table →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.Combined.total k.sys b (2 * Q) ≤ 2 ^ 128 →
          ∀
            (A :
              Cryptix.CertiAkita.Qrom.Prover (Ix.Cert.Akita.Binding.Direct.Game.Domain k b)
                Cryptix.CertiBlake2b.Digest64 W),
            Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                (Ix.Cert.Akita.Binding.Direct.Packed.failure p r f k b s init counts issue) ≤
              Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                  (Ix.Cert.Akita.Binding.Direct.Game.matrix p k b s issue table) +
                215 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * Q)
-/
#guard_msgs (whitespace := lax) in
#check @reduction

/--
info: limit_iff : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  {vk : ByteArray},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    b.shards = 1 →
      ∀ (Q : ℕ),
        Cryptix.CertiAkita.V7.Combined.total k.sys b (2 * Q) ≤ 2 ^ 64 ↔
          Q ≤ Ix.Cert.Akita.Binding.Direct.Workload.available k.sys b / 2
-/
#guard_msgs (whitespace := lax) in
#check @limit_iff

/--
info: inner_187 : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds),
  b.shards = 1 →
    k.sys.fri.numQueries = 187 →
      ∀ (Q : ℕ), Cryptix.CertiAkita.V7.Combined.total k.sys b (2 * Q) ≤ 2 ^ 64 ↔ Q ≤ 9223372036854122715
-/
#guard_msgs (whitespace := lax) in
#check @inner_187

/--
info: estimate : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Ix.Cert.Akita.Binding.Direct.Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64) {vk : ByteArray},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    b.shards = 1 →
      Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
        Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
          Bound p r f k b s init
-/
#guard_msgs (whitespace := lax) in
#check @estimate

/--
info: accepted_receipt : ∀ (p : Ix.Cert.Akita.Binding.Policy) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (i : Ix.Cert.Akita.Binding.QromBridge.Issue),
  Ix.Cert.Akita.Binding.Admission.verify p b i.vk i.claims i.envelope i.packet = true →
    ∃ r f k s pin pb,
      p.route = Ix.Cert.Akita.Binding.Direct.Form.route r f ∧
        Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some k ∧
          Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
            Ix.Cert.Akita.Binding.Direct.Host p i r f pin ∧
              Ix.Cert.Akita.Binding.Direct.Game.body? f i = some pb ∧
                Cryptix.CertiAkita.V7.Profile.Receipt k.sys b k.vkDigest64 (Ix.Cert.Akita.Binding.Direct.words p) pb ∧
                  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true ∧
                    Ix.Cert.Akita.Binding.Direct.resolves p i r f k b s (Ix.Cert.Akita.Binding.Direct.native k)
                        Cryptix.CertiAkita.OuterAir.Paired.Family.concrete ∧
                      ∀ (init : Cryptix.CertiFRI.P3.Digest64),
                        Ix.Cert.Akita.Binding.Direct.Game.Align p r f k b s init i ∧
                          Ix.Cert.Akita.Binding.Direct.Game.Information p r f k b s init ∧
                            Ix.Cert.Akita.Binding.Direct.Game.Conditional p r f k b s init ∧
                              (b.shards = 1 →
                                Ix.Cert.Akita.Binding.Direct.Metered.Bound p r f k b s init ∧ Bound p r f k b s init)
-/
#guard_msgs (whitespace := lax) in
#check @accepted_receipt

/--
info: 'Ix.Cert.Akita.Binding.Direct.Packed.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Packed.split

/--
info: 'Ix.Cert.Akita.Binding.Direct.Packed.individual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms individual

/--
info: 'Ix.Cert.Akita.Binding.Direct.Packed.price' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms price

/--
info: 'Ix.Cert.Akita.Binding.Direct.Packed.joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint

/--
info: 'Ix.Cert.Akita.Binding.Direct.Packed.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reduction

/--
info: 'Ix.Cert.Akita.Binding.Direct.Packed.limit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_iff

/--
info: 'Ix.Cert.Akita.Binding.Direct.Packed.inner_187' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_187

/--
info: 'Ix.Cert.Akita.Binding.Direct.Packed.estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms estimate

/--
info: 'Ix.Cert.Akita.Binding.Direct.Packed.accepted_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms accepted_receipt
