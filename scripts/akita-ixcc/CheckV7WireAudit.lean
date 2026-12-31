import CheckV7WireCertificate

/-! Complete byte-addressed and staged estimates at the Ix boundary. -/

set_option pp.proofs true
open Ix.Cert.Akita.Binding.Direct

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.check : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            Ix.Cert.Akita.Binding.QromBridge.Issue → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s i H =>
  resolves p i r f k b s
    (fun pb =>
      Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped k.sys) k.vkDigest64 pb H = true)
    (Cryptix.CertiAkita.V7.WireHash.publicPart H)
-/
#guard_msgs (whitespace := lax) in
#print Wire.check

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.failure : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            {W : Type} →
              (W → Ix.Cert.Akita.Binding.QromBridge.Issue) → W → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s {W} issue w H => Wire.check p r f k b s (issue w) H ∧ ¬Game.valid p f k s (issue w)
-/
#guard_msgs (whitespace := lax) in
#print Wire.failure

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.tagged : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            (extra : ℕ) →
              Cryptix.CertiAkita.V7.WireHash.Table →
                {W : Type} →
                  (W → Ix.Cert.Akita.Binding.QromBridge.Issue) →
                    W →
                      (Cryptix.CertiAkita.V7.WireHash.Domain k.sys extra → Cryptix.CertiAkita.V7.WireHash.Reply) →
                        Prop :=
fun p r f k b s extra outside {W} issue w H =>
  Wire.failure p r f k b s issue w
    (Cryptix.CertiAkita.V7.WireHash.oracle (Cryptix.CertiAkita.V7.Profile.capped k.sys) extra outside H)
-/
#guard_msgs (whitespace := lax) in
#print Wire.tagged

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.stage : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
        (b : Cryptix.CertiFRI.Stark.BatchBounds) →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            (extra : ℕ) →
              Cryptix.CertiAkita.V7.WireHash.Table →
                Cryptix.CertiFRI.P3.Digest64 →
                  Packed.Layout k b →
                    Ix.Cert.Akita.Binding.QromBridge.Issue →
                      (Wire.Joint k b extra → Cryptix.CertiAkita.V7.WireHash.Reply) → Prop :=
fun p r f k b s extra outside init counts i H =>
  resolves p i r f k b s (fun pb => Cryptix.CertiAkita.V7.WireHash.staged k.sys b extra counts outside H init pb = true)
    (Cryptix.CertiAkita.V7.WireHash.publicPart (Cryptix.CertiAkita.V7.WireHash.bytes k.sys b extra outside H))
-/
#guard_msgs (whitespace := lax) in
#print Wire.stage

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.stageBad : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
        (b : Cryptix.CertiFRI.Stark.BatchBounds) →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            (extra : ℕ) →
              Cryptix.CertiAkita.V7.WireHash.Table →
                Cryptix.CertiFRI.P3.Digest64 →
                  Packed.Layout k b →
                    {W : Type} →
                      (W → Ix.Cert.Akita.Binding.QromBridge.Issue) →
                        W → (Wire.Joint k b extra → Cryptix.CertiAkita.V7.WireHash.Reply) → Prop :=
fun p r f k b s extra outside init counts {W} issue w H =>
  Wire.stage p r f k b s extra outside init counts (issue w) H ∧ ¬Game.valid p f k s (issue w)
-/
#guard_msgs (whitespace := lax) in
#print Wire.stageBad

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.fails : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            (extra : ℕ) →
              Cryptix.CertiAkita.V7.WireHash.Table →
                (Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue) →
                  Cryptix.CertiAkita.V7.Port.OutputWord (Cryptix.CertiAkita.V7.WireHash.width k.sys extra + 1) →
                    (Cryptix.CertiAkita.V7.WireHash.Domain k.sys extra → Cryptix.CertiAkita.V7.WireHash.Reply) → Prop :=
fun p r f k b s extra outside issue => Wire.tagged p r f k b s extra outside (Metered.output issue)
-/
#guard_msgs (whitespace := lax) in
#print Wire.fails

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.original : Form →
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
    (extra : ℕ) →
      (Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue) →
        Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Option Cryptix.CertiAkita.V7.Sponge.Attempt :=
fun f k extra issue w => Game.body? f (issue w)
-/
#guard_msgs (whitespace := lax) in
#print Wire.original

/--
info: def Ix.Cert.Akita.Binding.Direct.Reduced.failure : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) →
        (b : Cryptix.CertiFRI.Stark.BatchBounds) →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            Cryptix.CertiFRI.P3.Digest64 →
              Packed.Layout k b →
                {W : Type} →
                  (W → Ix.Cert.Akita.Binding.QromBridge.Issue) → W → Cryptix.CertiAkita.V7.Narrow.Hash k.sys b → Prop :=
fun p r f k b s init counts {W} issue w H =>
  Packed.failure p r f k b s init counts issue w (Cryptix.CertiAkita.V7.Narrow.expand k.sys b H)
-/
#guard_msgs (whitespace := lax) in
#print Reduced.failure

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.PhysicalInfo : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s extra outside =>
  ∀ (W : Type) [inst : Fintype W] (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue)
    (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (Q : ℕ)
    (A :
      Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.PhysicalBox k.sys extra)
        Cryptix.CertiAkita.V7.WireHash.Reply W),
    p.cm = Cryptix.CertiAkita.Fp128.commit s (table (scope p)) →
      (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          Wire.failure p r f k b s issue w (Cryptix.CertiAkita.V7.WireHash.extend outside H)) ≤
        (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
              Cryptix.CertiAkita.V7.WireHash.witness s p.context table (fun u => (issue u).packet) w
                (Cryptix.CertiAkita.V7.WireHash.extend outside H)) +
            21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target Q +
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
            Cryptix.CertiAkita.V7.WireHash.missing k.sys b k.vkDigest64 (fun u => Game.body? f (issue u)) w
              (Cryptix.CertiAkita.V7.WireHash.extend outside H)
-/
#guard_msgs (whitespace := lax) in
#print Wire.PhysicalInfo

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.PhysicalCost : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s extra outside =>
  ∀ (source : Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue)
    (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
    (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys extra) (cap : Cryptix.CertiAkita.Meter.Cost),
    Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
        (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
      p.cm = Cryptix.CertiAkita.Fp128.commit s (table (scope p)) →
        (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
          (∀ (ε : ℝ),
              Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap ε →
                ∃ h,
                  Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                      (Wire.fails p r f k b s extra outside source) ≤
                    ε + 21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target A.calls +
                      Cryptix.CertiAkita.V7.WireHash.innerScore k.sys b k.vkDigest64 (Wire.original f k extra source)
                        extra outside A.calls (Cryptix.CertiAkita.Meter.Circuit.prover A) h) ∧
            ∀ (N : ℕ),
              A.calls + 101 ≤ N →
                N ≤ 2 ^ 64 →
                  Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap
                      (41 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                    Cryptix.CertiAkita.V7.WireHash.LiveLimit k.sys extra b k.vkDigest64 outside A.calls
                        (193 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                      Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                            (Wire.fails p r f k b s extra outside source) ≤
                          Cryptix.CertiAkita.V7.WireHash.share N ∧
                        Cryptix.CertiAkita.V7.WireHash.share N ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print Wire.PhysicalCost

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.Intermediate : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Cryptix.CertiFRI.P3.Digest64 → Prop :=
fun p r f k b s extra outside init =>
  ∀ (counts : Packed.Layout k b) (W : Type) [inst : Fintype W] (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue)
    (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver)
    (A : Cryptix.CertiAkita.Qrom.Prover (Wire.Joint k b extra) Cryptix.CertiAkita.V7.WireHash.Reply W) (Q : ℕ),
    p.cm = Cryptix.CertiAkita.Fp128.commit s (table (scope p)) →
      Cryptix.CertiAkita.V7.Combined.total k.sys b (2 * Q) ≤ 2 ^ 128 →
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
            (Wire.stageBad p r f k b s extra outside init counts issue) ≤
          (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
              Cryptix.CertiAkita.V7.WireHash.witness s p.context table (fun u => (issue u).packet) w
                (Cryptix.CertiAkita.V7.WireHash.bytes k.sys b extra outside H)) +
            215 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * Q)
-/
#guard_msgs (whitespace := lax) in
#print Wire.Intermediate

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.Compact : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Cryptix.CertiFRI.P3.Digest64 → Prop :=
fun p r f k b s init =>
  ∀ (counts : Packed.Layout k b)
    (source : Cryptix.CertiAkita.V7.Narrow.Output k.sys b → Ix.Cert.Akita.Binding.QromBridge.Issue)
    (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
    (A : Cryptix.CertiAkita.V7.Narrow.Strategy k.sys b) (cap : Cryptix.CertiAkita.Meter.Cost),
    Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
        (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
      p.cm = Cryptix.CertiAkita.Fp128.commit s (table (scope p)) →
        (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
          A.calls ≤ Workload.available k.sys b / 2 →
            Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.Narrow.format k.sys b) s cap
                (41 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * A.calls)) →
              Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                    (Reduced.failure p r f k b s init counts (Metered.output source)) ≤
                  Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * A.calls) ∧
                Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * A.calls) ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print Wire.Compact

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.Sampler : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
  ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun k extra outside =>
  ∀ (W : Type) [inst : Fintype W]
    (A :
      Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right k.sys extra)
        Cryptix.CertiAkita.V7.WireHash.Reply W)
    (Q : ℕ),
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
        (Cryptix.CertiAkita.V7.WireHash.abort k.sys extra outside) ≤
      1 / 2 ^ 1402
-/
#guard_msgs (whitespace := lax) in
#print Wire.Sampler

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.Dynamic : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
  Cryptix.CertiFRI.Stark.BatchBounds →
    ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Ix.Cert.Akita.Binding.V7Raw.Body → Prop :=
fun k b extra outside pb =>
  b = Cryptix.CertiAkita.V7.Index.dynamicBounds →
    k.sys.circuits.size = 62 →
      ∀ (H : Cryptix.CertiAkita.V7.WireHash.PhysicalBox k.sys extra → Cryptix.CertiAkita.V7.WireHash.Reply)
        (other : Cryptix.CertiAkita.V7.WireHash.Table),
        have program :=
          Cryptix.CertiAkita.V7.Physical.firstProgram (Cryptix.CertiAkita.V7.Profile.capped k.sys) k.vkDigest64 pb;
        Cryptix.CertiFRI.Oracle.OracleComp.run
            (Cryptix.CertiAkita.V7.WireHash.transcriptPart (Cryptix.CertiAkita.V7.WireHash.extend outside H)) program =
          Cryptix.CertiFRI.Oracle.OracleComp.run
            (Cryptix.CertiAkita.V7.WireHash.transcriptPart (Cryptix.CertiAkita.V7.WireHash.extend other H)) program
-/
#guard_msgs (whitespace := lax) in
#print Wire.Dynamic

/--
info: def Ix.Cert.Akita.Binding.Direct.Wire.Security : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
            ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Ix.Cert.Akita.Binding.V7Raw.Body → Prop :=
fun p r f k b s extra outside pb =>
  Wire.PhysicalInfo p r f k b s extra outside ∧
    Wire.PhysicalCost p r f k b s extra outside ∧
      Wire.Sampler k extra outside ∧
        Wire.Dynamic k b extra outside pb ∧
          ∀ (init : Cryptix.CertiFRI.P3.Digest64),
            Wire.Intermediate p r f k b s extra outside init ∧ (b.shards = 1 → Wire.Compact p r f k b s init)
-/
#guard_msgs (whitespace := lax) in
#print Wire.Security

/--
info: Wire.concrete : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (i : Ix.Cert.Akita.Binding.QromBridge.Issue),
  Wire.check p r f k b s i Cryptix.CertiAkita.V7.WireHash.concrete ↔
    resolves p i r f k b s (native k) Cryptix.CertiAkita.OuterAir.Paired.Family.concrete
-/
#guard_msgs (whitespace := lax) in
#check @Wire.concrete

/--
info: Wire.verified : ∀ (p : Ix.Cert.Akita.Binding.Policy) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (i : Ix.Cert.Akita.Binding.QromBridge.Issue),
  Ix.Cert.Akita.Binding.Admission.verify p b i.vk i.claims i.envelope i.packet = true ↔
    ∃ root form key setup,
      p.route = Form.route root form ∧
        Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some setup ∧
          Wire.check p root form key b setup i Cryptix.CertiAkita.V7.WireHash.concrete
-/
#guard_msgs (whitespace := lax) in
#check @Wire.verified

/--
info: Wire.subset : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) {W : Type} (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue)
  (w : W) (H : Cryptix.CertiAkita.V7.WireHash.Table),
  Wire.failure p r f k b s issue w H →
    Cryptix.CertiAkita.V7.WireHash.failure k.sys b k.vkDigest64 (allow p) s p.context (fun u => (issue u).packet)
      (fun u => Game.body? f (issue u)) w H
-/
#guard_msgs (whitespace := lax) in
#check @Wire.subset

/--
info: Wire.full : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  {W : Type} (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) [inst : Fintype W] (Q : ℕ)
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.PhysicalBox k.sys extra)
      Cryptix.CertiAkita.V7.WireHash.Reply W),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned (allow p) s table →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Wire.failure p r f k b s issue w (Cryptix.CertiAkita.V7.WireHash.extend outside H)) ≤
      (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
            Cryptix.CertiAkita.V7.WireHash.witness s p.context table (fun u => (issue u).packet) w
              (Cryptix.CertiAkita.V7.WireHash.extend outside H)) +
          21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target Q +
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          Cryptix.CertiAkita.V7.WireHash.missing k.sys b k.vkDigest64 (fun u => Game.body? f (issue u)) w
            (Cryptix.CertiAkita.V7.WireHash.extend outside H)
-/
#guard_msgs (whitespace := lax) in
#check @Wire.full

/--
info: Wire.basis : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  {W : Type} (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue) [inst : Fintype W]
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.PhysicalBox k.sys extra)
      Cryptix.CertiAkita.V7.WireHash.Reply W)
  (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Wire.failure p r f k b s issue w (Cryptix.CertiAkita.V7.WireHash.extend outside H)) =
    Cryptix.CertiAkita.Qrom.probability
      (Cryptix.CertiAkita.Qrom.InputEquiv.simulator
        (Cryptix.CertiAkita.V7.WireHash.reorder (Cryptix.CertiAkita.V7.Profile.capped k.sys) extra).symm A)
      Cryptix.CertiAkita.Qrom.xor Q (Wire.tagged p r f k b s extra outside issue)
-/
#guard_msgs (whitespace := lax) in
#check @Wire.basis

/--
info: Wire.stage_iff : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (init : Cryptix.CertiFRI.P3.Digest64) (counts : Packed.Layout k b) (i : Ix.Cert.Akita.Binding.QromBridge.Issue)
  (H : Wire.Joint k b extra → Cryptix.CertiAkita.V7.WireHash.Reply),
  Wire.stage p r f k b s extra outside init counts i H ↔
    Packed.accepted p r f k b s init counts i (Cryptix.CertiAkita.V7.WireHash.pulled k.sys b extra H ∘ Sum.inl)
      (Cryptix.CertiAkita.V7.WireHash.pulled k.sys b extra H ∘ Sum.inr)
-/
#guard_msgs (whitespace := lax) in
#check @Wire.stage_iff

/--
info: Wire.stage_eq : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (init : Cryptix.CertiFRI.P3.Digest64) (counts : Packed.Layout k b) {W : Type}
  (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue),
  Wire.stageBad p r f k b s extra outside init counts issue = fun w H =>
    Packed.failure p r f k b s init counts issue w (Cryptix.CertiAkita.V7.WireHash.pulled k.sys b extra H)
-/
#guard_msgs (whitespace := lax) in
#check @Wire.stage_eq

/--
info: Wire.witness_eq : ∀ (p : Ix.Cert.Akita.Binding.Policy) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) {W : Type} (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver),
  (fun w H =>
      Cryptix.CertiAkita.V7.WireHash.witness s p.context table (fun u => (issue u).packet) w
        (Cryptix.CertiAkita.V7.WireHash.bytes k.sys b extra outside H)) =
    fun w H => Game.matrix p k b s issue table w (Cryptix.CertiAkita.V7.WireHash.pulled k.sys b extra H)
-/
#guard_msgs (whitespace := lax) in
#check @Wire.witness_eq

/--
info: Wire.staged_bound : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (init : Cryptix.CertiFRI.P3.Digest64) (counts : Packed.Layout k b) {W : Type}
  (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue) (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver)
  [inst : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover (Wire.Joint k b extra) Cryptix.CertiAkita.V7.WireHash.Reply W)
  (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned (allow p) s table →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.Combined.total k.sys b (2 * Q) ≤ 2 ^ 128 →
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
              (Wire.stageBad p r f k b s extra outside init counts issue) ≤
            (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
                Cryptix.CertiAkita.V7.WireHash.witness s p.context table (fun u => (issue u).packet) w
                  (Cryptix.CertiAkita.V7.WireHash.bytes k.sys b extra outside H)) +
              215 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * Q)
-/
#guard_msgs (whitespace := lax) in
#check @Wire.staged_bound

/--
info: Wire.upper : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (issue : Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue)
  (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys extra),
  Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
      (Wire.fails p r f k b s extra outside issue) ≤
    Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
      (Cryptix.CertiAkita.V7.WireHash.attemptBad k.sys b k.vkDigest64 (allow p) s p.context
        Cryptix.CertiAkita.V7.Port.frame (Wire.original f k extra issue) extra outside)
-/
#guard_msgs (whitespace := lax) in
#check @Wire.upper

/--
info: Wire.residual : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (issue : Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
  (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys extra),
  Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
      (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
    p.cm = Cryptix.CertiAkita.Fp128.commit s (table (scope p)) →
      ∀ {cap : Cryptix.CertiAkita.Meter.Cost},
        (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
          ∀ {ε : ℝ},
            Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap ε →
              ∃ h,
                Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                    (Wire.fails p r f k b s extra outside issue) ≤
                  ε + 21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target A.calls +
                    Cryptix.CertiAkita.V7.WireHash.innerScore k.sys b k.vkDigest64 (Wire.original f k extra issue) extra
                      outside A.calls (Cryptix.CertiAkita.Meter.Circuit.prover A) h
-/
#guard_msgs (whitespace := lax) in
#check @Wire.residual

/--
info: Wire.conditional : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (issue : Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
  (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys extra),
  Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
      (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
    p.cm = Cryptix.CertiAkita.Fp128.commit s (table (scope p)) →
      ∀ {cap : Cryptix.CertiAkita.Meter.Cost},
        (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
          ∀ {N : ℕ},
            A.calls + 101 ≤ N →
              N ≤ 2 ^ 64 →
                Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap
                    (41 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                  Cryptix.CertiAkita.V7.WireHash.LiveLimit k.sys extra b k.vkDigest64 outside A.calls
                      (193 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                    Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                          (Wire.fails p r f k b s extra outside issue) ≤
                        Cryptix.CertiAkita.V7.WireHash.share N ∧
                      Cryptix.CertiAkita.V7.WireHash.share N ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Wire.conditional

/--
info: Reduced.completion : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64) (counts : Packed.Layout k b)
  (i : Ix.Cert.Akita.Binding.QromBridge.Issue) (H : Game.Hash k b),
  have test := fun T => Packed.accepted p r f k b s init counts i (T ∘ Sum.inl) (T ∘ Sum.inr);
  test (Cryptix.CertiAkita.V7.Narrow.expand k.sys b (H ∘ ⇑(Cryptix.CertiAkita.V7.Narrow.embedding k.sys b))) ↔ test H
-/
#guard_msgs (whitespace := lax) in
#check @Reduced.completion

/--
info: Reduced.estimate : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64) (counts : Packed.Layout k b)
  {W : Type} [inst : Fintype W] (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver)
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.Narrow.Domain k.sys b) Cryptix.CertiAkita.V7.Checked.D W)
  (Q : ℕ),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned (allow p) s table →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.Combined.total k.sys b (2 * Q) ≤ 2 ^ 128 →
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
              (Reduced.failure p r f k b s init counts issue) ≤
            (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
                Cryptix.CertiAkita.OuterAir.Paired.Public.found s p.context table (fun u => (issue u).packet) w
                  (H ∘ Sum.inl)) +
              215 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * Q)
-/
#guard_msgs (whitespace := lax) in
#check @Reduced.estimate

/--
info: Reduced.measured : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64) (counts : Packed.Layout k b)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver)
  (source : Cryptix.CertiAkita.V7.Narrow.Output k.sys b → Ix.Cert.Akita.Binding.QromBridge.Issue)
  (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (A : Cryptix.CertiAkita.V7.Narrow.Strategy k.sys b)
  {vk : ByteArray},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    b.shards = 1 →
      Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
        Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
          Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
              (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
            p.cm = Cryptix.CertiAkita.Fp128.commit s (table (scope p)) →
              ∀ {cap : Cryptix.CertiAkita.Meter.Cost},
                (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
                  A.calls ≤ Workload.available k.sys b / 2 →
                    Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.Narrow.format k.sys b) s cap
                        (41 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * A.calls)) →
                      Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                            (Reduced.failure p r f k b s init counts (Metered.output source)) ≤
                          Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * A.calls) ∧
                        Cryptix.CertiAkita.V7.Combined.share k.sys b (2 * A.calls) ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Reduced.measured

/--
info: Wire.information : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  Wire.PhysicalInfo p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#check @Wire.information

/--
info: Wire.processor : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  Wire.PhysicalCost p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#check @Wire.processor

/--
info: Wire.prices : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  {vk : ByteArray},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        ∀ (init : Cryptix.CertiFRI.P3.Digest64),
          Wire.Intermediate p r f k b s extra outside init ∧ (b.shards = 1 → Wire.Compact p r f k b s init)
-/
#guard_msgs (whitespace := lax) in
#check @Wire.prices

/--
info: Wire.security : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root) (f : Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  {vk : ByteArray},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    ∀ {pb : Ix.Cert.Akita.Binding.V7Raw.Body},
      Cryptix.CertiAkita.V7.Profile.Receipt k.sys b k.vkDigest64 (words p) pb →
        Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
          Wire.Security p r f k b s extra outside pb
-/
#guard_msgs (whitespace := lax) in
#check @Wire.security

/--
info: Wire.accepted_receipt : ∀ (p : Ix.Cert.Akita.Binding.Policy) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (i : Ix.Cert.Akita.Binding.QromBridge.Issue),
  Ix.Cert.Akita.Binding.Admission.verify p b i.vk i.claims i.envelope i.packet = true →
    ∃ root form key setup pin pb,
      p.route = Form.route root form ∧
        Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some key ∧
          Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some setup ∧
            Host p i root form pin ∧
              Game.body? form i = some pb ∧
                Cryptix.CertiAkita.V7.Profile.Receipt key.sys b key.vkDigest64 (words p) pb ∧
                  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped key.sys) b = true ∧
                    Wire.check p root form key b setup i Cryptix.CertiAkita.V7.WireHash.concrete ∧
                      (∀ (limit : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table),
                          Wire.Security p root form key b setup limit outside pb) ∧
                        ∀ (init : Cryptix.CertiFRI.P3.Digest64),
                          Game.Align p root form key b setup init i ∧
                            Game.Information p root form key b setup init ∧
                              Game.Conditional p root form key b setup init ∧
                                (b.shards = 1 →
                                  Metered.Bound p root form key b setup init ∧
                                    Packed.Bound p root form key b setup init)
-/
#guard_msgs (whitespace := lax) in
#check @Wire.accepted_receipt

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.concrete

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.verified

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.subset

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.full

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.basis

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.stage_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.stage_iff

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.stage_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.stage_eq

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.witness_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.witness_eq

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.staged_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.staged_bound

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.upper

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.residual

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.conditional

/--
info: 'Ix.Cert.Akita.Binding.Direct.Reduced.completion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Reduced.completion

/--
info: 'Ix.Cert.Akita.Binding.Direct.Reduced.estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Reduced.estimate

/--
info: 'Ix.Cert.Akita.Binding.Direct.Reduced.measured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Reduced.measured

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.information' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.information

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.processor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.processor

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.prices

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.security' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.security

/--
info: 'Ix.Cert.Akita.Binding.Direct.Wire.accepted_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Wire.accepted_receipt
