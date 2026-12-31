import CheckV7Port
import CheckDeployment

/-! The metered verifier consequence and the key layout characterization. -/

set_option pp.proofs true
open Ix.Cert.Akita Ix.Cert.Akita.Binding
open Ix.Cert.Akita.Binding.Direct

/--
info: def Ix.Cert.Akita.Binding.V7Raw.Deployment.SizeOk : Cryptix.CertiFRI.Stark.BatchBounds → Prop :=
fun b => max (max b.shards b.claims) (max b.messages b.len) < Cryptix.CertiFRI.P3.Goldilocks.order
-/
#guard_msgs (whitespace := lax) in
#print V7Raw.Deployment.SizeOk

/--
info: def Ix.Cert.Akita.Binding.Direct.Metered.output : {j : ℕ} →
  (Cryptix.CertiAkita.V7.Port.OutputWord j → QromBridge.Issue) →
    Cryptix.CertiAkita.V7.Port.OutputWord j → QromBridge.Issue :=
fun {j} issue w =>
  have __src := issue w;
  { vk := __src.vk, claims := __src.claims, envelope := __src.envelope, packet := Cryptix.CertiAkita.V7.Port.frame w }
-/
#guard_msgs (whitespace := lax) in
#print Metered.output

/--
info: def Ix.Cert.Akita.Binding.Direct.Metered.Bound : Policy →
  Root →
    Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → Cryptix.CertiFRI.P3.Digest64 → Prop :=
fun p r f k b s init =>
  ∀ (z : ℕ) (inner : Cryptix.CertiAkita.V7.Checked.Index k.sys b ↪ Cryptix.CertiAkita.Meter.Word z)
    (issue : Cryptix.CertiAkita.V7.Port.OutputWord (z + 1) → QromBridge.Issue)
    (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
    (A : Cryptix.CertiAkita.V7.Port.Strategy (Cryptix.CertiAkita.V7.Checked.Index k.sys b) (z + 1))
    (cap : Cryptix.CertiAkita.Meter.Cost),
    Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
        (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
      p.cm = Cryptix.CertiAkita.Fp128.commit s (table (scope p)) →
        (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
          A.calls ≤ Workload.available k.sys b →
            Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.Port.format inner) s cap
                (41 / 256 * Cryptix.CertiAkita.V7.Combined.share k.sys b A.calls) →
              Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                    (Game.failure p r f k b s init (Metered.output issue)) ≤
                  Cryptix.CertiAkita.V7.Combined.share k.sys b A.calls ∧
                Cryptix.CertiAkita.V7.Combined.share k.sys b A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print Metered.Bound

/--
info: @V7Key.layout : ∀ {vk : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    Cryptix.CertiFRI.Stark.Admissible.mainWidthOk k.sys = true ∧
      Cryptix.CertiFRI.Stark.Admissible.fixedOk k.sys = true ∧
        Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk k.sys = true
-/
#guard_msgs (whitespace := lax) in
#check @V7Key.layout

/--
info: @V7Raw.Deployment.range_iff : ∀ {vk : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    ∀ (b : Cryptix.CertiFRI.Stark.BatchBounds),
      Cryptix.CertiFRI.Stark.Admissible.boundsMax (Cryptix.CertiAkita.V7.Profile.capped k.sys) b <
          Cryptix.CertiFRI.P3.Goldilocks.order ↔
        V7Raw.Deployment.SizeOk b
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.Deployment.range_iff

/--
info: @V7Raw.Deployment.check_iff : ∀ {vk : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    ∀ (b : Cryptix.CertiFRI.Stark.BatchBounds),
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true ↔
        Cryptix.CertiFRI.Stark.Admissible.heightOk (Cryptix.CertiAkita.V7.Profile.capped k.sys) = true ∧
          V7Raw.Deployment.SizeOk b
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.Deployment.check_iff

/--
info: @V7Raw.Deployment.core_iff : ∀ {vk : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key} {pb : V7Raw.Body},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    pb.batch.preamble.headers.size = 1 →
      ∀ {claim : Cryptix.CertiFRI.P3.Digest64},
        Cryptix.CertiWHIR.Hop3Air.verifyBatchV7Core (Cryptix.CertiAkita.V7.Profile.capped k.sys) k.vkDigest64 claim pb =
            true →
          ∀ (b : Cryptix.CertiFRI.Stark.BatchBounds),
            Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true ↔
              V7Raw.Deployment.SizeOk b
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.Deployment.core_iff

/--
info: @V7Raw.Deployment.height : ∀ {vk raw claims : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key}
  {pb : V7Raw.Body},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    V7Raw.bodyDecoder.run raw = some pb →
      Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vk claims raw = true →
        ∀ (b : Cryptix.CertiFRI.Stark.BatchBounds),
          Cryptix.CertiAkita.V7.Prefix.check k.sys b raw = true →
            Cryptix.CertiFRI.Stark.Admissible.heightOk (Cryptix.CertiAkita.V7.Profile.capped k.sys) = true
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.Deployment.height

/--
info: @V7Raw.Deployment.admission_iff : ∀ {vk raw claims : ByteArray} {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key}
  {pb : V7Raw.Body},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    V7Raw.bodyDecoder.run raw = some pb →
      Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes vk claims raw = true →
        ∀ (b : Cryptix.CertiFRI.Stark.BatchBounds),
          (Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b &&
                Cryptix.CertiAkita.V7.Prefix.check k.sys b raw) =
              true ↔
            V7Raw.Deployment.SizeOk b ∧
              Cryptix.CertiAkita.V7Guard.eligible k.sys raw = true ∧
                Cryptix.CertiAkita.V7.Profile.within k.sys b pb = true
-/
#guard_msgs (whitespace := lax) in
#check @V7Raw.Deployment.admission_iff

/--
info: Metered.of_checked : ∀ (p : Policy) (r : Root) (f : Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (init : Cryptix.CertiFRI.P3.Digest64) {vk : ByteArray},
  Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vk = some k →
    b.shards = 1 → Game.Conditional p r f k b s init → Metered.Bound p r f k b s init
-/
#guard_msgs (whitespace := lax) in
#check @Metered.of_checked

/--
info: Metered.accepted : ∀ (p : Policy) (b : Cryptix.CertiFRI.Stark.BatchBounds) (i : QromBridge.Issue),
  Admission.verify p b i.vk i.claims i.envelope i.packet = true →
    b.shards = 1 →
      ∃ r f k s,
        p.route = Form.route r f ∧
          Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some k ∧
            Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some s ∧
              resolves p i r f k b s (native k) Cryptix.CertiAkita.OuterAir.Paired.Family.concrete ∧
                ∀ (init : Cryptix.CertiFRI.P3.Digest64), Game.Align p r f k b s init i ∧ Metered.Bound p r f k b s init
-/
#guard_msgs (whitespace := lax) in
#check @Metered.accepted

/--
info: 'Ix.Cert.Akita.V7Key.layout' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Key.layout

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.Deployment.range_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.Deployment.range_iff

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.Deployment.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.Deployment.check_iff

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.Deployment.core_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.Deployment.core_iff

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.Deployment.height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.Deployment.height

/--
info: 'Ix.Cert.Akita.Binding.V7Raw.Deployment.admission_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7Raw.Deployment.admission_iff

/--
info: 'Ix.Cert.Akita.Binding.Direct.Metered.of_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Metered.of_checked

/--
info: 'Ix.Cert.Akita.Binding.Direct.Metered.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Metered.accepted
