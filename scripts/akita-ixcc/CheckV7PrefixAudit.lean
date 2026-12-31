import CheckV7PrefixCertificate

/-! Five disjoint opening probabilities and the six-input Ix receipt. -/

set_option autoImplicit false
set_option pp.proofs true

/--
info: def Ix.Cert.Akita.Binding.Direct.Prefix.Openings : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Ix.Cert.Akita.Binding.Direct.Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s extra outside =>
  ∀ (source : Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue)
    (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
    (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys extra) (cap : Cryptix.CertiAkita.Meter.Cost),
    Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
        (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
      p.cm = Cryptix.CertiAkita.Fp128.commit s (table (Ix.Cert.Akita.Binding.Direct.scope p)) →
        (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
          (∀ (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret)
              (h : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash),
              Cryptix.CertiAkita.V7.WireHash.pcsScore k.sys b k.vkDigest64
                  (Ix.Cert.Akita.Binding.Direct.Wire.original f k extra source) extra outside A.calls
                  (Cryptix.CertiAkita.Meter.Circuit.prover A) policy h =
                ∑ c,
                  Cryptix.CertiAkita.V7.PcsPart.charge k.sys extra b k.vkDigest64 outside policy
                    (Ix.Cert.Akita.Binding.Direct.Wire.original f k extra source) A.calls
                    (Cryptix.CertiAkita.Meter.Circuit.prover A) h c) ∧
            (∀ (ε : ℝ),
                Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap ε →
                  ∃ h,
                    ∀ (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
                      Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                          (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                        ε + 21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target A.calls +
                          (Cryptix.CertiAkita.V7.MainPrice.total k.sys b A.calls +
                              ∑ c,
                                Cryptix.CertiAkita.V7.PcsPart.charge k.sys extra b k.vkDigest64 outside policy
                                  (Ix.Cert.Akita.Binding.Direct.Wire.original f k extra source) A.calls
                                  (Cryptix.CertiAkita.Meter.Circuit.prover A) h c +
                            1 / 2 ^ 1402)) ∧
              (b = Cryptix.CertiAkita.V7.Index.dynamicBounds →
                Cryptix.CertiAkita.V7.MainPrice.check k.sys = true →
                  ∀ (N : ℕ),
                    A.calls + 101 ≤ N →
                      N ≤ 2 ^ 64 →
                        Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap
                            (41 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                          ∀ (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret)
                            (rates : Cryptix.CertiAkita.V7.PcsPart.Site → ℝ),
                            ∑ c, rates c ≤ 3 / 4 * Cryptix.CertiAkita.V7.WireHash.share N →
                              (∀ (c : Cryptix.CertiAkita.V7.PcsPart.Site),
                                  Cryptix.CertiAkita.V7.PcsPart.Limit k.sys extra b k.vkDigest64 outside policy A.calls
                                    c (rates c)) →
                                Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                                      (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                                    Cryptix.CertiAkita.V7.WireHash.share N ∧
                                  Cryptix.CertiAkita.V7.WireHash.share N ≤ 1 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Prefix.Openings

/--
info: def Ix.Cert.Akita.Binding.Direct.Prefix.Certificate : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Ix.Cert.Akita.Binding.Direct.Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s extra outside =>
  Ix.Cert.Akita.Binding.Direct.Prefix.Security p r f k b s extra outside ∧
    Ix.Cert.Akita.Binding.Direct.Prefix.Openings p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Prefix.Certificate

/--
info: Ix.Cert.Akita.Binding.Direct.Prefix.openings : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap k.sys b ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys extra →
          Ix.Cert.Akita.Binding.Direct.Prefix.Openings p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Prefix.openings

/--
info: Ix.Cert.Akita.Binding.Direct.Prefix.certificate : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap k.sys b ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys extra →
          Ix.Cert.Akita.Binding.Direct.Prefix.Certificate p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Prefix.certificate

/--
info: Ix.Cert.Akita.Binding.Direct.Prefix.accepted_receipt : ∀ (p : Ix.Cert.Akita.Binding.Policy)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (i : Ix.Cert.Akita.Binding.QromBridge.Issue),
  Ix.Cert.Akita.Binding.Admission.verify p b i.vk i.claims i.envelope i.packet = true →
    ∃ root form key setup pin pb,
      p.route = Ix.Cert.Akita.Binding.Direct.Form.route root form ∧
        Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key i.vk = some key ∧
          Cryptix.CertiAkita.Fp128.setup? Cryptix.CertiAkita.Fp128.seed = some setup ∧
            Ix.Cert.Akita.Binding.Direct.Host p i root form pin ∧
              Ix.Cert.Akita.Binding.Direct.Game.body? form i = some pb ∧
                Cryptix.CertiAkita.V7.Profile.Receipt key.sys b key.vkDigest64 (Ix.Cert.Akita.Binding.Direct.words p)
                    pb ∧
                  Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped key.sys) b = true ∧
                    Ix.Cert.Akita.Binding.Direct.Wire.check p root form key b setup i
                        Cryptix.CertiAkita.V7.WireHash.concrete ∧
                      (∀ (limit : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table),
                          Ix.Cert.Akita.Binding.Direct.Wire.Security p root form key b setup limit outside pb) ∧
                        Ix.Cert.Akita.Binding.Direct.Prefix.Budget key ∧
                          (b.shards = 1 →
                              (∀ (outside : Cryptix.CertiAkita.V7.WireHash.Table),
                                  Ix.Cert.Akita.Binding.Direct.Prefix.Certificate p root form key b setup
                                    (Cryptix.CertiAkita.V7.PrefixChain.cap key.sys b) outside) ∧
                                ∀ (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table),
                                  Cryptix.CertiAkita.V7.PrefixChain.cap key.sys b ≤
                                      Cryptix.CertiAkita.V7.WireHash.span key.sys extra →
                                    Ix.Cert.Akita.Binding.Direct.Prefix.Certificate p root form key b setup extra
                                      outside) ∧
                            ∀ (init : Cryptix.CertiFRI.P3.Digest64),
                              Ix.Cert.Akita.Binding.Direct.Game.Align p root form key b setup init i ∧
                                Ix.Cert.Akita.Binding.Direct.Game.Information p root form key b setup init ∧
                                  Ix.Cert.Akita.Binding.Direct.Game.Conditional p root form key b setup init ∧
                                    (b.shards = 1 →
                                      Ix.Cert.Akita.Binding.Direct.Metered.Bound p root form key b setup init ∧
                                        Ix.Cert.Akita.Binding.Direct.Packed.Bound p root form key b setup init)
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Prefix.accepted_receipt

/--
info: 'Ix.Cert.Akita.Binding.Direct.Prefix.openings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Prefix.openings

/--
info: 'Ix.Cert.Akita.Binding.Direct.Prefix.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Prefix.certificate

/--
info: 'Ix.Cert.Akita.Binding.Direct.Prefix.accepted_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Prefix.accepted_receipt
