import CheckV7RecordedCertificate

/-! All physical challenge prices and remaining authenticated row and matrix terms. -/

set_option autoImplicit false
set_option pp.proofs true

/--
info: def Ix.Cert.Akita.Binding.Direct.Recorded.Budget : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key → Prop :=
fun k =>
  have cap := Cryptix.CertiAkita.V7.Recovery.cap k.sys Cryptix.CertiAkita.V7.Index.dynamicBounds;
  k.sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound k.sys 5 = 1264 →
      k.sys.fri.maxLogArity ≤ 4 →
        cap = 28212552 ∧
          Cryptix.CertiAkita.V7.WireHash.span k.sys cap = 28212552 ∧
            (∀ (n : ℕ), cap ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys n ↔ cap ≤ n) ∧
              (Cryptix.CertiAkita.V7.WireHash.span k.sys (cap - 1) = 28212551 ∧
                  ¬cap ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys (cap - 1)) ∧
                Cryptix.CertiAkita.V7.WireHash.width k.sys cap + 1 = 225700954 ∧
                  (Cryptix.CertiAkita.V7.WireHash.format k.sys cap).keyWidth = 225863287 ∧
                    ∀ (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
                      (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys cap),
                      Cryptix.CertiAkita.V7.Port.cost B A =
                        {
                          time :=
                            (Cryptix.CertiAkita.Meter.Circuit.tape A).length + B.code.length + 2 * B.width +
                              69119440898,
                          width := 2 * B.width + 23264178190, calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Recorded.Budget

/--
info: def Ix.Cert.Akita.Binding.Direct.Recorded.Information : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Ix.Cert.Akita.Binding.Direct.Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s extra outside =>
  ∀ (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret) (W : Type) [inst : Fintype W]
    (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue) (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver)
    (Q : ℕ)
    (A :
      Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.PhysicalBox k.sys extra)
        Cryptix.CertiAkita.V7.WireHash.Reply W),
    p.cm = Cryptix.CertiAkita.Fp128.commit s (table (Ix.Cert.Akita.Binding.Direct.scope p)) →
      ∃ h,
        (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
            Ix.Cert.Akita.Binding.Direct.Wire.failure p r f k b s issue w
              (Cryptix.CertiAkita.V7.WireHash.extend outside H)) ≤
          (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
                Cryptix.CertiAkita.V7.WireHash.witness s p.context table (fun u => (issue u).packet) w
                  (Cryptix.CertiAkita.V7.WireHash.extend outside H)) +
              21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target Q +
            (Cryptix.CertiAkita.V7.MainPrice.total k.sys b Q +
                (Cryptix.CertiAkita.V7.Recovery.rowScore k.sys extra b k.vkDigest64 outside policy
                    (fun u => Ix.Cert.Akita.Binding.Direct.Game.body? f (issue u)) Q
                    (Cryptix.CertiAkita.Qrom.InputEquiv.simulator
                      (Cryptix.CertiAkita.V7.WireHash.reorder (Cryptix.CertiAkita.V7.Profile.capped k.sys) extra).symm
                      A)
                    h +
                  Cryptix.CertiAkita.V7.RecoverPrice.priced (Cryptix.CertiAkita.V7.Profile.schedule k.sys) Q) +
              1 / 2 ^ 1402)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Recorded.Information

/--
info: def Ix.Cert.Akita.Binding.Direct.Recorded.Measured : Ix.Cert.Akita.Binding.Policy →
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
          ∀ (ε : ℝ),
            Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap ε →
              ∃ h,
                ∀ (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
                  Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                      (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                    ε + 21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target A.calls +
                      (Cryptix.CertiAkita.V7.MainPrice.total k.sys b A.calls +
                          (Cryptix.CertiAkita.V7.Recovery.rowScore k.sys extra b k.vkDigest64 outside policy
                              (Ix.Cert.Akita.Binding.Direct.Wire.original f k extra source) A.calls
                              (Cryptix.CertiAkita.Meter.Circuit.prover A) h +
                            Cryptix.CertiAkita.V7.RecoverPrice.priced (Cryptix.CertiAkita.V7.Profile.schedule k.sys)
                              A.calls) +
                        1 / 2 ^ 1402)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Recorded.Measured

/--
info: def Ix.Cert.Akita.Binding.Direct.Recorded.Curve : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Ix.Cert.Akita.Binding.Direct.Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s extra outside =>
  Cryptix.CertiAkita.V7.MainPrice.tally k.sys b ≤ 2 ^ 50 →
    ∀ (source : Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue)
      (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
      (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys extra) (cap : Cryptix.CertiAkita.Meter.Cost),
      Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
          (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
        p.cm = Cryptix.CertiAkita.Fp128.commit s (table (Ix.Cert.Akita.Binding.Direct.scope p)) →
          (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
            ∀ (N : ℕ),
              A.calls + 101 ≤ N →
                N ≤ 2 ^ 64 →
                  (∀ (ε : ℝ),
                      Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap
                          ε →
                        ∃ h,
                          ∀ (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
                            Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                                (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                              ε + (201 / 256 + 1 / 1024) * Cryptix.CertiAkita.V7.WireHash.share N +
                                Cryptix.CertiAkita.V7.Recovery.rowScore k.sys extra b k.vkDigest64 outside policy
                                  (Ix.Cert.Akita.Binding.Direct.Wire.original f k extra source) A.calls
                                  (Cryptix.CertiAkita.Meter.Circuit.prover A) h) ∧
                    (Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap
                        (41 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                      (∀ (h : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash),
                          ∃ policy,
                            Cryptix.CertiAkita.V7.Recovery.rowScore k.sys extra b k.vkDigest64 outside policy
                                (Ix.Cert.Akita.Binding.Direct.Wire.original f k extra source) A.calls
                                (Cryptix.CertiAkita.Meter.Circuit.prover A) h ≤
                              13 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                        Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                              (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                            Cryptix.CertiAkita.V7.WireHash.share N ∧
                          Cryptix.CertiAkita.V7.WireHash.share N ≤ 1 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Recorded.Curve

/--
info: def Ix.Cert.Akita.Binding.Direct.Recorded.Logs : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Ix.Cert.Akita.Binding.Direct.Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s extra outside =>
  Cryptix.CertiAkita.V7.MainPrice.tally k.sys b ≤ 2 ^ 50 →
    ∀ (source : Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue)
      (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
      (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys extra) (cap : Cryptix.CertiAkita.Meter.Cost),
      Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
          (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
        p.cm = Cryptix.CertiAkita.Fp128.commit s (table (Ix.Cert.Akita.Binding.Direct.scope p)) →
          (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
            ∀ (N : ℕ),
              A.calls + 101 ≤ N →
                N ≤ 2 ^ 64 →
                  ∀ (ε : ℝ),
                    Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap ε →
                      ∃ h,
                        ∀ (choose : Cryptix.CertiAkita.V7.RowLog.Selector),
                          Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                              (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                            ε + (201 / 256 + 1 / 1024) * Cryptix.CertiAkita.V7.WireHash.share N +
                              Cryptix.CertiAkita.V7.Recovery.exposureScore k.sys extra b k.vkDigest64 outside choose
                                (Ix.Cert.Akita.Binding.Direct.Wire.original f k extra source) A.calls
                                (Cryptix.CertiAkita.Meter.Circuit.prover A) h
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Recorded.Logs

/--
info: def Ix.Cert.Akita.Binding.Direct.Recorded.Certificate : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Ix.Cert.Akita.Binding.Direct.Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s extra outside =>
  Ix.Cert.Akita.Binding.Direct.Recorded.Information p r f k b s extra outside ∧
    Ix.Cert.Akita.Binding.Direct.Recorded.Measured p r f k b s extra outside ∧
      Ix.Cert.Akita.Binding.Direct.Recorded.Curve p r f k b s extra outside ∧
        Ix.Cert.Akita.Binding.Direct.Recorded.Logs p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Recorded.Certificate

/--
info: Ix.Cert.Akita.Binding.Direct.Recorded.budget : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key),
  Ix.Cert.Akita.Binding.Direct.Recorded.Budget k
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Recorded.budget

/--
info: Ix.Cert.Akita.Binding.Direct.Recorded.prices : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  Cryptix.CertiAkita.V7.Recovery.Conditions k.sys extra b →
    k.sys.fri.numQueries = 187 →
      Ix.Cert.Akita.Binding.Direct.Recorded.Information p r f k b s extra outside ∧
        Ix.Cert.Akita.Binding.Direct.Recorded.Measured p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Recorded.prices

/--
info: Ix.Cert.Akita.Binding.Direct.Recorded.fields : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) {Q N : ℕ},
  Cryptix.CertiAkita.V7.MainPrice.tally k.sys b ≤ 2 ^ 50 →
    Q + 101 ≤ N →
      N ≤ 2 ^ 64 → Cryptix.CertiAkita.V7.MainPrice.total k.sys b Q ≤ 1 / 1024 * Cryptix.CertiAkita.V7.WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Recorded.fields

/--
info: Ix.Cert.Akita.Binding.Direct.Recorded.numerical : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  Ix.Cert.Akita.Binding.Direct.Recorded.Measured p r f k b s extra outside →
    Ix.Cert.Akita.Binding.Direct.Recorded.Curve p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Recorded.numerical

/--
info: Ix.Cert.Akita.Binding.Direct.Recorded.logs : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  Ix.Cert.Akita.Binding.Direct.Recorded.Curve p r f k b s extra outside →
    Ix.Cert.Akita.Binding.Direct.Recorded.Logs p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Recorded.logs

/--
info: Ix.Cert.Akita.Binding.Direct.Recorded.certificate : ∀ (p : Ix.Cert.Akita.Binding.Policy)
  (r : Ix.Cert.Akita.Binding.Root) (f : Ix.Cert.Akita.Binding.Direct.Form)
  (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  Cryptix.CertiAkita.V7.Recovery.Conditions k.sys extra b →
    k.sys.fri.numQueries = 187 → Ix.Cert.Akita.Binding.Direct.Recorded.Certificate p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Recorded.certificate

/--
info: Ix.Cert.Akita.Binding.Direct.Recorded.accepted_receipt : ∀ (p : Ix.Cert.Akita.Binding.Policy)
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
                        Ix.Cert.Akita.Binding.Direct.Recorded.Budget key ∧
                          (b.shards = 1 →
                              key.sys.fri.numQueries = 187 →
                                (∀ (outside : Cryptix.CertiAkita.V7.WireHash.Table),
                                    Ix.Cert.Akita.Binding.Direct.Recorded.Certificate p root form key b setup
                                      (Cryptix.CertiAkita.V7.Recovery.cap key.sys b) outside) ∧
                                  ∀ (extra : ℕ) (outside : Cryptix.CertiAkita.V7.WireHash.Table),
                                    Cryptix.CertiAkita.V7.Recovery.cap key.sys b ≤
                                        Cryptix.CertiAkita.V7.WireHash.span key.sys extra →
                                      Ix.Cert.Akita.Binding.Direct.Recorded.Certificate p root form key b setup extra
                                        outside) ∧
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
#check @Ix.Cert.Akita.Binding.Direct.Recorded.accepted_receipt

/--
info: 'Ix.Cert.Akita.Binding.Direct.Recorded.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Recorded.budget

/--
info: 'Ix.Cert.Akita.Binding.Direct.Recorded.prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Recorded.prices

/--
info: 'Ix.Cert.Akita.Binding.Direct.Recorded.fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Recorded.fields

/--
info: 'Ix.Cert.Akita.Binding.Direct.Recorded.numerical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Recorded.numerical

/--
info: 'Ix.Cert.Akita.Binding.Direct.Recorded.logs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Recorded.logs

/--
info: 'Ix.Cert.Akita.Binding.Direct.Recorded.certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Recorded.certificate

/--
info: 'Ix.Cert.Akita.Binding.Direct.Recorded.accepted_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Recorded.accepted_receipt
