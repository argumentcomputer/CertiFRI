import CheckV7PrefixPort

/-! Physical admission costs and remaining premises. -/

set_option autoImplicit false
set_option pp.proofs true

/--
info: def Ix.Cert.Akita.Binding.Direct.Prefix.Information : Ix.Cert.Akita.Binding.Policy →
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
                Cryptix.CertiAkita.V7.WireHash.pcsScore k.sys b k.vkDigest64
                  (fun u => Ix.Cert.Akita.Binding.Direct.Game.body? f (issue u)) extra outside Q
                  (Cryptix.CertiAkita.Qrom.InputEquiv.simulator
                    (Cryptix.CertiAkita.V7.WireHash.reorder (Cryptix.CertiAkita.V7.Profile.capped k.sys) extra).symm A)
                  policy h +
              1 / 2 ^ 1402)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Prefix.Information

/--
info: def Ix.Cert.Akita.Binding.Direct.Prefix.Measured : Ix.Cert.Akita.Binding.Policy →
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
          (∀ (ε : ℝ),
              Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap ε →
                ∃ h,
                  ∀ (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
                    Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                        (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                      ε + 21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target A.calls +
                        (Cryptix.CertiAkita.V7.MainPrice.total k.sys b A.calls +
                            Cryptix.CertiAkita.V7.WireHash.pcsScore k.sys b k.vkDigest64
                              (Ix.Cert.Akita.Binding.Direct.Wire.original f k extra source) extra outside A.calls
                              (Cryptix.CertiAkita.Meter.Circuit.prover A) policy h +
                          1 / 2 ^ 1402)) ∧
            ∀ (N : ℕ),
              A.calls + 101 ≤ N →
                N ≤ 2 ^ 64 →
                  (∃ policy,
                      Cryptix.CertiAkita.V7.PrefixPrice.PcsLimit k.sys extra b k.vkDigest64 outside policy A.calls
                        (Cryptix.CertiAkita.V7.MainPrice.remaining k.sys b A.calls N)) →
                    Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap
                        (41 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                      Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                            (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                          Cryptix.CertiAkita.V7.WireHash.share N ∧
                        Cryptix.CertiAkita.V7.WireHash.share N ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Prefix.Measured

/--
info: def Ix.Cert.Akita.Binding.Direct.Prefix.Dynamic : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Ix.Cert.Akita.Binding.Direct.Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s extra outside =>
  b = Cryptix.CertiAkita.V7.Index.dynamicBounds →
    Cryptix.CertiAkita.V7.MainPrice.check k.sys = true →
      ∀ (source : Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue)
        (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver)
        (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys extra)
        (cap : Cryptix.CertiAkita.Meter.Cost),
        Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
            (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
          p.cm = Cryptix.CertiAkita.Fp128.commit s (table (Ix.Cert.Akita.Binding.Direct.scope p)) →
            (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
              ∀ (N : ℕ),
                A.calls + 101 ≤ N →
                  N ≤ 2 ^ 64 →
                    Cryptix.CertiAkita.V7.MainPrice.total k.sys b A.calls ≤
                        1220609 / 2 ^ 40 * Cryptix.CertiAkita.V7.WireHash.share N ∧
                      (∀ (ε : ℝ),
                          Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s
                              cap ε →
                            ∃ h,
                              (∃ policy,
                                  Cryptix.CertiAkita.V7.WireHash.pcsScore k.sys b k.vkDigest64
                                      (Ix.Cert.Akita.Binding.Direct.Wire.original f k extra source) extra outside
                                      A.calls (Cryptix.CertiAkita.Meter.Circuit.prover A) policy h ≤
                                    3 / 4 * Cryptix.CertiAkita.V7.WireHash.share N) →
                                Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                                    (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                                  ε + 215 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) ∧
                        ((∃ policy,
                            Cryptix.CertiAkita.V7.PrefixPrice.PcsLimit k.sys extra b k.vkDigest64 outside policy A.calls
                              (3 / 4 * Cryptix.CertiAkita.V7.WireHash.share N)) →
                          Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s
                              cap (41 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                            Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                                  (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                                Cryptix.CertiAkita.V7.WireHash.share N ∧
                              Cryptix.CertiAkita.V7.WireHash.share N ≤ 1 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Prefix.Dynamic

/--
info: def Ix.Cert.Akita.Binding.Direct.Prefix.Budget : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key → Prop :=
fun k =>
  have cap := Cryptix.CertiAkita.V7.PrefixChain.cap k.sys Cryptix.CertiAkita.V7.Index.dynamicBounds;
  k.sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound k.sys 5 = 1264 →
      k.sys.fri.maxLogArity ≤ 4 →
        cap = 6269512 ∧
          Cryptix.CertiAkita.V7.WireHash.span k.sys cap = 6269512 ∧
            (∀ (n : ℕ), cap ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys n ↔ cap ≤ n) ∧
              (Cryptix.CertiAkita.V7.WireHash.span k.sys (cap - 1) = 6269511 ∧
                  ¬cap ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys (cap - 1)) ∧
                Cryptix.CertiAkita.V7.WireHash.width k.sys cap + 1 = 50156632 ∧
                  (Cryptix.CertiAkita.V7.WireHash.format k.sys cap).keyWidth = 50318965 ∧
                    ∀ (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
                      (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys cap),
                      Cryptix.CertiAkita.V7.Port.cost B A =
                        {
                          time :=
                            (Cryptix.CertiAkita.Meter.Circuit.tape A).length + B.code.length + 2 * B.width +
                              15402878366,
                          width := 2 * B.width + 5183113024, calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Prefix.Budget

/--
info: def Ix.Cert.Akita.Binding.Direct.Prefix.Security : Ix.Cert.Akita.Binding.Policy →
  Ix.Cert.Akita.Binding.Root →
    Ix.Cert.Akita.Binding.Direct.Form →
      Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiAkita.OuterAir.FirstFold.Setup → ℕ → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun p r f k b s extra outside =>
  Ix.Cert.Akita.Binding.Direct.Prefix.Information p r f k b s extra outside ∧
    Ix.Cert.Akita.Binding.Direct.Prefix.Measured p r f k b s extra outside ∧
      Ix.Cert.Akita.Binding.Direct.Prefix.Dynamic p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#print Ix.Cert.Akita.Binding.Direct.Prefix.Security

/--
info: Ix.Cert.Akita.Binding.Direct.Prefix.physical : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap k.sys b ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys extra →
          ∀ (W : Type) [inst : Fintype W] (issue : W → Ix.Cert.Akita.Binding.QromBridge.Issue)
            (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) (Q : ℕ)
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
                        Cryptix.CertiAkita.V7.WireHash.pcsScore k.sys b k.vkDigest64
                          (fun u => Ix.Cert.Akita.Binding.Direct.Game.body? f (issue u)) extra outside Q
                          (Cryptix.CertiAkita.Qrom.InputEquiv.simulator
                            (Cryptix.CertiAkita.V7.WireHash.reorder (Cryptix.CertiAkita.V7.Profile.capped k.sys)
                                extra).symm
                            A)
                          policy h +
                      1 / 2 ^ 1402)
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Prefix.physical

/--
info: Ix.Cert.Akita.Binding.Direct.Prefix.residual : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap k.sys b ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys extra →
          ∀ (source : Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue)
            (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver)
            (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
            (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys extra),
            Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
                (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
              p.cm = Cryptix.CertiAkita.Fp128.commit s (table (Ix.Cert.Akita.Binding.Direct.scope p)) →
                ∀ {cap : Cryptix.CertiAkita.Meter.Cost},
                  (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
                    ∀ {ε : ℝ},
                      Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s cap
                          ε →
                        ∃ h,
                          Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                              (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                            ε + 21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target A.calls +
                              (Cryptix.CertiAkita.V7.MainPrice.total k.sys b A.calls +
                                  Cryptix.CertiAkita.V7.WireHash.pcsScore k.sys b k.vkDigest64
                                    (Ix.Cert.Akita.Binding.Direct.Wire.original f k extra source) extra outside A.calls
                                    (Cryptix.CertiAkita.Meter.Circuit.prover A) policy h +
                                1 / 2 ^ 1402)
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Prefix.residual

/--
info: Ix.Cert.Akita.Binding.Direct.Prefix.conditional : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (policy : Cryptix.CertiAkita.V7.PrefixPrice.Interpret),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap k.sys b ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys extra →
          ∀ (source : Cryptix.CertiAkita.V7.WireHash.Output k.sys extra → Ix.Cert.Akita.Binding.QromBridge.Issue)
            (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver)
            (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
            (A : Cryptix.CertiAkita.V7.WireHash.Strategy k.sys extra),
            Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
                (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s p.context table) →
              p.cm = Cryptix.CertiAkita.Fp128.commit s (table (Ix.Cert.Akita.Binding.Direct.scope p)) →
                ∀ {cap : Cryptix.CertiAkita.Meter.Cost},
                  (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
                    ∀ {N : ℕ},
                      A.calls + 101 ≤ N →
                        N ≤ 2 ^ 64 →
                          Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format k.sys extra) s
                              cap (41 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                            ∀ {ε : ℝ},
                              ε ≤ Cryptix.CertiAkita.V7.MainPrice.remaining k.sys b A.calls N →
                                Cryptix.CertiAkita.V7.PrefixPrice.PcsLimit k.sys extra b k.vkDigest64 outside policy
                                    A.calls ε →
                                  Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                                        (Ix.Cert.Akita.Binding.Direct.Wire.fails p r f k b s extra outside source) ≤
                                      Cryptix.CertiAkita.V7.WireHash.share N ∧
                                    Cryptix.CertiAkita.V7.WireHash.share N ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Prefix.conditional

/--
info: Ix.Cert.Akita.Binding.Direct.Prefix.prices : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap k.sys b ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys extra →
          Ix.Cert.Akita.Binding.Direct.Prefix.Information p r f k b s extra outside ∧
            Ix.Cert.Akita.Binding.Direct.Prefix.Measured p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Prefix.prices

/--
info: Ix.Cert.Akita.Binding.Direct.Prefix.dynamic : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap k.sys b ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys extra →
          Ix.Cert.Akita.Binding.Direct.Prefix.Dynamic p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Prefix.dynamic

/--
info: Ix.Cert.Akita.Binding.Direct.Prefix.budget : ∀ (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key),
  Ix.Cert.Akita.Binding.Direct.Prefix.Budget k
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Prefix.budget

/--
info: Ix.Cert.Akita.Binding.Direct.Prefix.security : ∀ (p : Ix.Cert.Akita.Binding.Policy) (r : Ix.Cert.Akita.Binding.Root)
  (f : Ix.Cert.Akita.Binding.Direct.Form) (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table),
  b.shards = 1 →
    Cryptix.CertiAkita.V7.Profile.prepared k.sys b = true →
      Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped k.sys) b = true →
        Cryptix.CertiAkita.V7.PrefixChain.cap k.sys b ≤ Cryptix.CertiAkita.V7.WireHash.span k.sys extra →
          Ix.Cert.Akita.Binding.Direct.Prefix.Security p r f k b s extra outside
-/
#guard_msgs (whitespace := lax) in
#check @Ix.Cert.Akita.Binding.Direct.Prefix.security

/--
info: 'Ix.Cert.Akita.Binding.Direct.Prefix.physical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Prefix.physical

/--
info: 'Ix.Cert.Akita.Binding.Direct.Prefix.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Prefix.residual

/--
info: 'Ix.Cert.Akita.Binding.Direct.Prefix.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Prefix.conditional

/--
info: 'Ix.Cert.Akita.Binding.Direct.Prefix.prices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Prefix.prices

/--
info: 'Ix.Cert.Akita.Binding.Direct.Prefix.dynamic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Prefix.dynamic

/--
info: 'Ix.Cert.Akita.Binding.Direct.Prefix.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Prefix.budget

/--
info: 'Ix.Cert.Akita.Binding.Direct.Prefix.security' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Akita.Binding.Direct.Prefix.security
