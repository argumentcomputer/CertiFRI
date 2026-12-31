import CryptixProofs.CertiAkita.V7NarrowMeter

/-! Quantum support reduction and smaller port costs. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Narrow.Domain : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.Stark.BatchBounds → Type :=
fun sys b => Cryptix.CertiAkita.OuterAir.Paired.Public.Domain ⊕ Cryptix.CertiAkita.V7.Support.Small sys b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Narrow.Domain

/--
info: def Cryptix.CertiAkita.V7.Narrow.embedding : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiAkita.V7.Narrow.Domain sys b ↪ Cryptix.CertiAkita.V7.Combined.Domain sys b :=
fun sys b =>
  (Function.Embedding.refl Cryptix.CertiAkita.OuterAir.Paired.Public.Domain).sumMap
    { toFun := Subtype.val, inj' := Cryptix.CertiAkita.V7.Narrow.embedding._proof_1 sys b }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Narrow.embedding

/--
info: def Cryptix.CertiAkita.V7.Narrow.expand : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiAkita.V7.Narrow.Hash sys b → Cryptix.CertiAkita.V7.Combined.Hash sys b :=
fun sys b G => Sum.elim (G ∘ Sum.inl) (Cryptix.CertiAkita.V7.Support.extend sys b (G ∘ Sum.inr))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Narrow.expand

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Narrow.format : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiAkita.Meter.Format
      (Cryptix.CertiAkita.OuterAir.Paired.Family.Domain Cryptix.CertiAkita.OuterAir.Paired.Public.Statement ⊕
        Cryptix.CertiAkita.V7.Support.Small sys b)
      Cryptix.CertiBlake2b.Digest64
      (Cryptix.CertiAkita.V7.Port.OutputWord (Cryptix.CertiAkita.V7.Support.width sys b + 1))
      (Option Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Witness) :=
fun sys b => Cryptix.CertiAkita.V7.Port.format (Cryptix.CertiAkita.V7.Support.embedding sys b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Narrow.format

/--
info: def Cryptix.CertiAkita.V7.Narrow.realization : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} →
      {ctx : Cryptix.CertiAkita.V7.Checked.D → Cryptix.CertiAkita.OuterGkr.Context} →
        {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} →
          (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) →
            Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
                (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) →
              Cryptix.CertiAkita.Meter.Realization
                (Cryptix.CertiAkita.V7.Port.format (Cryptix.CertiAkita.V7.Support.embedding sys b))
                Cryptix.CertiAkita.V7.Port.frame
                (fun b_1 =>
                  Cryptix.CertiAkita.OuterAir.Sequence.move Sum.inl
                    (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table b_1))
                100 :=
fun sys b {s} {ctx} {table} B proof =>
  Cryptix.CertiAkita.V7.Port.lift (Cryptix.CertiAkita.V7.Support.embedding sys b) B
    (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) proof
    (Cryptix.CertiAkita.OuterAir.Paired.Public.extract_cost s ctx table)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Narrow.realization

/--
info: Cryptix.CertiAkita.V7.Narrow.section_eq : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (G : Cryptix.CertiAkita.V7.Narrow.Hash sys b),
  Cryptix.CertiAkita.V7.Narrow.expand sys b G ∘ ⇑(Cryptix.CertiAkita.V7.Narrow.embedding sys b) = G
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Narrow.section_eq

/--
info: Cryptix.CertiAkita.V7.Narrow.on_outer : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (H : Cryptix.CertiAkita.V7.Combined.Hash sys b),
  Cryptix.CertiAkita.V7.Narrow.expand sys b (H ∘ ⇑(Cryptix.CertiAkita.V7.Narrow.embedding sys b)) ∘ Sum.inl =
    H ∘ Sum.inl
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Narrow.on_outer

/--
info: Cryptix.CertiAkita.V7.Narrow.on_inner : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (H : Cryptix.CertiAkita.V7.Combined.Hash sys b) (x : Cryptix.CertiAkita.V7.Support.Small sys b),
  Cryptix.CertiAkita.V7.Narrow.expand sys b (H ∘ ⇑(Cryptix.CertiAkita.V7.Narrow.embedding sys b)) (Sum.inr ↑x) =
    H (Sum.inr ↑x)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Narrow.on_inner

/--
info: Cryptix.CertiAkita.V7.Narrow.packed : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (init : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      ∀ (counts : Cryptix.CertiAkita.V7.Sponge.X (Cryptix.CertiAkita.V7.Profile.capped sys) b → ℕ)
        (H : Cryptix.CertiAkita.V7.Combined.Hash sys b) (a : Cryptix.CertiAkita.V7.Sponge.Attempt),
        Cryptix.CertiAkita.V7.Profile.covered sys b a = true →
          have verify := fun T =>
            Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init
              Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel (Cryptix.CertiAkita.V7.Profile.capped sys) true
              (Cryptix.CertiAkita.V7Duplex.Pack.source counts (Cryptix.CertiBlake2b.P3Bridge.toP3Digest ∘ T ∘ Sum.inr))
              a;
          verify (Cryptix.CertiAkita.V7.Narrow.expand sys b (H ∘ ⇑(Cryptix.CertiAkita.V7.Narrow.embedding sys b))) =
            verify H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Narrow.packed

/--
info: Cryptix.CertiAkita.V7.Narrow.probability_eq : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) {W : Type} [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.Narrow.Domain sys b) Cryptix.CertiAkita.V7.Checked.D W)
  (Q : ℕ) (P : W → Cryptix.CertiAkita.V7.Combined.Hash sys b → Prop),
  (∀ (w : W) (T : Cryptix.CertiAkita.V7.Combined.Domain sys b → Cryptix.CertiAkita.V7.Checked.D),
      P w (Cryptix.CertiAkita.V7.Narrow.expand sys b (T ∘ ⇑(Cryptix.CertiAkita.V7.Narrow.embedding sys b))) ↔ P w T) →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w G =>
        P w (Cryptix.CertiAkita.V7.Narrow.expand sys b G)) =
      Cryptix.CertiAkita.Qrom.probability
        (Cryptix.CertiAkita.Qrom.InputEmbed.simulator (Cryptix.CertiAkita.V7.Narrow.embedding sys b) A)
        Cryptix.CertiAkita.Qrom.xor Q P
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Narrow.probability_eq

/--
info: Cryptix.CertiAkita.V7.Narrow.charged : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiAkita.V7.Checked.D → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
  (body :
    Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table))
  (A : Cryptix.CertiAkita.V7.Narrow.Strategy sys b),
  (Cryptix.CertiAkita.V7.Narrow.realization sys b B body).cost A = Cryptix.CertiAkita.V7.Port.cost B A
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Narrow.charged

/--
info: Cryptix.CertiAkita.V7.Narrow.witness_bound : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiAkita.V7.Checked.D → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor),
  Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) →
    ∀ (A : Cryptix.CertiAkita.V7.Narrow.Strategy sys b) {cap : Cryptix.CertiAkita.Meter.Cost} {ε : ℝ},
      (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
        Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.Narrow.format sys b) s cap ε →
          (Cryptix.CertiAkita.Qrom.probability (Cryptix.CertiAkita.Meter.Circuit.prover A) Cryptix.CertiAkita.Qrom.xor
              A.calls fun w H =>
              Cryptix.CertiAkita.OuterAir.Paired.Public.found s ctx table Cryptix.CertiAkita.V7.Port.frame w
                (H ∘ Sum.inl)) ≤
            ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Narrow.witness_bound

/--
info: Cryptix.CertiAkita.V7.Narrow.stable : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiAkita.V7.Checked.D → Cryptix.CertiAkita.OuterGkr.Context} (init : Cryptix.CertiFRI.P3.Digest64)
  (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
  (attempt : Cryptix.CertiAkita.V7.Narrow.Output sys b → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
    Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
      ∀ (w : Cryptix.CertiAkita.V7.Narrow.Output sys b) (T : Cryptix.CertiAkita.V7.Combined.Hash sys b),
        Cryptix.CertiAkita.V7.Combined.bad sys b init permit s ctx Cryptix.CertiAkita.V7.Port.frame attempt w
            (Cryptix.CertiAkita.V7.Narrow.expand sys b (T ∘ ⇑(Cryptix.CertiAkita.V7.Narrow.embedding sys b))) ↔
          Cryptix.CertiAkita.V7.Combined.bad sys b init permit s ctx Cryptix.CertiAkita.V7.Port.frame attempt w T
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Narrow.stable

/--
info: Cryptix.CertiAkita.V7.Narrow.conditional : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiAkita.V7.Checked.D → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor),
  Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) →
    ∀ (A : Cryptix.CertiAkita.V7.Narrow.Strategy sys b) (init : Cryptix.CertiFRI.P3.Digest64)
      (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
      (attempt : Cryptix.CertiAkita.V7.Narrow.Output sys b → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
      Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned permit s table →
        Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
          Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
            ∀ {cap : Cryptix.CertiAkita.Meter.Cost},
              (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
                Cryptix.CertiAkita.V7.Combined.total sys b A.calls ≤ 2 ^ 64 →
                  Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.Narrow.format sys b) s cap
                      (41 / 256 * Cryptix.CertiAkita.V7.Combined.share sys b A.calls) →
                    (Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor fun w H =>
                          Cryptix.CertiAkita.V7.Combined.bad sys b init permit s ctx Cryptix.CertiAkita.V7.Port.frame
                            attempt w (Cryptix.CertiAkita.V7.Narrow.expand sys b H)) ≤
                        Cryptix.CertiAkita.V7.Combined.share sys b A.calls ∧
                      Cryptix.CertiAkita.V7.Combined.share sys b A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Narrow.conditional

/--
info: Cryptix.CertiAkita.V7.Narrow.dynamic_cost : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.numQueries = 187 →
        sys.fri.maxLogArity ≤ 4 →
          sys.fri.logFinalPolyLen = 8 →
            ∀ (adv : Cryptix.CertiAkita.V7.Narrow.Strategy sys Cryptix.CertiAkita.V7.Index.dynamicBounds),
              Cryptix.CertiAkita.V7.Port.cost B adv =
                {
                  time :=
                    (Cryptix.CertiAkita.Meter.Circuit.tape adv).length + B.code.length + 2 * B.width + 84558961904,
                  width := 2 * B.width + 28461141143, calls := adv.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Narrow.dynamic_cost

/--
info: 'Cryptix.CertiAkita.V7.Narrow.section_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Narrow.section_eq

/--
info: 'Cryptix.CertiAkita.V7.Narrow.on_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Narrow.on_outer

/--
info: 'Cryptix.CertiAkita.V7.Narrow.on_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Narrow.on_inner

/--
info: 'Cryptix.CertiAkita.V7.Narrow.packed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Narrow.packed

/--
info: 'Cryptix.CertiAkita.V7.Narrow.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Narrow.probability_eq

/--
info: 'Cryptix.CertiAkita.V7.Narrow.charged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Narrow.charged

/--
info: 'Cryptix.CertiAkita.V7.Narrow.witness_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Narrow.witness_bound

/--
info: 'Cryptix.CertiAkita.V7.Narrow.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Narrow.stable

/--
info: 'Cryptix.CertiAkita.V7.Narrow.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Narrow.conditional

/--
info: 'Cryptix.CertiAkita.V7.Narrow.dynamic_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Narrow.dynamic_cost
