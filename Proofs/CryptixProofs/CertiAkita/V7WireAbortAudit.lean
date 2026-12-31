import CryptixProofs.CertiAkita.V7WireDynamic

/-! Simultaneous rejection and conditioned physical estimate. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Window.Start : Type :=
UInt64 × Cryptix.CertiFRI.P3.Digest64 × UInt64 × Fin 8
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Window.Start

/--
info: def Cryptix.CertiAkita.V7.Window.loss : ℝ :=
5 / ↑(2 ^ 2048)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Window.loss

/--
info: def Cryptix.CertiAkita.V7.Window.fails : {X : Type} →
  ((X → Cryptix.CertiAkita.V7.Window.Reply) → Cryptix.CertiAkita.V7.Physical.Hash) →
    Cryptix.CertiAkita.V7.Window.Start → (X → Cryptix.CertiAkita.V7.Window.Reply) → Prop :=
fun {X} eval a H =>
  Cryptix.CertiAkita.V7Sample.ext 64 (Cryptix.CertiAkita.V7.Physical.window (eval H) a.1 a.2.1 a.2.2.1 a.2.2.2) = none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Window.fails

/--
info: def Cryptix.CertiAkita.V7.WireHash.squeeze : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) → UInt64 → Cryptix.CertiFRI.P3.Digest64 → UInt64 ↪ Cryptix.CertiAkita.V7.WireHash.Right sys extra :=
fun sys extra r d =>
  {
    toFun := fun i =>
      Cryptix.CertiAkita.V7.WireHash.rest (Cryptix.CertiAkita.V7.Profile.capped sys) extra
        (Sum.inr (Cryptix.CertiAkita.V7.Physical.Key.squeeze r d i))
        (Cryptix.CertiAkita.V7.WireHash.squeeze._proof_1 sys extra r d i),
    inj' := Cryptix.CertiAkita.V7.WireHash.squeeze._proof_2 sys extra r d }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.squeeze

/--
info: def Cryptix.CertiAkita.V7.WireHash.feed : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.WireHash.Table →
      (Cryptix.CertiAkita.V7.WireHash.Right sys extra → Cryptix.CertiAkita.V7.WireHash.Reply) →
        Cryptix.CertiAkita.V7.Physical.Key → Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝ :=
fun sys extra outside G =>
  Cryptix.CertiAkita.V7.WireHash.transcriptPart
    (Cryptix.CertiAkita.V7.WireHash.only (Cryptix.CertiAkita.V7.Profile.capped sys) extra outside G)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.feed

/--
info: def Cryptix.CertiAkita.V7.WireHash.abort : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.WireHash.Table →
      {U : Type} → U → (Cryptix.CertiAkita.V7.WireHash.Right sys extra → Cryptix.CertiAkita.V7.WireHash.Reply) → Prop :=
fun sys extra outside {U} x G =>
  Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.WireHash.feed sys extra outside G)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.abort

/--
info: def Cryptix.CertiAkita.V7.WireHash.live_missing : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.WireHash.Table →
      {U : Type} →
        Cryptix.CertiFRI.Stark.BatchBounds →
          Cryptix.CertiFRI.P3.Digest64 →
            (U → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
              U → (Cryptix.CertiAkita.V7.WireHash.Right sys extra → Cryptix.CertiAkita.V7.WireHash.Reply) → Prop :=
fun sys extra outside {U} b vk attempt u G =>
  Cryptix.CertiAkita.V7.WireHash.inner sys b vk attempt extra outside u G ∧
    ¬Cryptix.CertiAkita.V7.Physical.Aborted (Cryptix.CertiAkita.V7.WireHash.feed sys extra outside G)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.live_missing

/--
info: def Cryptix.CertiAkita.V7.WireHash.share : ℕ → ℝ :=
fun N => (↑N / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.share

/--
info: def Cryptix.CertiAkita.V7.WireHash.LiveLimit : Cryptix.CertiAkita.V7.System5 →
  ℕ →
    Cryptix.CertiFRI.Stark.BatchBounds →
      Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.V7.WireHash.Table → ℕ → ℝ → Prop :=
fun sys extra b vk outside Q ε =>
  ∀ (U : Type) [inst : Fintype U] (attempt : U → Option Cryptix.CertiAkita.V7.Sponge.Attempt)
    (A :
      Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
        Cryptix.CertiAkita.V7.WireHash.Reply U),
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
        (Cryptix.CertiAkita.V7.WireHash.live_missing sys extra outside b vk attempt) ≤
      ε
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.LiveLimit

/--
info: Cryptix.CertiAkita.V7.Window.count : Fintype.card Cryptix.CertiAkita.V7.Window.Start = 2 ^ 643
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Window.count

/--
info: Cryptix.CertiAkita.V7.Window.distinct : ∀ (i : UInt64), Function.Injective fun t => i + (↑t).toUInt64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Window.distinct

/--
info: @Cryptix.CertiAkita.V7.Window.uniform : ∀ {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  (addr : UInt64 → Cryptix.CertiFRI.P3.Digest64 → UInt64 ↪ X)
  (eval : (X → Cryptix.CertiAkita.V7.Window.Reply) → Cryptix.CertiAkita.V7.Physical.Hash),
  (∀ (H : X → Cryptix.CertiAkita.V7.Window.Reply) (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64) (i : UInt64),
      eval H (Cryptix.CertiAkita.V7.Physical.Key.squeeze r d i) =
        Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H ((addr r d) i))) →
    ∀ (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64) (i : UInt64) (j : Fin 8)
      (test : Cryptix.CertiAkita.V7Sample.Tape 320 → ℝ),
      (Cryptix.CertiFRI.Oracle.Program.avg fun H => test (Cryptix.CertiAkita.V7.Physical.window (eval H) r d i j)) =
        Cryptix.CertiFRI.Oracle.Program.avg test
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Window.uniform

/--
info: @Cryptix.CertiAkita.V7.Window.single : ∀ {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  (addr : UInt64 → Cryptix.CertiFRI.P3.Digest64 → UInt64 ↪ X)
  (eval : (X → Cryptix.CertiAkita.V7.Window.Reply) → Cryptix.CertiAkita.V7.Physical.Hash),
  (∀ (H : X → Cryptix.CertiAkita.V7.Window.Reply) (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64) (i : UInt64),
      eval H (Cryptix.CertiAkita.V7.Physical.Key.squeeze r d i) =
        Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H ((addr r d) i))) →
    ∀ (a : Cryptix.CertiAkita.V7.Window.Start),
      (Cryptix.CertiFRI.Oracle.Program.avg fun H =>
          Cryptix.CertiAkita.V7.Window.flag (Cryptix.CertiAkita.V7.Window.fails eval a H)) <
        Cryptix.CertiAkita.V7.Window.loss
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Window.single

/--
info: @Cryptix.CertiAkita.V7.Window.simultaneous : ∀ {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  (addr : UInt64 → Cryptix.CertiFRI.P3.Digest64 → UInt64 ↪ X)
  (eval : (X → Cryptix.CertiAkita.V7.Window.Reply) → Cryptix.CertiAkita.V7.Physical.Hash),
  (∀ (H : X → Cryptix.CertiAkita.V7.Window.Reply) (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64) (i : UInt64),
      eval H (Cryptix.CertiAkita.V7.Physical.Key.squeeze r d i) =
        Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H ((addr r d) i))) →
    (Cryptix.CertiFRI.Oracle.Program.avg fun H => if Cryptix.CertiAkita.V7.Physical.Exhausted (eval H) then 1 else 0) ≤
      1 / 2 ^ 1402
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Window.simultaneous

/--
info: @Cryptix.CertiAkita.V7.Window.adaptive : ∀ {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  (addr : UInt64 → Cryptix.CertiFRI.P3.Digest64 → UInt64 ↪ X)
  (eval : (X → Cryptix.CertiAkita.V7.Window.Reply) → Cryptix.CertiAkita.V7.Physical.Hash),
  (∀ (H : X → Cryptix.CertiAkita.V7.Window.Reply) (r : UInt64) (d : Cryptix.CertiFRI.P3.Digest64) (i : UInt64),
      eval H (Cryptix.CertiAkita.V7.Physical.Key.squeeze r d i) =
        Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H ((addr r d) i))) →
    ∀ {W : Type} [inst_2 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Cryptix.CertiAkita.V7.Window.Reply W)
      (Q : ℕ) (event : W → (X → Cryptix.CertiAkita.V7.Window.Reply) → Prop),
      (∀ (w : W) (H : X → Cryptix.CertiAkita.V7.Window.Reply),
          event w H → Cryptix.CertiAkita.V7.Physical.Exhausted (eval H)) →
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q event ≤ 1 / 2 ^ 1402
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Window.adaptive

/--
info: Cryptix.CertiAkita.V7.WireHash.reads : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (G : Cryptix.CertiAkita.V7.WireHash.Right sys extra → Cryptix.CertiAkita.V7.WireHash.Reply) (r : UInt64)
  (d : Cryptix.CertiFRI.P3.Digest64) (i : UInt64),
  Cryptix.CertiAkita.V7.WireHash.feed sys extra outside G (Cryptix.CertiAkita.V7.Physical.Key.squeeze r d i) =
    Cryptix.CertiBlake2b.P3Bridge.toP3Digest (G ((Cryptix.CertiAkita.V7.WireHash.squeeze sys extra r d) i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.reads

/--
info: Cryptix.CertiAkita.V7.WireHash.abort_bound : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) {U : Type} [inst : Fintype U]
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra) Cryptix.CertiAkita.V7.WireHash.Reply
      U)
  (Q : ℕ),
  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
      (Cryptix.CertiAkita.V7.WireHash.abort sys extra outside) ≤
    1 / 2 ^ 1402
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.abort_bound

/--
info: Cryptix.CertiAkita.V7.WireHash.live_split : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) {U : Type} [inst : Fintype U]
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra) Cryptix.CertiAkita.V7.WireHash.Reply
      U)
  (Q : ℕ) (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (attempt : U → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
      (Cryptix.CertiAkita.V7.WireHash.inner sys b vk attempt extra outside) ≤
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
        (Cryptix.CertiAkita.V7.WireHash.live_missing sys extra outside b vk attempt) +
      1 / 2 ^ 1402
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.live_split

/--
info: @Cryptix.CertiAkita.V7.WireHash.share_small : ∀ {N : ℕ},
  N ≤ 2 ^ 64 → Cryptix.CertiAkita.V7.WireHash.share N ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.share_small

/--
info: @Cryptix.CertiAkita.V7.WireHash.price_abort : ∀ {N : ℕ},
  1 ≤ N → 1 / 2 ^ 1402 ≤ 1 / 256 * Cryptix.CertiAkita.V7.WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.price_abort

/--
info: @Cryptix.CertiAkita.V7.WireHash.price_outer : ∀ {Q N : ℕ},
  Q + 101 ≤ N → Cryptix.CertiAkita.OuterAir.Paired.Pinned.target Q ≤ Cryptix.CertiAkita.V7.WireHash.share N
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.price_outer

/--
info: Cryptix.CertiAkita.V7.WireHash.with_abort : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (Q : ℕ) {N : ℕ},
  Q + 101 ≤ N →
    Cryptix.CertiAkita.V7.WireHash.LiveLimit sys extra b vk outside Q
        (193 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
      Cryptix.CertiAkita.V7.WireHash.InnerLimit sys b vk extra outside Q
        (194 / 256 * Cryptix.CertiAkita.V7.WireHash.share N)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.with_abort

/--
info: Cryptix.CertiAkita.V7.WireHash.conditional : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
  (A : Cryptix.CertiAkita.V7.WireHash.Strategy sys extra)
  (attempt : Cryptix.CertiAkita.V7.WireHash.Output sys extra → Option Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned permit s table →
      ∀ {cap : Cryptix.CertiAkita.Meter.Cost},
        (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
          ∀ {N : ℕ},
            A.calls + 101 ≤ N →
              N ≤ 2 ^ 64 →
                Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format sys extra) s cap
                    (41 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                  Cryptix.CertiAkita.V7.WireHash.LiveLimit sys extra b vk outside A.calls
                      (193 / 256 * Cryptix.CertiAkita.V7.WireHash.share N) →
                    Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                          (Cryptix.CertiAkita.V7.WireHash.attemptBad sys b vk permit s ctx
                            Cryptix.CertiAkita.V7.Port.frame attempt extra outside) ≤
                        Cryptix.CertiAkita.V7.WireHash.share N ∧
                      Cryptix.CertiAkita.V7.WireHash.share N ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.conditional

/--
info: Cryptix.CertiAkita.V7.WireHash.first_inside : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (H : Cryptix.CertiAkita.V7.WireHash.Table),
  sys.circuits.size = 62 →
    ∀ {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {vk : Cryptix.CertiFRI.P3.Digest64}
      {claims : Array (Array Cryptix.CertiFRI.P3.Goldilocks)},
      Cryptix.CertiAkita.V7.Profile.Receipt sys Cryptix.CertiAkita.V7.Index.dynamicBounds vk claims a →
        ∀ (k : Cryptix.CertiAkita.V7.Physical.Key) (y : Cryptix.CertiBlake2b.P3Bridge.P3Digest64✝),
          (k, y) ∈
              Cryptix.CertiAkita.OracleReplay.trace (Cryptix.CertiAkita.V7.WireHash.transcriptPart H)
                (Cryptix.CertiAkita.V7.Physical.firstProgram (Cryptix.CertiAkita.V7.Profile.capped sys) vk a) →
            (Cryptix.CertiAkita.V7.WireHash.label (Sum.inr (Sum.inr k))).2.size ≤
              Cryptix.CertiAkita.V7.WireHash.span sys extra
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.first_inside

/--
info: Cryptix.CertiAkita.V7.WireHash.first_independent : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ),
  sys.circuits.size = 62 →
    ∀ {a : Cryptix.CertiAkita.V7.Sponge.Attempt} {vk : Cryptix.CertiFRI.P3.Digest64}
      {claims : Array (Array Cryptix.CertiFRI.P3.Goldilocks)},
      Cryptix.CertiAkita.V7.Profile.Receipt sys Cryptix.CertiAkita.V7.Index.dynamicBounds vk claims a →
        ∀
          (H :
            Cryptix.CertiAkita.V7.WireHash.Box (Cryptix.CertiAkita.V7.WireHash.span sys extra) →
              Cryptix.CertiAkita.V7.WireHash.Reply)
          (outside other : Cryptix.CertiAkita.V7.WireHash.Table),
          have program := Cryptix.CertiAkita.V7.Physical.firstProgram (Cryptix.CertiAkita.V7.Profile.capped sys) vk a;
          Cryptix.CertiFRI.Oracle.OracleComp.run
              (Cryptix.CertiAkita.V7.WireHash.transcriptPart (Cryptix.CertiAkita.V7.WireHash.extend outside H))
              program =
            Cryptix.CertiFRI.Oracle.OracleComp.run
              (Cryptix.CertiAkita.V7.WireHash.transcriptPart (Cryptix.CertiAkita.V7.WireHash.extend other H)) program
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.first_independent

/--
info: Cryptix.CertiAkita.V7.WireHash.dynamic_span : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 → Cryptix.CertiAkita.V7.WireHash.span sys extra = max 3134721 extra
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.dynamic_span

/--
info: Cryptix.CertiAkita.V7.WireHash.dynamic_width : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 → Cryptix.CertiAkita.V7.WireHash.width sys 0 = 25078302
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.dynamic_width

/--
info: Cryptix.CertiAkita.V7.WireHash.dynamic_cost : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 →
        ∀ (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) (A : Cryptix.CertiAkita.V7.WireHash.Strategy sys 0),
          Cryptix.CertiAkita.V7.Port.cost B A =
            { time := (Cryptix.CertiAkita.Meter.Circuit.tape A).length + B.code.length + 2 * B.width + 7728909692,
              width := 2 * B.width + 2600045137, calls := A.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.dynamic_cost

/--
info: 'Cryptix.CertiAkita.V7.Window.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Window.count

/--
info: 'Cryptix.CertiAkita.V7.Window.distinct' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Window.distinct

/--
info: 'Cryptix.CertiAkita.V7.Window.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Window.uniform

/--
info: 'Cryptix.CertiAkita.V7.Window.single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Window.single

/--
info: 'Cryptix.CertiAkita.V7.Window.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Window.simultaneous

/--
info: 'Cryptix.CertiAkita.V7.Window.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Window.adaptive

/--
info: 'Cryptix.CertiAkita.V7.WireHash.reads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.reads

/--
info: 'Cryptix.CertiAkita.V7.WireHash.abort_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.abort_bound

/--
info: 'Cryptix.CertiAkita.V7.WireHash.live_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.live_split

/--
info: 'Cryptix.CertiAkita.V7.WireHash.share_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.share_small

/--
info: 'Cryptix.CertiAkita.V7.WireHash.price_abort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.price_abort

/--
info: 'Cryptix.CertiAkita.V7.WireHash.price_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.price_outer

/--
info: 'Cryptix.CertiAkita.V7.WireHash.with_abort' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.with_abort

/--
info: 'Cryptix.CertiAkita.V7.WireHash.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.conditional

/--
info: 'Cryptix.CertiAkita.V7.WireHash.first_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.first_inside

/--
info: 'Cryptix.CertiAkita.V7.WireHash.first_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.first_independent

/--
info: 'Cryptix.CertiAkita.V7.WireHash.dynamic_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.dynamic_span

/--
info: 'Cryptix.CertiAkita.V7.WireHash.dynamic_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.dynamic_width

/--
info: 'Cryptix.CertiAkita.V7.WireHash.dynamic_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.dynamic_cost
