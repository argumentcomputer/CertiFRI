import CryptixProofs.CertiAkita.V7Meter

/-!
# Locks for combined comparison, accepted witnesses and matrix metering
-/

open Cryptix.CertiAkita

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Checked.Index : V7.System5 → Cryptix.CertiFRI.Stark.BatchBounds → Type :=
fun sys b => V7.Sponge.Scalar (V7.Profile.capped sys) b
-/
#guard_msgs (whitespace := lax) in
#print V7.Checked.Index

/--
info: def Cryptix.CertiAkita.V7.Checked.oracle : (sys : V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (V7.Checked.Index sys b → V7.Checked.D) →
      (q :
          Cryptix.CertiFRI.Oracle.SpongeQuery
            (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg Cryptix.CertiFRI.P3.Goldilocks
              Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64)
            Cryptix.CertiFRI.P3.Digest64
            (Cryptix.CertiFRI.Oracle.HashQuery Cryptix.CertiFRI.P3.Fp5Model Cryptix.CertiFRI.P3.Digest64)) →
        Cryptix.CertiFRI.Exec.Stark.STAnsSponge Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.GoldilocksExt5
          Cryptix.CertiFRI.P3.Digest64 Cryptix.CertiFRI.P3.Fp5Model 32 ((V7.Profile.capped sys).fri.numQueries + 1) 32
          q :=
fun sys b H =>
  V7.Sponge.oracle (V7.Profile.capped sys) b
    (V7.Sponge.blocks (V7.Profile.capped sys) b (Cryptix.CertiBlake2b.P3Bridge.toP3Digest ∘ H))
-/
#guard_msgs (whitespace := lax) in
#print V7.Checked.oracle

/--
info: def Cryptix.CertiAkita.V7.Checked.usage : V7.System5 → Cryptix.CertiFRI.Stark.BatchBounds → ℕ :=
fun sys b => V7.Sponge.calls (V7.Profile.capped sys) b
-/
#guard_msgs (whitespace := lax) in
#print V7.Checked.usage

/--
info: def Cryptix.CertiAkita.V7.Checked.Good : V7.System5 → V7.Sponge.Attempt → Prop :=
fun sys bdy =>
  Cryptix.CertiFRI.Qrom.BatchHasWitness Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel (V7.Profile.capped sys) bdy
-/
#guard_msgs (whitespace := lax) in
#print V7.Checked.Good

/--
info: def Cryptix.CertiAkita.V7.Checked.Accepted : (sys : V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiFRI.P3.Digest64 → V7.Sponge.Attempt → (V7.Checked.Index sys b → V7.Checked.D) → Prop :=
fun sys b init a H =>
  V7.Profile.covered sys b a = true ∧
    Cryptix.CertiFRI.Exec.Stark.batchPinnedPrunedSpongeAccepts init Cryptix.CertiFRI.P3.GoldilocksExt5.starkModel
        (V7.Profile.capped sys) true (V7.Checked.oracle sys b H) a =
      true
-/
#guard_msgs (whitespace := lax) in
#print V7.Checked.Accepted

/--
info: def Cryptix.CertiAkita.V7.Checked.bad : (sys : V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiFRI.P3.Digest64 →
      {W : Type} → (W → Option V7.Sponge.Attempt) → W → (V7.Checked.Index sys b → V7.Checked.D) → Prop :=
fun sys b init {W} attempt w H => ∃ a, attempt w = some a ∧ V7.Checked.Accepted sys b init a H ∧ ¬V7.Checked.Good sys a
-/
#guard_msgs (whitespace := lax) in
#print V7.Checked.bad

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Combined.Domain : V7.System5 → Cryptix.CertiFRI.Stark.BatchBounds → Type :=
fun sys b => OuterAir.Paired.Public.Domain ⊕ V7.Checked.Index sys b
-/
#guard_msgs (whitespace := lax) in
#print V7.Combined.Domain

/--
info: def Cryptix.CertiAkita.V7.Combined.fails : (sys : V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiFRI.P3.Digest64 →
      {W : Type} →
        (OuterAir.Paired.Public.Statement → Bool) →
          OuterAir.FirstFold.Setup →
            (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
              (W → ByteArray) →
                (W → Option V7.Sponge.Attempt) → W → OuterAir.Paired.Public.Hash → V7.Combined.Inner sys b → Prop :=
fun sys b init {W} permit s ctx packet attempt w H G =>
  ∃ a,
    attempt w = some a ∧
      Cryptix.CertiFRI.Oracle.OracleComp.run H (OuterAir.Paired.Public.real permit s ctx (packet w)) = true ∧
        V7.Checked.Accepted sys b init a G ∧
          ¬(V7.Checked.Good sys a ∧
              ∃ g, OuterAir.Paired.Public.Relation s ctx (OuterAir.Paired.Public.label (packet w)) g)
-/
#guard_msgs (whitespace := lax) in
#print V7.Combined.fails

/--
info: def Cryptix.CertiAkita.V7.Combined.bad : (sys : V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiFRI.P3.Digest64 →
      {W : Type} →
        (OuterAir.Paired.Public.Statement → Bool) →
          OuterAir.FirstFold.Setup →
            (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
              (W → ByteArray) → (W → Option V7.Sponge.Attempt) → W → V7.Combined.Hash sys b → Prop :=
fun sys b init {W} permit s ctx packet attempt w H =>
  V7.Combined.fails sys b init permit s ctx packet attempt w (H ∘ Sum.inl) (H ∘ Sum.inr)
-/
#guard_msgs (whitespace := lax) in
#print V7.Combined.bad

/--
info: def Cryptix.CertiAkita.V7.Combined.witness : (sys : V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    {W : Type} →
      OuterAir.FirstFold.Setup →
        (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
          OuterAir.Paired.Public.Resolver → (W → ByteArray) → W → V7.Combined.Hash sys b → Prop :=
fun sys b {W} s ctx table packet w H => OuterAir.Paired.Public.found s ctx table packet w (H ∘ Sum.inl)
-/
#guard_msgs (whitespace := lax) in
#print V7.Combined.witness

/--
info: def Cryptix.CertiAkita.V7.Combined.total : V7.System5 → Cryptix.CertiFRI.Stark.BatchBounds → ℕ → ℕ :=
fun sys b queries => V7.Combined.checks queries (V7.Checked.usage sys b)
-/
#guard_msgs (whitespace := lax) in
#print V7.Combined.total

/--
info: def Cryptix.CertiAkita.V7.Combined.share : V7.System5 → Cryptix.CertiFRI.Stark.BatchBounds → ℕ → ℝ :=
fun sys b queries => V7.Combined.curve queries (V7.Checked.usage sys b)
-/
#guard_msgs (whitespace := lax) in
#print V7.Combined.share

/--
info: def Cryptix.CertiAkita.V7.Combined.extractor : (sys : V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    OuterAir.FirstFold.Setup →
      (Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) →
        OuterAir.Paired.Public.Resolver →
          ByteArray →
            OuterAir.Sequence.Comp (V7.Combined.Domain sys b) (Option OuterAir.Paired.Pinned.MatrixWitness.Witness) :=
fun sys b s ctx table bs => OuterAir.Sequence.move Sum.inl (OuterAir.Paired.Public.extract s ctx table bs)
-/
#guard_msgs (whitespace := lax) in
#print V7.Combined.extractor

/--
info: V7.Checked.coverage : ∀ (sys : V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (a : V7.Sponge.Attempt),
  V7.Profile.covered sys b a = true →
    Cryptix.CertiFRI.Exec.Stark.BatchCoveredPinned (V7.Profile.capped sys) b.toBounds a
-/
#guard_msgs (whitespace := lax) in
#check @V7.Checked.coverage

/--
info: V7.Checked.witness : ∀ (sys : V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  {W : Type} (attempt : W → Option V7.Sponge.Attempt) [inst : Fintype W]
  (A : Qrom.Prover (V7.Checked.Index sys b) V7.Checked.D W) (Q : ℕ),
  V7.Profile.prepared sys b = true →
    V7.FixedKey.check (V7.Profile.capped sys) b = true →
      Q + 1 + V7.Checked.usage sys b ≤ 2 ^ 128 →
        Qrom.probability A Qrom.xor Q (V7.Checked.bad sys b init attempt) ≤
          194 / 256 * (↑(Q + V7.Checked.usage sys b + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @V7.Checked.witness

/--
info: V7.Combined.inner_bound : ∀ (sys : V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (init : Cryptix.CertiFRI.P3.Digest64) {W : Type} (attempt : W → Option V7.Sponge.Attempt) [inst : Fintype W]
  (A : Qrom.Joint OuterAir.Paired.Public.Domain (V7.Checked.Index sys b) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  V7.Profile.prepared sys b = true →
    V7.FixedKey.check (V7.Profile.capped sys) b = true →
      Q + 1 + V7.Checked.usage sys b ≤ 2 ^ 128 →
        (A.probability₂ Qrom.xor Q fun w x G => V7.Checked.bad sys b init attempt w G) ≤
          194 / 256 * (↑(Q + V7.Checked.usage sys b + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @V7.Combined.inner_bound

/--
info: V7.Combined.outer_bound : ∀ (sys : V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) {W : Type}
  (permit : OuterAir.Paired.Public.Statement → Bool) (s : OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (table : OuterAir.Paired.Public.Resolver)
  (packet : W → ByteArray) [inst : Fintype W]
  (A : Qrom.Joint OuterAir.Paired.Public.Domain (V7.Checked.Index sys b) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  OuterAir.Paired.Public.Assigned permit s table →
    (A.probability₂ Qrom.xor Q fun w H x => OuterAir.Paired.Public.unsound permit s ctx packet w H) ≤
      (A.probability₂ Qrom.xor Q fun w H x => OuterAir.Paired.Public.found s ctx table packet w H) +
        21 / 256 * OuterAir.Paired.Pinned.target Q
-/
#guard_msgs (whitespace := lax) in
#check @V7.Combined.outer_bound

/--
info: V7.Combined.joint : ∀ (sys : V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  {W : Type} (permit : OuterAir.Paired.Public.Statement → Bool) (s : OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (table : OuterAir.Paired.Public.Resolver)
  (packet : W → ByteArray) (attempt : W → Option V7.Sponge.Attempt) [inst : Fintype W]
  (A : Qrom.Joint OuterAir.Paired.Public.Domain (V7.Checked.Index sys b) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  OuterAir.Paired.Public.Assigned permit s table →
    V7.Profile.prepared sys b = true →
      V7.FixedKey.check (V7.Profile.capped sys) b = true →
        Q + 1 + V7.Checked.usage sys b ≤ 2 ^ 128 →
          A.probability₂ Qrom.xor Q (V7.Combined.fails sys b init permit s ctx packet attempt) ≤
            (A.probability₂ Qrom.xor Q fun w H x => OuterAir.Paired.Public.found s ctx table packet w H) +
              215 / 256 * V7.Combined.curve Q (V7.Checked.usage sys b)
-/
#guard_msgs (whitespace := lax) in
#check @V7.Combined.joint

/--
info: V7.Combined.reduction : ∀ (sys : V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (init : Cryptix.CertiFRI.P3.Digest64) {W : Type} [inst : Fintype W] (permit : OuterAir.Paired.Public.Statement → Bool)
  (s : OuterAir.FirstFold.Setup) (ctx : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context)
  (table : OuterAir.Paired.Public.Resolver) (packet : W → ByteArray) (attempt : W → Option V7.Sponge.Attempt)
  (A : Qrom.Prover (V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  OuterAir.Paired.Public.Assigned permit s table →
    V7.Profile.prepared sys b = true →
      V7.FixedKey.check (V7.Profile.capped sys) b = true →
        V7.Combined.total sys b Q ≤ 2 ^ 128 →
          Qrom.probability A Qrom.xor Q (V7.Combined.bad sys b init permit s ctx packet attempt) ≤
            Qrom.probability A Qrom.xor Q (V7.Combined.witness sys b s ctx table packet) +
              215 / 256 * V7.Combined.share sys b Q
-/
#guard_msgs (whitespace := lax) in
#check @V7.Combined.reduction

/--
info: V7.Combined.capped : ∀ (sys : V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (init : Cryptix.CertiFRI.P3.Digest64)
  {W : Type} [inst : Fintype W] (permit : OuterAir.Paired.Public.Statement → Bool) (s : OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (table : OuterAir.Paired.Public.Resolver)
  (packet : W → ByteArray) (attempt : W → Option V7.Sponge.Attempt)
  (A : Qrom.Prover (V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  OuterAir.Paired.Public.Assigned permit s table →
    V7.Profile.prepared sys b = true →
      V7.FixedKey.check (V7.Profile.capped sys) b = true →
        V7.Combined.total sys b Q ≤ 2 ^ 64 →
          Qrom.probability A Qrom.xor Q (V7.Combined.witness sys b s ctx table packet) ≤
              41 / 256 * V7.Combined.share sys b Q →
            Qrom.probability A Qrom.xor Q (V7.Combined.bad sys b init permit s ctx packet attempt) ≤
                V7.Combined.share sys b Q ∧
              V7.Combined.share sys b Q ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @V7.Combined.capped

/--
info: V7.Combined.extractor_cost : ∀ (sys : V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (s : OuterAir.FirstFold.Setup) (ctx : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context)
  (table : OuterAir.Paired.Public.Resolver) (bs : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (V7.Combined.extractor sys b s ctx table bs) 100
-/
#guard_msgs (whitespace := lax) in
#check @V7.Combined.extractor_cost

/--
info: V7.Combined.extractor_eq : ∀ (sys : V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds) (s : OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context) (table : OuterAir.Paired.Public.Resolver) (bs : ByteArray)
  (H : V7.Combined.Hash sys b),
  Cryptix.CertiFRI.Oracle.OracleComp.run H (V7.Combined.extractor sys b s ctx table bs) =
    Cryptix.CertiFRI.Oracle.OracleComp.run (H ∘ Sum.inl) (OuterAir.Paired.Public.extract s ctx table bs)
-/
#guard_msgs (whitespace := lax) in
#check @V7.Combined.extractor_eq

/--
info: @V7.Combined.calls_eq : ∀ {sys : V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {s : OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context} {table : OuterAir.Paired.Public.Resolver} {n : ℕ}
  {port :
    Meter.Format (V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 (Meter.Word n)
      (Option OuterAir.Paired.Pinned.MatrixWitness.Witness)}
  {packet : Meter.Word n → ByteArray} (M : Meter.Realization port packet (V7.Combined.extractor sys b s ctx table) 100)
  (A : Meter.Circuit (V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 (Meter.Word n)),
  (M.cost A).calls + V7.Checked.usage sys b + 1 = V7.Combined.total sys b A.calls
-/
#guard_msgs (whitespace := lax) in
#check @V7.Combined.calls_eq

/--
info: @V7.Combined.script_limit : ∀ {sys : V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {s : OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context} {table : OuterAir.Paired.Public.Resolver} {n : ℕ}
  {port :
    Meter.Format (V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 (Meter.Word n)
      (Option OuterAir.Paired.Pinned.MatrixWitness.Witness)}
  {packet : Meter.Word n → ByteArray} (M : Meter.Realization port packet (V7.Combined.extractor sys b s ctx table) 100)
  (A : Meter.Circuit (V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 (Meter.Word n)) {cap : Meter.Cost}
  {ε : ℝ},
  (M.cost A).Fits cap →
    Meter.Matrix.Limit port s cap ε →
      Qrom.probability A.prover Qrom.xor A.calls (V7.Combined.witness sys b s ctx table packet) ≤ ε
-/
#guard_msgs (whitespace := lax) in
#check @V7.Combined.script_limit

/--
info: @V7.Combined.conditional : ∀ {sys : V7.System5} {b : Cryptix.CertiFRI.Stark.BatchBounds} {s : OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiBlake2b.Digest64 → OuterGkr.Context} {table : OuterAir.Paired.Public.Resolver} {n : ℕ}
  {port :
    Meter.Format (V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 (Meter.Word n)
      (Option OuterAir.Paired.Pinned.MatrixWitness.Witness)}
  {packet : Meter.Word n → ByteArray} (M : Meter.Realization port packet (V7.Combined.extractor sys b s ctx table) 100)
  (A : Meter.Circuit (V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 (Meter.Word n))
  (init : Cryptix.CertiFRI.P3.Digest64) (permit : OuterAir.Paired.Public.Statement → Bool)
  (attempt : Meter.Word n → Option V7.Sponge.Attempt),
  OuterAir.Paired.Public.Assigned permit s table →
    V7.Profile.prepared sys b = true →
      V7.FixedKey.check (V7.Profile.capped sys) b = true →
        ∀ {cap : Meter.Cost},
          (M.cost A).Fits cap →
            (M.cost A).calls + V7.Checked.usage sys b + 1 ≤ 2 ^ 64 →
              Meter.Matrix.Limit port s cap (41 / 256 * V7.Combined.share sys b A.calls) →
                A.probability Qrom.xor (V7.Combined.bad sys b init permit s ctx packet attempt) ≤
                    V7.Combined.share sys b A.calls ∧
                  V7.Combined.share sys b A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @V7.Combined.conditional

/--
info: 'Cryptix.CertiAkita.V7.Checked.coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Checked.coverage

/--
info: 'Cryptix.CertiAkita.V7.Checked.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Checked.witness

/--
info: 'Cryptix.CertiAkita.V7.Combined.inner_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Combined.inner_bound

/--
info: 'Cryptix.CertiAkita.V7.Combined.outer_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Combined.outer_bound

/--
info: 'Cryptix.CertiAkita.V7.Combined.joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Combined.joint

/--
info: 'Cryptix.CertiAkita.V7.Combined.reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Combined.reduction

/--
info: 'Cryptix.CertiAkita.V7.Combined.capped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Combined.capped

/--
info: 'Cryptix.CertiAkita.V7.Combined.extractor_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Combined.extractor_cost

/--
info: 'Cryptix.CertiAkita.V7.Combined.extractor_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Combined.extractor_eq

/--
info: 'Cryptix.CertiAkita.V7.Combined.calls_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Combined.calls_eq

/--
info: 'Cryptix.CertiAkita.V7.Combined.script_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Combined.script_limit

/--
info: 'Cryptix.CertiAkita.V7.Combined.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms V7.Combined.conditional
