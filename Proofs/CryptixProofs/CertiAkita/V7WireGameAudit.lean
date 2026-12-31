import CryptixProofs.CertiAkita.V7WireMeter

/-! Physical oracle game, partition and computation costs. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.V7.WireHash.Full : Cryptix.CertiAkita.V7.System5 → ℕ → Type :=
fun sys extra => Cryptix.CertiAkita.OuterAir.Paired.Public.Domain ⊕ Cryptix.CertiAkita.V7.WireHash.Rest sys extra
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.Full

/--
info: def Cryptix.CertiAkita.V7.WireHash.reorder : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.WireHash.Full sys extra ≃
      Cryptix.CertiAkita.V7.WireHash.Box (Cryptix.CertiAkita.V7.WireHash.limit sys extra) :=
fun sys extra => Cryptix.CertiAkita.Qrom.Restriction.partition (Cryptix.CertiAkita.V7.WireHash.outer sys extra)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.reorder

/--
info: def Cryptix.CertiAkita.V7.WireHash.oracle : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.WireHash.Table →
      (Cryptix.CertiAkita.V7.WireHash.Full sys extra → Cryptix.CertiAkita.V7.WireHash.Reply) →
        Cryptix.CertiAkita.V7.WireHash.Label → Cryptix.CertiAkita.V7.WireHash.Reply :=
fun sys extra outside H =>
  Cryptix.CertiAkita.V7.WireHash.extend outside (H ∘ ⇑(Cryptix.CertiAkita.V7.WireHash.reorder sys extra).symm)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.oracle

/--
info: def Cryptix.CertiAkita.V7.WireHash.rest : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    (x : Cryptix.CertiAkita.V7.WireHash.InnerKey) →
      (Cryptix.CertiAkita.V7.WireHash.label (Sum.inr x)).2.size ≤ Cryptix.CertiAkita.V7.WireHash.limit sys extra →
        Cryptix.CertiAkita.V7.WireHash.Rest sys extra :=
fun sys extra x ok =>
  let v := ⟨Cryptix.CertiAkita.V7.WireHash.label (Sum.inr x), ok⟩;
  have free := Cryptix.CertiAkita.V7.WireHash.rest._proof_1 sys extra x ok;
  ⟨v, free⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.rest

/--
info: def Cryptix.CertiAkita.V7.WireHash.only : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.WireHash.Table →
      (Cryptix.CertiAkita.V7.WireHash.Rest sys extra → Cryptix.CertiAkita.V7.WireHash.Reply) →
        Cryptix.CertiAkita.V7.WireHash.Label → Cryptix.CertiAkita.V7.WireHash.Reply :=
fun sys extra outside G => Cryptix.CertiAkita.V7.WireHash.oracle sys extra outside (Sum.elim (fun x => default) G)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.only

/--
info: def Cryptix.CertiAkita.V7.WireHash.missing : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.Stark.BatchBounds →
    Cryptix.CertiFRI.P3.Digest64 →
      {W : Type} →
        (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) → W → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun sys b vk {W} attempt w H =>
  ∃ a,
    attempt w = some a ∧
      Cryptix.CertiAkita.V7.Profile.covered sys b a = true ∧
        Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true ∧
          ¬Cryptix.CertiAkita.V7.Checked.Good sys a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.missing

/--
info: def Cryptix.CertiAkita.V7.WireHash.failure : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.Stark.BatchBounds →
    Cryptix.CertiFRI.P3.Digest64 →
      (Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool) →
        Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
          (Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context) →
            {W : Type} →
              (W → ByteArray) →
                (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) → W → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun sys b vk permit s ctx {W} packet attempt w H =>
  ∃ a,
    attempt w = some a ∧
      Cryptix.CertiFRI.Oracle.OracleComp.run (Cryptix.CertiAkita.V7.WireHash.publicPart H)
            (Cryptix.CertiAkita.OuterAir.Paired.Public.real permit s ctx (packet w)) =
          true ∧
        Cryptix.CertiAkita.V7.Profile.covered sys b a = true ∧
          Cryptix.CertiAkita.V7.WireHash.execute (Cryptix.CertiAkita.V7.Profile.capped sys) vk a H = true ∧
            ¬(Cryptix.CertiAkita.V7.Checked.Good sys a ∧
                ∃ g,
                  Cryptix.CertiAkita.OuterAir.Paired.Public.Relation s ctx
                    (Cryptix.CertiAkita.OuterAir.Paired.Public.label (packet w)) g)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.failure

/--
info: def Cryptix.CertiAkita.V7.WireHash.witness : Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
  (Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context) →
    Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver →
      {W : Type} → (W → ByteArray) → W → Cryptix.CertiAkita.V7.WireHash.Table → Prop :=
fun s ctx table {W} packet w H =>
  Cryptix.CertiAkita.OuterAir.Paired.Public.found s ctx table packet w (Cryptix.CertiAkita.V7.WireHash.publicPart H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.witness

/--
info: def Cryptix.CertiAkita.V7.WireHash.inner : (sys : Cryptix.CertiAkita.V7.System5) →
  Cryptix.CertiFRI.Stark.BatchBounds →
    Cryptix.CertiFRI.P3.Digest64 →
      {W : Type} →
        (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
          (extra : ℕ) →
            Cryptix.CertiAkita.V7.WireHash.Table →
              W → (Cryptix.CertiAkita.V7.WireHash.Right sys extra → Cryptix.CertiAkita.V7.WireHash.Reply) → Prop :=
fun sys b vk {W} attempt extra outside w G =>
  Cryptix.CertiAkita.V7.WireHash.missing sys b vk attempt w
    (Cryptix.CertiAkita.V7.WireHash.only (Cryptix.CertiAkita.V7.Profile.capped sys) extra outside G)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.inner

/--
info: def Cryptix.CertiAkita.V7.WireHash.attemptBad : (sys : Cryptix.CertiAkita.V7.System5) →
  Cryptix.CertiFRI.Stark.BatchBounds →
    Cryptix.CertiFRI.P3.Digest64 →
      (Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool) →
        Cryptix.CertiAkita.OuterAir.FirstFold.Setup →
          (Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context) →
            {W : Type} →
              (W → ByteArray) →
                (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
                  (extra : ℕ) →
                    Cryptix.CertiAkita.V7.WireHash.Table →
                      W →
                        (Cryptix.CertiAkita.V7.WireHash.Domain sys extra → Cryptix.CertiAkita.V7.WireHash.Reply) →
                          Prop :=
fun sys b vk permit s ctx {W} packet attempt extra outside w H =>
  Cryptix.CertiAkita.V7.WireHash.failure sys b vk permit s ctx packet attempt w
    (Cryptix.CertiAkita.V7.WireHash.oracle (Cryptix.CertiAkita.V7.Profile.capped sys) extra outside H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.attemptBad

/--
info: def Cryptix.CertiAkita.V7.WireHash.pureInner : (sys : Cryptix.CertiAkita.V7.System5) →
  {W : Type} →
    [inst : Fintype W] →
      (extra : ℕ) →
        ℕ →
          Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
              Cryptix.CertiAkita.V7.WireHash.Reply W →
            Cryptix.CertiAkita.OuterAir.Paired.Public.Hash →
              Cryptix.CertiAkita.Qrom.Prover
                (Cryptix.CertiAkita.V7.WireHash.Rest (Cryptix.CertiAkita.V7.Profile.capped sys) extra)
                Cryptix.CertiAkita.V7.WireHash.Reply
                (Cryptix.CertiAkita.Qrom.Local.Register Cryptix.CertiAkita.OuterAir.Paired.Public.Domain
                  (Cryptix.CertiAkita.V7.WireHash.Rest (Cryptix.CertiAkita.V7.Profile.capped sys) extra)
                  Cryptix.CertiAkita.V7.WireHash.Reply W) :=
fun sys {W} [Fintype W] extra Q A H =>
  Cryptix.CertiAkita.Qrom.Local.isolate A Cryptix.CertiAkita.Qrom.xor Q Cryptix.CertiAkita.V7.WireHash.initial
    (Cryptix.CertiAkita.V7.WireHash.spare sys extra) H
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.pureInner

/--
info: def Cryptix.CertiAkita.V7.WireHash.innerScore : (sys : Cryptix.CertiAkita.V7.System5) →
  Cryptix.CertiFRI.Stark.BatchBounds →
    Cryptix.CertiFRI.P3.Digest64 →
      {W : Type} →
        (W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) →
          [inst : Fintype W] →
            (extra : ℕ) →
              Cryptix.CertiAkita.V7.WireHash.Table →
                ℕ →
                  Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
                      Cryptix.CertiAkita.V7.WireHash.Reply W →
                    Cryptix.CertiAkita.OuterAir.Paired.Public.Hash → ℝ :=
fun sys b vk {W} attempt [Fintype W] extra outside Q A H =>
  Cryptix.CertiAkita.Qrom.probability (Cryptix.CertiAkita.V7.WireHash.pureInner sys extra Q A H)
    Cryptix.CertiAkita.Qrom.xor Q fun u G =>
    Cryptix.CertiAkita.V7.WireHash.inner sys b vk attempt extra outside (Cryptix.CertiAkita.Qrom.Local.output u) G
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.innerScore

/--
info: def Cryptix.CertiAkita.V7.WireHash.InnerLimit : Cryptix.CertiAkita.V7.System5 →
  Cryptix.CertiFRI.Stark.BatchBounds →
    Cryptix.CertiFRI.P3.Digest64 → ℕ → Cryptix.CertiAkita.V7.WireHash.Table → ℕ → ℝ → Prop :=
fun sys b vk extra outside Q ε =>
  ∀ (U : Type) [inst : Fintype U] (body : U → Option Cryptix.CertiAkita.V7.Sponge.Attempt)
    (adv :
      Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Right sys extra)
        Cryptix.CertiAkita.V7.WireHash.Reply U),
    Cryptix.CertiAkita.Qrom.probability adv Cryptix.CertiAkita.Qrom.xor Q
        (Cryptix.CertiAkita.V7.WireHash.inner sys b vk body extra outside) ≤
      ε
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.InnerLimit

/--
info: def Cryptix.CertiAkita.V7.WireHash.width : Cryptix.CertiAkita.V7.System5 → ℕ → ℕ :=
fun sys extra =>
  512 +
    (Nat.clog 2 (Cryptix.CertiAkita.V7.WireHash.span sys extra + 1) + Cryptix.CertiAkita.V7.WireHash.span sys extra * 8)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.width

/--
info: def Cryptix.CertiAkita.V7.WireHash.encode : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.WireHash.Right sys extra →
      Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.WireHash.width sys extra) :=
fun sys extra x =>
  Fin.append (Cryptix.CertiAkita.V7.Index.digest (↑↑x).1)
    (Cryptix.CertiAkita.V7.Index.string (Cryptix.CertiAkita.V7.WireHash.span sys extra) (↑↑x).2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.encode

/--
info: def Cryptix.CertiAkita.V7.WireHash.port : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    Cryptix.CertiAkita.V7.WireHash.Right sys extra ↪
      Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.WireHash.width sys extra) :=
fun sys extra =>
  { toFun := Cryptix.CertiAkita.V7.WireHash.encode sys extra,
    inj' := Cryptix.CertiAkita.V7.WireHash.encode_injective sys extra }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.port

/--
info: def Cryptix.CertiAkita.V7.WireHash.implementation : (sys : Cryptix.CertiAkita.V7.System5) →
  (extra : ℕ) →
    {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup} →
      {ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context} →
        {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} →
          (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor) →
            Cryptix.CertiAkita.Meter.Compile.Body.Realizes B
                (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) →
              Cryptix.CertiAkita.Meter.Realization
                (Cryptix.CertiAkita.V7.Port.format (Cryptix.CertiAkita.V7.WireHash.port sys extra))
                Cryptix.CertiAkita.V7.Port.frame
                (fun b =>
                  Cryptix.CertiAkita.OuterAir.Sequence.move Sum.inl
                    (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table b))
                100 :=
fun sys extra {s} {ctx} {table} B proof =>
  Cryptix.CertiAkita.V7.Port.lift (Cryptix.CertiAkita.V7.WireHash.port sys extra) B
    (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) proof
    (Cryptix.CertiAkita.OuterAir.Paired.Public.extract_cost s ctx table)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.WireHash.implementation

/--
info: Cryptix.CertiAkita.V7.WireHash.oracle_concrete : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ),
  Cryptix.CertiAkita.V7.WireHash.oracle sys extra Cryptix.CertiAkita.V7.WireHash.concrete
      (Cryptix.CertiAkita.V7.WireHash.specialize sys extra) =
    Cryptix.CertiAkita.V7.WireHash.concrete
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.oracle_concrete

/--
info: Cryptix.CertiAkita.V7.WireHash.public_oracle : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (H : Cryptix.CertiAkita.V7.WireHash.Full sys extra → Cryptix.CertiAkita.V7.WireHash.Reply),
  Cryptix.CertiAkita.V7.WireHash.publicPart (Cryptix.CertiAkita.V7.WireHash.oracle sys extra outside H) = H ∘ Sum.inl
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.public_oracle

/--
info: Cryptix.CertiAkita.V7.WireHash.on_right : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (x : Cryptix.CertiAkita.V7.WireHash.InnerKey)
  (ok : (Cryptix.CertiAkita.V7.WireHash.label (Sum.inr x)).2.size ≤ Cryptix.CertiAkita.V7.WireHash.limit sys extra),
  (Cryptix.CertiAkita.V7.WireHash.reorder sys extra) (Sum.inr (Cryptix.CertiAkita.V7.WireHash.rest sys extra x ok)) =
    ⟨Cryptix.CertiAkita.V7.WireHash.label (Sum.inr x), ok⟩
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.on_right

/--
info: Cryptix.CertiAkita.V7.WireHash.inner_only : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (H : Cryptix.CertiAkita.V7.WireHash.Full sys extra → Cryptix.CertiAkita.V7.WireHash.Reply)
  (x : Cryptix.CertiAkita.V7.WireHash.InnerKey),
  Cryptix.CertiAkita.V7.WireHash.oracle sys extra outside H (Cryptix.CertiAkita.V7.WireHash.label (Sum.inr x)) =
    Cryptix.CertiAkita.V7.WireHash.only sys extra outside (H ∘ Sum.inr)
      (Cryptix.CertiAkita.V7.WireHash.label (Sum.inr x))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.inner_only

/--
info: Cryptix.CertiAkita.V7.WireHash.execute_inner : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table)
  (H : Cryptix.CertiAkita.V7.WireHash.Full sys extra → Cryptix.CertiAkita.V7.WireHash.Reply)
  (vk : Cryptix.CertiFRI.P3.Digest64) (a : Cryptix.CertiAkita.V7.Sponge.Attempt),
  Cryptix.CertiAkita.V7.WireHash.execute sys vk a (Cryptix.CertiAkita.V7.WireHash.oracle sys extra outside H) =
    Cryptix.CertiAkita.V7.WireHash.execute sys vk a
      (Cryptix.CertiAkita.V7.WireHash.only sys extra outside (H ∘ Sum.inr))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.execute_inner

/--
info: Cryptix.CertiAkita.V7.WireHash.probability_eq : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) {W : Type} [inst : Fintype W]
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Box (Cryptix.CertiAkita.V7.WireHash.limit sys extra))
      Cryptix.CertiAkita.V7.WireHash.Reply W)
  (Q : ℕ) (P : W → Cryptix.CertiAkita.V7.WireHash.Table → Prop),
  (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w G =>
      P w (Cryptix.CertiAkita.V7.WireHash.extend outside G)) =
    Cryptix.CertiAkita.Qrom.probability
      (Cryptix.CertiAkita.Qrom.InputEquiv.simulator (Cryptix.CertiAkita.V7.WireHash.reorder sys extra).symm A)
      Cryptix.CertiAkita.Qrom.xor Q fun w G => P w (Cryptix.CertiAkita.V7.WireHash.oracle sys extra outside G)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.probability_eq

/--
info: Cryptix.CertiAkita.V7.WireHash.cases : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context) {W : Type} (packet : W → ByteArray)
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) (w : W) (H : Cryptix.CertiAkita.V7.WireHash.Table),
  Cryptix.CertiAkita.V7.WireHash.failure sys b vk permit s ctx packet attempt w H →
    Cryptix.CertiAkita.OuterAir.Paired.Public.unsound permit s ctx packet w
        (Cryptix.CertiAkita.V7.WireHash.publicPart H) ∨
      Cryptix.CertiAkita.V7.WireHash.missing sys b vk attempt w H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.cases

/--
info: Cryptix.CertiAkita.V7.WireHash.outer_bound : ∀ (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) {W : Type} (packet : W → ByteArray) [inst : Fintype W]
  (Q : ℕ) {D : Type} [inst_1 : Fintype D] [inst_2 : DecidableEq D]
  (e : Cryptix.CertiAkita.OuterAir.Paired.Public.Domain ↪ D)
  (A : Cryptix.CertiAkita.Qrom.Prover D Cryptix.CertiAkita.V7.WireHash.Reply W),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned permit s table →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Cryptix.CertiAkita.OuterAir.Paired.Public.unsound permit s ctx packet w (H ∘ ⇑e)) ≤
      (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          Cryptix.CertiAkita.OuterAir.Paired.Public.found s ctx table packet w (H ∘ ⇑e)) +
        21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.outer_bound

/--
info: Cryptix.CertiAkita.V7.WireHash.full_bytes : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) {W : Type} (packet : W → ByteArray)
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W] (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (Q : ℕ)
  (A :
    Cryptix.CertiAkita.Qrom.Prover
      (Cryptix.CertiAkita.V7.WireHash.Box
        (Cryptix.CertiAkita.V7.WireHash.limit (Cryptix.CertiAkita.V7.Profile.capped sys) extra))
      Cryptix.CertiAkita.V7.WireHash.Reply W),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned permit s table →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
        Cryptix.CertiAkita.V7.WireHash.failure sys b vk permit s ctx packet attempt w
          (Cryptix.CertiAkita.V7.WireHash.extend outside H)) ≤
      (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
            Cryptix.CertiAkita.V7.WireHash.witness s ctx table packet w
              (Cryptix.CertiAkita.V7.WireHash.extend outside H)) +
          21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target Q +
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          Cryptix.CertiAkita.V7.WireHash.missing sys b vk attempt w (Cryptix.CertiAkita.V7.WireHash.extend outside H)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.full_bytes

/--
info: Cryptix.CertiAkita.V7.WireHash.missing_only : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64) {W : Type}
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (w : W)
  (H : Cryptix.CertiAkita.V7.WireHash.Domain sys extra → Cryptix.CertiAkita.V7.WireHash.Reply),
  Cryptix.CertiAkita.V7.WireHash.missing sys b vk attempt w
      (Cryptix.CertiAkita.V7.WireHash.oracle (Cryptix.CertiAkita.V7.Profile.capped sys) extra outside H) ↔
    Cryptix.CertiAkita.V7.WireHash.inner sys b vk attempt extra outside w (H ∘ Sum.inr)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.missing_only

/--
info: Cryptix.CertiAkita.V7.WireHash.actual : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  (vk : Cryptix.CertiFRI.P3.Digest64) (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) {W : Type} (packet : W → ByteArray)
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W] (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (Q : ℕ)
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
      Cryptix.CertiAkita.V7.WireHash.Reply W),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned permit s table →
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
        (Cryptix.CertiAkita.V7.WireHash.attemptBad sys b vk permit s ctx packet attempt extra outside) ≤
      (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
            Cryptix.CertiAkita.OuterAir.Paired.Public.found s ctx table packet w (H ∘ Sum.inl)) +
          21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target Q +
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
          Cryptix.CertiAkita.V7.WireHash.inner sys b vk attempt extra outside w (H ∘ Sum.inr)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.actual

/--
info: Cryptix.CertiAkita.V7.WireHash.average : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64) {W : Type}
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W] (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (Q : ℕ)
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
      Cryptix.CertiAkita.V7.WireHash.Reply W),
  (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.V7.WireHash.inner sys b vk attempt extra outside w (H ∘ Sum.inr)) =
    1 / ↑(Fintype.card Cryptix.CertiAkita.OuterAir.Paired.Public.Hash) *
      ∑ H, Cryptix.CertiAkita.V7.WireHash.innerScore sys b vk attempt extra outside Q A H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.average

/--
info: Cryptix.CertiAkita.V7.WireHash.isolated : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
  (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
  (s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup)
  (ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context)
  (table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver) {W : Type} (packet : W → ByteArray)
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W] (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (Q : ℕ)
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
      Cryptix.CertiAkita.V7.WireHash.Reply W),
  Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned permit s table →
    ∃ h,
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
          (Cryptix.CertiAkita.V7.WireHash.attemptBad sys b vk permit s ctx packet attempt extra outside) ≤
        (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H =>
              Cryptix.CertiAkita.OuterAir.Paired.Public.found s ctx table packet w (H ∘ Sum.inl)) +
            21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target Q +
          Cryptix.CertiAkita.V7.WireHash.innerScore sys b vk attempt extra outside Q A h
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.isolated

/--
info: Cryptix.CertiAkita.V7.WireHash.apply_limit : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64) {W : Type}
  (attempt : W → Option Cryptix.CertiAkita.V7.Sponge.Attempt) [inst : Fintype W] (extra : ℕ)
  (outside : Cryptix.CertiAkita.V7.WireHash.Table) (Q : ℕ)
  (A :
    Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.V7.WireHash.Domain sys extra)
      Cryptix.CertiAkita.V7.WireHash.Reply W)
  {ε : ℝ},
  Cryptix.CertiAkita.V7.WireHash.InnerLimit sys b vk extra outside Q ε →
    ∀ (h : Cryptix.CertiAkita.OuterAir.Paired.Public.Hash),
      Cryptix.CertiAkita.V7.WireHash.innerScore sys b vk attempt extra outside Q A h ≤ ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.apply_limit

/--
info: Cryptix.CertiAkita.V7.WireHash.encode_injective : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ),
  Function.Injective (Cryptix.CertiAkita.V7.WireHash.encode sys extra)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.encode_injective

/--
info: Cryptix.CertiAkita.V7.WireHash.bill : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
  (body :
    Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table))
  (A : Cryptix.CertiAkita.V7.WireHash.Strategy sys extra),
  (Cryptix.CertiAkita.V7.WireHash.implementation sys extra B body).cost A = Cryptix.CertiAkita.V7.Port.cost B A
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.bill

/--
info: Cryptix.CertiAkita.V7.WireHash.matrix : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor),
  Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) →
    ∀ (A : Cryptix.CertiAkita.V7.WireHash.Strategy sys extra) {cap : Cryptix.CertiAkita.Meter.Cost} {ε : ℝ},
      (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
        Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format sys extra) s cap ε →
          (Cryptix.CertiAkita.Qrom.probability (Cryptix.CertiAkita.Meter.Circuit.prover A) Cryptix.CertiAkita.Qrom.xor
              A.calls fun w H =>
              Cryptix.CertiAkita.OuterAir.Paired.Public.found s ctx table Cryptix.CertiAkita.V7.Port.frame w
                (H ∘ Sum.inl)) ≤
            ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.matrix

/--
info: Cryptix.CertiAkita.V7.WireHash.residual : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor),
  Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) →
    ∀ (A : Cryptix.CertiAkita.V7.WireHash.Strategy sys extra) {cap : Cryptix.CertiAkita.Meter.Cost} {ε : ℝ},
      (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
        Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format sys extra) s cap ε →
          ∀ (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
            (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
            (attempt : Cryptix.CertiAkita.V7.WireHash.Output sys extra → Option Cryptix.CertiAkita.V7.Sponge.Attempt)
            (outside : Cryptix.CertiAkita.V7.WireHash.Table),
            Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned permit s table →
              ∃ h,
                Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                    (Cryptix.CertiAkita.V7.WireHash.attemptBad sys b vk permit s ctx Cryptix.CertiAkita.V7.Port.frame
                      attempt extra outside) ≤
                  ε + 21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target A.calls +
                    Cryptix.CertiAkita.V7.WireHash.innerScore sys b vk attempt extra outside A.calls
                      (Cryptix.CertiAkita.Meter.Circuit.prover A) h
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.residual

/--
info: Cryptix.CertiAkita.V7.WireHash.with_inner : ∀ (sys : Cryptix.CertiAkita.V7.System5) (extra : ℕ)
  {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiAkita.V7.WireHash.Reply → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor),
  Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) →
    ∀ (A : Cryptix.CertiAkita.V7.WireHash.Strategy sys extra) {cap : Cryptix.CertiAkita.Meter.Cost} {ε : ℝ},
      (Cryptix.CertiAkita.V7.Port.cost B A).Fits cap →
        Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.WireHash.format sys extra) s cap ε →
          ∀ (b : Cryptix.CertiFRI.Stark.BatchBounds) (vk : Cryptix.CertiFRI.P3.Digest64)
            (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
            (attempt : Cryptix.CertiAkita.V7.WireHash.Output sys extra → Option Cryptix.CertiAkita.V7.Sponge.Attempt)
            (outside : Cryptix.CertiAkita.V7.WireHash.Table),
            Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned permit s table →
              ∀ {δ : ℝ},
                Cryptix.CertiAkita.V7.WireHash.InnerLimit sys b vk extra outside A.calls δ →
                  Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                      (Cryptix.CertiAkita.V7.WireHash.attemptBad sys b vk permit s ctx Cryptix.CertiAkita.V7.Port.frame
                        attempt extra outside) ≤
                    ε + 21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target A.calls + δ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.WireHash.with_inner

/--
info: 'Cryptix.CertiAkita.V7.WireHash.oracle_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.oracle_concrete

/--
info: 'Cryptix.CertiAkita.V7.WireHash.public_oracle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.public_oracle

/--
info: 'Cryptix.CertiAkita.V7.WireHash.on_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.on_right

/--
info: 'Cryptix.CertiAkita.V7.WireHash.inner_only' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.inner_only

/--
info: 'Cryptix.CertiAkita.V7.WireHash.execute_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.execute_inner

/--
info: 'Cryptix.CertiAkita.V7.WireHash.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.probability_eq

/--
info: 'Cryptix.CertiAkita.V7.WireHash.cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.cases

/--
info: 'Cryptix.CertiAkita.V7.WireHash.outer_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.outer_bound

/--
info: 'Cryptix.CertiAkita.V7.WireHash.full_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.full_bytes

/--
info: 'Cryptix.CertiAkita.V7.WireHash.missing_only' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.missing_only

/--
info: 'Cryptix.CertiAkita.V7.WireHash.actual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.actual

/--
info: 'Cryptix.CertiAkita.V7.WireHash.average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.average

/--
info: 'Cryptix.CertiAkita.V7.WireHash.isolated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.isolated

/--
info: 'Cryptix.CertiAkita.V7.WireHash.apply_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.apply_limit

/--
info: 'Cryptix.CertiAkita.V7.WireHash.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.encode_injective

/--
info: 'Cryptix.CertiAkita.V7.WireHash.bill' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.bill

/--
info: 'Cryptix.CertiAkita.V7.WireHash.matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.matrix

/--
info: 'Cryptix.CertiAkita.V7.WireHash.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.residual

/--
info: 'Cryptix.CertiAkita.V7.WireHash.with_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.WireHash.with_inner
