import CryptixProofs.CertiAkita.WeightedStepsReplay
import CryptixProofs.CertiAkita.WeightedStepsBound

/-!
# Audit for the first three weighted WHIR sum-check inputs

The single bound concerns stored setup and sum-check keys. It includes
collision risk. Faithful recording, scope, and later rounds are separate
obligations.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted.Steps

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Start.weight : Start →
  (Fin (22 + 1) → Bool) → Cryptix.CertiFRI.P3.Fp5Model :=
fun b =>
  Cryptix.CertiAkita.BlindedHop.Weighted.initialWeight b.active.x b.active.w
    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.beta) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.xi)
    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.z₀) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.z₁)
-/
#guard_msgs (whitespace := lax) in
#print Start.weight

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.seed : Cryptix.CertiAkita.BlindedHop.Weighted.Second →
  Cryptix.CertiAkita.BlindedHop.Weighted.EF → Start :=
fun a ξ =>
  have s := a.active;
  have scalar :=
    s.ordinaryTarget (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.rho)
            (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.gamma) +
          Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.beta *
            s.highTarget (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.rho)
              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.gamma) +
        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ * Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.y₀ +
      Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ ^ 2 * Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.y₁;
  { active := s, rho := a.rho, gamma := a.gamma, beta := a.beta, xi := ξ, z₀ := a.z₀, z₁ := a.z₁,
    claim := Function.invFun Cryptix.CertiFRI.P3.GoldilocksExt5.toModel scalar }
-/
#guard_msgs (whitespace := lax) in
#print seed

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.readStart : Cryptix.CertiAkita.BlindedHop.Weighted.Scope →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table → Cryptix.CertiFRI.P3.Digest64 → Option Start :=
fun scope D st => do
  let __x ← Cryptix.CertiWHIR.Qrom.dbAbsorbInfo D st
  match __x with
    | (r, s, body, y) =>
      have __do_jp := fun __r => do
        let a ← Cryptix.CertiAkita.BlindedHop.Weighted.readSecond scope D s body
        let __x ← Cryptix.CertiWHIR.Qrom.xofScanExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf y) 0
        match __x with
          | (fst, ξ) => pure (seed a ξ);
      if (r != 2) = true then do
        let __r ← failure
        __do_jp __r
      else __do_jp ()
-/
#guard_msgs (whitespace := lax) in
#print readStart

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.message : Cryptix.CertiAkita.BlindedHop.Weighted.Table →
  ByteArray → Option (Cryptix.CertiAkita.BlindedHop.Weighted.EF × Cryptix.CertiAkita.BlindedHop.Weighted.EF) :=
fun D bytes => (Cryptix.CertiWHIR.Qrom.decodeDigest64 bytes).bind (Cryptix.CertiWHIR.Qrom.dbPreimageSc D)
-/
#guard_msgs (whitespace := lax) in
#print message

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.after : Cryptix.CertiAkita.BlindedHop.Weighted.EF →
  Cryptix.CertiAkita.BlindedHop.Weighted.EF →
    Cryptix.CertiAkita.BlindedHop.Weighted.EF →
      Cryptix.CertiAkita.BlindedHop.Weighted.StepTarget → Option Cryptix.CertiAkita.BlindedHop.Weighted.StepTarget :=
fun α a b x =>
  match x with
  | { remaining := 0, st := st, v := v, a := a, b := b } => none
  | { remaining := m.succ, st := w, v := v, a := p, b := q } =>
    some
      { remaining := m, st := w.update α, v := Cryptix.CertiAkita.BlindedHop.Weighted.Updates.advance v p q α, a := a,
        b := b }
-/
#guard_msgs (whitespace := lax) in
#print after

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.readAux : Cryptix.CertiAkita.BlindedHop.Weighted.Scope →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    ℕ → Cryptix.CertiFRI.P3.Digest64 → ByteArray → Option (Start × Cryptix.CertiAkita.BlindedHop.Weighted.StepTarget) :=
fun scope D x x_1 x_2 =>
  Nat.brecOn (motive := fun x =>
    Cryptix.CertiFRI.P3.Digest64 → ByteArray → Option (Start × Cryptix.CertiAkita.BlindedHop.Weighted.StepTarget)) x
    (readAux._f scope D) x_1 x_2
-/
#guard_msgs (whitespace := lax) in
#print readAux

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.readStep : Cryptix.CertiAkita.BlindedHop.Weighted.Scope →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Fin 3 →
      Cryptix.CertiFRI.P3.Digest64 → ByteArray → Option (Start × Cryptix.CertiAkita.BlindedHop.Weighted.StepTarget) :=
fun scope D j => readAux scope D ↑j
-/
#guard_msgs (whitespace := lax) in
#print readStep

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.decodeKey : Cryptix.CertiWHIR.Qrom.WhirQromX →
  Option (Fin 3 × Cryptix.CertiFRI.P3.Digest64 × ByteArray) :=
fun x => do
  let __x ← Cryptix.CertiWHIR.Qrom.absorbKeyInfoOfOpt (some x)
  match __x with
    | (r, s, b) => if h : 3 ≤ r.toNat ∧ r.toNat < 6 then some (⟨r.toNat - 3, ⋯⟩, s, b) else none
-/
#guard_msgs (whitespace := lax) in
#print decodeKey

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.current : Cryptix.CertiAkita.BlindedHop.Weighted.Scope →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Cryptix.CertiWHIR.Qrom.WhirQromX → Option (Start × Cryptix.CertiAkita.BlindedHop.Weighted.StepTarget) :=
fun scope D x => (decodeKey x).bind fun i => readStep scope D i.1 i.2.1 i.2.2
-/
#guard_msgs (whitespace := lax) in
#print current

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.marked : Cryptix.CertiAkita.BlindedHop.Weighted.Scope →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Cryptix.CertiWHIR.Qrom.WhirQromX → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun scope D x y =>
  ∃ b t,
    current scope D x = some (b, t) ∧
      t.bad
        (b.active.candidates (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.rho)
          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.gamma))
        y
-/
#guard_msgs (whitespace := lax) in
#print marked

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.joint : Cryptix.CertiAkita.BlindedHop.Weighted.Scope →
  Cryptix.CertiAkita.BlindedHop.Weighted.Test :=
fun scope D x y => Cryptix.CertiAkita.BlindedHop.Weighted.mark scope D x y ∨ marked scope D x y
-/
#guard_msgs (whitespace := lax) in
#print joint

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Rebuilt : Cryptix.CertiAkita.BlindedHop.Weighted.Scope →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Cryptix.CertiAkita.BlindedHop.Weighted.Updates → Start → Fin 3 → Prop :=
fun scope D u b j =>
  readAux scope D (↑j) (u.ch j.castSucc).state (Cryptix.CertiWHIR.Qrom.digest64Bytes (u.msg j 0)) =
    some (b, u.project b.weight b.claim j)
-/
#guard_msgs (whitespace := lax) in
#print Rebuilt

/--
info: @scan_second : ∀ {a : Cryptix.CertiAkita.BlindedHop.Weighted.Second} {O : Cryptix.CertiWHIR.WhirHashOracle}
  {y : Cryptix.CertiWHIR.Qrom.WhirQromY} {c t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {ξ : Cryptix.CertiAkita.BlindedHop.Weighted.EF},
  Cryptix.CertiWHIR.Qrom.XofStreamAligned O (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf y)
      (Cryptix.CertiWHIR.chFlushWith O c) 0 →
    Cryptix.CertiWHIR.sampleChallengeExt5With O c = some (t, ξ) →
      ¬a.bad y →
        ∃ n, Cryptix.CertiWHIR.Qrom.xofScanExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf y) 0 = some (n, ξ)
-/
#guard_msgs (whitespace := lax) in
#check @scan_second

/--
info: @readStart_eq : ∀ {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {s d e : Cryptix.CertiFRI.P3.Digest64}
  {y : Cryptix.CertiWHIR.Qrom.WhirQromY} {a : Cryptix.CertiAkita.BlindedHop.Weighted.Second} {n : ℕ}
  {ξ claim : Cryptix.CertiAkita.BlindedHop.Weighted.EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D (Cryptix.CertiWHIR.Qrom.absorb2Key 2 s d e) = some y →
      Cryptix.CertiAkita.BlindedHop.Weighted.readSecond scope D s (Cryptix.CertiWHIR.Qrom.digest64PairBytes d e) =
          some a →
        Cryptix.CertiWHIR.Qrom.xofScanExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf y) 0 = some (n, ξ) →
          Cryptix.CertiFRI.P3.GoldilocksExt5.toModel claim =
              a.active.ordinaryTarget (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.rho)
                      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.gamma) +
                    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.beta *
                      a.active.highTarget (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.rho)
                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.gamma) +
                  Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ * Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.y₀ +
                Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ ^ 2 * Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a.y₁ →
            readStart scope D (y 0) =
              some
                { active := a.active, rho := a.rho, gamma := a.gamma, beta := a.beta, xi := ξ, z₀ := a.z₀, z₁ := a.z₁,
                  claim := claim }
-/
#guard_msgs (whitespace := lax) in
#check @readStart_eq

/--
info: @setup_clean : ∀ {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table},
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (joint scope) D → ¬Cryptix.CertiAkita.BlindedHop.Weighted.Hit scope D
-/
#guard_msgs (whitespace := lax) in
#check @setup_clean

/--
info: @no_collision : ∀ {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table},
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (joint scope) D →
    ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D
-/
#guard_msgs (whitespace := lax) in
#check @no_collision

/--
info: decode_key : ∀ (j : Fin 3) (st d : Cryptix.CertiFRI.P3.Digest64),
  decodeKey (Cryptix.CertiWHIR.Qrom.absorb1Key (2 + (↑j + 1).toUInt64) st d) =
    some (j, st, Cryptix.CertiWHIR.Qrom.digest64Bytes d)
-/
#guard_msgs (whitespace := lax) in
#check @decode_key

/--
info: @message_eq : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ {p q : Cryptix.CertiAkita.BlindedHop.Weighted.EF} {y : Cryptix.CertiWHIR.Qrom.WhirQromY},
      D (Cryptix.CertiWHIR.Qrom.scHashKey p q) = some y →
        message D (Cryptix.CertiWHIR.Qrom.digest64Bytes (y 0)) = some (p, q)
-/
#guard_msgs (whitespace := lax) in
#check @message_eq

/--
info: @Rebuilt.current_eq : ∀ {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {base : Start} {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates}
  {j : Fin 3},
  Rebuilt scope D u base j → current scope D (stepKey u j) = some (base, u.project base.weight base.claim j)
-/
#guard_msgs (whitespace := lax) in
#check @Rebuilt.current_eq

/--
info: @rebuild : ∀ {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {base : Start} {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (joint scope) D →
    readStart scope D t.state = some base →
      Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty →
        u.Replay D c t base.claim → ∀ (j : Fin 3), Rebuilt scope D u base j
-/
#guard_msgs (whitespace := lax) in
#check @rebuild

/--
info: @no_update_hit : ∀ {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {base : Start} {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (joint scope) D →
    readStart scope D t.state = some base →
      Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty →
        u.Replay D c t base.claim →
          ¬u.Hit base.weight base.claim base.active (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel base.rho)
              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel base.gamma) D
-/
#guard_msgs (whitespace := lax) in
#check @no_update_hit

/--
info: @start_stable : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {u : Cryptix.CertiWHIR.Qrom.WhirQromY} (scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
        ∀ (st : Cryptix.CertiFRI.P3.Digest64),
          u 0 ≠ st → readStart scope (Function.update D x (some u)) st = readStart scope D st
-/
#guard_msgs (whitespace := lax) in
#check @start_stable

/--
info: @aux_stable : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {u : Cryptix.CertiWHIR.Qrom.WhirQromY} (scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
        ∀ (j : ℕ) (s : Cryptix.CertiFRI.P3.Digest64) (b : ByteArray),
          u 0 ≠ s →
            (∀ (d : Cryptix.CertiFRI.P3.Digest64), Cryptix.CertiWHIR.Qrom.decodeDigest64 b = some d → u 0 ≠ d) →
              readAux scope (Function.update D x (some u)) j s b = readAux scope D j s b
-/
#guard_msgs (whitespace := lax) in
#check @aux_stable

/--
info: @current_stable : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {u : Cryptix.CertiWHIR.Qrom.WhirQromY} (scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
        ∀ (k : Cryptix.CertiWHIR.Qrom.WhirQromX),
          u 0 ∉ Cryptix.CertiWHIR.Qrom.keyRefDigests k →
            current scope (Function.update D x (some u)) k = current scope D k
-/
#guard_msgs (whitespace := lax) in
#check @current_stable

/--
info: stable_joint : ∀ (scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope),
  Cryptix.CertiAkita.BlindedHop.Weighted.Stable (joint scope)
-/
#guard_msgs (whitespace := lax) in
#check @stable_joint

/--
info: step_rate : ∀ (scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope) (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table)
  (x : Cryptix.CertiWHIR.Qrom.WhirQromX), Cryptix.CertiFRI.Oracle.FractionLE (marked scope D x) (1 / 2 ^ 313)
-/
#guard_msgs (whitespace := lax) in
#check @step_rate

/--
info: joint_rate : ∀ (scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope) (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table)
  (x : Cryptix.CertiWHIR.Qrom.WhirQromX), Cryptix.CertiFRI.Oracle.FractionLE (joint scope D x) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @joint_rate

/--
info: @joint_error : ∀ {W : Type u_1} (scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope)
  (input : Cryptix.CertiAkita.BlindedHop.Weighted.Adv W → Cryptix.CertiAkita.BlindedHop.Weighted.Input)
  [inst : Fintype W]
  {advU :
    ℕ →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k))
  {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.BlindedHop.Weighted.Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Q + Nv ≤ 2 ^ 128 →
    Cryptix.CertiFRI.Qrom.measProb (fun st => Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (joint scope) st.2)
        (Cryptix.CertiAkita.BlindedHop.Weighted.experiment (Cryptix.CertiAkita.BlindedHop.Weighted.programOf input)
          hAdvU hψ Q Nv) ≤
      49 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @joint_error

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.scan_second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scan_second

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.readStart_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms readStart_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.setup_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms setup_clean

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.no_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_collision

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.decode_key' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decode_key

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.message_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms message_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Rebuilt.current_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rebuilt.current_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.rebuild' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rebuild

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.no_update_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_update_hit

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.start_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms start_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.aux_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aux_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.current_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms current_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.stable_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stable_joint

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.step_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.joint_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Steps.joint_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint_error
