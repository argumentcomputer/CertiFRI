import CryptixProofs.CertiAkita.WeightedFoldMarkerBound

/-!
# Marker for the recorded sum-check and all three coset folds

These locks concern the first weighted round. Later transitions and
the transfer to the full Ix verifier have separate obligations.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.history : Cryptix.CertiAkita.BlindedHop.Weighted.Table →
  ℕ → Cryptix.CertiFRI.P3.Digest64 → Option (List Cryptix.CertiAkita.BlindedHop.Weighted.EF) :=
fun D x x_1 =>
  Nat.brecOn (motive := fun x => Cryptix.CertiFRI.P3.Digest64 → Option (List Cryptix.CertiAkita.BlindedHop.Weighted.EF))
    x (history._f D) x_1
-/
#guard_msgs (whitespace := lax) in
#print history

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.earlier : Cryptix.CertiAkita.BlindedHop.Weighted.Updates →
  Fin 4 → List Cryptix.CertiAkita.BlindedHop.Weighted.EF :=
fun u j => (List.ofFn fun i => u.alpha ⟨↑i, ⋯⟩).reverse
-/
#guard_msgs (whitespace := lax) in
#print earlier

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.prior : Cryptix.CertiAkita.BlindedHop.Weighted.Table →
  Cryptix.CertiWHIR.Qrom.WhirQromX → Option (List Cryptix.CertiAkita.BlindedHop.Weighted.EF) :=
fun D k => (Cryptix.CertiAkita.BlindedHop.Weighted.Steps.decodeKey k).bind fun t => history D (↑t.1) t.2.1
-/
#guard_msgs (whitespace := lax) in
#print prior

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.line : Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Start →
  List Cryptix.CertiAkita.BlindedHop.Weighted.EF → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun b x =>
  match (motive := List Cryptix.CertiAkita.BlindedHop.Weighted.EF → Cryptix.CertiFRI.P3.Fp5Model → Prop) x with
  | [] =>
    Cryptix.CertiAkita.BlindedHop.Weighted.Peel.bad₀ b.active (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.rho)
      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.gamma)
  | [a] =>
    Cryptix.CertiAkita.BlindedHop.Weighted.Peel.bad₁ b.active (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.rho)
      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.gamma) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a)
  | a₁ :: a₀ :: tail =>
    Cryptix.CertiAkita.BlindedHop.Weighted.Peel.bad₂ b.active (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.rho)
      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.gamma) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a₀)
      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a₁)
-/
#guard_msgs (whitespace := lax) in
#print line

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.extra : Cryptix.CertiAkita.BlindedHop.Weighted.Scope →
  Cryptix.CertiAkita.BlindedHop.Weighted.Table →
    Cryptix.CertiWHIR.Qrom.WhirQromX → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun scope D k y =>
  ∃ b t xs,
    Cryptix.CertiAkita.BlindedHop.Weighted.Steps.current scope D k = some (b, t) ∧
      prior D k = some xs ∧ Cryptix.CertiAkita.BlindedHop.Weighted.Peel.lineAnswer (line b xs) y
-/
#guard_msgs (whitespace := lax) in
#print extra

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.joint : Cryptix.CertiAkita.BlindedHop.Weighted.Scope →
  Cryptix.CertiAkita.BlindedHop.Weighted.Test :=
fun scope D k y => Cryptix.CertiAkita.BlindedHop.Weighted.Steps.joint scope D k y ∨ extra scope D k y
-/
#guard_msgs (whitespace := lax) in
#print joint

/--
info: @history_stable : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {y : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      y 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
        ∀ (j : ℕ) (st : Cryptix.CertiFRI.P3.Digest64),
          y 0 ≠ st → history (Function.update D x (some y)) j st = history D j st
-/
#guard_msgs (whitespace := lax) in
#check @history_stable

/--
info: @scan_actual : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope} {base : Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Start}
  {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (Cryptix.CertiAkita.BlindedHop.Weighted.Steps.joint scope) D →
    Cryptix.CertiAkita.BlindedHop.Weighted.Steps.readStart scope D t.state = some base →
      Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty →
        u.Replay D c t base.claim →
          ∀ (j : Fin 3),
            ∃ n,
              Cryptix.CertiWHIR.Qrom.xofScanExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf (u.block j)) 0 =
                some (n, u.alpha j)
-/
#guard_msgs (whitespace := lax) in
#check @scan_actual

/--
info: @observed : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope}
  {base : Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Start} {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (Cryptix.CertiAkita.BlindedHop.Weighted.Steps.joint scope) D →
    Cryptix.CertiAkita.BlindedHop.Weighted.Steps.readStart scope D t.state = some base →
      Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty →
        u.Replay D c t base.claim →
          ∀ (j : Fin 4),
            history D (↑j) (u.ch j).state = some (earlier u j) ∧
              Cryptix.CertiWHIR.Qrom.ChMeta (u.ch j) (2 + (↑j).toUInt64) (u.ch j).state ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#check @observed

/--
info: @history_actual : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope} {base : Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Start}
  {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (Cryptix.CertiAkita.BlindedHop.Weighted.Steps.joint scope) D →
    Cryptix.CertiAkita.BlindedHop.Weighted.Steps.readStart scope D t.state = some base →
      Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty →
        u.Replay D c t base.claim → ∀ (j : Fin 4), history D (↑j) (u.ch j).state = some (earlier u j)
-/
#guard_msgs (whitespace := lax) in
#check @history_actual

/--
info: @history₃ : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope}
  {base : Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Start} {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (Cryptix.CertiAkita.BlindedHop.Weighted.Steps.joint scope) D →
    Cryptix.CertiAkita.BlindedHop.Weighted.Steps.readStart scope D t.state = some base →
      Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty →
        u.Replay D c t base.claim → history D 3 (u.ch 3).state = some [u.alpha 2, u.alpha 1, u.alpha 0]
-/
#guard_msgs (whitespace := lax) in
#check @history₃

/--
info: @step_clean : ∀ {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table},
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (joint scope) D →
    ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (Cryptix.CertiAkita.BlindedHop.Weighted.Steps.joint scope) D
-/
#guard_msgs (whitespace := lax) in
#check @step_clean

/--
info: @prior_stable : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {u : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ Cryptix.CertiAkita.BlindedHop.Weighted.touched D →
        ∀ (k : Cryptix.CertiWHIR.Qrom.WhirQromX),
          u 0 ∉ Cryptix.CertiWHIR.Qrom.keyRefDigests k → prior (Function.update D x (some u)) k = prior D k
-/
#guard_msgs (whitespace := lax) in
#check @prior_stable

/--
info: stable_joint : ∀ (scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope),
  Cryptix.CertiAkita.BlindedHop.Weighted.Stable (joint scope)
-/
#guard_msgs (whitespace := lax) in
#check @stable_joint

/--
info: line_step_rate : ∀ (b : Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Start)
  (xs : List Cryptix.CertiAkita.BlindedHop.Weighted.EF) (t : Cryptix.CertiAkita.BlindedHop.Weighted.StepTarget),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun y =>
      Cryptix.CertiAkita.BlindedHop.Weighted.Peel.lineAnswer (line b xs) y ∨
        t.bad
          (b.active.candidates (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.rho)
            (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.gamma))
          y)
    (1 / 32 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @line_step_rate

/--
info: joint_rate : ∀ (scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope) (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table)
  (k : Cryptix.CertiWHIR.Qrom.WhirQromX), Cryptix.CertiFRI.Oracle.FractionLE (joint scope D k) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @joint_rate

/--
info: line_actual : ∀ (b : Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Start)
  (u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates) (j : Fin 3),
  line b (earlier u j.castSucc) =
    Cryptix.CertiAkita.BlindedHop.Weighted.Peel.lineBad b.active (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.rho)
      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b.gamma) u j
-/
#guard_msgs (whitespace := lax) in
#check @line_actual

/--
info: @no_line_bad : ∀ {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope}
  {base : Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Start} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (joint scope) D →
    Cryptix.CertiAkita.BlindedHop.Weighted.Steps.readStart scope D t.state = some base →
      Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty →
        u.Replay D c t base.claim →
          ∀ (j : Fin 3),
            ¬Cryptix.CertiAkita.BlindedHop.Weighted.Peel.lineBad base.active
                (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel base.rho)
                (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel base.gamma) u j
                (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.alpha j))
-/
#guard_msgs (whitespace := lax) in
#check @no_line_bad

/--
info: @lines_clean : ∀ {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope}
  {base : Cryptix.CertiAkita.BlindedHop.Weighted.Steps.Start} {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table}
  {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
  ¬Cryptix.CertiAkita.BlindedHop.Weighted.Trouble (joint scope) D →
    Cryptix.CertiAkita.BlindedHop.Weighted.Steps.readStart scope D t.state = some base →
      Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty →
        u.Replay D c t base.claim →
          Cryptix.CertiAkita.BlindedHop.Weighted.Peel.Clean base.active
            (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel base.rho)
            (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel base.gamma) u
-/
#guard_msgs (whitespace := lax) in
#check @lines_clean

/--
info: @mark_round_le : ∀ {scope : Cryptix.CertiAkita.BlindedHop.Weighted.Scope}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX}
  {y : Cryptix.CertiWHIR.Qrom.WhirQromY},
  joint scope D x y →
    ∃ r s b, Cryptix.CertiWHIR.Qrom.absorbKeyInfoOfOpt (some x) = some (r, s, b) ∧ 1 ≤ r.toNat ∧ r.toNat ≤ 5
-/
#guard_msgs (whitespace := lax) in
#check @mark_round_le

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
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.history_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms history_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.scan_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scan_actual

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.observed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms observed

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.history_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms history_actual

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.history₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms history₃

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.step_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_clean

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.prior_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prior_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.stable_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stable_joint

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.line_step_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms line_step_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.joint_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.line_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms line_actual

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.no_line_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_line_bad

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.lines_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lines_clean

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.mark_round_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mark_round_le

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.FoldMarker.joint_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint_error
