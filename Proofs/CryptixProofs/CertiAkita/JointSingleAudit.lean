import CryptixProofs.CertiAkita.JointSingleTest

/-! Exact single-query tagged-oracle simulation, readout and regression locks. -/

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.layout : (X Z Y W : Type) →
  Cryptix.CertiAkita.Qrom.JointSingle.Reg X Z Y W ≃
    Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W × Cryptix.CertiAkita.Qrom.JointSingle.Aux X Z Y :=
fun X Z Y W =>
  {
    toFun := fun x =>
      match x with
      | (x, b, z, d, Sum.inl i, r, w) => ((Sum.inl x, b, w), (i, z), r, d)
      | (x, b, z, d, Sum.inr j, r, w) => ((Sum.inr z, d, w), (x, j), b, r),
    invFun := fun x =>
      match x with
      | ((Sum.inl x, b, w), (i, z), r, d) => (x, b, z, d, Sum.inl i, r, w)
      | ((Sum.inr z, d, w), (x, j), b, r) => (x, b, z, d, Sum.inr j, r, w),
    left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.layout

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.slice : {X Z Y W : Type} →
  Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Reg X Z Y W) →
    Cryptix.CertiAkita.Qrom.JointSingle.Aux X Z Y →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W) :=
fun {X Z Y W} ψ aux a => ψ ((Cryptix.CertiAkita.Qrom.JointSingle.layout X Z Y W).symm (a, aux))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.slice

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.liftStep : {X Z Y W : Type} →
  (Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W) →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W)) →
    Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Reg X Z Y W) →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Reg X Z Y W) :=
fun {X Z Y W} U ψ v =>
  U (Cryptix.CertiAkita.Qrom.JointSingle.slice ψ ((Cryptix.CertiAkita.Qrom.JointSingle.layout X Z Y W) v).2)
    ((Cryptix.CertiAkita.Qrom.JointSingle.layout X Z Y W) v).1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.liftStep

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.embed : {X Z Y W : Type} →
  [Fintype Y] →
    X →
      Z →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W) →
          Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Reg X Z Y W) :=
fun {X Z Y W} [Fintype Y] x₀ z₀ ψ v =>
  have a := (Cryptix.CertiAkita.Qrom.JointSingle.layout X Z Y W) v;
  if a.2.1 = (x₀, z₀) then ψ a.1 / ↑√↑(Fintype.card (Y × Y)) else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.embed

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.both : {X Z Y W : Type} →
  (Y → Equiv.Perm Y) →
    (X → Y) →
      (Z → Y) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Reg X Z Y W) →
          Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Reg X Z Y W) :=
fun {X Z Y W} op H G ψ s =>
  ψ (s.1, (Equiv.symm (op (H s.1))) s.2.1, s.2.2.1, (Equiv.symm (op (G s.2.2.1))) s.2.2.2.1, s.2.2.2.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.both

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.simulator : {X Z Y W : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Z] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover (X ⊕ Z) Y W →
            X → Z → Cryptix.CertiAkita.Qrom.Joint X Z Y (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W) :=
fun {X Z Y W} [Fintype X] [Fintype Z] [Fintype Y] [Fintype W] A x₀ z₀ =>
  { init := Cryptix.CertiAkita.Qrom.JointSingle.embed x₀ z₀ A.init, norm := ⋯,
    before := fun j => Cryptix.CertiAkita.Qrom.JointSingle.liftStep (A.step j), between := fun x => id,
    unit_before := ⋯, unit_between := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.simulator

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.output : {X Z Y W : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Z] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover (X ⊕ Z) Y W →
            (Y → Equiv.Perm Y) →
              X →
                Z →
                  (X → Y) →
                    (Z → Y) → ℕ → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Reg X Z Y W) :=
fun {X Z Y W} [Fintype X] [Fintype Z] [Fintype Y] [Fintype W] A op x₀ z₀ H G j =>
  have M := (Cryptix.CertiAkita.Qrom.JointSingle.simulator A x₀ z₀).left op G;
  M.step j (Cryptix.CertiFRI.Qrom.runWithOracle H M.step (Cryptix.CertiFRI.Qrom.permOracleV op) M.init j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.output

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.Regression.op : Fin 3 → Equiv.Perm (Fin 3) :=
fun y => if y = 0 then Equiv.refl (Fin 3) else Equiv.addRight 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.Regression.op

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.Regression.start : Cryptix.CertiFRI.Qrom.QState
  Cryptix.CertiAkita.Qrom.JointSingle.Regression.Small :=
fun t => if t.2.1 = 0 ∧ t.2.2 = 0 then Sum.elim (fun x => 3 / 5) (fun x => 4 / 5) t.1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.Regression.start

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.Regression.reveal : Equiv.Perm
  Cryptix.CertiAkita.Qrom.JointSingle.Regression.Small :=
(Equiv.refl (Unit ⊕ Unit)).prodCongr (Equiv.prodComm (Fin 3) (Fin 3))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.Regression.reveal

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.Regression.test : Cryptix.CertiAkita.Qrom.Prover (Unit ⊕ Unit) (Fin 3)
  (Fin 3) :=
{ init := Cryptix.CertiAkita.Qrom.JointSingle.Regression.start,
  norm := Cryptix.CertiAkita.Qrom.JointSingle.Regression.unit✝,
  step := fun i =>
    if i = 0 then id else Cryptix.CertiFRI.Qrom.permUnitary Cryptix.CertiAkita.Qrom.JointSingle.Regression.reveal,
  unitary := Cryptix.CertiAkita.Qrom.JointSingle.Regression.test._proof_1 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.Regression.test

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.Regression.leftAt : Unit → Fin 3 :=
fun x => 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.Regression.leftAt

/--
info: def Cryptix.CertiAkita.Qrom.JointSingle.Regression.rightAt : Unit → Fin 3 :=
fun x => 2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.JointSingle.Regression.rightAt

/--
info: @Cryptix.CertiAkita.Qrom.JointSingle.lift_unitary : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z]
  [inst_2 : Fintype Y] [inst_3 : Fintype W]
  {U :
    Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W) →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W)},
  Cryptix.CertiFRI.Qrom.IsUnitary U → Cryptix.CertiFRI.Qrom.IsUnitary (Cryptix.CertiAkita.Qrom.JointSingle.liftStep U)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.JointSingle.lift_unitary

/--
info: @Cryptix.CertiAkita.Qrom.JointSingle.lift_embed : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (x₀ : X) (z₀ : Z)
  {U :
    Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W) →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W)},
  Cryptix.CertiFRI.Qrom.IsUnitary U →
    ∀ (ψ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W)),
      Cryptix.CertiAkita.Qrom.JointSingle.liftStep U (Cryptix.CertiAkita.Qrom.JointSingle.embed x₀ z₀ ψ) =
        Cryptix.CertiAkita.Qrom.JointSingle.embed x₀ z₀ (U ψ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.JointSingle.lift_embed

/--
info: @Cryptix.CertiAkita.Qrom.JointSingle.call : ∀ {X Z Y W : Type} [inst : Fintype Y] (op : Y → Equiv.Perm Y) (x₀ : X)
  (z₀ : Z) (H : X → Y) (G : Z → Y)
  (ψ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W)),
  Cryptix.CertiAkita.Qrom.JointSingle.both op H G (Cryptix.CertiAkita.Qrom.JointSingle.embed x₀ z₀ ψ) =
    Cryptix.CertiAkita.Qrom.JointSingle.embed x₀ z₀
      (Cryptix.CertiFRI.Qrom.permUnitary (Cryptix.CertiFRI.Qrom.stdOraclePerm op (Sum.elim H G)) ψ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.JointSingle.call

/--
info: @Cryptix.CertiAkita.Qrom.JointSingle.embed_norm : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (x₀ : X) (z₀ : Z)
  (ψ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W)),
  Cryptix.CertiFRI.Qrom.sqNorm (Cryptix.CertiAkita.Qrom.JointSingle.embed x₀ z₀ ψ) = Cryptix.CertiFRI.Qrom.sqNorm ψ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.JointSingle.embed_norm

/--
info: @Cryptix.CertiAkita.Qrom.JointSingle.measure_embed : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (x₀ : X) (z₀ : Z)
  (ψ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.JointSingle.Work X Z Y W)) (P : W → Prop),
  Cryptix.CertiFRI.Qrom.measProb (fun v => P v.2.2.2.2.2.2) (Cryptix.CertiAkita.Qrom.JointSingle.embed x₀ z₀ ψ) =
    Cryptix.CertiFRI.Qrom.measProb (fun a => P a.2.2) ψ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.JointSingle.measure_embed

/--
info: @Cryptix.CertiAkita.Qrom.JointSingle.output_succ : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover (X ⊕ Z) Y W) (op : Y → Equiv.Perm Y)
  (x₀ : X) (z₀ : Z) (H : X → Y) (G : Z → Y) (j : ℕ),
  Cryptix.CertiAkita.Qrom.JointSingle.output A op x₀ z₀ H G (j + 1) =
    Cryptix.CertiAkita.Qrom.JointSingle.liftStep (A.step (j + 1))
      (Cryptix.CertiAkita.Qrom.JointSingle.both op H G (Cryptix.CertiAkita.Qrom.JointSingle.output A op x₀ z₀ H G j))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.JointSingle.output_succ

/--
info: @Cryptix.CertiAkita.Qrom.JointSingle.simulation : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover (X ⊕ Z) Y W) (op : Y → Equiv.Perm Y)
  (x₀ : X) (z₀ : Z) (H : X → Y) (G : Z → Y) (Q : ℕ),
  Cryptix.CertiAkita.Qrom.JointSingle.output A op x₀ z₀ H G Q =
    Cryptix.CertiAkita.Qrom.JointSingle.embed x₀ z₀
      (A.step Q
        (Cryptix.CertiFRI.Qrom.runWithOracle (Sum.elim H G) A.step (Cryptix.CertiFRI.Qrom.permOracleV op) A.init Q))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.JointSingle.simulation

/--
info: @Cryptix.CertiAkita.Qrom.JointSingle.pointwise : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover (X ⊕ Z) Y W) (op : Y → Equiv.Perm Y)
  (x₀ : X) (z₀ : Z) (Q : ℕ) (H : X → Y) (G : Z → Y) (P : W → Prop),
  have M := (Cryptix.CertiAkita.Qrom.JointSingle.simulator A x₀ z₀).left op G;
  Cryptix.CertiFRI.Qrom.measProb (fun a => P a.2.2)
      (A.step Q
        (Cryptix.CertiFRI.Qrom.runWithOracle (Sum.elim H G) A.step (Cryptix.CertiFRI.Qrom.permOracleV op) A.init Q)) =
    Cryptix.CertiFRI.Qrom.measProb (fun s => P s.2.2.2.2.2.2)
      (M.step Q (Cryptix.CertiFRI.Qrom.runWithOracle H M.step (Cryptix.CertiFRI.Qrom.permOracleV op) M.init Q))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.JointSingle.pointwise

/--
info: @Cryptix.CertiAkita.Qrom.JointSingle.probability_eq : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover (X ⊕ Z) Y W) (op : Y → Equiv.Perm Y)
  (x₀ : X) (z₀ : Z) [inst_4 : DecidableEq X] [inst_5 : DecidableEq Z] (Q : ℕ) (P : W → (X ⊕ Z → Y) → Prop),
  Cryptix.CertiAkita.Qrom.probability A op Q P =
    (Cryptix.CertiAkita.Qrom.JointSingle.simulator A x₀ z₀).probability₂ op Q fun w H G => P w.2.2 (Sum.elim H G)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.JointSingle.probability_eq

/--
info: Cryptix.CertiAkita.Qrom.JointSingle.query_test : have M :=
  (Cryptix.CertiAkita.Qrom.JointSingle.simulator Cryptix.CertiAkita.Qrom.JointSingle.Regression.test () ()).left
    Cryptix.CertiAkita.Qrom.JointSingle.Regression.op Cryptix.CertiAkita.Qrom.JointSingle.Regression.rightAt;
Cryptix.CertiFRI.Qrom.measProb (fun s => s.2.2.2.2.2.2 = 1)
    (M.step 1
      (Cryptix.CertiFRI.Qrom.runWithOracle Cryptix.CertiAkita.Qrom.JointSingle.Regression.leftAt M.step
        (Cryptix.CertiFRI.Qrom.permOracleV Cryptix.CertiAkita.Qrom.JointSingle.Regression.op) M.init 1)) =
  16 / 25
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.JointSingle.query_test

/--
info: 'Cryptix.CertiAkita.Qrom.JointSingle.lift_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.JointSingle.lift_unitary

/--
info: 'Cryptix.CertiAkita.Qrom.JointSingle.lift_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.JointSingle.lift_embed

/--
info: 'Cryptix.CertiAkita.Qrom.JointSingle.call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.JointSingle.call

/--
info: 'Cryptix.CertiAkita.Qrom.JointSingle.embed_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.JointSingle.embed_norm

/--
info: 'Cryptix.CertiAkita.Qrom.JointSingle.measure_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.JointSingle.measure_embed

/--
info: 'Cryptix.CertiAkita.Qrom.JointSingle.output_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.JointSingle.output_succ

/--
info: 'Cryptix.CertiAkita.Qrom.JointSingle.simulation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.JointSingle.simulation

/--
info: 'Cryptix.CertiAkita.Qrom.JointSingle.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.JointSingle.pointwise

/--
info: 'Cryptix.CertiAkita.Qrom.JointSingle.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.JointSingle.probability_eq

/--
info: 'Cryptix.CertiAkita.Qrom.JointSingle.query_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.JointSingle.query_test
