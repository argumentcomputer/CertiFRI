import CryptixProofs.CertiAkita.OracleLocal
import CryptixProofs.CertiAkita.OracleWindow

/-! Finite query relabeling and restriction. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.Qrom.InputEquiv.simulator : {X D Y W : Type} →
  X ≃ D →
    [inst : Fintype X] →
      [inst_1 : Fintype D] →
        [inst_2 : Fintype Y] →
          [inst_3 : Fintype W] → Cryptix.CertiAkita.Qrom.Prover X Y W → Cryptix.CertiAkita.Qrom.Prover D Y W :=
fun {X D Y W} e [Fintype X] [Fintype D] [Fintype Y] [Fintype W] A =>
  { init := Cryptix.CertiAkita.Qrom.InputEquiv.move e A.init,
    norm := Cryptix.CertiAkita.Qrom.InputEquiv.simulator._proof_1 e A,
    step := fun j => Cryptix.CertiAkita.Qrom.InputEquiv.step e (A.step j),
    unitary := Cryptix.CertiAkita.Qrom.InputEquiv.simulator._proof_2 e A }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.InputEquiv.simulator

/--
info: def Cryptix.CertiAkita.Qrom.Restriction.partition : {X D : Type} →
  (e : X ↪ D) → X ⊕ Cryptix.CertiAkita.Qrom.Restriction.Extra e ≃ D :=
fun {X D} e =>
  ((Equiv.ofInjective (⇑e) (Function.Embedding.injective e)).sumCongr
        (Equiv.refl (Cryptix.CertiAkita.Qrom.Restriction.Extra e))).trans
    (Equiv.Set.sumCompl (Set.range ⇑e))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Restriction.partition

/--
info: def Cryptix.CertiAkita.Qrom.Local.isolate : {X Z Y W : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Z] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover (X ⊕ Z) Y W →
            (Y → Equiv.Perm Y) →
              ℕ →
                X → Z → (X → Y) → Cryptix.CertiAkita.Qrom.Prover Z Y (Cryptix.CertiAkita.Qrom.Local.Register X Z Y W) :=
fun {X Z Y W} [Fintype X] [Fintype Z] [Fintype Y] [Fintype W] A op Q x z H =>
  (Cryptix.CertiAkita.Qrom.JointSingle.simulator A x z).right op Q H
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Local.isolate

/--
info: @Cryptix.CertiAkita.Qrom.InputEquiv.cancel : ∀ {X D Y W : Type} (e : X ≃ D)
  (ψ : Cryptix.CertiFRI.Qrom.QState (X × Y × W)),
  Cryptix.CertiAkita.Qrom.InputEquiv.move e.symm (Cryptix.CertiAkita.Qrom.InputEquiv.move e ψ) = ψ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.InputEquiv.cancel

/--
info: @Cryptix.CertiAkita.Qrom.InputEquiv.call : ∀ {X D Y W : Type} (e : X ≃ D) (op : Y → Equiv.Perm Y) (H : D → Y)
  (ψ : Cryptix.CertiFRI.Qrom.QState (X × Y × W)),
  Cryptix.CertiFRI.Qrom.permUnitary (Cryptix.CertiFRI.Qrom.stdOraclePerm op H)
      (Cryptix.CertiAkita.Qrom.InputEquiv.move e ψ) =
    Cryptix.CertiAkita.Qrom.InputEquiv.move e
      (Cryptix.CertiFRI.Qrom.permUnitary (Cryptix.CertiFRI.Qrom.stdOraclePerm op (H ∘ ⇑e)) ψ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.InputEquiv.call

/--
info: @Cryptix.CertiAkita.Qrom.InputEquiv.norm_eq : ∀ {X D Y W : Type} (e : X ≃ D) [inst : Fintype X] [inst_1 : Fintype D]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (ψ : Cryptix.CertiFRI.Qrom.QState (X × Y × W)),
  Cryptix.CertiFRI.Qrom.sqNorm (Cryptix.CertiAkita.Qrom.InputEquiv.move e ψ) = Cryptix.CertiFRI.Qrom.sqNorm ψ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.InputEquiv.norm_eq

/--
info: @Cryptix.CertiAkita.Qrom.InputEquiv.unitary : ∀ {X D Y W : Type} (e : X ≃ D) [inst : Fintype X] [inst_1 : Fintype D]
  [inst_2 : Fintype Y] [inst_3 : Fintype W]
  {U : Cryptix.CertiFRI.Qrom.QState (X × Y × W) → Cryptix.CertiFRI.Qrom.QState (X × Y × W)},
  Cryptix.CertiFRI.Qrom.IsUnitary U → Cryptix.CertiFRI.Qrom.IsUnitary (Cryptix.CertiAkita.Qrom.InputEquiv.step e U)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.InputEquiv.unitary

/--
info: @Cryptix.CertiAkita.Qrom.InputEquiv.measure : ∀ {X D Y W : Type} (e : X ≃ D) [inst : Fintype X] [inst_1 : Fintype D]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (ψ : Cryptix.CertiFRI.Qrom.QState (X × Y × W)) (P : W → Prop),
  Cryptix.CertiFRI.Qrom.measProb (fun v => P v.2.2) (Cryptix.CertiAkita.Qrom.InputEquiv.move e ψ) =
    Cryptix.CertiFRI.Qrom.measProb (fun v => P v.2.2) ψ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.InputEquiv.measure

/--
info: @Cryptix.CertiAkita.Qrom.InputEquiv.run : ∀ {X D Y W : Type} (e : X ≃ D) [inst : Fintype X] [inst_1 : Fintype D]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y)
  (H : D → Y) (Q : ℕ),
  Cryptix.CertiFRI.Qrom.runWithOracle H (Cryptix.CertiAkita.Qrom.InputEquiv.simulator e A).step
      (Cryptix.CertiFRI.Qrom.permOracleV op) (Cryptix.CertiAkita.Qrom.InputEquiv.simulator e A).init Q =
    Cryptix.CertiAkita.Qrom.InputEquiv.move e
      (Cryptix.CertiFRI.Qrom.runWithOracle (H ∘ ⇑e) A.step (Cryptix.CertiFRI.Qrom.permOracleV op) A.init Q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.InputEquiv.run

/--
info: @Cryptix.CertiAkita.Qrom.InputEquiv.pointwise : ∀ {X D Y W : Type} (e : X ≃ D) [inst : Fintype X] [inst_1 : Fintype D]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (H : D → Y) (P : W → Prop),
  Cryptix.CertiFRI.Qrom.measProb (fun v => P v.2.2)
      ((Cryptix.CertiAkita.Qrom.InputEquiv.simulator e A).step Q
        (Cryptix.CertiFRI.Qrom.runWithOracle H (Cryptix.CertiAkita.Qrom.InputEquiv.simulator e A).step
          (Cryptix.CertiFRI.Qrom.permOracleV op) (Cryptix.CertiAkita.Qrom.InputEquiv.simulator e A).init Q)) =
    Cryptix.CertiFRI.Qrom.measProb (fun v => P v.2.2)
      (A.step Q (Cryptix.CertiFRI.Qrom.runWithOracle (H ∘ ⇑e) A.step (Cryptix.CertiFRI.Qrom.permOracleV op) A.init Q))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.InputEquiv.pointwise

/--
info: @Cryptix.CertiAkita.Qrom.InputEquiv.probability_eq : ∀ {X D Y W : Type} (e : X ≃ D) [inst : Fintype X]
  [inst_1 : Fintype D] [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W)
  (op : Y → Equiv.Perm Y) [inst_4 : DecidableEq X] [inst_5 : DecidableEq D] (Q : ℕ) (P : W → (X → Y) → Prop),
  Cryptix.CertiAkita.Qrom.probability A op Q P =
    Cryptix.CertiAkita.Qrom.probability (Cryptix.CertiAkita.Qrom.InputEquiv.simulator e A) op Q fun w H => P w (H ∘ ⇑e)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.InputEquiv.probability_eq

/--
info: @Cryptix.CertiAkita.Qrom.Restriction.active : ∀ {X D : Type} (e : X ↪ D) (x : X),
  (Cryptix.CertiAkita.Qrom.Restriction.partition e) (Sum.inl x) = e x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Restriction.active

/--
info: @Cryptix.CertiAkita.Qrom.Restriction.recover : ∀ {X D : Type} (e : X ↪ D) (x : X),
  (Cryptix.CertiAkita.Qrom.Restriction.partition e).symm (e x) = Sum.inl x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Restriction.recover

/--
info: @Cryptix.CertiAkita.Qrom.Restriction.transfer : ∀ {X D Y W : Type} [inst : Fintype X] [inst_1 : Fintype D]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : DecidableEq X] [inst_5 : DecidableEq D] [Nonempty Y] (e : X ↪ D)
  (A : Cryptix.CertiAkita.Qrom.Prover D Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (P R : W → (X → Y) → Prop) (c : ℝ) (x : X),
  (∀ (U : Type) [inst_7 : Fintype U] (read : U → W) (M : Cryptix.CertiAkita.Qrom.Prover X Y U),
      (Cryptix.CertiAkita.Qrom.probability M op Q fun u H => P (read u) H) ≤
        (Cryptix.CertiAkita.Qrom.probability M op Q fun u H => R (read u) H) + c) →
    (Cryptix.CertiAkita.Qrom.probability A op Q fun w H => P w (H ∘ ⇑e)) ≤
      (Cryptix.CertiAkita.Qrom.probability A op Q fun w H => R w (H ∘ ⇑e)) + c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Restriction.transfer

/--
info: @Cryptix.CertiAkita.Qrom.Local.average : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] [inst_4 : DecidableEq X] [inst_5 : DecidableEq Z]
  (A : Cryptix.CertiAkita.Qrom.Prover (X ⊕ Z) Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (x : X) (z : Z)
  (P : W → (Z → Y) → Prop),
  (Cryptix.CertiAkita.Qrom.probability A op Q fun w H => P w (H ∘ Sum.inr)) =
    1 / ↑(Fintype.card (X → Y)) *
      ∑ H,
        Cryptix.CertiAkita.Qrom.probability (Cryptix.CertiAkita.Qrom.Local.isolate A op Q x z H) op Q fun u G =>
          P (Cryptix.CertiAkita.Qrom.Local.output u) G
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Local.average

/--
info: @Cryptix.CertiAkita.Qrom.Local.exists_table : ∀ {X Z Y W : Type} [inst : Fintype X] [inst_1 : Fintype Z]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] [inst_4 : DecidableEq X] [inst_5 : DecidableEq Z] [Nonempty Y]
  (A : Cryptix.CertiAkita.Qrom.Prover (X ⊕ Z) Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (x : X) (z : Z)
  (P : W → (Z → Y) → Prop),
  ∃ H,
    (Cryptix.CertiAkita.Qrom.probability A op Q fun w T => P w (T ∘ Sum.inr)) ≤
      Cryptix.CertiAkita.Qrom.probability (Cryptix.CertiAkita.Qrom.Local.isolate A op Q x z H) op Q fun u G =>
        P (Cryptix.CertiAkita.Qrom.Local.output u) G
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Local.exists_table

/--
info: @Cryptix.CertiAkita.Qrom.Window.uniform : ∀ {I X Y : Type} [inst : Fintype I] [inst_1 : Fintype X] [inst_2 : Fintype Y]
  [Nonempty Y] [inst_4 : DecidableEq X] [inst_5 : DecidableEq I] (e : I ↪ X) (test : (I → Y) → ℝ),
  (Cryptix.CertiFRI.Oracle.Program.avg fun H => test (H ∘ ⇑e)) = Cryptix.CertiFRI.Oracle.Program.avg test
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Window.uniform

/--
info: @Cryptix.CertiAkita.Qrom.Window.union : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] (bad : I → X → Prop)
  {ε : ℝ},
  (∀ (i : I), (Cryptix.CertiFRI.Oracle.Program.avg fun x => if bad i x then 1 else 0) ≤ ε) →
    (Cryptix.CertiFRI.Oracle.Program.avg fun x => if ∃ i, bad i x then 1 else 0) ≤ ↑(Fintype.card I) * ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Window.union

/--
info: @Cryptix.CertiAkita.Qrom.Window.table_bound : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : Fintype Y]
  [inst_2 : DecidableEq X] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y)
  (Q : ℕ) (P : W → (X → Y) → Prop) (bad : (X → Y) → Prop),
  (∀ (w : W) (H : X → Y), P w H → bad H) →
    Cryptix.CertiAkita.Qrom.probability A op Q P ≤ Cryptix.CertiFRI.Oracle.Program.avg fun H => if bad H then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Window.table_bound

/--
info: 'Cryptix.CertiAkita.Qrom.InputEquiv.cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.InputEquiv.cancel

/--
info: 'Cryptix.CertiAkita.Qrom.InputEquiv.call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.InputEquiv.call

/--
info: 'Cryptix.CertiAkita.Qrom.InputEquiv.norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.InputEquiv.norm_eq

/--
info: 'Cryptix.CertiAkita.Qrom.InputEquiv.unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.InputEquiv.unitary

/--
info: 'Cryptix.CertiAkita.Qrom.InputEquiv.measure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.InputEquiv.measure

/--
info: 'Cryptix.CertiAkita.Qrom.InputEquiv.run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.InputEquiv.run

/--
info: 'Cryptix.CertiAkita.Qrom.InputEquiv.pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.InputEquiv.pointwise

/--
info: 'Cryptix.CertiAkita.Qrom.InputEquiv.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.InputEquiv.probability_eq

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Restriction.active

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Restriction.recover

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Restriction.transfer

/--
info: 'Cryptix.CertiAkita.Qrom.Local.average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Local.average

/--
info: 'Cryptix.CertiAkita.Qrom.Local.exists_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Local.exists_table

/--
info: 'Cryptix.CertiAkita.Qrom.Window.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Window.uniform

/--
info: 'Cryptix.CertiAkita.Qrom.Window.union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Window.union

/--
info: 'Cryptix.CertiAkita.Qrom.Window.table_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Window.table_bound
