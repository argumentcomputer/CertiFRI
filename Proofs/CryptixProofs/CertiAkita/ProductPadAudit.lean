import CryptixProofs.CertiAkita.ProductPadVector

/-!
# Oracle padding and projection locks

These checks cover the explicit uniform ancillary state and the
projection of the product oracle, also after single-query vectorization.
-/

open Cryptix.CertiAkita.Qrom Cryptix.CertiFRI.Qrom

/--
info: def Cryptix.CertiAkita.Qrom.ProductPad.operation : {Y Z : Type} →
  (Y → Equiv.Perm Y) → (Z → Equiv.Perm Z) → Y × Z → Equiv.Perm (Y × Z) :=
fun {Y Z} op padOp u => Equiv.prodCongr (op u.1) (padOp u.2)
-/
#guard_msgs (whitespace := lax) in
#print ProductPad.operation

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.ProductPad.State : Type → Type → Type → Type :=
fun X Y W => X × Y × W
-/
#guard_msgs (whitespace := lax) in
#print ProductPad.State

/--
info: def Cryptix.CertiAkita.Qrom.ProductPad.layout : (X Y Z W : Type) →
  ProductPad.State X (Y × Z) W ≃ ProductPad.State X Y W × Z :=
fun X Y Z W =>
  { toFun := fun v => ((v.1, v.2.1.1, v.2.2), v.2.1.2), invFun := fun p => (p.1.1, (p.1.2.1, p.2), p.1.2.2),
    left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print ProductPad.layout

/--
info: def Cryptix.CertiAkita.Qrom.ProductPad.slice : {X Y Z W : Type} →
  QState (ProductPad.State X (Y × Z) W) → Z → QState (ProductPad.State X Y W) :=
fun {X Y Z W} ψ z v => ψ ((ProductPad.layout X Y Z W).symm (v, z))
-/
#guard_msgs (whitespace := lax) in
#print ProductPad.slice

/--
info: def Cryptix.CertiAkita.Qrom.ProductPad.liftStep : {X Y Z W : Type} →
  (QState (ProductPad.State X Y W) → QState (ProductPad.State X Y W)) →
    QState (ProductPad.State X (Y × Z) W) → QState (ProductPad.State X (Y × Z) W) :=
fun {X Y Z W} U ψ v => U (ProductPad.slice ψ v.2.1.2) ((ProductPad.layout X Y Z W) v).1
-/
#guard_msgs (whitespace := lax) in
#print ProductPad.liftStep

/--
info: def Cryptix.CertiAkita.Qrom.ProductPad.embed : {X Y Z W : Type} →
  [Fintype Z] → QState (ProductPad.State X Y W) → QState (ProductPad.State X (Y × Z) W) :=
fun {X Y Z W} [Fintype Z] ψ v => ψ ((ProductPad.layout X Y Z W) v).1 / ↑√↑(Fintype.card Z)
-/
#guard_msgs (whitespace := lax) in
#print ProductPad.embed

/--
info: def Cryptix.CertiAkita.Qrom.ProductPad.simulator : {X Y Z W : Type} →
  [inst : Fintype X] →
    [inst_1 : Fintype Y] →
      [inst_2 : Fintype W] → [inst_3 : Fintype Z] → [Nonempty Z] → Prover X Y W → Prover X (Y × Z) W :=
fun {X Y Z W} [Fintype X] [Fintype Y] [Fintype W] [Fintype Z] [Nonempty Z] A =>
  { init := ProductPad.embed A.init, norm := ⋯, step := fun j => ProductPad.liftStep (A.step j), unitary := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print ProductPad.simulator

/--
info: @ProductPad.operation_blank : ∀ {Y Z : Type} (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z) (y₀ : Y) (z₀ : Z),
  (∀ (y : Y), (op y) y₀ = y) →
    (∀ (z : Z), (padOp z) z₀ = z) → ∀ (u : Y × Z), (ProductPad.operation op padOp u) (y₀, z₀) = u
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.operation_blank

/--
info: @ProductPad.lift_unitary : ∀ {X Y Z W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : Fintype Z] {U : QState (ProductPad.State X Y W) → QState (ProductPad.State X Y W)},
  IsUnitary U → IsUnitary (ProductPad.liftStep U)
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.lift_unitary

/--
info: @ProductPad.lift_embed : ∀ {X Y Z W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : Fintype Z] {U : QState (ProductPad.State X Y W) → QState (ProductPad.State X Y W)},
  IsUnitary U →
    ∀ (ψ : QState (ProductPad.State X Y W)), ProductPad.liftStep U (ProductPad.embed ψ) = ProductPad.embed (U ψ)
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.lift_embed

/--
info: @ProductPad.call : ∀ {X Y Z W : Type} [inst : Fintype Z] (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z)
  (H : X → Y × Z) (ψ : QState (ProductPad.State X Y W)),
  permUnitary (stdOraclePerm (ProductPad.operation op padOp) H) (ProductPad.embed ψ) =
    ProductPad.embed (permUnitary (stdOraclePerm op fun x => (H x).1) ψ)
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.call

/--
info: @ProductPad.embed_norm : ∀ {X Y Z W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : Fintype Z] [Nonempty Z] (ψ : QState (ProductPad.State X Y W)), sqNorm (ProductPad.embed ψ) = sqNorm ψ
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.embed_norm

/--
info: @ProductPad.measure_embed : ∀ {X Y Z W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : Fintype Z] [Nonempty Z] (ψ : QState (ProductPad.State X Y W)) (P : W → Prop),
  measProb (fun v => P v.2.2) (ProductPad.embed ψ) = measProb (fun v => P v.2.2) ψ
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.measure_embed

/--
info: @ProductPad.run_simulator : ∀ {X Y Z W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : Fintype Z] [inst_4 : Nonempty Z] (A : Prover X Y W) (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z)
  (H : X → Y × Z) (Q : ℕ),
  runWithOracle H (ProductPad.simulator A).step (permOracleV (ProductPad.operation op padOp))
      (ProductPad.simulator A).init Q =
    ProductPad.embed (runWithOracle (fun x => (H x).1) A.step (permOracleV op) A.init Q)
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.run_simulator

/--
info: @ProductPad.readout_eq : ∀ {X Y Z W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : Fintype Z] [inst_4 : Nonempty Z] (A : Prover X Y W) (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z)
  (H : X → Y × Z) (Q : ℕ) (P : W → Prop),
  measProb (fun v => P v.2.2)
      ((ProductPad.simulator A).step Q
        (runWithOracle H (ProductPad.simulator A).step (permOracleV (ProductPad.operation op padOp))
          (ProductPad.simulator A).init Q)) =
    measProb (fun a => P a.2.2) (A.step Q (runWithOracle (fun x => (H x).1) A.step (permOracleV op) A.init Q))
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.readout_eq

/--
info: @ProductPad.average_fst : ∀ {X Y Z : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z] [Nonempty Z]
  [inst_4 : DecidableEq X] (r : (X → Y) → ℝ),
  (1 / ↑(Fintype.card (X → Y × Z)) * ∑ H, r fun x => (H x).1) = 1 / ↑(Fintype.card (X → Y)) * ∑ H, r H
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.average_fst

/--
info: @ProductPad.probability_eq : ∀ {X Y Z W : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : Fintype Z] [inst_4 : Nonempty Z] (A : Prover X Y W) (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z)
  [inst_5 : DecidableEq X] (Q : ℕ) (P : W → (X → Y) → Prop),
  probability A op Q P =
    probability (ProductPad.simulator A) (ProductPad.operation op padOp) Q fun w H => P w fun x => (H x).1
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.probability_eq

/--
info: @ProductPad.vector_eq : ∀ {X Y Z W : Type} {k : ℕ} [inst : Fintype X] [inst_1 : DecidableEq X] [inst_2 : Fintype Y]
  [inst_3 : Nonempty Y] [inst_4 : Fintype Z] [inst_5 : Nonempty Z] [inst_6 : Fintype W] (A : Prover (X × Fin k) Y W)
  (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z) (Q : ℕ) (P : W → (X → Fin k → Y) → Prop),
  (probability A op Q fun w H => P w (Function.curry H)) =
    probability (VectorSingle.simulator (ProductPad.simulator A))
      (VectorOracle.operation (ProductPad.operation op padOp)) Q fun s H => P s.2.2 fun x i => (H x i).1
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.vector_eq

/--
info: @ProductPad.vector_blank : ∀ {Y Z : Type} {k : ℕ} (op : Y → Equiv.Perm Y) (padOp : Z → Equiv.Perm Z) (y₀ : Y) (z₀ : Z),
  (∀ (y : Y), (op y) y₀ = y) →
    (∀ (z : Z), (padOp z) z₀ = z) →
      ∀ (u : Fin k → Y × Z), ((VectorOracle.operation (ProductPad.operation op padOp) u) fun x => (y₀, z₀)) = u
-/
#guard_msgs (whitespace := lax) in
#check @ProductPad.vector_blank

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.operation_blank' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.operation_blank

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.lift_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.lift_unitary

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.lift_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.lift_embed

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.call

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.embed_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.embed_norm

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.measure_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.measure_embed

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.run_simulator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.run_simulator

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.readout_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.readout_eq

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.average_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.average_fst

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.probability_eq

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.vector_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.vector_eq

/--
info: 'Cryptix.CertiAkita.Qrom.ProductPad.vector_blank' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProductPad.vector_blank
