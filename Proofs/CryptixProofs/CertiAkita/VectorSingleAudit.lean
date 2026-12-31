import CryptixProofs.CertiAkita.VectorSingle

/-!
# One vector call per scalar call

These locks cover the register layout, uniform amplitudes, oracle action,
final measured event and query count, including the subsequent
classical verifier's single marked query.
-/

open Cryptix.CertiAkita.Qrom Cryptix.CertiFRI.Qrom

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.VectorSingle.Scalar : Type → Type → Type → ℕ → Type :=
fun X Y W k => (X × Fin k) × Y × W
-/
#guard_msgs (whitespace := lax) in
#print VectorSingle.Scalar

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.VectorSingle.Vector : Type → Type → Type → ℕ → Type :=
fun X Y W k => X × (Fin k → Y) × Fin k × Y × W
-/
#guard_msgs (whitespace := lax) in
#print VectorSingle.Vector

/--
info: def Cryptix.CertiAkita.Qrom.VectorSingle.layout : (X Y W : Type) →
  (k : ℕ) → VectorSingle.Vector X Y W k ≃ VectorSingle.Scalar X Y W k × (Fin k → Y) :=
fun X Y W k =>
  {
    toFun := fun x =>
      match x with
      | (x, b, i, y, w) => (((x, i), b i, w), Function.update b i y),
    invFun := fun x =>
      match x with
      | (((x, i), y, w), b) => (x, Function.update b i y, i, b i, w),
    left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print VectorSingle.layout

/--
info: def Cryptix.CertiAkita.Qrom.VectorSingle.slice : {X Y W : Type} →
  {k : ℕ} → QState (VectorSingle.Vector X Y W k) → (Fin k → Y) → QState (VectorSingle.Scalar X Y W k) :=
fun {X Y W} {k} ψ b a => ψ ((VectorSingle.layout X Y W k).symm (a, b))
-/
#guard_msgs (whitespace := lax) in
#print VectorSingle.slice

/--
info: def Cryptix.CertiAkita.Qrom.VectorSingle.liftStep : {X Y W : Type} →
  {k : ℕ} →
    (QState (VectorSingle.Scalar X Y W k) → QState (VectorSingle.Scalar X Y W k)) →
      QState (VectorSingle.Vector X Y W k) → QState (VectorSingle.Vector X Y W k) :=
fun {X Y W} {k} U ψ v =>
  U (VectorSingle.slice ψ ((VectorSingle.layout X Y W k) v).2) ((VectorSingle.layout X Y W k) v).1
-/
#guard_msgs (whitespace := lax) in
#print VectorSingle.liftStep

/--
info: def Cryptix.CertiAkita.Qrom.VectorSingle.embed : {X Y W : Type} →
  {k : ℕ} → [Fintype Y] → QState (VectorSingle.Scalar X Y W k) → QState (VectorSingle.Vector X Y W k) :=
fun {X Y W} {k} [Fintype Y] ψ v => ψ ((VectorSingle.layout X Y W k) v).1 / ↑√↑(Fintype.card (Fin k → Y))
-/
#guard_msgs (whitespace := lax) in
#print VectorSingle.embed

/--
info: def Cryptix.CertiAkita.Qrom.VectorSingle.simulator : {X Y W : Type} →
  {k : ℕ} →
    [inst : Fintype X] →
      [inst_1 : Fintype Y] →
        [inst_2 : Fintype W] → [Nonempty Y] → Prover (X × Fin k) Y W → Prover X (Fin k → Y) (Fin k × Y × W) :=
fun {X Y W} {k} [Fintype X] [Fintype Y] [Fintype W] [Nonempty Y] A =>
  { init := VectorSingle.embed A.init, norm := ⋯, step := fun j => VectorSingle.liftStep (A.step j), unitary := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print VectorSingle.simulator

/--
info: @VectorSingle.lift_unitary : ∀ {X Y W : Type} {k : ℕ} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  {U : QState (VectorSingle.Scalar X Y W k) → QState (VectorSingle.Scalar X Y W k)},
  IsUnitary U → IsUnitary (VectorSingle.liftStep U)
-/
#guard_msgs (whitespace := lax) in
#check @VectorSingle.lift_unitary

/--
info: @VectorSingle.lift_embed : ∀ {X Y W : Type} {k : ℕ} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  {U : QState (VectorSingle.Scalar X Y W k) → QState (VectorSingle.Scalar X Y W k)},
  IsUnitary U →
    ∀ (ψ : QState (VectorSingle.Scalar X Y W k)),
      VectorSingle.liftStep U (VectorSingle.embed ψ) = VectorSingle.embed (U ψ)
-/
#guard_msgs (whitespace := lax) in
#check @VectorSingle.lift_embed

/--
info: @VectorSingle.embed_norm : ∀ {X Y W : Type} {k : ℕ} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [Nonempty Y] (ψ : QState (VectorSingle.Scalar X Y W k)), sqNorm (VectorSingle.embed ψ) = sqNorm ψ
-/
#guard_msgs (whitespace := lax) in
#check @VectorSingle.embed_norm

/--
info: @VectorSingle.measure_embed : ∀ {X Y W : Type} {k : ℕ} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [Nonempty Y] (ψ : QState (VectorSingle.Scalar X Y W k)) (P : W → Prop),
  measProb (fun v => P v.2.2.2.2) (VectorSingle.embed ψ) = measProb (fun a => P a.2.2) ψ
-/
#guard_msgs (whitespace := lax) in
#check @VectorSingle.measure_embed

/--
info: @VectorSingle.call : ∀ {X Y W : Type} {k : ℕ} [inst : Fintype Y] (op : Y → Equiv.Perm Y) (H : X × Fin k → Y)
  (ψ : QState (VectorSingle.Scalar X Y W k)),
  permUnitary (stdOraclePerm (VectorOracle.operation op) (Function.curry H)) (VectorSingle.embed ψ) =
    VectorSingle.embed (permUnitary (stdOraclePerm op H) ψ)
-/
#guard_msgs (whitespace := lax) in
#check @VectorSingle.call

/--
info: @VectorSingle.run_simulator : ∀ {X Y W : Type} {k : ℕ} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : Nonempty Y] (A : Prover (X × Fin k) Y W) (op : Y → Equiv.Perm Y) (H : X × Fin k → Y) (Q : ℕ),
  runWithOracle (Function.curry H) (VectorSingle.simulator A).step (permOracleV (VectorOracle.operation op))
      (VectorSingle.simulator A).init Q =
    VectorSingle.embed (runWithOracle H A.step (permOracleV op) A.init Q)
-/
#guard_msgs (whitespace := lax) in
#check @VectorSingle.run_simulator

/--
info: @VectorSingle.readout_eq : ∀ {X Y W : Type} {k : ℕ} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : Nonempty Y] (A : Prover (X × Fin k) Y W) (op : Y → Equiv.Perm Y) (H : X × Fin k → Y) (Q : ℕ) (P : W → Prop),
  measProb (fun v => P v.2.2.2.2)
      ((VectorSingle.simulator A).step Q
        (runWithOracle (Function.curry H) (VectorSingle.simulator A).step (permOracleV (VectorOracle.operation op))
          (VectorSingle.simulator A).init Q)) =
    measProb (fun a => P a.2.2) (A.step Q (runWithOracle H A.step (permOracleV op) A.init Q))
-/
#guard_msgs (whitespace := lax) in
#check @VectorSingle.readout_eq

/--
info: @VectorSingle.probability_eq : ∀ {X Y W : Type} {k : ℕ} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [inst_3 : Nonempty Y] (A : Prover (X × Fin k) Y W) (op : Y → Equiv.Perm Y) [inst_4 : DecidableEq X] (Q : ℕ)
  (P : W → (X → Fin k → Y) → Prop),
  (probability A op Q fun w H => P w (Function.curry H)) =
    probability (VectorSingle.simulator A) (VectorOracle.operation op) Q fun s H => P s.2.2 H
-/
#guard_msgs (whitespace := lax) in
#check @VectorSingle.probability_eq

/--
info: @VectorSingle.vector_query_bound : ∀ {X Y W : Type} {k : ℕ} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype W]
  [Nonempty Y] [inst_4 : DecidableEq X] [DecidableEq Y] (key : W → X) (mark : X → (Fin k → Y) → Prop) {ε : ℝ},
  (∀ (x : X), Cryptix.CertiFRI.Oracle.FractionLE (mark x) ε) →
    0 ≤ ε →
      ∀ (A : Prover (X × Fin k) Y W) (op : Y → Equiv.Perm Y) (x₀ : X) (y₀ : Y),
        (∀ (u : Y), (op u) y₀ = u) →
          ∀ (Q : ℕ),
            (probability A op Q fun w H => mark (key w) fun i => H (key w, i)) ≤
              16 * ↑(Q + 2) ^ 2 * ε + 2 / ↑(Fintype.card (Fin k → Y))
-/
#guard_msgs (whitespace := lax) in
#check @VectorSingle.vector_query_bound

/--
info: 'Cryptix.CertiAkita.Qrom.VectorSingle.lift_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VectorSingle.lift_unitary

/--
info: 'Cryptix.CertiAkita.Qrom.VectorSingle.lift_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VectorSingle.lift_embed

/--
info: 'Cryptix.CertiAkita.Qrom.VectorSingle.embed_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VectorSingle.embed_norm

/--
info: 'Cryptix.CertiAkita.Qrom.VectorSingle.measure_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VectorSingle.measure_embed

/--
info: 'Cryptix.CertiAkita.Qrom.VectorSingle.call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VectorSingle.call

/--
info: 'Cryptix.CertiAkita.Qrom.VectorSingle.run_simulator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VectorSingle.run_simulator

/--
info: 'Cryptix.CertiAkita.Qrom.VectorSingle.readout_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VectorSingle.readout_eq

/--
info: 'Cryptix.CertiAkita.Qrom.VectorSingle.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VectorSingle.probability_eq

/--
info: 'Cryptix.CertiAkita.Qrom.VectorSingle.vector_query_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms VectorSingle.vector_query_bound

-- Exercise zero calls and an oracle-dependent readout after one call
-- with a permutation family containing a three-cycle.
namespace Cryptix.CertiAkita.Qrom.VectorSingle

private def shift (u : Fin 3) := Equiv.addRight u

example : ¬Function.Involutive (shift 1) := by
  intro h
  have h0 : shift 1 (shift 1 0) ≠ 0 := by decide
  exact h0 (h 0)

example (A : Prover (Bool × Fin 2) (Fin 3) Bool)
    (P : Bool → (Bool → Fin 2 → Fin 3) → Prop) :
    probability A shift 0 (fun w H => P w (Function.curry H)) =
      probability (simulator A) (VectorOracle.operation shift) 0 (fun v H => P v.2.2 H) :=
  probability_eq A shift 0 P

example (A : Prover (Bool × Fin 2) (Fin 3) Bool) :
    probability A shift 1 (fun w H => H (w,0) = H (!w,1)) =
      probability (simulator A) (VectorOracle.operation shift) 1
        (fun v H => H v.2.2 0 = H (!v.2.2) 1) :=
  probability_eq A shift 1 (fun w H => H w 0 = H (!w) 1)

end Cryptix.CertiAkita.Qrom.VectorSingle
