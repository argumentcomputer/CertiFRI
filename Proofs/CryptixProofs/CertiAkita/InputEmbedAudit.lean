import CryptixProofs.CertiAkita.InputEmbed

/-!
# Oracle-domain embedding locks

The simulator extends prover unitaries by the identity on unused
addresses, and preserves the original measured event at any call count.
-/

open Cryptix.CertiAkita.Qrom Cryptix.CertiFRI.Qrom

/--
info: def Cryptix.CertiAkita.Qrom.InputEmbed.inside : {X D R : Type} → (X ↪ D) → QState (D × R) → QState (X × R) :=
fun {X D R} e φ s => φ (e s.1, s.2)
-/
#guard_msgs (whitespace := lax) in
#print InputEmbed.inside

/--
info: def Cryptix.CertiAkita.Qrom.InputEmbed.outside : {X D R : Type} →
  (e : X ↪ D) → QState (D × R) → QState (Restriction.Extra e × R) :=
fun {X D R} e φ s => φ ((Restriction.partition e) (Sum.inr s.1), s.2)
-/
#guard_msgs (whitespace := lax) in
#print InputEmbed.outside

/--
info: def Cryptix.CertiAkita.Qrom.InputEmbed.combine : {X D R : Type} →
  (e : X ↪ D) → QState (X × R) → QState (Restriction.Extra e × R) → QState (D × R) :=
fun {X D R} e ψ χ s =>
  match (Restriction.partition e).symm s.1 with
  | Sum.inl x => ψ (x, s.2)
  | Sum.inr z => χ (z, s.2)
-/
#guard_msgs (whitespace := lax) in
#print InputEmbed.combine

/--
info: def Cryptix.CertiAkita.Qrom.InputEmbed.embed : {X D R : Type} → (X ↪ D) → QState (X × R) → QState (D × R) :=
fun {X D R} e ψ => InputEmbed.combine e ψ 0
-/
#guard_msgs (whitespace := lax) in
#print InputEmbed.embed

/--
info: def Cryptix.CertiAkita.Qrom.InputEmbed.liftStep : {X D R : Type} →
  (X ↪ D) → (QState (X × R) → QState (X × R)) → QState (D × R) → QState (D × R) :=
fun {X D R} e F φ => InputEmbed.combine e (F (InputEmbed.inside e φ)) (InputEmbed.outside e φ)
-/
#guard_msgs (whitespace := lax) in
#print InputEmbed.liftStep

/--
info: def Cryptix.CertiAkita.Qrom.InputEmbed.simulator : {X D Y W : Type} →
  (X ↪ D) →
    [inst : Fintype X] →
      [inst_1 : Fintype D] → [inst_2 : Fintype Y] → [inst_3 : Fintype W] → Prover X Y W → Prover D Y W :=
fun {X D Y W} e [Fintype X] [Fintype D] [Fintype Y] [Fintype W] A =>
  { init := InputEmbed.embed e A.init, norm := ⋯, step := fun i => InputEmbed.liftStep e (A.step i), unitary := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print InputEmbed.simulator

/--
info: @InputEmbed.inside_combine : ∀ {X D R : Type} (e : X ↪ D) (ψ : QState (X × R)) (χ : QState (Restriction.Extra e × R)),
  InputEmbed.inside e (InputEmbed.combine e ψ χ) = ψ
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.inside_combine

/--
info: @InputEmbed.outside_combine : ∀ {X D R : Type} (e : X ↪ D) (ψ : QState (X × R)) (χ : QState (Restriction.Extra e × R)),
  InputEmbed.outside e (InputEmbed.combine e ψ χ) = χ
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.outside_combine

/--
info: @InputEmbed.ext : ∀ {X D R : Type} (e : X ↪ D) {ψ φ : QState (D × R)},
  InputEmbed.inside e ψ = InputEmbed.inside e φ → InputEmbed.outside e ψ = InputEmbed.outside e φ → ψ = φ
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.ext

/--
info: @InputEmbed.lift_embed : ∀ {X D R : Type} (e : X ↪ D) (F : QState (X × R) → QState (X × R)) (ψ : QState (X × R)),
  InputEmbed.liftStep e F (InputEmbed.embed e ψ) = InputEmbed.embed e (F ψ)
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.lift_embed

/--
info: @InputEmbed.lift_outside : ∀ {X D R : Type} (e : X ↪ D) (F : QState (X × R) → QState (X × R)) (φ : QState (D × R)),
  InputEmbed.outside e (InputEmbed.liftStep e F φ) = InputEmbed.outside e φ
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.lift_outside

/--
info: @InputEmbed.call : ∀ {X D Y W : Type} (e : X ↪ D) (op : Y → Equiv.Perm Y) (H : D → Y) (ψ : QState (X × Y × W)),
  permUnitary (stdOraclePerm op H) (InputEmbed.embed e ψ) =
    InputEmbed.embed e (permUnitary (stdOraclePerm op (H ∘ ⇑e)) ψ)
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.call

/--
info: @InputEmbed.embed_norm : ∀ {X D R : Type} (e : X ↪ D) [inst : Fintype X] [inst_1 : Fintype D] [inst_2 : Fintype R]
  (ψ : QState (X × R)), sqNorm (InputEmbed.embed e ψ) = sqNorm ψ
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.embed_norm

/--
info: @InputEmbed.lift_unitary : ∀ {X D R : Type} (e : X ↪ D) [inst : Fintype X] [inst_1 : Fintype D] [inst_2 : Fintype R]
  {F : QState (X × R) → QState (X × R)}, IsUnitary F → IsUnitary (InputEmbed.liftStep e F)
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.lift_unitary

/--
info: @InputEmbed.measure_embed : ∀ {X D Y W : Type} (e : X ↪ D) [inst : Fintype X] [inst_1 : Fintype D] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (ψ : QState (X × Y × W)) (P : W → Prop),
  measProb (fun d => P d.2.2) (InputEmbed.embed e ψ) = measProb (fun s => P s.2.2) ψ
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.measure_embed

/--
info: @InputEmbed.run_simulator : ∀ {X D Y W : Type} (e : X ↪ D) [inst : Fintype X] [inst_1 : Fintype D] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (A : Prover X Y W) (op : Y → Equiv.Perm Y) (H : D → Y) (Q : ℕ),
  runWithOracle H (InputEmbed.simulator e A).step (permOracleV op) (InputEmbed.simulator e A).init Q =
    InputEmbed.embed e (runWithOracle (H ∘ ⇑e) A.step (permOracleV op) A.init Q)
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.run_simulator

/--
info: @InputEmbed.run_outside : ∀ {X D Y W : Type} (e : X ↪ D) [inst : Fintype X] [inst_1 : Fintype D] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (A : Prover X Y W) (op : Y → Equiv.Perm Y) (H : D → Y) (Q : ℕ),
  InputEmbed.outside e
      ((InputEmbed.simulator e A).step Q
        (runWithOracle H (InputEmbed.simulator e A).step (permOracleV op) (InputEmbed.simulator e A).init Q)) =
    0
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.run_outside

/--
info: @InputEmbed.readout_eq : ∀ {X D Y W : Type} (e : X ↪ D) [inst : Fintype X] [inst_1 : Fintype D] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (A : Prover X Y W) (op : Y → Equiv.Perm Y) (H : D → Y) (Q : ℕ) (P : W → Prop),
  measProb (fun s => P s.2.2)
      ((InputEmbed.simulator e A).step Q
        (runWithOracle H (InputEmbed.simulator e A).step (permOracleV op) (InputEmbed.simulator e A).init Q)) =
    measProb (fun s => P s.2.2) (A.step Q (runWithOracle (H ∘ ⇑e) A.step (permOracleV op) A.init Q))
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.readout_eq

/--
info: @InputEmbed.probability_eq : ∀ {X D Y W : Type} (e : X ↪ D) [inst : Fintype X] [inst_1 : Fintype D] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] (A : Prover X Y W) (op : Y → Equiv.Perm Y) [inst_4 : DecidableEq X] [inst_5 : DecidableEq D]
  [Nonempty Y] (Q : ℕ) (P : W → (X → Y) → Prop),
  probability A op Q P = probability (InputEmbed.simulator e A) op Q fun w H => P w (H ∘ ⇑e)
-/
#guard_msgs (whitespace := lax) in
#check @InputEmbed.probability_eq

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.inside_combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.inside_combine

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.outside_combine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.outside_combine

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.ext

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.lift_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.lift_embed

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.lift_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.lift_outside

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.call

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.embed_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.embed_norm

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.lift_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.lift_unitary

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.measure_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.measure_embed

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.run_simulator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.run_simulator

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.run_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.run_outside

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.readout_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.readout_eq

/--
info: 'Cryptix.CertiAkita.Qrom.InputEmbed.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms InputEmbed.probability_eq

-- The proper-subset case includes an event selected by the measured
-- output. The identity case exercises an empty complement at zero calls.

namespace Cryptix.CertiAkita.Qrom.InputEmbed

example (A : Prover (Fin 2) Bool (Fin 2)) (op : Bool → Equiv.Perm Bool) (Q : ℕ) :
    let e : Fin 2 ↪ Fin 3 := ⟨Fin.succ,Fin.succ_injective _⟩
    probability A op Q (fun w H => H w = true) =
      probability (simulator e A) op Q (fun w H => H w.succ = true) := by
  intro e
  exact probability_eq e A op Q (fun w H => H w = true)

example (A : Prover Bool Bool Bool) (op : Bool → Equiv.Perm Bool)
    (P : Bool → (Bool → Bool) → Prop) :
    probability A op 0 P = probability (simulator (Function.Embedding.refl Bool) A) op 0 P :=
  probability_eq (Function.Embedding.refl Bool) A op 0 P

end Cryptix.CertiAkita.Qrom.InputEmbed
