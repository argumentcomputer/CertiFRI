import CryptixProofs.CertiAkita.ReprogramStrategyScale

/-! A reversible response on each measured key, including every zero-mass branch. -/

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.euclidean : {Z : Type} →
  Cryptix.CertiFRI.Qrom.QState Z → Cryptix.CertiAkita.Quantum.State Z :=
fun {Z} ψ => WithLp.toLp 2 ψ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Reprogram.euclidean

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.reversible : {Z : Type} →
  [inst : Fintype Z] →
    (U : Cryptix.CertiFRI.Qrom.QState Z → Cryptix.CertiFRI.Qrom.QState Z) →
      Cryptix.CertiFRI.Qrom.IsUnitary U →
        Cryptix.CertiAkita.Quantum.State Z ≃ₗᵢ[ℂ] Cryptix.CertiAkita.Quantum.State Z :=
fun {Z} [Fintype Z] U unit =>
  have f :=
    { toFun := fun v => Cryptix.CertiAkita.Qrom.Reprogram.euclidean (U v.ofLp), map_add' := ⋯, map_smul' := ⋯,
      norm_map' := ⋯ };
  f.toLinearIsometryEquiv ⋯
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Reprogram.reversible

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.selected : {X Y W : Type} →
  [inst : Fintype X] →
    [DecidableEq X] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover X Y W →
            (Y → Equiv.Perm Y) →
              (Q : ℕ) →
                (W → X) →
                  (X → Y) →
                    Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                      X → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W) :=
fun {X Y W} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W] A op Q key H slot x =>
  match slot with
  | none =>
    Cryptix.CertiFRI.Qrom.proj (fun t => key t.2.2 = x) (A.step Q (Cryptix.CertiAkita.Qrom.Reprogram.before A op H Q))
  | some (j, snd) => Cryptix.CertiAkita.Qrom.Reprogram.measure A op H (↑j) x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Reprogram.selected

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.state : {X Y W : Type} →
  [inst : Fintype X] →
    [DecidableEq X] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover X Y W →
            (Y → Equiv.Perm Y) →
              (Q : ℕ) →
                (W → X) →
                  (X → Y) →
                    Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                      X → Cryptix.CertiAkita.Quantum.State (Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W) :=
fun {X Y W} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W] A op Q key H slot x =>
  Cryptix.CertiAkita.Qrom.Reprogram.euclidean (Cryptix.CertiAkita.Qrom.Reprogram.selected A op Q key H slot x)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Reprogram.state

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.suffix : {X Y W : Type} →
  [inst : Fintype X] →
    [DecidableEq X] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover X Y W →
            (Y → Equiv.Perm Y) →
              (Q : ℕ) →
                (X → Y) →
                  Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                    X →
                      Y →
                        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W) →
                          Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W) :=
fun {X Y W} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W] A op Q H slot x y =>
  match (motive :=
    Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W))
    slot with
  | none => id
  | some (j, b) =>
    have G := Function.update H x y;
    Cryptix.CertiAkita.Qrom.Reprogram.finish A op G (↑j + 1) (Q - 1 - ↑j) ∘
      Cryptix.CertiAkita.Qrom.Reprogram.ask op (if b = true then G else H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Reprogram.suffix

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.strategy : {X Y W Seed Reply : Type} →
  [inst : Fintype X] →
    [DecidableEq X] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover X Y W →
            (Y → Equiv.Perm Y) →
              (Q : ℕ) →
                (X → Y) →
                  Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                    X →
                      (Seed → Y) →
                        (Seed → Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W → Reply) →
                          Cryptix.CertiAkita.Quantum.Strategy (Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W) Seed
                            Reply :=
fun {X Y W Seed Reply} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W] A op Q H slot x answer read =>
  {
    act := fun c =>
      Cryptix.CertiAkita.Qrom.Reprogram.reversible (Cryptix.CertiAkita.Qrom.Reprogram.suffix A op Q H slot x (answer c))
        ⋯,
    read := read }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Reprogram.strategy

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.post : {X Y W : Type} →
  [inst : Fintype X] →
    [DecidableEq X] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover X Y W →
            (Y → Equiv.Perm Y) →
              (Q : ℕ) →
                (W → X) →
                  (X → Y) →
                    Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                      X → Y → Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W) :=
fun {X Y W} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W] A op Q key H slot x y =>
  match slot with
  | none => Cryptix.CertiAkita.Qrom.Reprogram.selected A op Q key H none x
  | some k => Cryptix.CertiAkita.Qrom.Reprogram.trial A op Q H x y (some k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Reprogram.post

/--
info: def Cryptix.CertiAkita.Qrom.Reprogram.normalized : {X Y W : Type} →
  [inst : Fintype X] →
    [DecidableEq X] →
      [inst_2 : Fintype Y] →
        [inst_3 : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover X Y W →
            (Y → Equiv.Perm Y) →
              (Q : ℕ) →
                (W → X) →
                  (X → Y) →
                    Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                      X → Cryptix.CertiAkita.Quantum.State (Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W) :=
fun {X Y W} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype W] A op Q key H slot x =>
  have v := Cryptix.CertiAkita.Qrom.Reprogram.state A op Q key H slot x;
  if v = 0 then Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init else Cryptix.CertiAkita.Quantum.Strategy.unitBranch v
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Reprogram.normalized

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.euclidean_sq : ∀ {Z : Type} [inst : Fintype Z] (ψ : Cryptix.CertiFRI.Qrom.QState Z),
  ‖Cryptix.CertiAkita.Qrom.Reprogram.euclidean ψ‖ ^ 2 = Cryptix.CertiFRI.Qrom.sqNorm ψ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.euclidean_sq

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.reversible_apply : ∀ {Z : Type} [inst : Fintype Z]
  (U : Cryptix.CertiFRI.Qrom.QState Z → Cryptix.CertiFRI.Qrom.QState Z) (unit : Cryptix.CertiFRI.Qrom.IsUnitary U)
  (ψ : Cryptix.CertiFRI.Qrom.QState Z),
  (Cryptix.CertiAkita.Qrom.Reprogram.reversible U unit) (Cryptix.CertiAkita.Qrom.Reprogram.euclidean ψ) =
    Cryptix.CertiAkita.Qrom.Reprogram.euclidean (U ψ)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.reversible_apply

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.state_mass : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (key : W → X) (H : X → Y) (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : X),
  ‖Cryptix.CertiAkita.Qrom.Reprogram.state A op Q key H slot x‖ ^ 2 =
    Cryptix.CertiAkita.Qrom.Reprogram.mass A op Q key H slot x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.state_mass

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.suffix_unitary : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (H : X → Y) (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : X) (y : Y),
  Cryptix.CertiFRI.Qrom.IsUnitary (Cryptix.CertiAkita.Qrom.Reprogram.suffix A op Q H slot x y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.suffix_unitary

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.action : ∀ {X Y W Seed Reply : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (key : W → X) (H : X → Y) (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : X) (answer : Seed → Y)
  (read : Seed → Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W → Reply) (seed : Seed),
  ((Cryptix.CertiAkita.Qrom.Reprogram.strategy A op Q H slot x answer read).act seed)
      (Cryptix.CertiAkita.Qrom.Reprogram.state A op Q key H slot x) =
    Cryptix.CertiAkita.Qrom.Reprogram.euclidean
      (Cryptix.CertiAkita.Qrom.Reprogram.post A op Q key H slot x (answer seed))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.action

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.strategy_accept_sq : ∀ {X Y W Seed Reply : Type} [inst : Fintype X]
  [inst_1 : DecidableEq X] [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W)
  (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X) (H : X → Y) (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : X)
  (answer : Seed → Y) (read : Seed → Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W → Reply) (f : Seed → Reply → Prop)
  (seed : Seed),
  ‖(Cryptix.CertiAkita.Qrom.Reprogram.strategy A op Q H slot x answer read).accept f seed
          (Cryptix.CertiAkita.Qrom.Reprogram.state A op Q key H slot x)‖ ^
      2 =
    Cryptix.CertiFRI.Qrom.measProb (fun t => f seed (read seed t))
      (Cryptix.CertiAkita.Qrom.Reprogram.post A op Q key H slot x (answer seed))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.strategy_accept_sq

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.trial_accept_eq : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (key : W → X) (P : W → (X → Y) → Prop) (H : X → Y) (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : X) (y : Y),
  Cryptix.CertiFRI.Qrom.measProb (Cryptix.CertiAkita.Qrom.Reprogram.accept key P x (Function.update H x y))
      (Cryptix.CertiAkita.Qrom.Reprogram.trial A op Q H x y slot) =
    Cryptix.CertiFRI.Qrom.measProb (Cryptix.CertiAkita.Qrom.Reprogram.accept key P x (Function.update H x y))
      (Cryptix.CertiAkita.Qrom.Reprogram.post A op Q key H slot x y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.trial_accept_eq

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.trial_le_accept : ∀ {X Y W Seed Reply : Type} [inst : Fintype X]
  [inst_1 : DecidableEq X] [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W)
  (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X) (P : W → (X → Y) → Prop) (H : X → Y)
  (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : X) (answer : Seed → Y)
  (read : Seed → Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W → Reply) (f : Seed → Reply → Prop) (seed : Seed),
  (∀ (t : Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W),
      Cryptix.CertiAkita.Qrom.Reprogram.accept key P x (Function.update H x (answer seed)) t → f seed (read seed t)) →
    Cryptix.CertiFRI.Qrom.measProb
        (Cryptix.CertiAkita.Qrom.Reprogram.accept key P x (Function.update H x (answer seed)))
        (Cryptix.CertiAkita.Qrom.Reprogram.trial A op Q H x (answer seed) slot) ≤
      ‖(Cryptix.CertiAkita.Qrom.Reprogram.strategy A op Q H slot x answer read).accept f seed
            (Cryptix.CertiAkita.Qrom.Reprogram.state A op Q key H slot x)‖ ^
        2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.trial_le_accept

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.normalized_unit : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (key : W → X) (H : X → Y) (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : X),
  ‖Cryptix.CertiAkita.Qrom.Reprogram.normalized A op Q key H slot x‖ ^ 2 = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.normalized_unit

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.normalized_norm : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (key : W → X) (H : X → Y) (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : X),
  ‖Cryptix.CertiAkita.Qrom.Reprogram.normalized A op Q key H slot x‖ = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.normalized_norm

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.state_factor : ∀ {X Y W : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ)
  (key : W → X) (H : X → Y) (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : X),
  Cryptix.CertiAkita.Qrom.Reprogram.state A op Q key H slot x =
    ↑‖Cryptix.CertiAkita.Qrom.Reprogram.state A op Q key H slot x‖ •
      Cryptix.CertiAkita.Qrom.Reprogram.normalized A op Q key H slot x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.state_factor

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.scaled_accept : ∀ {X Y W Seed Reply : Type} [inst : Fintype X]
  [inst_1 : DecidableEq X] [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W)
  (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X) (H : X → Y) (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : X)
  (answer : Seed → Y) (read : Seed → Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W → Reply) (f : Seed → Reply → Prop)
  (seed : Seed),
  ‖(Cryptix.CertiAkita.Qrom.Reprogram.strategy A op Q H slot x answer read).accept f seed
          (Cryptix.CertiAkita.Qrom.Reprogram.state A op Q key H slot x)‖ ^
      2 =
    Cryptix.CertiAkita.Qrom.Reprogram.mass A op Q key H slot x *
      ‖(Cryptix.CertiAkita.Qrom.Reprogram.strategy A op Q H slot x answer read).accept f seed
            (Cryptix.CertiAkita.Qrom.Reprogram.normalized A op Q key H slot x)‖ ^
        2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.scaled_accept

/--
info: @Cryptix.CertiAkita.Qrom.Reprogram.trial_le_scaled : ∀ {X Y W Seed Reply : Type} [inst : Fintype X]
  [inst_1 : DecidableEq X] [inst_2 : Fintype Y] [inst_3 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W)
  (op : Y → Equiv.Perm Y) (Q : ℕ) (key : W → X) (P : W → (X → Y) → Prop) (H : X → Y)
  (slot : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : X) (answer : Seed → Y)
  (read : Seed → Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W → Reply) (f : Seed → Reply → Prop) (seed : Seed),
  (∀ (t : Cryptix.CertiAkita.Qrom.Reprogram.Space X Y W),
      Cryptix.CertiAkita.Qrom.Reprogram.accept key P x (Function.update H x (answer seed)) t → f seed (read seed t)) →
    Cryptix.CertiFRI.Qrom.measProb
        (Cryptix.CertiAkita.Qrom.Reprogram.accept key P x (Function.update H x (answer seed)))
        (Cryptix.CertiAkita.Qrom.Reprogram.trial A op Q H x (answer seed) slot) ≤
      Cryptix.CertiAkita.Qrom.Reprogram.mass A op Q key H slot x *
        ‖(Cryptix.CertiAkita.Qrom.Reprogram.strategy A op Q H slot x answer read).accept f seed
              (Cryptix.CertiAkita.Qrom.Reprogram.normalized A op Q key H slot x)‖ ^
          2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Reprogram.trial_le_scaled

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.euclidean_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.euclidean_sq

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.reversible_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.reversible_apply

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.state_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.state_mass

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.suffix_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.suffix_unitary

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.action

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.strategy_accept_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.strategy_accept_sq

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.trial_accept_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.trial_accept_eq

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.trial_le_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.trial_le_accept

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.normalized_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.normalized_unit

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.normalized_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.normalized_norm

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.state_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.state_factor

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.scaled_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.scaled_accept

/--
info: 'Cryptix.CertiAkita.Qrom.Reprogram.trial_le_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Reprogram.trial_le_scaled
