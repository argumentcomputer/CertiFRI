import CryptixProofs.CertiAkita.BlindedObserverWrapped

/-!
# M22 algebraic privacy for finite quantum observers

These locks cover an independent oracle after the classical view.
The joint Fiat–Shamir transcript requires a separate argument.
-/

open Cryptix.CertiAkita.BlindedHop.Observer

/--
info: structure Cryptix.CertiAkita.BlindedHop.Observer.Strategy.{u_1, u_2, u_3} (X : Type u_1) (W : Type u_2) (Y : Type u_3)
  [Fintype X] [Fintype W] : Type (max (max u_1 u_2) u_3)
number of parameters: 5
fields:
  Cryptix.CertiAkita.BlindedHop.Observer.Strategy.steps : ℕ →
      Cryptix.CertiFRI.Qrom.QState (X × W) → Cryptix.CertiFRI.Qrom.QState (X × W)
  Cryptix.CertiAkita.BlindedHop.Observer.Strategy.response : X →
      Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W
  Cryptix.CertiAkita.BlindedHop.Observer.Strategy.finish : Cryptix.CertiFRI.Qrom.QState (X × W) →
      Cryptix.CertiFRI.Qrom.QState (X × W)
  Cryptix.CertiAkita.BlindedHop.Observer.Strategy.event : X × W → Prop
  Cryptix.CertiAkita.BlindedHop.Observer.Strategy.steps_unitary : ∀ (i : ℕ),
      Cryptix.CertiFRI.Qrom.IsUnitary (self.steps i)
  Cryptix.CertiAkita.BlindedHop.Observer.Strategy.response_unitary : ∀ (x : X) (y : Y),
      Cryptix.CertiFRI.Qrom.IsUnitary (self.response x y)
  Cryptix.CertiAkita.BlindedHop.Observer.Strategy.finish_unitary : Cryptix.CertiFRI.Qrom.IsUnitary self.finish
constructor:
  Cryptix.CertiAkita.BlindedHop.Observer.Strategy.mk.{u_1, u_2, u_3} {X : Type u_1} {W : Type u_2} {Y : Type u_3}
    [Fintype X] [Fintype W] (steps : ℕ → Cryptix.CertiFRI.Qrom.QState (X × W) → Cryptix.CertiFRI.Qrom.QState (X × W))
    (response : X → Y → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W)
    (finish : Cryptix.CertiFRI.Qrom.QState (X × W) → Cryptix.CertiFRI.Qrom.QState (X × W)) (event : X × W → Prop)
    (steps_unitary : ∀ (i : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (steps i))
    (response_unitary : ∀ (x : X) (y : Y), Cryptix.CertiFRI.Qrom.IsUnitary (response x y))
    (finish_unitary : Cryptix.CertiFRI.Qrom.IsUnitary finish) : Strategy X W Y
-/
#guard_msgs (whitespace := lax) in
#print Strategy

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Observer.Aux.{u_1, u_2} : (X : Type u_1) →
  (W : Type u_2) → [Fintype X] → [Fintype W] → Type (max 0 u_1 u_2) :=
fun X W [Fintype X] [Fintype W] => { ψ // Cryptix.CertiFRI.Qrom.IsUnitState ψ }
-/
#guard_msgs (whitespace := lax) in
#print Aux

/--
info: def Cryptix.CertiAkita.BlindedHop.Observer.accept.{u_1, u_2, u_3} : {X : Type u_1} →
  {W : Type u_2} →
    {Y : Type u_3} → [inst : Fintype X] → [inst_1 : Fintype W] → Strategy X W Y → Aux X W → ℕ → (X → Y) → ℝ :=
fun {X} {W} {Y} [Fintype X] [Fintype W] obs ψ q H =>
  Cryptix.CertiFRI.Qrom.measProb obs.event
    (obs.finish (Cryptix.CertiFRI.Qrom.runWithOracle H obs.steps obs.response (↑ψ) q))
-/
#guard_msgs (whitespace := lax) in
#print accept

/--
info: def Cryptix.CertiAkita.BlindedHop.Observer.query.{u_1, u_2, u_3} : {X : Type u_1} →
  {W : Type u_2} →
    {Y : Type u_3} →
      [inst : Fintype X] →
        [inst_1 : Fintype W] →
          Strategy X W Y → (X → Y) → Cryptix.CertiFRI.Qrom.QState (X × W) → Cryptix.CertiFRI.Qrom.QState (X × W) :=
fun {X} {W} {Y} [Fintype X] [Fintype W] obs H s p => obs.response p.1 (H p.1) (fun w => s (p.1, w)) p.2
-/
#guard_msgs (whitespace := lax) in
#print query

/--
info: def Cryptix.CertiAkita.BlindedHop.Observer.averaged.{u_1, u_2, u_3} : {X : Type u_1} →
  {W : Type u_2} →
    {Y : Type u_3} → [inst : Fintype X] → [inst_1 : Fintype W] → [Fintype Y] → Strategy X W Y → Aux X W → ℕ → ℝ :=
fun {X} {W} {Y} [Fintype X] [Fintype W] [Fintype Y] obs ψ q => Cryptix.CertiFRI.Oracle.Program.avg (accept obs ψ q)
-/
#guard_msgs (whitespace := lax) in
#print averaged

/--
info: def Cryptix.CertiAkita.BlindedHop.Observer.observe.{u_1, u_2, u_3, u_4, u_5} : {B : Type u_1} →
  {X : Type u_2} →
    {W : Type u_3} →
      {Y : Type u_4} →
        [inst : Fintype X] →
          [inst_1 : Fintype W] →
            [Fintype Y] → (B → Strategy X W Y) → (B → Aux X W) → (B → ℕ) → {Ω : Type u_5} → [Fintype Ω] → (Ω → B) → ℝ :=
fun {B} {X} {W} {Y} [Fintype X] [Fintype W] [Fintype Y] circuit start queries {Ω} [Fintype Ω] f =>
  Cryptix.CertiFRI.Zk.unifExpect f fun b => averaged (circuit b) (start b) (queries b)
-/
#guard_msgs (whitespace := lax) in
#print observe

/--
info: def Cryptix.CertiAkita.BlindedHop.Observer.loss.{u_1, u_2, u_3, u_5} : {B : Type u_1} →
  {X : Type u_2} →
    {W : Type u_3} →
      [inst : Fintype X] →
        [inst_1 : Fintype W] → (B → Aux X W) → (B → Aux X W) → {Ω : Type u_5} → [Fintype Ω] → (Ω → B) → ℝ :=
fun {B} {X} {W} [Fintype X] [Fintype W] start other {Ω} [Fintype Ω] f =>
  Cryptix.CertiFRI.Zk.unifExpect f fun b => Cryptix.CertiFRI.Qrom.normQ (↑(start b) - ↑(other b))
-/
#guard_msgs (whitespace := lax) in
#print loss

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Observer.Report.{u_7, u_8} : Type u_7 →
  Type u_8 → ℕ → Type (max u_7 u_8) :=
fun Payload Metadata retryLimit => Option Payload × Metadata × Fin (retryLimit + 1)
-/
#guard_msgs (whitespace := lax) in
#print Report

/--
info: def Cryptix.CertiAkita.BlindedHop.Observer.SameLaw.{u_1, u_7, u_8, u_9} : {B : Type u_1} →
  {A : Type u_7} → {U : Type u_8} → {U' : Type u_9} → [Fintype U] → [Fintype U'] → (A → U → B) → (A → U' → B) → Prop :=
fun {B} {A} {U} {U'} [Fintype U] [Fintype U'] wrap wrap' =>
  ∀ (a : A) (b : B), Cryptix.CertiFRI.Zk.unifMass (wrap a) b = Cryptix.CertiFRI.Zk.unifMass (wrap' a) b
-/
#guard_msgs (whitespace := lax) in
#print SameLaw

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Observer.Public.{u_1} : ℕ → Type u_1 → Type (max 0 u_1) :=
fun k R => Cryptix.CertiFRI.P3.Fp5Model × Cryptix.CertiFRI.P3.Fp5Model × Cryptix.CertiAkita.BlindedHop.View k R
-/
#guard_msgs (whitespace := lax) in
#print Public

/--
info: @query_unitary : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : Fintype X] [inst_1 : Fintype W]
  (obs : Strategy X W Y) (H : X → Y), Cryptix.CertiFRI.Qrom.IsUnitary (query obs H)
-/
#guard_msgs (whitespace := lax) in
#check @query_unitary

/--
info: @run_unitary : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : Fintype X] [inst_1 : Fintype W]
  (obs : Strategy X W Y) (q : ℕ) (H : X → Y),
  Cryptix.CertiFRI.Qrom.IsUnitary fun s => Cryptix.CertiFRI.Qrom.runWithOracle H obs.steps obs.response s q
-/
#guard_msgs (whitespace := lax) in
#check @run_unitary

/--
info: @accept_bounds : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : Fintype X] [inst_1 : Fintype W]
  (obs : Strategy X W Y) (ψ : Aux X W) (q : ℕ) (H : X → Y), 0 ≤ accept obs ψ q H ∧ accept obs ψ q H ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @accept_bounds

/--
info: @measurement_gap : ∀ {S : Type u_1} [inst : Fintype S] (P : S → Prop) [inst_1 : DecidablePred P]
  {ψ φ : Cryptix.CertiFRI.Qrom.QState S},
  Cryptix.CertiFRI.Qrom.IsUnitState ψ →
    Cryptix.CertiFRI.Qrom.IsUnitState φ →
      |Cryptix.CertiFRI.Qrom.measProb P ψ - Cryptix.CertiFRI.Qrom.measProb P φ| ≤ Cryptix.CertiFRI.Qrom.normQ (ψ - φ)
-/
#guard_msgs (whitespace := lax) in
#check @measurement_gap

/--
info: @accept_gap : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : Fintype X] [inst_1 : Fintype W]
  (obs : Strategy X W Y) (ψ φ : Aux X W) (q : ℕ) (H : X → Y),
  |accept obs ψ q H - accept obs φ q H| ≤ Cryptix.CertiFRI.Qrom.normQ (↑ψ - ↑φ)
-/
#guard_msgs (whitespace := lax) in
#check @accept_gap

/--
info: @averaged_bounds : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : Fintype X] [inst_1 : Fintype W]
  [inst_2 : Fintype Y] (obs : Strategy X W Y) (ψ : Aux X W) (q : ℕ) [Nonempty Y],
  0 ≤ averaged obs ψ q ∧ averaged obs ψ q ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @averaged_bounds

/--
info: @averaged_gap : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : Fintype X] [inst_1 : Fintype W]
  [inst_2 : Fintype Y] (obs : Strategy X W Y) (ψ φ : Aux X W) (q : ℕ) [Nonempty Y],
  |averaged obs ψ q - averaged obs φ q| ≤ Cryptix.CertiFRI.Qrom.normQ (↑ψ - ↑φ)
-/
#guard_msgs (whitespace := lax) in
#check @averaged_gap

/--
info: @purified : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} [inst : Fintype X] [inst_1 : Fintype W] [inst_2 : Fintype Y]
  (obs : Strategy X W Y) (ψ : Aux X W) (q : ℕ) [Nonempty Y],
  Cryptix.CertiFRI.Qrom.measProb (fun s => obs.event s.1)
      (Cryptix.CertiFRI.Qrom.liftAdvStd obs.finish (Cryptix.CertiFRI.Qrom.stdRun obs.steps obs.response (↑ψ) q)) =
    averaged obs ψ q
-/
#guard_msgs (whitespace := lax) in
#check @purified

/--
info: @loss_self : ∀ {B : Type u_1} {X : Type u_2} {W : Type u_3} [inst : Fintype X] [inst_1 : Fintype W]
  (start : B → Aux X W) {Ω : Type u_4} [inst_2 : Fintype Ω] (f : Ω → B), loss start start f = 0
-/
#guard_msgs (whitespace := lax) in
#check @loss_self

/--
info: @auxiliary : ∀ {B : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype X] [inst_1 : Fintype W]
  [inst_2 : Fintype Y] [Nonempty Y] (circuit : B → Strategy X W Y) (start other : B → Aux X W) (queries : B → ℕ)
  {Ω : Type u_5} [inst_4 : Fintype Ω] (f : Ω → B),
  |observe circuit start queries f - observe circuit other queries f| ≤ loss start other f
-/
#guard_msgs (whitespace := lax) in
#check @auxiliary

/--
info: @contraction : ∀ {B : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype B] [inst_1 : Fintype X]
  [inst_2 : Fintype W] [inst_3 : Fintype Y] [Nonempty Y] (circuit : B → Strategy X W Y) (start : B → Aux X W)
  (queries : B → ℕ) {Ω : Type u_5} {Ω' : Type u_6} [inst_5 : Fintype Ω] [inst_6 : Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  (f : Ω → B) (g : Ω' → B),
  |observe circuit start queries f - observe circuit start queries g| ≤ Cryptix.CertiFRI.Zk.tvDist f g
-/
#guard_msgs (whitespace := lax) in
#check @contraction

/--
info: @with_loss : ∀ {B : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype B] [inst_1 : Fintype X]
  [inst_2 : Fintype W] [inst_3 : Fintype Y] [Nonempty Y] (circuit : B → Strategy X W Y) (start other : B → Aux X W)
  (queries : B → ℕ) {Ω : Type u_5} {Ω' : Type u_6} [inst_5 : Fintype Ω] [inst_6 : Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  (f : Ω → B) (g : Ω' → B),
  |observe circuit start queries f - observe circuit other queries g| ≤
    Cryptix.CertiFRI.Zk.tvDist f g + loss start other g
-/
#guard_msgs (whitespace := lax) in
#check @with_loss

/--
info: @same_input : ∀ {B : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [Fintype B] [inst : Fintype X]
  [inst_1 : Fintype W] [inst_2 : Fintype Y] (circuit : B → Strategy X W Y) (start : B → Aux X W) (queries : B → ℕ)
  {Ω : Type u_5} [inst_3 : Fintype Ω] {A : Type u_6} {U : Type u_7} {U' : Type u_8} [inst_4 : Fintype U]
  [inst_5 : Fintype U'] {wrap : A → U → B} {wrap' : A → U' → B},
  SameLaw wrap wrap' →
    ∀ (f : Ω → A),
      observe circuit start queries (Cryptix.CertiAkita.BlindedHop.wrapped wrap f) =
        observe circuit start queries (Cryptix.CertiAkita.BlindedHop.wrapped wrap' f)
-/
#guard_msgs (whitespace := lax) in
#check @same_input

/--
info: @wrapped_advantage : ∀ {k : ℕ} {R : Type u_1} {U : Type u_2} [Fintype R] [inst : Fintype U] [Nonempty U]
  {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5} {f : Cryptix.CertiAkita.BlindedHop.Columns}
  {xs : Fin k → Cryptix.CertiFRI.P3.GoldilocksField},
  Cryptix.CertiAkita.BlindedHop.honest point targets f →
    k ≤ Cryptix.CertiAkita.BlindedHop.sampleCap →
      Function.Injective xs →
        (∀ (i : Fin k), xs i ≠ 0) →
          ∀ (rest : Cryptix.CertiAkita.BlindedHop.Downstream R) {B : Type u_3} {X : Type u_4} {W : Type u_5}
            {Y : Type u_6} [Fintype B] [inst_3 : Fintype X] [inst_4 : Fintype W] [inst_5 : Fintype Y] [Nonempty Y]
            (circuit : B → Strategy X W Y) (start : B → Aux X W) (queries : B → ℕ) (wrap : Public k R → U → B),
            |observe circuit start queries
                    (Cryptix.CertiAkita.BlindedHop.wrapped wrap
                      (Cryptix.CertiAkita.BlindedHop.tagged fun γ =>
                        Cryptix.CertiAkita.BlindedHop.tagged (Cryptix.CertiAkita.BlindedHop.real point f xs rest γ))) -
                  observe circuit start queries
                    (Cryptix.CertiAkita.BlindedHop.wrapped wrap
                      (Cryptix.CertiAkita.BlindedHop.tagged fun γ =>
                        Cryptix.CertiAkita.BlindedHop.tagged
                          (Cryptix.CertiAkita.BlindedHop.sim point targets xs rest γ)))| ≤
              1 / 2 ^ 319
-/
#guard_msgs (whitespace := lax) in
#check @wrapped_advantage

/--
info: @wrapped_auxiliary : ∀ {k : ℕ} {R : Type u_1} {U : Type u_2} [Fintype R] [inst : Fintype U] [Nonempty U]
  {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5} {f : Cryptix.CertiAkita.BlindedHop.Columns}
  {xs : Fin k → Cryptix.CertiFRI.P3.GoldilocksField},
  Cryptix.CertiAkita.BlindedHop.honest point targets f →
    k ≤ Cryptix.CertiAkita.BlindedHop.sampleCap →
      Function.Injective xs →
        (∀ (i : Fin k), xs i ≠ 0) →
          ∀ (rest : Cryptix.CertiAkita.BlindedHop.Downstream R) {B : Type u_3} {X : Type u_4} {W : Type u_5}
            {Y : Type u_6} [Fintype B] [inst_3 : Fintype X] [inst_4 : Fintype W] [inst_5 : Fintype Y] [Nonempty Y]
            (circuit : B → Strategy X W Y) (start other : B → Aux X W) (queries : B → ℕ) (wrap : Public k R → U → B),
            have out :=
              Cryptix.CertiAkita.BlindedHop.wrapped wrap
                (Cryptix.CertiAkita.BlindedHop.tagged fun γ =>
                  Cryptix.CertiAkita.BlindedHop.tagged (Cryptix.CertiAkita.BlindedHop.sim point targets xs rest γ));
            |observe circuit start queries
                    (Cryptix.CertiAkita.BlindedHop.wrapped wrap
                      (Cryptix.CertiAkita.BlindedHop.tagged fun γ =>
                        Cryptix.CertiAkita.BlindedHop.tagged (Cryptix.CertiAkita.BlindedHop.real point f xs rest γ))) -
                  observe circuit other queries out| ≤
              1 / 2 ^ 319 + loss start other out
-/
#guard_msgs (whitespace := lax) in
#check @wrapped_auxiliary

/--
info: @reported_advantage : ∀ {k : ℕ} {R : Type u_1} {U : Type u_2} [Fintype R] [inst : Fintype U] [Nonempty U]
  {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5} {f : Cryptix.CertiAkita.BlindedHop.Columns}
  {xs : Fin k → Cryptix.CertiFRI.P3.GoldilocksField},
  Cryptix.CertiAkita.BlindedHop.honest point targets f →
    k ≤ Cryptix.CertiAkita.BlindedHop.sampleCap →
      Function.Injective xs →
        (∀ (i : Fin k), xs i ≠ 0) →
          ∀ (rest : Cryptix.CertiAkita.BlindedHop.Downstream R) {X : Type u_3} {W : Type u_4} {Y : Type u_5}
            [inst_2 : Fintype X] [inst_3 : Fintype W] [inst_4 : Fintype Y] [Nonempty Y] {Payload : Type u_6}
            {Metadata : Type u_7} {U' : Type u_8} [Fintype Payload] [Fintype Metadata] [inst_8 : Fintype U']
            {retryLimit : ℕ} (observer : Report Payload Metadata retryLimit → Strategy X W Y)
            (aux : Report Payload Metadata retryLimit → Aux X W) (q : Report Payload Metadata retryLimit → ℕ)
            {wrap : Public k R → U → Report Payload Metadata retryLimit}
            {wrap' : Public k R → U' → Report Payload Metadata retryLimit},
            SameLaw wrap wrap' →
              |observe observer aux q
                      (Cryptix.CertiAkita.BlindedHop.wrapped wrap
                        (Cryptix.CertiAkita.BlindedHop.tagged fun γ =>
                          Cryptix.CertiAkita.BlindedHop.tagged
                            (Cryptix.CertiAkita.BlindedHop.real point f xs rest γ))) -
                    observe observer aux q
                      (Cryptix.CertiAkita.BlindedHop.wrapped wrap'
                        (Cryptix.CertiAkita.BlindedHop.tagged fun γ =>
                          Cryptix.CertiAkita.BlindedHop.tagged
                            (Cryptix.CertiAkita.BlindedHop.sim point targets xs rest γ)))| ≤
                1 / 2 ^ 319
-/
#guard_msgs (whitespace := lax) in
#check @reported_advantage

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.query_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms query_unitary

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.run_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms run_unitary

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.accept_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms accept_bounds

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.measurement_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurement_gap

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.accept_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms accept_gap

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.averaged_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms averaged_bounds

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.averaged_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms averaged_gap

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.purified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms purified

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.loss_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms loss_self

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.auxiliary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms auxiliary

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.contraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contraction

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.with_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms with_loss

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.same_input' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms same_input

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.wrapped_advantage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wrapped_advantage

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.wrapped_auxiliary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wrapped_auxiliary

/--
info: 'Cryptix.CertiAkita.BlindedHop.Observer.reported_advantage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reported_advantage
