import CryptixProofs.CertiAkita.BlindedSaltFresh
import CryptixProofs.CertiAkita.BlindedSaltIndexed
import CryptixProofs.CertiAkita.BlindedSaltOuter

/-!
# Audit of hidden-input query privacy

The finite oracle experiments, state transition estimates and their
numeric bounds are fixed below. The result for unindexed locations
charges the failure probability of a supplied freshness event. Only
the position-separated case enjoys the stronger row-independent
bound. These signatures concern a classical view followed by quantum
queries to the same oracle.
-/

open Cryptix.CertiAkita.BlindedHop

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.indicator : Prop → ℝ :=
fun p => if p then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Salt.indicator

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.Rare.{u_1, u_3} : {Ω : Type u_1} →
  {X : Type u_3} → [Fintype Ω] → (Ω → X → Prop) → ℝ → Prop :=
fun {Ω} {X} [Fintype Ω] bad δ => ∀ (x : X), (Cryptix.CertiFRI.Oracle.Program.avg fun ω => Salt.indicator (bad ω x)) ≤ δ
-/
#guard_msgs (whitespace := lax) in
#print Salt.Rare

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.restricted.{u_1, u_3, u_4} : {Ω : Type u_1} →
  {X : Type u_3} →
    {W : Type u_4} → (Ω → X → Prop) → Cryptix.CertiFRI.Qrom.QState (X × W) → Ω → Cryptix.CertiFRI.Qrom.QState (X × W) :=
fun {Ω} {X} {W} bad ψ ω => Cryptix.CertiFRI.Qrom.proj (fun p => bad ω p.1) ψ
-/
#guard_msgs (whitespace := lax) in
#print Salt.restricted

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.guessed.{u_3, u_5, u_6} : {X : Type u_3} →
  {I : Type u_5} → {S : Type u_6} → (X → I → Option S) → (I → S) → X → Prop :=
fun {X} {I} {S} decode σ x => ∃ i, decode x i = some (σ i)
-/
#guard_msgs (whitespace := lax) in
#print Salt.guessed

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.distance.{u_1, u_2, u_3, u_4} : {Ω : Type u_1} →
  {X : Type u_2} →
    {W : Type u_3} →
      {Y : Type u_4} →
        [inst : Fintype X] →
          [inst_1 : Fintype W] → Observer.Strategy X W Y → Observer.Aux X W → ℕ → (X → Y) → (Ω → X → Y) → Ω → ℝ :=
fun {Ω} {X} {W} {Y} [Fintype X] [Fintype W] obs ψ q H G ω =>
  Cryptix.CertiFRI.Qrom.normQ
    (Cryptix.CertiFRI.Qrom.runWithOracle (G ω) obs.steps obs.response (↑ψ) q -
      Cryptix.CertiFRI.Qrom.runWithOracle H obs.steps obs.response (↑ψ) q)
-/
#guard_msgs (whitespace := lax) in
#print Salt.distance

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.reference.{u_2, u_3, u_4} : {X : Type u_2} →
  {W : Type u_3} →
    {Y : Type u_4} →
      [inst : Fintype X] →
        [inst_1 : Fintype W] →
          Observer.Strategy X W Y → Observer.Aux X W → ℕ → (X → Y) → Cryptix.CertiFRI.Qrom.QState (X × W) :=
fun {X} {W} {Y} [Fintype X] [Fintype W] obs ψ q H =>
  obs.steps q (Cryptix.CertiFRI.Qrom.runWithOracle H obs.steps obs.response (↑ψ) q)
-/
#guard_msgs (whitespace := lax) in
#print Salt.reference

/--
info: @[reducible] def Cryptix.CertiAkita.BlindedHop.Salt.Salt64 : Type :=
Cryptix.CertiWHIR.WhirZk.Salt64
-/
#guard_msgs (whitespace := lax) in
#print Salt.Salt64

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.run.{u_1, u_2, u_3, u_4, u_5} : {X : Type u_1} →
  {W : Type u_2} →
    {Y : Type u_3} →
      {I : Type u_4} →
        {B : Type u_5} →
          [inst : Fintype X] →
            [inst_1 : Fintype W] →
              ((X → Y) → (I → Y) → B) →
                (B → Observer.Strategy X W Y) → (B → Observer.Aux X W) → (B → ℕ) → (X → Y) → (I → Y) → ℝ :=
fun {X} {W} {Y} {I} {B} [Fintype X] [Fintype W] view obs aux q H d =>
  have b := view H d;
  Observer.accept (obs b) (aux b) (q b) H
-/
#guard_msgs (whitespace := lax) in
#print Salt.run

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.real64.{u_1, u_2, u_3, u_4, u_5} : {X : Type u_1} →
  {W : Type u_2} →
    {Y : Type u_3} →
      {I : Type u_4} →
        {B : Type u_5} →
          [Fintype I] →
            [DecidableEq I] →
              [inst : Fintype X] →
                [DecidableEq X] →
                  [inst_2 : Fintype W] →
                    [Fintype Y] →
                      (I → Salt.Salt64 → X) →
                        ((X → Y) → (I → Y) → B) →
                          (B → Observer.Strategy X W Y) → (B → Observer.Aux X W) → (B → ℕ) → ℝ :=
fun {X} {W} {Y} {I} {B} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] location view
    obs aux q =>
  Cryptix.CertiFRI.Oracle.Program.avg fun σ =>
    Cryptix.CertiFRI.Oracle.Program.avg fun H => Salt.run view obs aux q H fun i => H (location i (σ i))
-/
#guard_msgs (whitespace := lax) in
#print Salt.real64

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.ideal64.{u_1, u_2, u_3, u_4, u_5} : {X : Type u_1} →
  {W : Type u_2} →
    {Y : Type u_3} →
      {I : Type u_4} →
        {B : Type u_5} →
          [Fintype I] →
            [DecidableEq I] →
              [inst : Fintype X] →
                [DecidableEq X] →
                  [inst_2 : Fintype W] →
                    [Fintype Y] →
                      ((X → Y) → (I → Y) → B) → (B → Observer.Strategy X W Y) → (B → Observer.Aux X W) → (B → ℕ) → ℝ :=
fun {X} {W} {Y} {I} {B} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] view obs aux
    q =>
  Cryptix.CertiFRI.Oracle.Program.avg fun H => Cryptix.CertiFRI.Oracle.Program.avg fun d => Salt.run view obs aux q H d
-/
#guard_msgs (whitespace := lax) in
#print Salt.ideal64

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.exchange.{u_1, u_3, u_4} : {X : Type u_1} →
  {Y : Type u_3} → {I : Type u_4} → (I → X) → (X → Y) × (I → Y) → (X → Y) × (I → Y) :=
fun {X} {Y} {I} addr p => (Function.extend addr p.2 p.1, fun i => p.1 (addr i))
-/
#guard_msgs (whitespace := lax) in
#print Salt.exchange

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.programmed.{u_1, u_3, u_4} : {X : Type u_1} →
  {Y : Type u_3} → {I : Type u_4} → (I → Salt.Salt64 → X) → (X → Y) → (I → Y) → (I → Salt.Salt64) → X → Y :=
fun {X} {Y} {I} location H d σ => Function.extend (fun i => location i (σ i)) d H
-/
#guard_msgs (whitespace := lax) in
#print Salt.programmed

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.hybrid.{u_1, u_2, u_3, u_4, u_5} : {X : Type u_1} →
  {W : Type u_2} →
    {Y : Type u_3} →
      {I : Type u_4} →
        {B : Type u_5} →
          [Fintype I] →
            [DecidableEq I] →
              [inst : Fintype X] →
                [DecidableEq X] →
                  [inst_2 : Fintype W] →
                    [Fintype Y] →
                      (I → Salt.Salt64 → X) →
                        ((X → Y) → (I → Y) → B) →
                          (B → Observer.Strategy X W Y) → (B → Observer.Aux X W) → (B → ℕ) → (I → Salt.Salt64) → ℝ :=
fun {X} {W} {Y} {I} {B} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] location view
    obs aux q σ =>
  Cryptix.CertiFRI.Oracle.Program.avg fun H =>
    Cryptix.CertiFRI.Oracle.Program.avg fun d =>
      have b := view H d;
      Observer.accept (obs b) (aux b) (q b) (Salt.programmed location H d σ)
-/
#guard_msgs (whitespace := lax) in
#print Salt.hybrid

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.Fresh.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → (J → Salt.Salt64) → (I → Salt.Salt64) → Prop :=
fun {I} {J} shown σ => Function.Injective σ ∧ ∀ (i : I) (j : J), σ i ≠ shown j
-/
#guard_msgs (whitespace := lax) in
#print Salt.Fresh

/--
info: def Cryptix.CertiAkita.BlindedHop.Salt.repeatAt.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → (J → Salt.Salt64) → I × (I ⊕ J) → (I → Salt.Salt64) → Prop :=
fun {I} {J} shown p σ =>
  match p.2 with
  | Sum.inl j => p.1 ≠ j ∧ σ j = σ p.1
  | Sum.inr j => shown j = σ p.1
-/
#guard_msgs (whitespace := lax) in
#print Salt.repeatAt

/--
info: @Salt.avg_normQ : ∀ {Ω : Type u_1} {A : Type u_2} [inst : Fintype Ω] [inst_1 : Fintype A] [Nonempty Ω]
  (f : Ω → Cryptix.CertiFRI.Qrom.QState A),
  (Cryptix.CertiFRI.Oracle.Program.avg fun ω => Cryptix.CertiFRI.Qrom.normQ (f ω)) ≤
    √(Cryptix.CertiFRI.Oracle.Program.avg fun ω => Cryptix.CertiFRI.Qrom.sqNorm (f ω))
-/
#guard_msgs (whitespace := lax) in
#check @Salt.avg_normQ

/--
info: @Salt.avg_weight : ∀ {Ω : Type u_1} {X : Type u_2} {W : Type u_3} [inst : Fintype Ω] [inst_1 : Fintype X]
  [inst_2 : Fintype W] {bad : Ω → X → Prop} {δ : ℝ},
  Salt.Rare bad δ →
    ∀ {ψ : Cryptix.CertiFRI.Qrom.QState (X × W)},
      Cryptix.CertiFRI.Qrom.IsUnitState ψ →
        (Cryptix.CertiFRI.Oracle.Program.avg fun ω => Cryptix.CertiFRI.Qrom.sqNorm (Salt.restricted bad ψ ω)) ≤ δ
-/
#guard_msgs (whitespace := lax) in
#check @Salt.avg_weight

/--
info: @Salt.avg_amplitude : ∀ {Ω : Type u_1} {X : Type u_2} {W : Type u_3} [inst : Fintype Ω] [inst_1 : Fintype X]
  [inst_2 : Fintype W] [Nonempty Ω] {bad : Ω → X → Prop} {δ : ℝ},
  Salt.Rare bad δ →
    ∀ {ψ : Cryptix.CertiFRI.Qrom.QState (X × W)},
      Cryptix.CertiFRI.Qrom.IsUnitState ψ →
        (Cryptix.CertiFRI.Oracle.Program.avg fun ω => Cryptix.CertiFRI.Qrom.normQ (Salt.restricted bad ψ ω)) ≤ √δ
-/
#guard_msgs (whitespace := lax) in
#check @Salt.avg_amplitude

/--
info: @Salt.coordinate : ∀ {I : Type u_1} {S : Type u_2} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype S]
  [Nonempty S] (i : I) (a : Option S),
  (Cryptix.CertiFRI.Oracle.Program.avg fun σ => Salt.indicator (a = some (σ i))) ≤ 1 / ↑(Fintype.card S)
-/
#guard_msgs (whitespace := lax) in
#check @Salt.coordinate

/--
info: @Salt.guessed_rare : ∀ {X : Type u_1} {I : Type u_2} {S : Type u_3} [inst : Fintype I] [inst_1 : DecidableEq I]
  [inst_2 : Fintype S] [Nonempty S] (decode : X → I → Option S),
  Salt.Rare (Salt.guessed decode) (↑(Fintype.card I) / ↑(Fintype.card S))
-/
#guard_msgs (whitespace := lax) in
#check @Salt.guessed_rare

/--
info: @Salt.accept_le_distance : ∀ {Ω : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype X]
  [inst_1 : Fintype W] (obs : Observer.Strategy X W Y) (ψ : Observer.Aux X W) (q : ℕ) (H : X → Y) (G : Ω → X → Y)
  (ω : Ω), |Observer.accept obs ψ q (G ω) - Observer.accept obs ψ q H| ≤ Salt.distance obs ψ q H G ω
-/
#guard_msgs (whitespace := lax) in
#check @Salt.accept_le_distance

/--
info: @Salt.query_gap : ∀ {Ω : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype X] [inst_1 : Fintype W]
  (obs : Observer.Strategy X W Y) (H : X → Y) (G : Ω → X → Y) (bad : Ω → X → Prop),
  (∀ (ω : Ω) (x : X), ¬bad ω x → G ω x = H x) →
    ∀ (a : Cryptix.CertiFRI.Qrom.QState (X × W)) (ω : Ω),
      Cryptix.CertiFRI.Qrom.normQ (Observer.query obs (G ω) a - Observer.query obs H a) ≤
        Cryptix.CertiFRI.Qrom.normQ (Salt.restricted bad a ω) * 2
-/
#guard_msgs (whitespace := lax) in
#check @Salt.query_gap

/--
info: @Salt.progress : ∀ {Ω : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype X] [inst_1 : Fintype W]
  (obs : Observer.Strategy X W Y) (ψ : Observer.Aux X W) (q : ℕ) (H : X → Y) (G : Ω → X → Y) (bad : Ω → X → Prop),
  (∀ (ω : Ω) (x : X), ¬bad ω x → G ω x = H x) →
    ∀ (ω : Ω),
      Salt.distance obs ψ (q + 1) H G ω ≤
        Salt.distance obs ψ q H G ω + Cryptix.CertiFRI.Qrom.normQ (Salt.restricted bad (Salt.reference obs ψ q H) ω) * 2
-/
#guard_msgs (whitespace := lax) in
#check @Salt.progress

/--
info: @Salt.avg_distance : ∀ {Ω : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype X]
  [inst_1 : Fintype W] (obs : Observer.Strategy X W Y) (ψ : Observer.Aux X W) (q : ℕ) (H : X → Y) (G : Ω → X → Y)
  (bad : Ω → X → Prop),
  (∀ (ω : Ω) (x : X), ¬bad ω x → G ω x = H x) →
    ∀ [inst_2 : Fintype Ω] [Nonempty Ω] {δ : ℝ},
      Salt.Rare bad δ → Cryptix.CertiFRI.Oracle.Program.avg (Salt.distance obs ψ q H G) ≤ 2 * ↑q * √δ
-/
#guard_msgs (whitespace := lax) in
#check @Salt.avg_distance

/--
info: @Salt.avg_gap : ∀ {Ω : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype X] [inst_1 : Fintype W]
  (obs : Observer.Strategy X W Y) (ψ : Observer.Aux X W) (q : ℕ) (H : X → Y) (G : Ω → X → Y) (bad : Ω → X → Prop),
  (∀ (ω : Ω) (x : X), ¬bad ω x → G ω x = H x) →
    ∀ [inst_2 : Fintype Ω] [Nonempty Ω] {δ : ℝ},
      Salt.Rare bad δ →
        (Cryptix.CertiFRI.Oracle.Program.avg fun ω => |Observer.accept obs ψ q (G ω) - Observer.accept obs ψ q H|) ≤
          2 * ↑q * √δ
-/
#guard_msgs (whitespace := lax) in
#check @Salt.avg_gap

/--
info: @Salt.gap : ∀ {Ω : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype X] [inst_1 : Fintype W]
  (obs : Observer.Strategy X W Y) (ψ : Observer.Aux X W) (q : ℕ) (H : X → Y) (G : Ω → X → Y) (bad : Ω → X → Prop),
  (∀ (ω : Ω) (x : X), ¬bad ω x → G ω x = H x) →
    ∀ [inst_2 : Fintype Ω] [Nonempty Ω] {δ : ℝ},
      Salt.Rare bad δ →
        |(Cryptix.CertiFRI.Oracle.Program.avg fun ω => Observer.accept obs ψ q (G ω)) - Observer.accept obs ψ q H| ≤
          2 * ↑q * √δ
-/
#guard_msgs (whitespace := lax) in
#check @Salt.gap

/--
info: @Salt.numeric : ∀ {n q : ℕ}, n ≤ 2 ^ 24 → q ≤ 2 ^ 64 → 2 * ↑q * √(↑n / ↑(Fintype.card Salt.Salt64)) ≤ 1 / 2 ^ 179
-/
#guard_msgs (whitespace := lax) in
#check @Salt.numeric

/--
info: @Salt.avg_salted : ∀ {I : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} {S : Type u_5} [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : Fintype W] (obs : Observer.Strategy X W Y)
  (ψ : Observer.Aux X W) (q : ℕ) (H : X → Y) [inst_4 : Fintype S] [Nonempty S] (G : (I → S) → X → Y)
  (decode : X → I → Option S),
  (∀ (σ : I → S) (x : X), (∀ (i : I), decode x i ≠ some (σ i)) → G σ x = H x) →
    (Cryptix.CertiFRI.Oracle.Program.avg fun σ => |Observer.accept obs ψ q (G σ) - Observer.accept obs ψ q H|) ≤
      2 * ↑q * √(↑(Fintype.card I) / ↑(Fintype.card S))
-/
#guard_msgs (whitespace := lax) in
#check @Salt.avg_salted

/--
info: @Salt.salted : ∀ {I : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} {S : Type u_5} [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : Fintype W] (obs : Observer.Strategy X W Y)
  (ψ : Observer.Aux X W) (q : ℕ) (H : X → Y) [inst_4 : Fintype S] [Nonempty S] (G : (I → S) → X → Y)
  (decode : X → I → Option S),
  (∀ (σ : I → S) (x : X), (∀ (i : I), decode x i ≠ some (σ i)) → G σ x = H x) →
    |(Cryptix.CertiFRI.Oracle.Program.avg fun σ => Observer.accept obs ψ q (G σ)) - Observer.accept obs ψ q H| ≤
      2 * ↑q * √(↑(Fintype.card I) / ↑(Fintype.card S))
-/
#guard_msgs (whitespace := lax) in
#check @Salt.salted

/--
info: @Salt.avg_gap64 : ∀ {I : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : Fintype W] (obs : Observer.Strategy X W Y)
  (ψ : Observer.Aux X W) (q : ℕ) (H : X → Y) (G : (I → Salt.Salt64) → X → Y) (decode : X → I → Option Salt.Salt64),
  (∀ (σ : I → Salt.Salt64) (x : X), (∀ (i : I), decode x i ≠ some (σ i)) → G σ x = H x) →
    Fintype.card I ≤ 2 ^ 24 →
      q ≤ 2 ^ 64 →
        (Cryptix.CertiFRI.Oracle.Program.avg fun σ => |Observer.accept obs ψ q (G σ) - Observer.accept obs ψ q H|) ≤
          1 / 2 ^ 179
-/
#guard_msgs (whitespace := lax) in
#check @Salt.avg_gap64

/--
info: @Salt.gap64 : ∀ {I : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype I] [inst_1 : DecidableEq I]
  [inst_2 : Fintype X] [inst_3 : Fintype W] (obs : Observer.Strategy X W Y) (ψ : Observer.Aux X W) (q : ℕ) (H : X → Y)
  (G : (I → Salt.Salt64) → X → Y) (decode : X → I → Option Salt.Salt64),
  (∀ (σ : I → Salt.Salt64) (x : X), (∀ (i : I), decode x i ≠ some (σ i)) → G σ x = H x) →
    Fintype.card I ≤ 2 ^ 24 →
      q ≤ 2 ^ 64 →
        |(Cryptix.CertiFRI.Oracle.Program.avg fun σ => Observer.accept obs ψ q (G σ)) - Observer.accept obs ψ q H| ≤
          1 / 2 ^ 179
-/
#guard_msgs (whitespace := lax) in
#check @Salt.gap64

/--
info: @Salt.gap64_of_injective : ∀ {I : Type u_1} {X : Type u_2} {W : Type u_3} {Y : Type u_4} [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : Fintype W] (obs : Observer.Strategy X W Y)
  (ψ : Observer.Aux X W) (q : ℕ) (H : X → Y) (G : (I → Salt.Salt64) → X → Y),
  Fintype.card I ≤ 2 ^ 24 →
    q ≤ 2 ^ 64 →
      ∀ (location : I → Salt.Salt64 → X),
        (∀ (i : I), Function.Injective (location i)) →
          (∀ (σ : I → Salt.Salt64) (x : X), (∀ (i : I), x ≠ location i (σ i)) → G σ x = H x) →
            |(Cryptix.CertiFRI.Oracle.Program.avg fun σ => Observer.accept obs ψ q (G σ)) - Observer.accept obs ψ q H| ≤
              1 / 2 ^ 179
-/
#guard_msgs (whitespace := lax) in
#check @Salt.gap64_of_injective

/--
info: @Salt.exchange_twice : ∀ {X : Type u_1} {Y : Type u_2} {I : Type u_3} (addr : I → X),
  Function.Injective addr → Function.Involutive (Salt.exchange addr)
-/
#guard_msgs (whitespace := lax) in
#check @Salt.exchange_twice

/--
info: @Salt.exchange_average : ∀ {X : Type u_1} {Y : Type u_2} {I : Type u_3} (addr : I → X) [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : DecidableEq X] [inst_4 : Fintype Y] [Nonempty Y],
  Function.Injective addr →
    ∀ (F : (X → Y) → (I → Y) → ℝ),
      (Cryptix.CertiFRI.Oracle.Program.avg fun H => F H fun i => H (addr i)) =
        Cryptix.CertiFRI.Oracle.Program.avg fun H =>
          Cryptix.CertiFRI.Oracle.Program.avg fun d => F (Function.extend addr d H) d
-/
#guard_msgs (whitespace := lax) in
#check @Salt.exchange_average

/--
info: @Salt.programmed_off : ∀ {X : Type u_1} {Y : Type u_2} {I : Type u_3} (location : I → Salt.Salt64 → X) (H : X → Y)
  (d : I → Y) (σ : I → Salt.Salt64) (x : X), (∀ (i : I), x ≠ location i (σ i)) → Salt.programmed location H d σ x = H x
-/
#guard_msgs (whitespace := lax) in
#check @Salt.programmed_off

/--
info: @Salt.real_programmed : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} {I : Type u_4} {B : Type u_5} [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : DecidableEq X] [inst_4 : Fintype W] [inst_5 : Fintype Y]
  [Nonempty Y] (location : I → Salt.Salt64 → X) (view : (X → Y) → (I → Y) → B) (obs : B → Observer.Strategy X W Y)
  (aux : B → Observer.Aux X W) (q : B → ℕ),
  (∀ (σ : I → Salt.Salt64), Function.Injective fun i => location i (σ i)) →
    Salt.real64 location view obs aux q =
      Cryptix.CertiFRI.Oracle.Program.avg fun H =>
        Cryptix.CertiFRI.Oracle.Program.avg fun d =>
          Cryptix.CertiFRI.Oracle.Program.avg fun σ => Salt.run view obs aux q (Salt.programmed location H d σ) d
-/
#guard_msgs (whitespace := lax) in
#check @Salt.real_programmed

/--
info: @Salt.coupling64 : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} {I : Type u_4} {B : Type u_5} [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : DecidableEq X] [inst_4 : Fintype W] [inst_5 : Fintype Y]
  [Nonempty Y] (location : I → Salt.Salt64 → X) (view : (X → Y) → (I → Y) → B) (obs : B → Observer.Strategy X W Y)
  (aux : B → Observer.Aux X W) (q : B → ℕ),
  Fintype.card I ≤ 2 ^ 24 →
    (∀ (b : B), q b ≤ 2 ^ 64) →
      (∀ (σ : I → Salt.Salt64), Function.Injective fun i => location i (σ i)) →
        (∀ (i : I), Function.Injective (location i)) →
          (∀ (σ : I → Salt.Salt64) (G H : X → Y) (d : I → Y),
              (∀ (x : X), (∀ (i : I), x ≠ location i (σ i)) → G x = H x) → view G d = view H d) →
            |Salt.real64 location view obs aux q - Salt.ideal64 view obs aux q| ≤ 1 / 2 ^ 179
-/
#guard_msgs (whitespace := lax) in
#check @Salt.coupling64

/--
info: @Salt.hybrid_ideal : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} {I : Type u_4} {B : Type u_5} [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : DecidableEq X] [inst_4 : Fintype W] [inst_5 : Fintype Y]
  [Nonempty Y] (location : I → Salt.Salt64 → X) (view : (X → Y) → (I → Y) → B) (obs : B → Observer.Strategy X W Y)
  (aux : B → Observer.Aux X W) (q : B → ℕ),
  Fintype.card I ≤ 2 ^ 24 →
    (∀ (b : B), q b ≤ 2 ^ 64) →
      (∀ (i : I), Function.Injective (location i)) →
        |Cryptix.CertiFRI.Oracle.Program.avg (Salt.hybrid location view obs aux q) - Salt.ideal64 view obs aux q| ≤
          1 / 2 ^ 179
-/
#guard_msgs (whitespace := lax) in
#check @Salt.hybrid_ideal

/--
info: @Salt.real_hybrid : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} {I : Type u_4} {B : Type u_5} [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : DecidableEq X] [inst_4 : Fintype W] [inst_5 : Fintype Y]
  [Nonempty Y] (location : I → Salt.Salt64 → X) (view : (X → Y) → (I → Y) → B) (obs : B → Observer.Strategy X W Y)
  (aux : B → Observer.Aux X W) (q : B → ℕ) (Good : (I → Salt.Salt64) → Prop),
  (∀ (σ : I → Salt.Salt64), Good σ → Function.Injective fun i => location i (σ i)) →
    (∀ (σ : I → Salt.Salt64),
        Good σ →
          ∀ (G H : X → Y) (d : I → Y),
            (∀ (x : X), (∀ (i : I), x ≠ location i (σ i)) → G x = H x) → view G d = view H d) →
      |Salt.real64 location view obs aux q -
            Cryptix.CertiFRI.Oracle.Program.avg (Salt.hybrid location view obs aux q)| ≤
        Cryptix.CertiFRI.Oracle.Program.avg fun σ => if Good σ then 0 else 1
-/
#guard_msgs (whitespace := lax) in
#check @Salt.real_hybrid

/--
info: @Salt.coupling64_good : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} {I : Type u_4} {B : Type u_5} [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : DecidableEq X] [inst_4 : Fintype W] [inst_5 : Fintype Y]
  [Nonempty Y] (location : I → Salt.Salt64 → X) (view : (X → Y) → (I → Y) → B) (obs : B → Observer.Strategy X W Y)
  (aux : B → Observer.Aux X W) (q : B → ℕ) (Good : (I → Salt.Salt64) → Prop),
  Fintype.card I ≤ 2 ^ 24 →
    (∀ (b : B), q b ≤ 2 ^ 64) →
      (∀ (σ : I → Salt.Salt64), Good σ → Function.Injective fun i => location i (σ i)) →
        (∀ (i : I), Function.Injective (location i)) →
          (∀ (σ : I → Salt.Salt64),
              Good σ →
                ∀ (G H : X → Y) (d : I → Y),
                  (∀ (x : X), (∀ (i : I), x ≠ location i (σ i)) → G x = H x) → view G d = view H d) →
            |Salt.real64 location view obs aux q - Salt.ideal64 view obs aux q| ≤
              1 / 2 ^ 179 + Cryptix.CertiFRI.Oracle.Program.avg fun σ => if Good σ then 0 else 1
-/
#guard_msgs (whitespace := lax) in
#check @Salt.coupling64_good

/--
info: @Salt.identify : ∀ {X : Type u_1} {I : Type u_2} [DecidableEq I] (location : I → Salt.Salt64 → X),
  (∀ (σ : I → Salt.Salt64), Function.Injective fun i => location i (σ i)) →
    (∀ (i : I), Function.Injective (location i)) →
      ∀ {i j : I} {s t : Salt.Salt64}, location i s = location j t → i = j ∧ s = t
-/
#guard_msgs (whitespace := lax) in
#check @Salt.identify

/--
info: @Salt.indexed_rare : ∀ {X : Type u_1} {I : Type u_2} [inst : DecidableEq I] (location : I → Salt.Salt64 → X),
  (∀ (σ : I → Salt.Salt64), Function.Injective fun i => location i (σ i)) →
    (∀ (i : I), Function.Injective (location i)) →
      ∀ [inst_1 : Fintype I], Salt.Rare (fun σ x => ∃ i, x = location i (σ i)) (1 / ↑(Fintype.card Salt.Salt64))
-/
#guard_msgs (whitespace := lax) in
#check @Salt.indexed_rare

/--
info: @Salt.indexed_gap : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} {I : Type u_4} [inst : DecidableEq I]
  (location : I → Salt.Salt64 → X),
  (∀ (σ : I → Salt.Salt64), Function.Injective fun i => location i (σ i)) →
    (∀ (i : I), Function.Injective (location i)) →
      ∀ [inst_1 : Fintype I] [inst_2 : Fintype X] [inst_3 : Fintype W] (obs : Observer.Strategy X W Y)
        (aux : Observer.Aux X W) (q : ℕ) (H : X → Y) (G : (I → Salt.Salt64) → X → Y),
        q ≤ 2 ^ 64 →
          (∀ (σ : I → Salt.Salt64) (x : X), (∀ (i : I), x ≠ location i (σ i)) → G σ x = H x) →
            |(Cryptix.CertiFRI.Oracle.Program.avg fun σ => Observer.accept obs aux q (G σ)) -
                  Observer.accept obs aux q H| ≤
              1 / 2 ^ 191
-/
#guard_msgs (whitespace := lax) in
#check @Salt.indexed_gap

/--
info: @Salt.indexed64 : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} {I : Type u_4} {B : Type u_5} [inst : DecidableEq I]
  (location : I → Salt.Salt64 → X) [inst_1 : Fintype I] [inst_2 : Fintype X] [inst_3 : Fintype W]
  [inst_4 : DecidableEq X] [inst_5 : Fintype Y] [Nonempty Y] (view : (X → Y) → (I → Y) → B)
  (obs : B → Observer.Strategy X W Y) (aux : B → Observer.Aux X W) (q : B → ℕ),
  (∀ (b : B), q b ≤ 2 ^ 64) →
    (∀ (σ : I → Salt.Salt64), Function.Injective fun i => location i (σ i)) →
      (∀ (i : I), Function.Injective (location i)) →
        (∀ (σ : I → Salt.Salt64) (G H : X → Y) (d : I → Y),
            (∀ (x : X), (∀ (i : I), x ≠ location i (σ i)) → G x = H x) → view G d = view H d) →
          |Salt.real64 location view obs aux q - Salt.ideal64 view obs aux q| ≤ 1 / 2 ^ 191
-/
#guard_msgs (whitespace := lax) in
#check @Salt.indexed64

/--
info: @Salt.pair64 : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} {I : Type u_4} {J : Type u_5} [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : Fintype W] [inst_4 : Fintype J] [inst_5 : DecidableEq J]
  (obs : Observer.Strategy X W Y) (ψ : Observer.Aux X W) (q : ℕ) (H : X → Y) (G : (I → Salt.Salt64) → X → Y)
  (G' : (J → Salt.Salt64) → X → Y) (decode : X → I → Option Salt.Salt64) (decode' : X → J → Option Salt.Salt64),
  (∀ (σ : I → Salt.Salt64) (x : X), (∀ (i : I), decode x i ≠ some (σ i)) → G σ x = H x) →
    (∀ (τ : J → Salt.Salt64) (x : X), (∀ (j : J), decode' x j ≠ some (τ j)) → G' τ x = H x) →
      Fintype.card I ≤ 2 ^ 24 →
        Fintype.card J ≤ 2 ^ 24 →
          q ≤ 2 ^ 64 →
            |(Cryptix.CertiFRI.Oracle.Program.avg fun σ => Observer.accept obs ψ q (G σ)) -
                  Cryptix.CertiFRI.Oracle.Program.avg fun τ => Observer.accept obs ψ q (G' τ)| ≤
              1 / 2 ^ 178
-/
#guard_msgs (whitespace := lax) in
#check @Salt.pair64

/--
info: @Salt.gap64_outer : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} {I : Type u_4} {Θ : Type u_5} [inst : Fintype I]
  [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : Fintype W] [inst_4 : Fintype Θ] [Nonempty Θ]
  (obs : Θ → Observer.Strategy X W Y) (aux : Θ → Observer.Aux X W) (q : Θ → ℕ) (H : Θ → X → Y)
  (G : Θ → (I → Salt.Salt64) → X → Y) (decode : Θ → X → I → Option Salt.Salt64),
  (∀ (θ : Θ) (σ : I → Salt.Salt64) (x : X), (∀ (i : I), decode θ x i ≠ some (σ i)) → G θ σ x = H θ x) →
    Fintype.card I ≤ 2 ^ 24 →
      (∀ (θ : Θ), q θ ≤ 2 ^ 64) →
        |(Cryptix.CertiFRI.Oracle.Program.avg fun θ =>
                Cryptix.CertiFRI.Oracle.Program.avg fun σ => Observer.accept (obs θ) (aux θ) (q θ) (G θ σ)) -
              Cryptix.CertiFRI.Oracle.Program.avg fun θ => Observer.accept (obs θ) (aux θ) (q θ) (H θ)| ≤
          1 / 2 ^ 179
-/
#guard_msgs (whitespace := lax) in
#check @Salt.gap64_outer

/--
info: @Salt.coupling64_good_outer : ∀ {X : Type u_1} {W : Type u_2} {Y : Type u_3} {I : Type u_4} {B : Type u_5}
  {Θ : Type u_6} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype X] [inst_3 : Fintype W]
  [inst_4 : Fintype Θ] [Nonempty Θ] [inst_6 : DecidableEq X] [inst_7 : Fintype Y] [Nonempty Y]
  (location : Θ → I → Salt.Salt64 → X) (view : Θ → (X → Y) → (I → Y) → B) (obs : Θ → B → Observer.Strategy X W Y)
  (aux : Θ → B → Observer.Aux X W) (q : Θ → B → ℕ) (Good : Θ → (I → Salt.Salt64) → Prop),
  Fintype.card I ≤ 2 ^ 24 →
    (∀ (θ : Θ) (b : B), q θ b ≤ 2 ^ 64) →
      (∀ (θ : Θ) (σ : I → Salt.Salt64), Good θ σ → Function.Injective fun i => location θ i (σ i)) →
        (∀ (θ : Θ) (i : I), Function.Injective (location θ i)) →
          (∀ (θ : Θ) (σ : I → Salt.Salt64),
              Good θ σ →
                ∀ (G H : X → Y) (d : I → Y),
                  (∀ (x : X), (∀ (i : I), x ≠ location θ i (σ i)) → G x = H x) → view θ G d = view θ H d) →
            |(Cryptix.CertiFRI.Oracle.Program.avg fun θ => Salt.real64 (location θ) (view θ) (obs θ) (aux θ) (q θ)) -
                  Cryptix.CertiFRI.Oracle.Program.avg fun θ => Salt.ideal64 (view θ) (obs θ) (aux θ) (q θ)| ≤
              1 / 2 ^ 179 +
                Cryptix.CertiFRI.Oracle.Program.avg fun θ =>
                  Cryptix.CertiFRI.Oracle.Program.avg fun σ => if Good θ σ then 0 else 1
-/
#guard_msgs (whitespace := lax) in
#check @Salt.coupling64_good_outer

/--
info: @Salt.fresh_iff : ∀ {I : Type u_1} {J : Type u_2} (shown : J → Salt.Salt64) (σ : I → Salt.Salt64),
  Salt.Fresh shown σ ↔ ∀ (p : I × (I ⊕ J)), ¬Salt.repeatAt shown p σ
-/
#guard_msgs (whitespace := lax) in
#check @Salt.fresh_iff

/--
info: @Salt.repeat_rate : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : DecidableEq I]
  (shown : J → Salt.Salt64) (p : I × (I ⊕ J)),
  (Cryptix.CertiFRI.Oracle.Program.avg fun σ => Salt.indicator (Salt.repeatAt shown p σ)) ≤
    1 / ↑(Fintype.card Salt.Salt64)
-/
#guard_msgs (whitespace := lax) in
#check @Salt.repeat_rate

/--
info: @Salt.failure : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  (shown : J → Salt.Salt64),
  (Cryptix.CertiFRI.Oracle.Program.avg fun σ => if Salt.Fresh shown σ then 0 else 1) ≤
    ↑(Fintype.card I) * (↑(Fintype.card I) + ↑(Fintype.card J)) / ↑(Fintype.card Salt.Salt64)
-/
#guard_msgs (whitespace := lax) in
#check @Salt.failure

/--
info: @Salt.fresh_bound : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype J]
  (shown : J → Salt.Salt64),
  Fintype.card I + Fintype.card J ≤ 2 ^ 24 →
    (Cryptix.CertiFRI.Oracle.Program.avg fun σ => if Salt.Fresh shown σ then 0 else 1) ≤ 1 / 2 ^ 464
-/
#guard_msgs (whitespace := lax) in
#check @Salt.fresh_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.avg_normQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.avg_normQ

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.avg_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.avg_weight

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.avg_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.avg_amplitude

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.coordinate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.guessed_rare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.guessed_rare

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.accept_le_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.accept_le_distance

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.query_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.query_gap

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.progress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.progress

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.avg_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.avg_distance

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.avg_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.avg_gap

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.gap

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.numeric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.numeric

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.avg_salted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.avg_salted

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.salted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.salted

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.avg_gap64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.avg_gap64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.gap64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.gap64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.gap64_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.gap64_of_injective

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.exchange_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.exchange_twice

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.exchange_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.exchange_average

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.programmed_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.programmed_off

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.real_programmed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.real_programmed

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.coupling64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.coupling64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.hybrid_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.hybrid_ideal

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.real_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.real_hybrid

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.coupling64_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.coupling64_good

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.identify' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.identify

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.indexed_rare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.indexed_rare

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.indexed_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.indexed_gap

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.indexed64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.indexed64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.pair64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.pair64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.gap64_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.gap64_outer

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.coupling64_good_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.coupling64_good_outer

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.fresh_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.fresh_iff

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.repeat_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.repeat_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.failure

/--
info: 'Cryptix.CertiAkita.BlindedHop.Salt.fresh_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Salt.fresh_bound
