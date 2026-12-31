import CryptixProofs.CertiAkita.ShellExtraction

/-!
# Locks for distinct measured shell responses and packed extraction
-/

open Cryptix.CertiAkita.Quantum Cryptix.CertiAkita.Shallow

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.both : {C : Type} → [Fintype C] → (C → C → ℝ) → ℝ :=
fun {C} [Fintype C] f => Cryptix.CertiFRI.Oracle.Program.avg fun c => Cryptix.CertiFRI.Oracle.Program.avg (f c)
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.both

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.penalty : {C K : Type} → (C → K) → (C → ℝ) → C → C → ℝ :=
fun {C K} key u c d => if key c = key d then u c else 0
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.penalty

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.coherent.{u_1} : {C K : Type} →
  [Fintype C] → (C → K) → {H : Type u_1} → [NormedAddCommGroup H] → (C → H → H) → H → ℝ :=
fun {C K} [Fintype C] key {H} [NormedAddCommGroup H] P x =>
  DistinctProbe.both fun c d => if key c = key d then 0 else ‖P d (P c x)‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.coherent

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.select : {C S B R : Type} →
  [inst : Fintype S] → Strategy S C B → (C → B → Prop) → (C → B → R) → C → R → State S → State S :=
fun {C S B R} [Fintype S] U V answer c a x => U.accept (fun e b => V e b ∧ answer e b = a) c x
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.select

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.pair : {C S B R : Type} →
  [inst : Fintype S] → Strategy S C B → (C → B → Prop) → (C → B → R) → C → C → State S → R → R → State S :=
fun {C S B R} [Fintype S] U V answer c d x a b =>
  DistinctProbe.select U V answer d b (DistinctProbe.select U V answer c a x)
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.pair

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.two : {C S B R : Type} →
  [inst : Fintype S] → Strategy S C B → (C → B → Prop) → (C → B → R) → [Fintype R] → C → C → State S → ℝ :=
fun {C S B R} [Fintype S] U V answer [Fintype R] c d x => ∑ a, ∑ b, ‖DistinctProbe.pair U V answer c d x a b‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.two

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.recorded : {C S B R K : Type} →
  [inst : Fintype S] →
    Strategy S C B → (C → B → Prop) → (C → B → R) → [Fintype R] → [Fintype C] → (C → K) → State S → ℝ :=
fun {C S B R K} [Fintype S] U V answer [Fintype R] [Fintype C] key x =>
  DistinctProbe.both fun c d => if key c = key d then 0 else DistinctProbe.two U V answer c d x
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.recorded

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.gap : {C S B R K : Type} →
  [inst : Fintype S] →
    Strategy S C B → (C → B → Prop) → (C → B → R) → [Fintype R] → [Fintype C] → (C → K) → State S → ℝ :=
fun {C S B R K} [Fintype S] U V answer [Fintype R] [Fintype C] key x =>
  |DistinctProbe.coherent key (U.accept V) x - DistinctProbe.recorded U V answer key x|
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.gap

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.rate : ℝ :=
1 / 2 ^ 265
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.rate

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.factor : ℕ → ℝ :=
fun Q => ↑(2 * Q + 1) ^ 2
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.factor

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.twice : {B W : Type} →
  [inst : Fintype W] → (p : Plan) → (B → Lane p) → (B → ShellTicket.Oracle p → Prop) → ShellTicket.Statistic p B W :=
fun {B W} [Fintype W] p choose P H x U ψ =>
  DistinctProbe.coherent (Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p x.1))
    (U.accept (ShellTicket.pass p choose P H x)) ψ
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.twice

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.answers : {B W : Type} →
  [inst : Fintype W] →
    (p : Plan) →
      (B → Lane p) →
        (B → ShellTicket.Oracle p → Prop) →
          {R : Lane p → Type} →
            [(v : Lane p) → Fintype (R v)] → ((v : Lane p) → B → R v) → ShellTicket.Statistic p B W :=
fun {B W} [Fintype W] p choose P {R} [(v : Lane p) → Fintype (R v)] out H x U ψ =>
  DistinctProbe.recorded U (ShellTicket.pass p choose P H x) (fun x_1 => out x)
    (Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p x.1)) ψ
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.answers

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.disturbance : {B W : Type} →
  [inst : Fintype W] →
    (p : Plan) →
      (B → Lane p) →
        (B → ShellTicket.Oracle p → Prop) →
          {R : Lane p → Type} →
            [(v : Lane p) → Fintype (R v)] → ((v : Lane p) → B → R v) → ShellTicket.Statistic p B W :=
fun {B W} [Fintype W] p choose P {R} [(v : Lane p) → Fintype (R v)] out H x U ψ =>
  DistinctProbe.gap U (ShellTicket.pass p choose P H x) (fun x_1 => out x)
    (Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p x.1)) ψ
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.disturbance

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.agrees : {B : Type} →
  (p : Plan) →
    (B → Lane p) →
      (B → ShellTicket.Oracle p → Prop) →
        {R : Lane p → Type} →
          ((v : Lane p) → B → R v) → ((v : Lane p) → ShellTicket.Oracle p → R v) → B → ShellTicket.Oracle p → Prop :=
fun {B} p choose P {R} out source b G => P b G ∧ out (choose b) b = source (choose b) G
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.agrees

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.differs : {B : Type} →
  (p : Plan) →
    (B → Lane p) →
      (B → ShellTicket.Oracle p → Prop) →
        {R : Lane p → Type} →
          ((v : Lane p) → B → R v) → ((v : Lane p) → ShellTicket.Oracle p → R v) → B → ShellTicket.Oracle p → Prop :=
fun {B} p choose P {R} out source b G => P b G ∧ out (choose b) b ≠ source (choose b) G
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.differs

/--
info: structure Cryptix.CertiAkita.Shallow.ShellTicket.Rows (u : Cryptix.CertiAkita.Fp128.UnitShell.Profile) : Type
number of parameters: 1
fields:
  Cryptix.CertiAkita.Shallow.ShellTicket.Rows.m : ℕ
  Cryptix.CertiAkita.Shallow.ShellTicket.Rows.h : ℕ
  Cryptix.CertiAkita.Shallow.ShellTicket.Rows.n : ℕ
  Cryptix.CertiAkita.Shallow.ShellTicket.Rows.r : ℕ
  Cryptix.CertiAkita.Shallow.ShellTicket.Rows.fit : self.m ≤ 2 ^ 64
  Cryptix.CertiAkita.Shallow.ShellTicket.Rows.positive : 0 < self.h
  Cryptix.CertiAkita.Shallow.ShellTicket.Rows.A : Cryptix.CertiAkita.RingMatrix Cryptix.CertiAkita.Fp128.q
      (self.h * u.d) self.r self.n
  Cryptix.CertiAkita.Shallow.ShellTicket.Rows.images : Vector
      (Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns u self.h self.r) self.m
constructor:
  Cryptix.CertiAkita.Shallow.ShellTicket.Rows.mk {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} (m h n r : ℕ)
    (fit : m ≤ 2 ^ 64) (positive : 0 < h) (A : Cryptix.CertiAkita.RingMatrix Cryptix.CertiAkita.Fp128.q (h * u.d) r n)
    (images : Vector (Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns u h r) m) : ShellTicket.Rows u
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.Rows

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.checks : (p : Plan) →
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
    (x : Lane p) → ShellTicket.Oracle p → (rows x.1).Value → Prop :=
fun p rows x G z =>
  let s := rows x.1;
  ↑x.2 < s.m ∧
    Cryptix.CertiAkita.Fp128.UnitShell.Recover.check (atSite p x.1) s.h s.A s.images
        (ShellTicket.window p G x.1 (ShellTicket.checks._proof_1 p rows x)) z =
      true
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.checks

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.checked : {B : Type} →
  (p : Plan) →
    (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
      (B → Lane p) →
        (B → ShellTicket.Oracle p → Prop) → ((x : Lane p) → B → (rows x.1).Value) → B → ShellTicket.Oracle p → Prop :=
fun {B} p rows choose P value b G => P b G ∧ ShellTicket.checks p rows (choose b) G (value (choose b) b)
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.checked

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.returns : (p : Plan) →
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
    ShellTicket.Table p →
      (x : Lane p) →
        Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiBlake2b.Digest64 → (rows x.1).Value → (rows x.1).Value → Prop :=
fun p rows H x d e a b =>
  let s := rows x.1;
  ∃ i,
    Fin.castLE (ShellTicket.checks._proof_1 p rows x) i = x.2 ∧
      ∃ y,
        Cryptix.CertiAkita.Fp128.UnitShell.Recover.extract? (atSite p x.1) s.h s.A s.images i
              (ShellTicket.window p (ShellTicket.refresh p H x d) x.1 (ShellTicket.checks._proof_1 p rows x))
              (ShellTicket.window p (ShellTicket.refresh p H x e) x.1 (ShellTicket.checks._proof_1 p rows x)) a b =
            some y ∧
          Cryptix.CertiAkita.Fp128.UnitShell.Recover.image s.A y = s.images.get i
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.returns

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.extracted : {B W : Type} →
  (p : Plan) →
    (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
      (B → Lane p) →
        (B → ShellTicket.Oracle p → Prop) →
          ((x : Lane p) → B → (rows x.1).Value) → [inst : Fintype W] → ShellTicket.Statistic p B W :=
fun {B W} p rows choose P value [Fintype W] H x U ψ =>
  have V := ShellTicket.pass p choose (ShellTicket.checked p rows choose P value) H x;
  DistinctProbe.both fun d e =>
    if
        Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p x.1) d =
          Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p x.1) e then
      0
    else
      ∑ a,
        ∑ b,
          if ShellTicket.returns p rows H x d e a b then ‖DistinctProbe.pair U V (fun x_1 => value x) d e ψ a b‖ ^ 2
          else 0
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.extracted

/--
info: @DistinctProbe.lower : ∀ {C K : Type} [inst : Fintype C] (key : C → K) {δ : ℝ},
  (∀ (c : C), (Cryptix.CertiFRI.Oracle.Program.avg fun d => if key c = key d then 1 else 0) ≤ δ) →
    ∀ {H : Type u_1} [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H] (P : C → H → H),
      (∀ (c : C) (x y : H), inner ℝ (P c x) (y - P c y) = 0) →
        ∀ [Nonempty C] (x : H) {r : ℝ},
          0 ≤ r →
            ∀ (t : ℝ),
              ((4 * r * t - r ^ 2 - 2 * r * δ) * Cryptix.CertiFRI.Oracle.Program.avg fun j => ‖P j x‖ ^ 2) -
                  2 * r * t ^ 2 * ‖x‖ ^ 2 ≤
                DistinctProbe.coherent key P x
-/
#guard_msgs (whitespace := lax) in
#check @DistinctProbe.lower

/--
info: @DistinctProbe.cube : ∀ {C K : Type} [inst : Fintype C] (key : C → K) {δ : ℝ},
  (∀ (c : C), (Cryptix.CertiFRI.Oracle.Program.avg fun d => if key c = key d then 1 else 0) ≤ δ) →
    ∀ {H : Type u_1} [inst_1 : NormedAddCommGroup H] [inst_2 : InnerProductSpace ℝ H] (P : C → H → H),
      (∀ (c : C) (x y : H), inner ℝ (P c x) (y - P c y) = 0) →
        ∀ [Nonempty C] (x : H),
          ‖x‖ ^ 2 = 1 →
            have p := Cryptix.CertiFRI.Oracle.Program.avg fun j => ‖P j x‖ ^ 2;
            δ ≤ p → p * (p - δ) ^ 2 ≤ DistinctProbe.coherent key P x
-/
#guard_msgs (whitespace := lax) in
#check @DistinctProbe.cube

/--
info: @DistinctProbe.pair_witness : ∀ {C S B R : Type} [inst : Fintype S] (U : Strategy S C B) (V : C → B → Prop)
  (answer : C → B → R) {c d : C} {a b : R} {x : State S},
  DistinctProbe.pair U V answer c d x a b ≠ 0 → (∃ z, V c z ∧ answer c z = a) ∧ ∃ w, V d w ∧ answer d w = b
-/
#guard_msgs (whitespace := lax) in
#check @DistinctProbe.pair_witness

/--
info: @DistinctProbe.select_sq : ∀ {C S B R : Type} [inst : Fintype S] (U : Strategy S C B) (V : C → B → Prop)
  (answer : C → B → R) [inst_1 : Fintype R] (c : C) (x : State S),
  ∑ a, ‖DistinctProbe.select U V answer c a x‖ ^ 2 = ‖U.accept V c x‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @DistinctProbe.select_sq

/--
info: @DistinctProbe.two_eq : ∀ {C S B R : Type} [inst : Fintype S] (U : Strategy S C B) (V : C → B → Prop)
  (answer : C → B → R) [inst_1 : Fintype R] (c d : C) (x : State S),
  DistinctProbe.two U V answer c d x = ∑ a, ‖U.accept V d (DistinctProbe.select U V answer c a x)‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @DistinctProbe.two_eq

/--
info: @DistinctProbe.comparison_le : ∀ {C S B R K : Type} [inst : Fintype S] (U : Strategy S C B) (V : C → B → Prop)
  (answer : C → B → R) [inst_1 : Fintype R] [inst_2 : Fintype C] (key : C → K) (expected : C → R) (x : State S),
  DistinctProbe.coherent key (U.accept fun e b => V e b ∧ answer e b = expected e) x ≤
    DistinctProbe.recorded U V answer key x
-/
#guard_msgs (whitespace := lax) in
#check @DistinctProbe.comparison_le

/--
info: @DistinctProbe.record_le : ∀ {C S B R K : Type} [inst : Fintype S] (U : Strategy S C B) (V : C → B → Prop)
  (answer : C → B → R) [inst_1 : Fintype R] [inst_2 : Fintype C] (key : C → K) (x : State S) [Nonempty C],
  0 ≤ DistinctProbe.recorded U V answer key x ∧ DistinctProbe.recorded U V answer key x ≤ ‖x‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @DistinctProbe.record_le

/--
info: ShellTicket.rare : ∀ (u : Cryptix.CertiAkita.Fp128.UnitShell.Profile) (c : Cryptix.CertiBlake2b.Digest64),
  (Cryptix.CertiFRI.Oracle.Program.avg fun d =>
      if Cryptix.CertiAkita.Fp128.UnitShell.slot u c = Cryptix.CertiAkita.Fp128.UnitShell.slot u d then 1 else 0) ≤
    ShellTicket.rate
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.rare

/--
info: @ShellTicket.shifted_cube : ∀ {B W : Type} [inst : Fintype W] (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (reward : ShellTicket.Statistic p B W),
  (∀ (H : ShellTicket.Table p) (x : Lane p) (U : Strategy (ShellTicket.Register p W) Cryptix.CertiBlake2b.Digest64 B)
      (ψ : State (ShellTicket.Register p W)), ‖ψ‖ ^ 2 = 1 → ShellTicket.twice p choose P H x U ψ ≤ reward H x U ψ) →
    have t := ShellTicket.mean p packet choose A Q (ShellTicket.shot p choose P);
    ShellTicket.rate ≤ t → t * (t - ShellTicket.rate) ^ 2 ≤ ShellTicket.mean p packet choose A Q reward
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.shifted_cube

/--
info: @ShellTicket.transfer : ∀ {B W : Type} [inst : Fintype W] (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (reward : ShellTicket.Statistic p B W),
  (∀ (H : ShellTicket.Table p) (x : Lane p) (U : Strategy (ShellTicket.Register p W) Cryptix.CertiBlake2b.Digest64 B)
      (ψ : State (ShellTicket.Register p W)), ‖ψ‖ ^ 2 = 1 → ShellTicket.twice p choose P H x U ψ ≤ reward H x U ψ) →
    have a := Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (ShellTicket.event p packet P);
    have cost := ShellTicket.mean p packet choose A Q reward;
    max 0 (a - ShellTicket.factor Q * ShellTicket.rate) ^ 3 ≤ ShellTicket.factor Q ^ 3 * cost
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.transfer

/--
info: ShellTicket.slot_budget : ∀ (Q : ℕ), ShellTicket.factor Q * ShellTicket.rate ≤ 1 / 128 * (↑(Q + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.slot_budget

/--
info: @ShellTicket.answers_bound : ∀ {B W : Type} [inst : Fintype W] (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) {R : Lane p → Type} [inst_1 : (v : Lane p) → Fintype (R v)] (out : (v : Lane p) → B → R v),
  have a := Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (ShellTicket.event p packet P);
  have recovered := ShellTicket.mean p packet choose A Q (ShellTicket.answers p choose P out);
  have readout := ShellTicket.mean p packet choose A Q (ShellTicket.disturbance p choose P out);
  max 0 (a - ShellTicket.factor Q * ShellTicket.rate) ^ 3 ≤ ShellTicket.factor Q ^ 3 * (recovered + readout)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.answers_bound

/--
info: @ShellTicket.comparison_bound : ∀ {B W : Type} [inst : Fintype W] (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) {R : Lane p → Type} [inst_1 : (v : Lane p) → Fintype (R v)] (out : (v : Lane p) → B → R v)
  (source : (v : Lane p) → ShellTicket.Oracle p → R v),
  have a := Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (ShellTicket.event p packet P);
  have e :=
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
      (ShellTicket.event p packet (ShellTicket.differs p choose P out source));
  have recovered := ShellTicket.mean p packet choose A Q (ShellTicket.answers p choose P out);
  max 0 (a - e - ShellTicket.factor Q * ShellTicket.rate) ^ 3 ≤ ShellTicket.factor Q ^ 3 * recovered
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.comparison_bound

/--
info: ShellTicket.returned : ∀ (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (H : ShellTicket.Table p)
  (x : Lane p) (d e : Cryptix.CertiBlake2b.Digest64) (a b : (rows x.1).Value),
  Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p x.1) d ≠ Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p x.1) e →
    ShellTicket.checks p rows x (ShellTicket.refresh p H x d) a →
      ShellTicket.checks p rows x (ShellTicket.refresh p H x e) b → ShellTicket.returns p rows H x d e a b
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.returned

/--
info: @ShellTicket.extracted_eq : ∀ {B W : Type} (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v))
  (choose : B → Lane p) (P : B → ShellTicket.Oracle p → Prop) (value : (x : Lane p) → B → (rows x.1).Value)
  [inst : Fintype W],
  ShellTicket.extracted p rows choose P value =
    ShellTicket.answers p choose (ShellTicket.checked p rows choose P value) value
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.extracted_eq

/--
info: @ShellTicket.fs_to_block : ∀ {B W : Type} (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v))
  (choose : B → Lane p) (P : B → ShellTicket.Oracle p → Prop) (value : (x : Lane p) → B → (rows x.1).Value)
  [inst : Fintype W] (packet : W → B) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ),
  have V := ShellTicket.checked p rows choose P value;
  have a := Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (ShellTicket.event p packet V);
  have extractedBlock := ShellTicket.mean p packet choose A Q (ShellTicket.extracted p rows choose P value);
  have readout := ShellTicket.mean p packet choose A Q (ShellTicket.disturbance p choose V value);
  max 0 (a - ShellTicket.factor Q * ShellTicket.rate) ^ 3 ≤ ShellTicket.factor Q ^ 3 * (extractedBlock + readout)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.fs_to_block

/--
info: @ShellTicket.fs_to_block_comparison : ∀ {B W : Type} (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v))
  (choose : B → Lane p) (P : B → ShellTicket.Oracle p → Prop) (value : (x : Lane p) → B → (rows x.1).Value)
  [inst : Fintype W] (packet : W → B) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (source : (v : Lane p) → ShellTicket.Oracle p → (rows v.1).Value),
  have V := ShellTicket.checked p rows choose P value;
  have a := Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (ShellTicket.event p packet V);
  have bad := ShellTicket.event p packet (ShellTicket.differs p choose V value source);
  have extractedBlock := ShellTicket.mean p packet choose A Q (ShellTicket.extracted p rows choose P value);
  max 0
        (a - Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q bad -
          ShellTicket.factor Q * ShellTicket.rate) ^
      3 ≤
    ShellTicket.factor Q ^ 3 * extractedBlock
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.fs_to_block_comparison

/--
info: 'Cryptix.CertiAkita.Quantum.DistinctProbe.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DistinctProbe.lower

/--
info: 'Cryptix.CertiAkita.Quantum.DistinctProbe.cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DistinctProbe.cube

/--
info: 'Cryptix.CertiAkita.Quantum.DistinctProbe.pair_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DistinctProbe.pair_witness

/--
info: 'Cryptix.CertiAkita.Quantum.DistinctProbe.select_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DistinctProbe.select_sq

/--
info: 'Cryptix.CertiAkita.Quantum.DistinctProbe.two_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DistinctProbe.two_eq

/--
info: 'Cryptix.CertiAkita.Quantum.DistinctProbe.comparison_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DistinctProbe.comparison_le

/--
info: 'Cryptix.CertiAkita.Quantum.DistinctProbe.record_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DistinctProbe.record_le

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.rare' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.rare

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.shifted_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.shifted_cube

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.transfer

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.slot_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.slot_budget

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.answers_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.answers_bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.comparison_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.comparison_bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.returned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.returned

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.extracted_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.extracted_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.fs_to_block' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.fs_to_block

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.fs_to_block_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.fs_to_block_comparison
