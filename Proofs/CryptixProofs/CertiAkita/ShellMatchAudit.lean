import CryptixProofs.CertiAkita.ShellMatch

/-!
# Statement locks for measured shell extraction without supplied blocks
-/

open Cryptix.CertiAkita.Quantum Cryptix.CertiAkita.Shallow

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.top : {R : Type} → [Fintype R] → [Nonempty R] → (R → ℝ) → R :=
fun {R} [Fintype R] [Nonempty R] u => Classical.choose (DistinctProbe.top._proof_1 u)
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.top

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.conflict : {R : Type} → [Fintype R] → (R → ℝ) → ℝ :=
fun {R} [Fintype R] u => ∑ a, ∑ b, if a = b then 0 else u a * u b
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.conflict

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.law : {R C B S : Type} →
  [inst : Fintype S] → Strategy S C B → (C → B → Prop) → (B → R) → State S → C → R → ℝ :=
fun {R C B S} [Fintype S] U V out ψ c a => ‖DistinctProbe.select U V (fun x => out) c a ψ‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.law

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.mode : {R : Type} →
  [Fintype R] →
    [Nonempty R] → {C B S : Type} → [inst : Fintype S] → Strategy S C B → (C → B → Prop) → (B → R) → State S → C → R :=
fun {R} [Fintype R] [Nonempty R] {C B S} [Fintype S] U V out ψ c => DistinctProbe.top (DistinctProbe.law U V out ψ c)
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.mode

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.clipped : {R : Type} →
  [Fintype R] →
    [Nonempty R] →
      {C B S : Type} → [inst : Fintype S] → Strategy S C B → (C → B → Prop) → (B → R) → State S → C → B → Prop :=
fun {R} [Fintype R] [Nonempty R] {C B S} [Fintype S] U V out ψ c b => V c b ∧ out b = DistinctProbe.mode U V out ψ c
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.clipped

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.peak : {R : Type} →
  [Fintype R] →
    [Nonempty R] →
      {C B S : Type} → [Fintype C] → [inst : Fintype S] → Strategy S C B → (C → B → Prop) → (B → R) → State S → ℝ :=
fun {R} [Fintype R] [Nonempty R] {C B S} [Fintype C] [Fintype S] U V out ψ =>
  Cryptix.CertiFRI.Oracle.Program.avg fun c => ‖U.accept (DistinctProbe.clipped U V out ψ) c ψ‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.peak

/--
info: def Cryptix.CertiAkita.Quantum.DistinctProbe.different : {R : Type} →
  [Fintype R] →
    {C B S : Type} → [Fintype C] → [inst : Fintype S] → Strategy S C B → (C → B → Prop) → (B → R) → State S → ℝ :=
fun {R} [Fintype R] {C B S} [Fintype C] [Fintype S] U V out ψ =>
  Cryptix.CertiFRI.Oracle.Program.avg fun c => DistinctProbe.conflict (DistinctProbe.law U V out ψ c)
-/
#guard_msgs (whitespace := lax) in
#print DistinctProbe.different

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.opposing : {B W : Type} →
  [inst : Fintype W] →
    (p : Plan) →
      (B → Lane p) →
        (B → ShellTicket.Oracle p → Prop) →
          {R : Lane p → Type} →
            [(x : Lane p) → Fintype (R x)] → ((x : Lane p) → B → R x) → ShellTicket.Statistic p B W :=
fun {B W} [Fintype W] p choose P {R} [(x : Lane p) → Fintype (R x)] out H x U ψ =>
  DistinctProbe.different U (ShellTicket.pass p choose P H x) (out x) ψ
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.opposing

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.largest : {B W : Type} →
  [inst : Fintype W] →
    (p : Plan) →
      (B → Lane p) →
        (B → ShellTicket.Oracle p → Prop) →
          {R : Lane p → Type} →
            [(x : Lane p) → Fintype (R x)] →
              ((x : Lane p) → B → R x) → [∀ (x : Lane p), Nonempty (R x)] → ShellTicket.Statistic p B W :=
fun {B W} [Fintype W] p choose P {R} [(x : Lane p) → Fintype (R x)] out [∀ (x : Lane p), Nonempty (R x)] H x U ψ =>
  DistinctProbe.peak U (ShellTicket.pass p choose P H x) (out x) ψ
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.largest

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.responseMass : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      {R : Lane p → Type} →
        (W → B) →
          (B → Lane p) →
            (B → ScalarProgram p Bool) →
              ((x : Lane p) → B → R x) →
                Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
                  (Q : ℕ) →
                    ℕ →
                      ShellTicket.Table p →
                        Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                          (x : Lane p) → Cryptix.CertiBlake2b.Digest64 → R x → ℝ :=
fun {p} {B W} [Fintype W] {R} packet choose test value A Q Nv H j x d a =>
  ‖ShellCost.Script.eval H (ShellCost.single packet choose test value A Q Nv j x d a)
        (Cryptix.CertiAkita.Qrom.Reprogram.euclidean A.init)‖ ^
    2
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.responseMass

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.repeated : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      {R : Lane p → Type} →
        (W → B) →
          (B → Lane p) →
            (B → ScalarProgram p Bool) →
              ((x : Lane p) → B → R x) →
                Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
                  (Q : ℕ) →
                    ℕ →
                      ShellTicket.Table p →
                        Cryptix.CertiAkita.Qrom.Reprogram.Slot Q → Lane p → [(x : Lane p) → Fintype (R x)] → ℝ :=
fun {p} {B W} [Fintype W] {R} packet choose test value A Q Nv H j x [(x : Lane p) → Fintype (R x)] =>
  Cryptix.CertiFRI.Oracle.Program.avg fun d =>
    DistinctProbe.conflict (ShellCost.responseMass packet choose test value A Q Nv H j x d)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.repeated

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.matched : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      {R : Lane p → Type} →
        (W → B) →
          (B → Lane p) →
            (B → ScalarProgram p Bool) →
              ((x : Lane p) → B → R x) →
                Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
                  ℕ → ℕ → [(x : Lane p) → Fintype (R x)] → ℝ :=
fun {p} {B W} [Fintype W] {R} packet choose test value A Q Nv [(x : Lane p) → Fintype (R x)] =>
  Cryptix.CertiFRI.Oracle.Program.avg fun G =>
    Cryptix.CertiFRI.Oracle.Program.avg fun k => ∑ v, ShellCost.repeated packet choose test value A Q Nv G k v
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.matched

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.light : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (W → B) →
        (B → Lane p) →
          (B → ScalarProgram p Bool) →
            Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W → ℕ → ℝ → ℝ :=
fun {p} {B W} [Fintype W] packet choose test A Q τ =>
  Cryptix.CertiFRI.Oracle.Program.avg fun G =>
    Cryptix.CertiFRI.Oracle.Program.avg fun k =>
      ∑ v,
        have w := ShellTicket.weight p packet choose A Q G k v;
        if w < τ then
          w *
            ShellTicket.shot p choose (ShellCost.predicate test) G v (ShellTicket.continuation p packet A Q G k v)
              (ShellTicket.start p packet choose A Q G k v)
        else 0
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.light

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.restricted : {B : Type} →
  (p : Plan) →
    (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
      (Site p → ℕ) →
        (B → Lane p) →
          (B → ScalarProgram p Bool) → ((x : Lane p) → B → (rows x.1).Value) → B → ShellTicket.Oracle p → Prop :=
fun {B} p rows limits choose extra value =>
  ShellTicket.checked p rows choose
    (fun b G =>
      ShellCost.predicate extra b G ∧
        Cryptix.CertiAkita.Fp128.UnitShell.Bind.fits (limits (choose b).1) (value (choose b) b) = true)
    value
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.restricted

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.validates : (p : Plan) →
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
    (Site p → ℕ) → (x : Lane p) → (rows x.1).Value → (rows x.1).Value → Bool :=
fun p rows limits x a b =>
  Cryptix.CertiAkita.Fp128.UnitShell.Bind.validate (rows x.1).A (2 * limits x.1)
    (Cryptix.CertiAkita.Fp128.UnitShell.Bind.difference a b)
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.validates

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.evidence : {B W : Type} →
  [inst : Fintype W] →
    (p : Plan) →
      (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
        (Site p → ℕ) →
          (B → Lane p) →
            (B → ScalarProgram p Bool) →
              ((x : Lane p) → B → (rows x.1).Value) →
                (W → B) → Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W → ℕ → ℕ → ℝ :=
fun {B W} [Fintype W] p rows limits choose extra value packet A Q Nv =>
  have test := ShellCost.rowCheck p rows limits choose extra value;
  Cryptix.CertiFRI.Oracle.Program.avg fun H =>
    Cryptix.CertiFRI.Oracle.Program.avg fun j =>
      ∑ x,
        Cryptix.CertiFRI.Oracle.Program.avg fun d =>
          have f := ShellCost.responseMass packet choose test value A Q Nv H j x d;
          ∑ a, ∑ b, if ShellCost.validates p rows limits x a b = true then f a * f b else 0
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.evidence

/--
info: def Cryptix.CertiAkita.Shallow.ShellCost.trials : {B W : Type} →
  [inst : Fintype W] →
    (p : Plan) →
      (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) →
        (Site p → ℕ) →
          (B → Lane p) →
            (B → ScalarProgram p Bool) →
              ((x : Lane p) → B → (rows x.1).Value) →
                (W → B) → Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W → ℕ → ℕ → Bool → ℝ :=
fun {B W} [Fintype W] p rows limits choose extra value packet A Q Nv restore =>
  ShellCost.success packet choose (ShellCost.rowCheck p rows limits choose extra value) value A Q Nv restore
-/
#guard_msgs (whitespace := lax) in
#print ShellCost.trials

/--
info: @DistinctProbe.conflict_sq : ∀ {R : Type} [inst : Fintype R] [inst_1 : Nonempty R] (u : R → ℝ),
  (∀ (a : R), 0 ≤ u a) → (∑ a, u a - u (DistinctProbe.top u)) ^ 2 ≤ DistinctProbe.conflict u
-/
#guard_msgs (whitespace := lax) in
#check @DistinctProbe.conflict_sq

/--
info: @DistinctProbe.loss_sq : ∀ {R : Type} [inst : Fintype R] [inst_1 : Nonempty R] {C B S : Type} [inst_2 : Fintype C]
  [Nonempty C] [inst_4 : Fintype S] (U : Strategy S C B) (V : C → B → Prop) (out : B → R) (ψ : State S),
  ((Cryptix.CertiFRI.Oracle.Program.avg fun c => ‖U.accept V c ψ‖ ^ 2) - DistinctProbe.peak U V out ψ) ^ 2 ≤
    DistinctProbe.different U V out ψ
-/
#guard_msgs (whitespace := lax) in
#check @DistinctProbe.loss_sq

/--
info: @ShellTicket.loss_reserve : ∀ {B W : Type} [inst : Fintype W] (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) {R : Lane p → Type} [inst_1 : (x : Lane p) → Fintype (R x)] (out : (x : Lane p) → B → R x)
  [inst_2 : ∀ (x : Lane p), Nonempty (R x)],
  have total := ShellTicket.mean p packet choose A Q (ShellTicket.shot p choose P);
  have high := ShellTicket.mean p packet choose A Q (ShellTicket.largest p choose P out);
  (total - high) ^ 2 ≤ ShellTicket.mean p packet choose A Q (ShellTicket.opposing p choose P out)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.loss_reserve

/--
info: @ShellTicket.largest_lower : ∀ {B W : Type} [inst : Fintype W] (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) {R : Lane p → Type} [inst_1 : (x : Lane p) → Fintype (R x)] (out : (x : Lane p) → B → R x)
  [inst_2 : ∀ (x : Lane p), Nonempty (R x)] {r : ℝ},
  0 ≤ r →
    ∀ (t : ℝ),
      (4 * r * t - r ^ 2 - 2 * r * ShellTicket.rate) *
            ShellTicket.mean p packet choose A Q (ShellTicket.largest p choose P out) -
          2 * r * t ^ 2 ≤
        ShellTicket.mean p packet choose A Q (ShellTicket.answers p choose P out)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.largest_lower

/--
info: @ShellTicket.mode_bound : ∀ {B W : Type} [inst : Fintype W] (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) {R : Lane p → Type} [inst_1 : (x : Lane p) → Fintype (R x)] (out : (x : Lane p) → B → R x)
  [∀ (x : Lane p), Nonempty (R x)] {η g : ℝ},
  0 ≤ η →
    0 ≤ g →
      ShellTicket.mean p packet choose A Q (ShellTicket.opposing p choose P out) ≤ η ^ 2 →
        ShellTicket.mean p packet choose A Q (ShellTicket.answers p choose P out) ≤ g ^ 3 →
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (ShellTicket.event p packet P) ≤
            ShellTicket.factor Q * (ShellTicket.rate + g + η)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.mode_bound

/--
info: @ShellCost.repeated_eq : ∀ {p : Plan} {B W : Type} [inst : Fintype W] {R : Lane p → Type} (packet : W → B)
  (choose : B → Lane p) (test : B → ScalarProgram p Bool) (value : (x : Lane p) → B → R x)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ) (H : ShellTicket.Table p)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) [inst_1 : (x : Lane p) → Fintype (R x)],
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ShellCost.repeated packet choose test value A Q Nv H j x =
      ShellTicket.weight p packet choose A Q H j x ^ 2 *
        ShellTicket.opposing p choose (ShellCost.predicate test) value H x (ShellTicket.continuation p packet A Q H j x)
          (ShellTicket.start p packet choose A Q H j x)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.repeated_eq

/--
info: @ShellCost.charged : ∀ {p : Plan} {B W : Type} [inst : Fintype W] {R : Lane p → Type} (packet : W → B)
  (choose : B → Lane p) (test : B → ScalarProgram p Bool) (value : (x : Lane p) → B → R x)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  [inst_1 : (x : Lane p) → Fintype (R x)],
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ {τ : ℝ},
      0 ≤ τ →
        τ * ShellTicket.mean p packet choose A Q (ShellTicket.opposing p choose (ShellCost.predicate test) value) ≤
          τ * ShellCost.light packet choose test A Q τ + ShellCost.matched packet choose test value A Q Nv
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.charged

/--
info: @ShellCost.repeat_bound : ∀ {p : Plan} {B W : Type} [inst : Fintype W] {R : Lane p → Type} (packet : W → B)
  (choose : B → Lane p) (test : B → ScalarProgram p Bool) (value : (x : Lane p) → B → R x)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  [inst_1 : (x : Lane p) → Fintype (R x)] [∀ (x : Lane p), Nonempty (R x)],
  (∀ (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (test b) Nv) →
    ∀ {τ η g : ℝ},
      0 < τ →
        0 ≤ η →
          0 ≤ g →
            τ * ShellCost.light packet choose test A Q τ + ShellCost.matched packet choose test value A Q Nv ≤
                τ * η ^ 2 →
              ShellTicket.mean p packet choose A Q (ShellTicket.answers p choose (ShellCost.predicate test) value) ≤
                  g ^ 3 →
                Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                    (ShellTicket.event p packet (ShellCost.predicate test)) ≤
                  ShellTicket.factor Q * (ShellTicket.rate + g + η)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.repeat_bound

/--
info: @ShellCost.restricted_eq : ∀ {B : Type} (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v))
  (limits : Site p → ℕ) (choose : B → Lane p) (extra : B → ScalarProgram p Bool)
  (value : (x : Lane p) → B → (rows x.1).Value),
  ShellCost.predicate (ShellCost.rowCheck p rows limits choose extra value) =
    ShellCost.restricted p rows limits choose extra value
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.restricted_eq

/--
info: @ShellCost.from_mass : ∀ {B W : Type} [inst : Fintype W] (p : Plan)
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (limits : Site p → ℕ) (choose : B → Lane p)
  (extra : B → ScalarProgram p Bool) (value : (x : Lane p) → B → (rows x.1).Value) (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ) (H : ShellTicket.Table p)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64)
  (a : (rows x.1).Value),
  (∀ (z : B),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (ShellCost.rowCheck p rows limits choose extra value z) Nv) →
    ShellCost.responseMass packet choose (ShellCost.rowCheck p rows limits choose extra value) value A Q Nv H j x d a ≠
        0 →
      let s := rows x.1;
      Cryptix.CertiAkita.Fp128.UnitShell.Bind.boundedCheck (atSite p x.1) s.h (limits x.1) s.A s.images
          (ShellTicket.window p (ShellTicket.refresh p H x d) x.1 s.fit) a =
        true
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.from_mass

/--
info: @ShellCost.retained : ∀ {B W : Type} [inst : Fintype W] (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v))
  (limits : Site p → ℕ) (choose : B → Lane p) (extra : B → ScalarProgram p Bool)
  (value : (x : Lane p) → B → (rows x.1).Value) (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ) (H : ShellTicket.Table p)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64)
  (a b : (rows x.1).Value),
  (∀ (z : B),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (ShellCost.rowCheck p rows limits choose extra value z) Nv) →
    have test := ShellCost.rowCheck p rows limits choose extra value;
    have f := ShellCost.responseMass packet choose test value A Q Nv H j x d;
    (if ShellCost.validates p rows limits x a b = true then f a * f b else 0) = if a = b then 0 else f a * f b
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.retained

/--
info: @ShellCost.evidence_eq : ∀ {B W : Type} [inst : Fintype W] (p : Plan)
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (limits : Site p → ℕ) (choose : B → Lane p)
  (extra : B → ScalarProgram p Bool) (value : (x : Lane p) → B → (rows x.1).Value) (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ),
  (∀ (z : B),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (ShellCost.rowCheck p rows limits choose extra value z) Nv) →
    ShellCost.evidence p rows limits choose extra value packet A Q Nv =
      ShellCost.matched packet choose (ShellCost.rowCheck p rows limits choose extra value) value A Q Nv
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.evidence_eq

/--
info: @ShellCost.trials_eq : ∀ {B W : Type} [inst : Fintype W] (p : Plan)
  (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (limits : Site p → ℕ) (choose : B → Lane p)
  (extra : B → ScalarProgram p Bool) (value : (x : Lane p) → B → (rows x.1).Value) (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ),
  (∀ (z : B),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (ShellCost.rowCheck p rows limits choose extra value z) Nv) →
    ∀ (restore : Bool),
      ShellCost.trials p rows limits choose extra value packet A Q Nv restore =
        ShellTicket.mean p packet choose A Q
          (ShellTicket.extracted p rows choose
            (fun b G =>
              ShellCost.predicate extra b G ∧
                Cryptix.CertiAkita.Fp128.UnitShell.Bind.fits (limits (choose b).1) (value (choose b) b) = true)
            value)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.trials_eq

/--
info: @ShellCost.unknown : ∀ {B W : Type} [inst : Fintype W] (p : Plan) (rows : (v : Site p) → ShellTicket.Rows (atSite p v))
  (limits : Site p → ℕ) (choose : B → Lane p) (extra : B → ScalarProgram p Bool)
  (value : (x : Lane p) → B → (rows x.1).Value) (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ),
  (∀ (z : B),
      Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (ShellCost.rowCheck p rows limits choose extra value z) Nv) →
    ∀ (restore : Bool) {τ η g : ℝ},
      0 < τ →
        0 ≤ η →
          0 ≤ g →
            τ * ShellCost.light packet choose (ShellCost.rowCheck p rows limits choose extra value) A Q τ +
                  ShellCost.evidence p rows limits choose extra value packet A Q Nv ≤
                τ * η ^ 2 →
              ShellCost.trials p rows limits choose extra value packet A Q Nv restore ≤ g ^ 3 →
                Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
                    (ShellTicket.event p packet
                      (ShellCost.predicate (ShellCost.rowCheck p rows limits choose extra value))) ≤
                  ShellTicket.factor Q * (ShellTicket.rate + g + η)
-/
#guard_msgs (whitespace := lax) in
#check @ShellCost.unknown

/--
info: 'Cryptix.CertiAkita.Quantum.DistinctProbe.conflict_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DistinctProbe.conflict_sq

/--
info: 'Cryptix.CertiAkita.Quantum.DistinctProbe.loss_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DistinctProbe.loss_sq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.loss_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.loss_reserve

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.largest_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.largest_lower

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.mode_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.mode_bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.repeated_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.repeated_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.charged' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.charged

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.repeat_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.repeat_bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.restricted_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.restricted_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.from_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.from_mass

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.retained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.retained

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.evidence_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.evidence_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.trials_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.trials_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellCost.unknown' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellCost.unknown
