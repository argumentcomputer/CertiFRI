import CryptixProofs.CertiAkita.ShellBudget

/-!
# Locks for the public-reference shell experiment and joint alternative
-/

open Cryptix.CertiAkita.Shallow.ShellTicket

set_option pp.proofs true
set_option exponentiation.threshold 1024

/--
info: structure Cryptix.CertiAkita.Shallow.ShellTicket.Supply {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} (s : Rows u) :
  Type
number of parameters: 2
fields:
  Cryptix.CertiAkita.Shallow.ShellTicket.Supply.radius : ℕ
  Cryptix.CertiAkita.Shallow.ShellTicket.Supply.room : 2 * self.radius < Cryptix.CertiAkita.Fp128.q
  Cryptix.CertiAkita.Shallow.ShellTicket.Supply.xs : Vector s.Value s.m
  Cryptix.CertiAkita.Shallow.ShellTicket.Supply.small : ∀ (i : Fin s.m),
      Cryptix.CertiAkita.Fp128.UnitShell.Bind.Digits self.radius (self.xs.get i)
  Cryptix.CertiAkita.Shallow.ShellTicket.Supply.pin : Cryptix.CertiAkita.Fp128.UnitShell.Recover.publicImages s.A
        self.xs =
      s.images
constructor:
  Cryptix.CertiAkita.Shallow.ShellTicket.Supply.mk {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} {s : Rows u}
    (radius : ℕ) (room : 2 * radius < Cryptix.CertiAkita.Fp128.q) (xs : Vector s.Value s.m)
    (small : ∀ (i : Fin s.m), Cryptix.CertiAkita.Fp128.UnitShell.Bind.Digits radius (xs.get i))
    (pin : Cryptix.CertiAkita.Fp128.UnitShell.Recover.publicImages s.A xs = s.images) : Supply s
-/
#guard_msgs (whitespace := lax) in
#print Supply

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.Supply.limit : {u : Cryptix.CertiAkita.Fp128.UnitShell.Profile} →
  {s : Rows u} → Supply s → ℕ :=
fun {u} {s} z => Cryptix.CertiAkita.Fp128.UnitShell.Bind.foldHeight u s.m z.radius
-/
#guard_msgs (whitespace := lax) in
#print Supply.limit

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.readAll : {α : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    {m : ℕ} →
      (Fin m → Cryptix.CertiAkita.Shallow.Key p) →
        ((Fin m → Cryptix.CertiBlake2b.Digest64) → α) → Cryptix.CertiAkita.Shallow.ScalarProgram p α :=
fun {α} p x x_1 x_2 =>
  Nat.brecOn (motive := fun x =>
    (Fin x → Cryptix.CertiAkita.Shallow.Key p) →
      ((Fin x → Cryptix.CertiBlake2b.Digest64) → α) → Cryptix.CertiAkita.Shallow.ScalarProgram p α)
    x (readAll._f p) x_1 x_2
-/
#guard_msgs (whitespace := lax) in
#print readAll

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.reference : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v)) →
    ((v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) →
      (x : Cryptix.CertiAkita.Shallow.Lane p) →
        Oracle p →
          Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns (Cryptix.CertiAkita.Shallow.atSite p x.1) (rows x.1).h
            (rows x.1).n :=
fun p rows src x G =>
  let s := rows x.1;
  Cryptix.CertiAkita.Fp128.UnitShell.Recover.fold (Cryptix.CertiAkita.Shallow.atSite p x.1) s.h
    (window p G x.1 (reference._proof_1 p rows x)) (src x.1).xs
-/
#guard_msgs (whitespace := lax) in
#print reference

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.cap : {B : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v)) →
      ((v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) →
        (B → Cryptix.CertiAkita.Shallow.Lane p) →
          (B → Oracle p → Prop) →
            ((x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) → B → Oracle p → Prop :=
fun {B} p rows src choose P value b G =>
  P b G ∧ Cryptix.CertiAkita.Fp128.UnitShell.Bind.fits (src (choose b).1).limit (value (choose b) b) = true
-/
#guard_msgs (whitespace := lax) in
#print cap

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.bounded : {B : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v)) →
      ((v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) →
        (B → Cryptix.CertiAkita.Shallow.Lane p) →
          (B → Oracle p → Prop) →
            ((x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) → B → Oracle p → Prop :=
fun {B} p rows src choose P value => checked p rows choose (cap p rows src choose P value) value
-/
#guard_msgs (whitespace := lax) in
#print bounded

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.witness : {B : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v)) →
      ((v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) →
        (B → Cryptix.CertiAkita.Shallow.Lane p) →
          ((x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) →
            B → Cryptix.CertiAkita.Shallow.ScalarProgram p Bool :=
fun {B} p rows src choose value b =>
  let x := choose b;
  let s := rows x.1;
  have z := src x.1;
  readAll p (fun j => (Cryptix.CertiAkita.Shallow.address p) (lane p x.1 (witness._proof_1 p rows choose b) j))
    fun ds =>
    Cryptix.CertiAkita.Fp128.UnitShell.Bind.validate s.A (2 * z.limit)
      (Cryptix.CertiAkita.Fp128.UnitShell.Bind.difference (value x b)
        (Cryptix.CertiAkita.Fp128.UnitShell.Recover.fold (Cryptix.CertiAkita.Shallow.atSite p x.1) s.h (Vector.ofFn ds)
          z.xs))
-/
#guard_msgs (whitespace := lax) in
#print witness

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.matrix : {B W : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v)) →
      ((v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) →
        (B → Cryptix.CertiAkita.Shallow.Lane p) →
          ((x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) → (W → B) → W → Table p → Prop :=
fun {B W} p rows src choose value packet w H =>
  Cryptix.CertiFRI.Oracle.OracleComp.run (keys p H) (witness p rows src choose value (packet w)) = true
-/
#guard_msgs (whitespace := lax) in
#print matrix

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.correct : (p : Cryptix.CertiAkita.Shallow.Plan) →
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v)) →
    ((v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) →
      Table p →
        (x : Cryptix.CertiAkita.Shallow.Lane p) →
          Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiBlake2b.Digest64 → (rows x.1).Value → (rows x.1).Value → Prop :=
fun p rows src H x d e a b =>
  let s := rows x.1;
  ∃ i,
    Fin.castLE (correct._proof_1 p rows x) i = x.2 ∧
      Cryptix.CertiAkita.Fp128.UnitShell.Recover.extract? (Cryptix.CertiAkita.Shallow.atSite p x.1) s.h s.A s.images i
          (window p (refresh p H x d) x.1 (correct._proof_1 p rows x))
          (window p (refresh p H x e) x.1 (correct._proof_1 p rows x)) a b =
        some ((src x.1).xs.get i)
-/
#guard_msgs (whitespace := lax) in
#print correct

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.exactBlock : {B W : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v)) →
      ((v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) →
        (B → Cryptix.CertiAkita.Shallow.Lane p) →
          (B → Oracle p → Prop) →
            ((x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) → [inst : Fintype W] → Statistic p B W :=
fun {B W} p rows src choose P value [Fintype W] H x U ψ =>
  have V := Cryptix.CertiAkita.Shallow.ShellTicket.pass p choose (bounded p rows src choose P value) H x;
  Cryptix.CertiAkita.Quantum.DistinctProbe.both fun d e =>
    if
        Cryptix.CertiAkita.Fp128.UnitShell.slot (Cryptix.CertiAkita.Shallow.atSite p x.1) d =
          Cryptix.CertiAkita.Fp128.UnitShell.slot (Cryptix.CertiAkita.Shallow.atSite p x.1) e then
      0
    else
      ∑ a,
        ∑ b,
          if correct p rows src H x d e a b then
            ‖Cryptix.CertiAkita.Quantum.DistinctProbe.pair U V (fun x_1 => value x) d e ψ a b‖ ^ 2
          else 0
-/
#guard_msgs (whitespace := lax) in
#print exactBlock

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.joint : {α B W : Type} →
  (p : Cryptix.CertiAkita.Shallow.Plan) →
    (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v)) →
      ((v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) →
        (B → Cryptix.CertiAkita.Shallow.Lane p) →
          (B → Oracle p → Prop) →
            ((x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) →
              (W → B) →
                ((x : Cryptix.CertiAkita.Shallow.Site p) →
                    Cryptix.CertiAkita.Shallow.Comparison (Cryptix.CertiAkita.Shallow.atSite p x)) →
                  (W → Cryptix.CertiAkita.Shallow.ScalarProgram p α) → W → Table p → Prop :=
fun {α B W} p rows src choose P value packet cmp verifier w H =>
  Cryptix.CertiAkita.Shallow.hitRow p cmp verifier w H ∨ event p packet (bounded p rows src choose P value) w H
-/
#guard_msgs (whitespace := lax) in
#print joint

/--
info: @readAll_run : ∀ {α : Type} (p : Cryptix.CertiAkita.Shallow.Plan) (G : Oracle p) {m : ℕ}
  (label : Fin m → Cryptix.CertiAkita.Shallow.Key p) (finish : (Fin m → Cryptix.CertiBlake2b.Digest64) → α),
  Cryptix.CertiFRI.Oracle.OracleComp.run G (readAll p label finish) = finish fun i => G (label i)
-/
#guard_msgs (whitespace := lax) in
#check @readAll_run

/--
info: @readAll_cost : ∀ {α : Type} (p : Cryptix.CertiAkita.Shallow.Plan) {m : ℕ}
  (label : Fin m → Cryptix.CertiAkita.Shallow.Key p) (finish : (Fin m → Cryptix.CertiBlake2b.Digest64) → α),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (readAll p label finish) m
-/
#guard_msgs (whitespace := lax) in
#check @readAll_cost

/--
info: @witness_run : ∀ {B : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (choose : B → Cryptix.CertiAkita.Shallow.Lane p)
  (value : (x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) (b : B) (G : Oracle p),
  have x := choose b;
  Cryptix.CertiFRI.Oracle.OracleComp.run G (witness p rows src choose value b) =
    Cryptix.CertiAkita.Fp128.UnitShell.Bind.validate (rows x.1).A (2 * (src x.1).limit)
      (Cryptix.CertiAkita.Fp128.UnitShell.Bind.difference (value x b) (reference p rows src x G))
-/
#guard_msgs (whitespace := lax) in
#check @witness_run

/--
info: @witness_cost : ∀ {B : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (choose : B → Cryptix.CertiAkita.Shallow.Lane p)
  (value : (x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) (b : B),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (witness p rows src choose value b) (rows (choose b).1).m
-/
#guard_msgs (whitespace := lax) in
#check @witness_cost

/--
info: honest_check : ∀ (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (x : Cryptix.CertiAkita.Shallow.Lane p)
  (G : Oracle p),
  let s := rows x.1;
  Cryptix.CertiAkita.Fp128.UnitShell.Bind.boundedCheck (Cryptix.CertiAkita.Shallow.atSite p x.1) s.h (src x.1).limit s.A
      s.images (window p G x.1 s.fit) (reference p rows src x G) =
    true
-/
#guard_msgs (whitespace := lax) in
#check @honest_check

/--
info: @mismatch : ∀ {B : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (choose : B → Cryptix.CertiAkita.Shallow.Lane p)
  (P : B → Oracle p → Prop) (value : (x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) (b : B)
  (G : Oracle p),
  differs p choose (bounded p rows src choose P value) value (reference p rows src) b G →
    Cryptix.CertiFRI.Oracle.OracleComp.run G (witness p rows src choose value b) = true
-/
#guard_msgs (whitespace := lax) in
#check @mismatch

/--
info: @mismatch_bound : ∀ {B W : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (choose : B → Cryptix.CertiAkita.Shallow.Lane p)
  (P : B → Oracle p → Prop) (value : (x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) [inst : Fintype W]
  (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Shallow.Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  have V := bounded p rows src choose P value;
  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
      (event p packet (differs p choose V value (reference p rows src))) ≤
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (matrix p rows src choose value packet)
-/
#guard_msgs (whitespace := lax) in
#check @mismatch_bound

/--
info: correct_iff : ∀ (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (H : Table p)
  (x : Cryptix.CertiAkita.Shallow.Lane p) (d e : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.Fp128.UnitShell.slot (Cryptix.CertiAkita.Shallow.atSite p x.1) d ≠
      Cryptix.CertiAkita.Fp128.UnitShell.slot (Cryptix.CertiAkita.Shallow.atSite p x.1) e →
    (correct p rows src H x d e (reference p rows src x (refresh p H x d)) (reference p rows src x (refresh p H x e)) ↔
      ↑x.2 < (rows x.1).m)
-/
#guard_msgs (whitespace := lax) in
#check @correct_iff

/--
info: @lower_exact : ∀ {B W : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (choose : B → Cryptix.CertiAkita.Shallow.Lane p)
  (P : B → Oracle p → Prop) (value : (x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) [inst : Fintype W]
  (H : Table p) (x : Cryptix.CertiAkita.Shallow.Lane p)
  (U : Cryptix.CertiAkita.Quantum.Strategy (Register p W) Cryptix.CertiBlake2b.Digest64 B)
  (ψ : Cryptix.CertiAkita.Quantum.State (Register p W)),
  have V := bounded p rows src choose P value;
  twice p choose (agrees p choose V value (reference p rows src)) H x U ψ ≤ exactBlock p rows src choose P value H x U ψ
-/
#guard_msgs (whitespace := lax) in
#check @lower_exact

/--
info: @fs_to_exact : ∀ {B W : Type} (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (choose : B → Cryptix.CertiAkita.Shallow.Lane p)
  (P : B → Oracle p → Prop) (value : (x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) [inst : Fintype W]
  (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Shallow.Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  have V := bounded p rows src choose P value;
  have a := Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (event p packet V);
  have w := Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (matrix p rows src choose value packet);
  have recovered := mean p packet choose A Q (exactBlock p rows src choose P value);
  max 0 (a - w - factor Q * rate) ^ 3 ≤ factor Q ^ 3 * recovered
-/
#guard_msgs (whitespace := lax) in
#check @fs_to_exact

/--
info: @one_budget : ∀ {B W : Type} [inst : Fintype W] (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (choose : B → Cryptix.CertiAkita.Shallow.Lane p)
  (P : B → Oracle p → Prop) (value : (x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Shallow.Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  {t : ℝ},
  mean p packet choose A Q (exactBlock p rows src choose P value) ≤ t ^ 3 →
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
        (event p packet (bounded p rows src choose P value)) ≤
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (matrix p rows src choose value packet) +
          1 / 128 * (↑(Q + 1) / 2 ^ 128) ^ 2 +
        factor Q * t
-/
#guard_msgs (whitespace := lax) in
#check @one_budget

/--
info: @joint_budget : ∀ {α B W : Type} [inst : Fintype W] (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (choose : B → Cryptix.CertiAkita.Shallow.Lane p)
  (P : B → Oracle p → Prop) (value : (x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Shallow.Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (cmp :
    (x : Cryptix.CertiAkita.Shallow.Site p) →
      Cryptix.CertiAkita.Shallow.Comparison (Cryptix.CertiAkita.Shallow.atSite p x))
  (verifier : W → Cryptix.CertiAkita.Shallow.ScalarProgram p α) (Nv : ℕ),
  (∀ (w : W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (verifier w) Nv) →
    ∀ {t : ℝ},
      mean p packet choose A Q (exactBlock p rows src choose P value) ≤ t ^ 3 →
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
            (joint p rows src choose P value packet cmp verifier) ≤
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (matrix p rows src choose value packet) +
              35 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2 +
            factor Q * t
-/
#guard_msgs (whitespace := lax) in
#check @joint_budget

/--
info: @extract_or_bound : ∀ {α B W : Type} [inst : Fintype W] (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (choose : B → Cryptix.CertiAkita.Shallow.Lane p)
  (P : B → Oracle p → Prop) (value : (x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Shallow.Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (cmp :
    (x : Cryptix.CertiAkita.Shallow.Site p) →
      Cryptix.CertiAkita.Shallow.Comparison (Cryptix.CertiAkita.Shallow.atSite p x))
  (verifier : W → Cryptix.CertiAkita.Shallow.ScalarProgram p α) (Nv : ℕ),
  (∀ (w : W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (verifier w) Nv) →
    ∀ (t : ℝ),
      have success :=
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
          (joint p rows src choose P value packet cmp verifier);
      have witnessMass :=
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (matrix p rows src choose value packet);
      have exactMass := mean p packet choose A Q (exactBlock p rows src choose P value);
      success ≤ witnessMass + 35 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2 + factor Q * t ∨ t ^ 3 < exactMass
-/
#guard_msgs (whitespace := lax) in
#check @extract_or_bound

/--
info: @at_64 : ∀ {α B W : Type} [inst : Fintype W] (p : Cryptix.CertiAkita.Shallow.Plan)
  (rows : (v : Cryptix.CertiAkita.Shallow.Site p) → Rows (Cryptix.CertiAkita.Shallow.atSite p v))
  (src : (v : Cryptix.CertiAkita.Shallow.Site p) → Supply (rows v)) (choose : B → Cryptix.CertiAkita.Shallow.Lane p)
  (P : B → Oracle p → Prop) (value : (x : Cryptix.CertiAkita.Shallow.Lane p) → B → (rows x.1).Value) (packet : W → B)
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Shallow.Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (cmp :
    (x : Cryptix.CertiAkita.Shallow.Site p) →
      Cryptix.CertiAkita.Shallow.Comparison (Cryptix.CertiAkita.Shallow.atSite p x))
  (verifier : W → Cryptix.CertiAkita.Shallow.ScalarProgram p α) (Nv : ℕ),
  (∀ (w : W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (verifier w) Nv) →
    Q + Nv + 1 ≤ 2 ^ 64 →
      have success :=
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q
          (joint p rows src choose P value packet cmp verifier);
      have witnessMass :=
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (matrix p rows src choose value packet);
      have exactMass := mean p packet choose A Q (exactBlock p rows src choose P value);
      success ≤ witnessMass + 37 / 256 * (1 / 2 ^ 128) ∨ rate ^ 3 < exactMass
-/
#guard_msgs (whitespace := lax) in
#check @at_64

/--
info: rate_cube : rate ^ 3 = 1 / 2 ^ 795
-/
#guard_msgs (whitespace := lax) in
#check @rate_cube

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.readAll_run' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms readAll_run

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.readAll_cost' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms readAll_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.witness_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_run

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.witness_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.honest_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms honest_check

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.mismatch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mismatch

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.mismatch_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mismatch_bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.correct_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms correct_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.lower_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lower_exact

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.fs_to_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fs_to_exact

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.one_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_budget

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.joint_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint_budget

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.extract_or_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms extract_or_bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms at_64

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.rate_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rate_cube
