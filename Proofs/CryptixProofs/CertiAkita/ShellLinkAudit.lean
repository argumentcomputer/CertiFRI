import CryptixProofs.CertiAkita.ShellLinkBound

/-!
# Locks for recorded shell links and the adaptive message comparison
-/

open Cryptix.CertiAkita.Shallow

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellLink.Level : Plan → Type :=
fun p => Fin p.levels.length
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.Level

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellLink.X : Plan → Type → Type :=
fun p M => M ⊕ Site p
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.X

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellLink.DB : Plan → Type → Type :=
fun p M => ShellLink.X p M → Option Cryptix.CertiAkita.Shallow.Stream
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.DB

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellLink.Scalar : Plan → Type → Type :=
fun p M => ShellLink.X p M × Fin (2 ^ 64)
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.Scalar

/--
info: def Cryptix.CertiAkita.Shallow.ShellLink.child : {M : Type} →
  (p : Plan) → (M → ShellLink.Level p) → M → Cryptix.CertiAkita.Shallow.Stream → Site p :=
fun {M} p level m u => (level m, u 0)
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.child

/--
info: def Cryptix.CertiAkita.Shallow.ShellLink.clash : {M : Type} →
  (p : Plan) → (M → ShellLink.Level p) → ShellLink.DB p M → Prop :=
fun {M} p level D =>
  ∃ m n u v,
    m ≠ n ∧ D (Sum.inl m) = some u ∧ D (Sum.inl n) = some v ∧ ShellLink.child p level m u = ShellLink.child p level n v
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.clash

/--
info: def Cryptix.CertiAkita.Shallow.ShellLink.marked : {M : Type} →
  (p : Plan) → (M → ShellLink.Level p) → (M → Cryptix.CertiAkita.Shallow.Stream → Prop) → ShellLink.DB p M → Prop :=
fun {M} p level test D =>
  ∃ m u v, D (Sum.inl m) = some u ∧ D (Sum.inr (ShellLink.child p level m u)) = some v ∧ test m v
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.marked

/--
info: def Cryptix.CertiAkita.Shallow.ShellLink.bad : {M : Type} →
  (p : Plan) → (M → ShellLink.Level p) → (M → Cryptix.CertiAkita.Shallow.Stream → Prop) → ShellLink.DB p M → Prop :=
fun {M} p level test D => ShellLink.clash p level D ∨ ShellLink.marked p level test D
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.bad

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellLink.Program : Plan → Type → Type → Type :=
fun p M α => Cryptix.CertiFRI.Oracle.OracleComp (fun x => Cryptix.CertiBlake2b.Digest64) α
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.Program

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellLink.Oracle : Plan → Type → Type :=
fun p M => ShellLink.Scalar p M → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.Oracle

/--
info: def Cryptix.CertiAkita.Shallow.ShellLink.seen : {α M : Type} →
  (p : Plan) → ShellLink.Oracle p M → ShellLink.Program p M α → ShellLink.Scalar p M → Prop :=
fun {α M} p H c x => ∃ d, (x, d) ∈ Cryptix.CertiAkita.OracleReplay.trace H c
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.seen

/--
info: def Cryptix.CertiAkita.Shallow.ShellLink.widen : {α M : Type} →
  (p : Plan) → ShellLink.Program p M α → ShellLink.VectorProgram p M α :=
fun {α M} p x => Cryptix.CertiFRI.Oracle.OracleComp.brecOn x (ShellLink.widen._f p)
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.widen

/--
info: def Cryptix.CertiAkita.Shallow.ShellLink.link : {M : Type} →
  (p : Plan) → (M → ShellLink.Level p) → ShellLink.Oracle p M → M → Site p :=
fun {M} p level H m => (level m, H (Sum.inl m, 0))
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.link

/--
info: def Cryptix.CertiAkita.Shallow.ShellLink.touched : {α M : Type} →
  (p : Plan) → (M → ShellLink.Level p) → ShellLink.Oracle p M → ShellLink.Program p M α → M → Prop :=
fun {α M} p level H c m =>
  ShellLink.seen p H c (Sum.inl m, 0) ∧ ∃ j, ShellLink.seen p H c (Sum.inr (ShellLink.link p level H m), j)
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.touched

/--
info: def Cryptix.CertiAkita.Shallow.ShellLink.repeated : {α M : Type} →
  (p : Plan) → (M → ShellLink.Level p) → ShellLink.Oracle p M → ShellLink.Program p M α → Prop :=
fun {α M} p level H c =>
  ∃ m n,
    m ≠ n ∧
      ShellLink.seen p H c (Sum.inl m, 0) ∧
        ShellLink.seen p H c (Sum.inl n, 0) ∧ ShellLink.link p level H m = ShellLink.link p level H n
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.repeated

/--
info: def Cryptix.CertiAkita.Shallow.ShellLink.hit : {α M : Type} →
  (p : Plan) →
    (M → ShellLink.Level p) →
      (M → Cryptix.CertiAkita.Shallow.Stream → Prop) → ShellLink.Oracle p M → ShellLink.Program p M α → Prop :=
fun {α M} p level test H c =>
  ∃ m, ShellLink.touched p level H c m ∧ test m fun i => H (Sum.inr (ShellLink.link p level H m), i)
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.hit

/--
info: def Cryptix.CertiAkita.Shallow.ShellLink.issue : {α M W : Type} →
  (p : Plan) →
    (M → ShellLink.Level p) →
      (M → Cryptix.CertiAkita.Shallow.Stream → Prop) →
        (W → ShellLink.Program p M α) → W → ShellLink.Oracle p M → Prop :=
fun {α M W} p level test verifier w H =>
  ShellLink.repeated p level H (verifier w) ∨ ShellLink.hit p level test H (verifier w)
-/
#guard_msgs (whitespace := lax) in
#print ShellLink.issue

/--
info: @ShellLink.unique_parent : ∀ {M : Type} {p : Plan} {level : M → ShellLink.Level p} {D : ShellLink.DB p M},
  ¬ShellLink.clash p level D →
    ∀ {m n : M} {u v : Cryptix.CertiAkita.Shallow.Stream},
      D (Sum.inl m) = some u →
        D (Sum.inl n) = some v → ShellLink.child p level m u = ShellLink.child p level n v → m = n
-/
#guard_msgs (whitespace := lax) in
#check @ShellLink.unique_parent

/--
info: @ShellLink.progress_max : ∀ {M : Type} [inst : DecidableEq M] [inst_1 : Fintype M] (p : Plan)
  (level : M → ShellLink.Level p) (test : M → Cryptix.CertiAkita.Shallow.Stream → Prop) {ε : ℝ},
  0 ≤ ε →
    (∀ (m : M), Cryptix.CertiFRI.Oracle.FractionLE (test m) ε) →
      ∀ (N : ℕ), Cryptix.CertiAkita.Qrom.Progress (ShellLink.bad p level test) N (max ε (↑N / 2 ^ 512))
-/
#guard_msgs (whitespace := lax) in
#check @ShellLink.progress_max

/--
info: @ShellLink.progress_small : ∀ {M : Type} [inst : DecidableEq M] [inst_1 : Fintype M] (p : Plan)
  (level : M → ShellLink.Level p) (test : M → Cryptix.CertiAkita.Shallow.Stream → Prop),
  (∀ (m : M), Cryptix.CertiFRI.Oracle.FractionLE (test m) (1 / 2 ^ 265)) →
    ∀ N ≤ 2 ^ 247, Cryptix.CertiAkita.Qrom.Progress (ShellLink.bad p level test) N (1 / 2 ^ 265)
-/
#guard_msgs (whitespace := lax) in
#check @ShellLink.progress_small

/--
info: @ShellLink.widen_run : ∀ {α M : Type} (p : Plan) (c : ShellLink.Program p M α)
  (G : ShellLink.X p M → Cryptix.CertiAkita.Shallow.Stream),
  Cryptix.CertiFRI.Oracle.OracleComp.run G (ShellLink.widen p c) =
    Cryptix.CertiFRI.Oracle.OracleComp.run (Function.uncurry G) c
-/
#guard_msgs (whitespace := lax) in
#check @ShellLink.widen_run

/--
info: @ShellLink.widen_cost : ∀ {α M : Type} (p : Plan) (c : ShellLink.Program p M α) {n : ℕ},
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound c n →
    Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (ShellLink.widen p c) n
-/
#guard_msgs (whitespace := lax) in
#check @ShellLink.widen_cost

/--
info: @ShellLink.widen_trace : ∀ {α M : Type} (p : Plan) (c : ShellLink.Program p M α)
  (G : ShellLink.X p M → Cryptix.CertiAkita.Shallow.Stream),
  Cryptix.CertiAkita.OracleReplay.trace G (ShellLink.widen p c) =
    List.map (fun t => (t.1.1, G t.1.1)) (Cryptix.CertiAkita.OracleReplay.trace (Function.uncurry G) c)
-/
#guard_msgs (whitespace := lax) in
#check @ShellLink.widen_trace

/--
info: @ShellLink.stored : ∀ {α M : Type} (p : Plan) {c : ShellLink.Program p M α}
  {G : ShellLink.X p M → Cryptix.CertiAkita.Shallow.Stream} {D : ShellLink.DB p M},
  (∀ (x : ShellLink.X p M) (y : Cryptix.CertiAkita.Shallow.Stream),
      (x, y) ∈ Cryptix.CertiAkita.OracleReplay.trace G (ShellLink.widen p c) → D x = some y) →
    ∀ {x : ShellLink.X p M} {i : Fin (2 ^ 64)}, ShellLink.seen p (Function.uncurry G) c (x, i) → D x = some (G x)
-/
#guard_msgs (whitespace := lax) in
#check @ShellLink.stored

/--
info: @ShellLink.recorded_bad : ∀ {α M : Type} (p : Plan) (level : M → ShellLink.Level p)
  (test : M → Cryptix.CertiAkita.Shallow.Stream → Prop) {c : ShellLink.Program p M α}
  {G : ShellLink.X p M → Cryptix.CertiAkita.Shallow.Stream} {D : ShellLink.DB p M},
  (∀ (x : ShellLink.X p M) (y : Cryptix.CertiAkita.Shallow.Stream),
      (x, y) ∈ Cryptix.CertiAkita.OracleReplay.trace G (ShellLink.widen p c) → D x = some y) →
    ShellLink.repeated p level (Function.uncurry G) c ∨ ShellLink.hit p level test (Function.uncurry G) c →
      ShellLink.bad p level test D
-/
#guard_msgs (whitespace := lax) in
#check @ShellLink.recorded_bad

/--
info: @ShellLink.bound : ∀ {α M W : Type} [inst : Fintype M] [inst_1 : DecidableEq M] [inst_2 : Fintype W] (p : Plan)
  (level : M → ShellLink.Level p) (test : M → Cryptix.CertiAkita.Shallow.Stream → Prop)
  (verifier : W → ShellLink.Program p M α)
  (A : Cryptix.CertiAkita.Qrom.Prover (ShellLink.Scalar p M) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ),
  (∀ (m : M), Cryptix.CertiFRI.Oracle.FractionLE (test m) (1 / 2 ^ 265)) →
    (∀ (w : W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (verifier w) Nv) →
      2 * Q + 1 + Nv ≤ 2 ^ 247 →
        Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (ShellLink.issue p level test verifier) ≤
          17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @ShellLink.bound

/--
info: @ShellLink.covered : ∀ {α M W : Type} [inst : Fintype M] [inst_1 : DecidableEq M] [inst_2 : Fintype W] (p : Plan)
  (level : M → ShellLink.Level p) (test : M → Cryptix.CertiAkita.Shallow.Stream → Prop)
  (verifier : W → ShellLink.Program p M α)
  (A : Cryptix.CertiAkita.Qrom.Prover (ShellLink.Scalar p M) Cryptix.CertiBlake2b.Digest64 W) (Q Nv : ℕ)
  (P : W → ShellLink.Oracle p M → Prop),
  (∀ (w : W) (H : ShellLink.Oracle p M), P w H → ShellLink.issue p level test verifier w H) →
    (∀ (m : M), Cryptix.CertiFRI.Oracle.FractionLE (test m) (1 / 2 ^ 265)) →
      (∀ (w : W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (verifier w) Nv) →
        Q + Nv + 1 ≤ 2 ^ 64 →
          Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q P ≤
            17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @ShellLink.covered

/--
info: 'Cryptix.CertiAkita.Shallow.ShellLink.unique_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellLink.unique_parent

/--
info: 'Cryptix.CertiAkita.Shallow.ShellLink.progress_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellLink.progress_max

/--
info: 'Cryptix.CertiAkita.Shallow.ShellLink.progress_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellLink.progress_small

/--
info: 'Cryptix.CertiAkita.Shallow.ShellLink.widen_run' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellLink.widen_run

/--
info: 'Cryptix.CertiAkita.Shallow.ShellLink.widen_cost' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellLink.widen_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellLink.widen_trace' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellLink.widen_trace

/--
info: 'Cryptix.CertiAkita.Shallow.ShellLink.stored' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellLink.stored

/--
info: 'Cryptix.CertiAkita.Shallow.ShellLink.recorded_bad' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellLink.recorded_bad

/--
info: 'Cryptix.CertiAkita.Shallow.ShellLink.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellLink.bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellLink.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellLink.covered
