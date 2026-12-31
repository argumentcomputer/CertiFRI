import Cryptix.CertiAkita.ShellMessageRowBytes
import CryptixProofs.CertiAkita.ShellMessageRowBound

/-!
# Packed row comparison bound to a complete parent message

These declarations lock the two fixed tables per message, exact parent
bytes, child addresses, scalar replay, trace witnesses and the joint
quantum-oracle inequality. The native digest instantiation is an
execution correspondence.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Shallow Cryptix.CertiAkita.Fp128
  Cryptix.CertiFRI.Oracle Cryptix.CertiBlake2b

/--
info: structure Cryptix.CertiAkita.Shallow.ShellMessageRow.Row (profile : UnitShell.Profile) : Type
number of parameters: 1
fields:
  Cryptix.CertiAkita.Shallow.ShellMessageRow.Row.n : ℕ
  Cryptix.CertiAkita.Shallow.ShellMessageRow.Row.fits : self.n ≤ 2 ^ 64
  Cryptix.CertiAkita.Shallow.ShellMessageRow.Row.left : Vector (Vector F profile.d) self.n
  Cryptix.CertiAkita.Shallow.ShellMessageRow.Row.right : Vector (Vector F profile.d) self.n
constructor:
  Cryptix.CertiAkita.Shallow.ShellMessageRow.Row.mk {profile : UnitShell.Profile} (n : ℕ) (fits : n ≤ 2 ^ 64)
    (left right : Vector (Vector F profile.d) n) : ShellMessageRow.Row profile
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.Row

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.Row.x : {profile : UnitShell.Profile} →
  (r : ShellMessageRow.Row profile) → Fin r.n → Cryptix.CertiAkita.Poly q profile.d :=
fun {profile} r i => (r.left.get i).get
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.Row.x

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.Row.y : {profile : UnitShell.Profile} →
  (r : ShellMessageRow.Row profile) → Fin r.n → Cryptix.CertiAkita.Poly q profile.d :=
fun {profile} r i => (r.right.get i).get
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.Row.y

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.Row.compare : {profile : UnitShell.Profile} →
  (r : ShellMessageRow.Row profile) → (Fin r.n → Digest64) → Bool :=
fun {profile} r ds =>
  have cache := Vector.ofFn fun i => UnitShell.draw profile (ds i);
  have c := fun i => (cache.get i).get;
  ShellRow.different r.x r.y && ShellRow.pack c r.x == ShellRow.pack c r.y
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.Row.compare

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellMessageRow.Rows : {M : Type} →
  (p : Plan) → ShellMessage.Codec p M → Type :=
fun {M} p codec => (m : M) → ShellMessageRow.Row (p.levels.get (codec.level m))
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.Rows

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.lane : {M : Type} →
  (p : Plan) →
    (codec : ShellMessage.Codec p M) →
      (rows : ShellMessageRow.Rows p codec) → (m : M) → Digest64 → Fin (rows m).n → ShellMessage.Scalar p M :=
fun {M} p codec rows m link j => (Sum.inr (codec.level m, link), Fin.castLE ⋯ j)
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.lane

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.evaluate : {M : Type} →
  (p : Plan) →
    (codec : ShellMessage.Codec p M) → ShellMessageRow.Rows p codec → M → (ShellMessage.Scalar p M → Digest64) → Bool :=
fun {M} p codec rows m H =>
  have link := H (Sum.inl m, 0);
  (rows m).compare fun j => H (ShellMessageRow.lane p codec rows m link j)
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.evaluate

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.native : {M : Type} →
  (p : Plan) → (codec : ShellMessage.Codec p M) → ShellMessageRow.Rows p codec → M → Bool :=
fun {M} p codec rows m => ShellMessageRow.evaluate p codec rows m (ShellMessage.concrete p codec)
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.native

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.verify : {M W : Type} →
  (p : Plan) → (codec : ShellMessage.Codec p M) → ShellMessageRow.Rows p codec → (W → M) → W → Bool :=
fun {M W} p codec rows choose w => ShellMessageRow.native p codec rows (choose w)
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.verify

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.bytes : (p : Plan) →
  (cap : ℕ) → ShellMessageRow.Rows p (ShellMessage.bounded p cap) → ShellMessage.Level p → ByteArray → Bool :=
fun p cap rows level b =>
  Option.any (ShellMessageRow.native p (ShellMessage.bounded p cap) rows) (ShellMessage.read? p cap level 0 b)
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.bytes

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.window : {X : Type} →
  (n : ℕ) → (Fin n → X) → OracleComp (fun x => Digest64) (Fin n → Digest64) :=
fun {X} x x_1 =>
  Nat.brecOn (motive := fun x => (Fin x → X) → OracleComp (fun x => Digest64) (Fin x → Digest64)) x
    ShellMessageRow.window._f x_1
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.window

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.test : {M : Type} →
  (p : Plan) → (codec : ShellMessage.Codec p M) → ShellMessageRow.Rows p codec → M → Shallow.Stream → Prop :=
fun {M} p codec rows m => (ShellRow.test (p.levels.get (codec.level m)) ⋯ (rows m).x (rows m).y).holds
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.test

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.program : {M : Type} →
  (p : Plan) → (codec : ShellMessage.Codec p M) → ShellMessageRow.Rows p codec → M → ShellLink.Program p M Bool :=
fun {M} p codec rows m =>
  OracleComp.queryBind (Sum.inl m, 0) fun link =>
    (ShellMessageRow.window (rows m).n (ShellMessageRow.lane p codec rows m link)).bind fun ds =>
      OracleComp.pure ((rows m).compare ds)
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.program

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.childKey : {M : Type} →
  (p : Plan) →
    (codec : ShellMessage.Codec p M) →
      (rows : ShellMessageRow.Rows p codec) → (m : M) → ShellLink.Oracle p M → Fin (rows m).n → ShellLink.Scalar p M :=
fun {M} p codec rows m H j => (Sum.inr (ShellLink.link p codec.level H m), Fin.castLE ⋯ j)
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.childKey

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.replay : {M W : Type} →
  (p : Plan) →
    (codec : ShellMessage.Codec p M) → ShellMessageRow.Rows p codec → (W → M) → W → ShellLink.Program p M Bool :=
fun {M W} p codec rows choose w => ShellMessageRow.program p codec rows (choose w)
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.replay

/--
info: def Cryptix.CertiAkita.Shallow.ShellMessageRow.event : {M W : Type} →
  (p : Plan) →
    (codec : ShellMessage.Codec p M) → ShellMessageRow.Rows p codec → (W → M) → W → ShellLink.Oracle p M → Prop :=
fun {M W} p codec rows choose w H => ShellMessageRow.evaluate p codec rows (choose w) H = true
-/
#guard_msgs (whitespace := lax) in
#print ShellMessageRow.event

/--
info: @ShellMessageRow.Row.compare_eq : ∀ {profile : UnitShell.Profile} (r : ShellMessageRow.Row profile)
  (ds : Fin r.n → Digest64),
  r.compare ds = (ShellRow.different r.x r.y && ShellRow.fold profile ds r.x == ShellRow.fold profile ds r.y)
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.Row.compare_eq

/--
info: @ShellMessageRow.Row.compare_iff : ∀ {profile : UnitShell.Profile} (r : ShellMessageRow.Row profile)
  (ds : Fin r.n → Digest64),
  r.compare ds = true ↔ ShellRow.fold profile ds r.x = ShellRow.fold profile ds r.y ∧ r.x ≠ r.y
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.Row.compare_iff

/--
info: @ShellMessageRow.Row.positive : ∀ {profile : UnitShell.Profile} (r : ShellMessageRow.Row profile)
  {ds : Fin r.n → Digest64}, r.compare ds = true → 0 < r.n
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.Row.positive

/--
info: @ShellMessageRow.native_eq : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M),
  ShellMessageRow.native p codec rows m =
    ShellRow.collision p (codec.level m) (ShellMessage.link p codec m) ⋯ (rows m).x (rows m).y
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.native_eq

/--
info: ShellMessageRow.bytes_iff : ∀ (p : Plan) (cap : ℕ) (rows : ShellMessageRow.Rows p (ShellMessage.bounded p cap))
  (level : ShellMessage.Level p) (b : ByteArray),
  ShellMessageRow.bytes p cap rows level b = true ↔
    ∃ m,
      m.1 = level ∧
        ShellMessage.parentInput p (ShellMessage.bounded p cap) m 0 = b ∧
          ShellRow.collision p m.1 (hashWithPersonal ShellMessage.personal b) ⋯ (rows m).x (rows m).y = true
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.bytes_iff

/--
info: ShellMessageRow.bytes_parent : ∀ (p : Plan) (cap : ℕ) (rows : ShellMessageRow.Rows p (ShellMessage.bounded p cap))
  (m : ShellMessage.Message p cap),
  ShellMessageRow.bytes p cap rows m.1 (ShellMessage.parentInput p (ShellMessage.bounded p cap) m 0) =
    ShellMessageRow.native p (ShellMessage.bounded p cap) rows m
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.bytes_parent

/--
info: @ShellMessageRow.window_run : ∀ {X : Type} (H : X → Digest64) (n : ℕ) (f : Fin n → X),
  OracleComp.run H (ShellMessageRow.window n f) = fun i => H (f i)
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.window_run

/--
info: @ShellMessageRow.window_cost : ∀ {X : Type} (n : ℕ) (f : Fin n → X), (ShellMessageRow.window n f).QueryBound n
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.window_cost

/--
info: @ShellMessageRow.window_trace : ∀ {X : Type} (H : X → Digest64) (n : ℕ) (f : Fin n → X),
  OracleReplay.trace H (ShellMessageRow.window n f) = List.ofFn fun i => (f i, H (f i))
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.window_trace

/--
info: @ShellMessageRow.test_rate : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M), FractionLE (ShellMessageRow.test p codec rows m) (1 / 2 ^ 265)
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.test_rate

/--
info: @ShellMessageRow.cost : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M) (rows : ShellMessageRow.Rows p codec)
  (m : M), OracleComp.QueryBound (ShellMessageRow.program p codec rows m) ((rows m).n + 1)
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.cost

/--
info: @ShellMessageRow.run_eq : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M) (rows : ShellMessageRow.Rows p codec)
  (m : M) (H : ShellLink.Oracle p M),
  OracleComp.run H (ShellMessageRow.program p codec rows m) = ShellMessageRow.evaluate p codec rows m H
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.run_eq

/--
info: @ShellMessageRow.run_iff : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M) (H : ShellLink.Oracle p M),
  OracleComp.run H (ShellMessageRow.program p codec rows m) = true ↔
    ShellMessageRow.test p codec rows m fun j => H (Sum.inr (ShellLink.link p codec.level H m), j)
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.run_iff

/--
info: @ShellMessageRow.run_native : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M),
  OracleComp.run (ShellMessage.concrete p codec) (ShellMessageRow.program p codec rows m) =
    ShellMessageRow.native p codec rows m
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.run_native

/--
info: @ShellMessageRow.run_collision : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M),
  OracleComp.run (ShellMessage.concrete p codec) (ShellMessageRow.program p codec rows m) =
    ShellRow.collision p (codec.level m) (ShellMessage.link p codec m) ⋯ (rows m).x (rows m).y
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.run_collision

/--
info: @ShellMessageRow.trace_eq : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M) (H : ShellLink.Oracle p M),
  OracleReplay.trace H (ShellMessageRow.program p codec rows m) =
    ((Sum.inl m, 0), H (Sum.inl m, 0)) ::
      List.ofFn fun j => (ShellMessageRow.childKey p codec rows m H j, H (ShellMessageRow.childKey p codec rows m H j))
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.trace_eq

/--
info: @ShellMessageRow.trace_length : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M) (H : ShellLink.Oracle p M),
  (OracleReplay.trace H (ShellMessageRow.program p codec rows m)).length = (rows m).n + 1
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.trace_length

/--
info: @ShellMessageRow.seen_parent : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M) (H : ShellLink.Oracle p M),
  ShellLink.seen p H (ShellMessageRow.program p codec rows m) (Sum.inl m, 0)
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.seen_parent

/--
info: @ShellMessageRow.seen_child : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M) (H : ShellLink.Oracle p M) (j : Fin (rows m).n),
  ShellLink.seen p H (ShellMessageRow.program p codec rows m) (ShellMessageRow.childKey p codec rows m H j)
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.seen_child

/--
info: @ShellMessageRow.positive : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M) (H : ShellLink.Oracle p M),
  OracleComp.run H (ShellMessageRow.program p codec rows m) = true → 0 < (rows m).n
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.positive

/--
info: @ShellMessageRow.witnessed : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M) (H : ShellLink.Oracle p M),
  OracleComp.run H (ShellMessageRow.program p codec rows m) = true →
    ShellLink.hit p codec.level (ShellMessageRow.test p codec rows) H (ShellMessageRow.program p codec rows m)
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.witnessed

/--
info: @ShellMessageRow.only_parent : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M) (H : ShellLink.Oracle p M) {v : M} {k : Fin (2 ^ 64)},
  ShellLink.seen p H (ShellMessageRow.program p codec rows m) (Sum.inl v, k) → v = m ∧ k = 0
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.only_parent

/--
info: @ShellMessageRow.no_repetition : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M) (H : ShellLink.Oracle p M),
  ¬ShellLink.repeated p codec.level H (ShellMessageRow.program p codec rows m)
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.no_repetition

/--
info: @ShellMessageRow.hit_iff : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M) (H : ShellLink.Oracle p M),
  ShellLink.hit p codec.level (ShellMessageRow.test p codec rows) H (ShellMessageRow.program p codec rows m) ↔
    OracleComp.run H (ShellMessageRow.program p codec rows m) = true
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.hit_iff

/--
info: @ShellMessageRow.zero_reject : ∀ {M : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (m : M) (H : ShellLink.Oracle p M),
  (rows m).n = 0 → OracleComp.run H (ShellMessageRow.program p codec rows m) = false
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.zero_reject

/--
info: @ShellMessageRow.issue_iff : ∀ {M W : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (H : ShellLink.Oracle p M) (choose : W → M) (w : W),
  ShellLink.issue p codec.level (ShellMessageRow.test p codec rows) (ShellMessageRow.replay p codec rows choose) w H ↔
    ShellMessageRow.event p codec rows choose w H
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.issue_iff

/--
info: @ShellMessageRow.executable : ∀ {M W : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (choose : W → M) (w : W),
  OracleComp.run (ShellMessage.concrete p codec) (ShellMessageRow.replay p codec rows choose w) =
    ShellMessageRow.verify p codec rows choose w
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.executable

/--
info: @ShellMessageRow.event_native : ∀ {M W : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (choose : W → M) (w : W),
  ShellMessageRow.event p codec rows choose w (ShellMessage.concrete p codec) ↔
    ShellMessageRow.verify p codec rows choose w = true
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.event_native

/--
info: @ShellMessageRow.budget : ∀ {M W : Type} (p : Plan) (codec : ShellMessage.Codec p M)
  (rows : ShellMessageRow.Rows p codec) (choose : W → M) {Nv : ℕ},
  (∀ (w : W), (rows (choose w)).n + 1 ≤ Nv) →
    ∀ (w : W), OracleComp.QueryBound (ShellMessageRow.replay p codec rows choose w) Nv
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.budget

/--
info: @ShellMessageRow.bound : ∀ {M W : Type} [inst : Fintype M] [inst_1 : DecidableEq M] [inst_2 : Fintype W] (p : Plan)
  (codec : ShellMessage.Codec p M) (rows : ShellMessageRow.Rows p codec) (choose : W → M)
  (A : Qrom.Prover (ShellLink.Scalar p M) Digest64 W) (Q Nv : ℕ),
  (∀ (w : W), (rows (choose w)).n + 1 ≤ Nv) →
    Q + Nv + 1 ≤ 2 ^ 64 →
      Qrom.probability A Qrom.xor Q (ShellMessageRow.event p codec rows choose) ≤
        17 / 256 * (↑(Q + Nv + 1) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @ShellMessageRow.bound

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.Row.compare_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.Row.compare_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.Row.compare_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.Row.compare_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.Row.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.Row.positive

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.native_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.native_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.bytes_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.bytes_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.bytes_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.bytes_parent

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.window_run' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.window_run

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.window_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.window_cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.window_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.window_trace

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.test_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.test_rate

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.cost

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.run_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.run_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.run_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.run_native' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.run_native

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.run_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.run_collision

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.trace_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.trace_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.trace_length

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.seen_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.seen_parent

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.seen_child' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.seen_child

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.positive

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.witnessed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.witnessed

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.only_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.only_parent

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.no_repetition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.no_repetition

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.hit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.hit_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.zero_reject' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.zero_reject

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.issue_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.issue_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.executable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.executable

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.event_native' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.event_native

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.budget

/--
info: 'Cryptix.CertiAkita.Shallow.ShellMessageRow.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellMessageRow.bound
