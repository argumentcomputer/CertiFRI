import CryptixProofs.CertiAkita.ShellTicketLane

/-!
# Audit of the single-lane shell reduction

The selector reads only the measured output packet. The final predicate
may inspect the full scalar oracle, and its own evaluation cost is
separate from the prover's query count. The two-response recovery
theorem requires a common public image vector and distinct shell slots.
-/

open Cryptix.CertiAkita.Shallow

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellTicket.Table : Plan → Type :=
fun p => Lane p → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.Table

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellTicket.Oracle : Plan → Type :=
fun p => Key p → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.Oracle

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellTicket.Register : Plan → Type → Type :=
fun p W => Cryptix.CertiAkita.Qrom.Reprogram.Space (Lane p) Cryptix.CertiBlake2b.Digest64 W
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.Register

/--
info: @[reducible] def Cryptix.CertiAkita.Shallow.ShellTicket.Statistic : Plan → Type → (W : Type) → [Fintype W] → Type :=
fun p B W [Fintype W] =>
  ShellTicket.Table p →
    Lane p →
      Cryptix.CertiAkita.Quantum.Strategy (ShellTicket.Register p W) Cryptix.CertiBlake2b.Digest64 B →
        Cryptix.CertiAkita.Quantum.State (ShellTicket.Register p W) → ℝ
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.Statistic

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.keys : (p : Plan) → ShellTicket.Table p → ShellTicket.Oracle p :=
fun p H => H ∘ ⇑(address p).symm
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.keys

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.refresh : (p : Plan) →
  ShellTicket.Table p → Lane p → Cryptix.CertiBlake2b.Digest64 → ShellTicket.Oracle p :=
fun p H x d => Function.update (ShellTicket.keys p H) ((address p) x) d
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.refresh

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.event : {B W : Type} →
  (p : Plan) → (W → B) → (B → ShellTicket.Oracle p → Prop) → W → ShellTicket.Table p → Prop :=
fun {B W} p packet P w H => P (packet w) (ShellTicket.keys p H)
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.event

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.pass : {B : Type} →
  (p : Plan) →
    (B → Lane p) →
      (B → ShellTicket.Oracle p → Prop) → ShellTicket.Table p → Lane p → Cryptix.CertiBlake2b.Digest64 → B → Prop :=
fun {B} p choose P H x d b => choose b = x ∧ P b (ShellTicket.refresh p H x d)
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.pass

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.weight : {B W : Type} →
  (p : Plan) →
    (W → B) →
      (B → Lane p) →
        [inst : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
            (Q : ℕ) → ShellTicket.Table p → Cryptix.CertiAkita.Qrom.Reprogram.Slot Q → Lane p → ℝ :=
fun {B W} p packet choose [Fintype W] A Q H j x =>
  Cryptix.CertiAkita.Qrom.Reprogram.mass A Cryptix.CertiAkita.Qrom.xor Q (choose ∘ packet) H j x
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.weight

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.start : {B W : Type} →
  (p : Plan) →
    (W → B) →
      (B → Lane p) →
        [inst : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
            (Q : ℕ) →
              ShellTicket.Table p →
                Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                  Lane p →
                    Cryptix.CertiAkita.Quantum.State
                      (Cryptix.CertiAkita.Qrom.Reprogram.Space (Lane p) Cryptix.CertiBlake2b.Digest64 W) :=
fun {B W} p packet choose [Fintype W] A Q H j x =>
  Cryptix.CertiAkita.Qrom.Reprogram.normalized A Cryptix.CertiAkita.Qrom.xor Q (choose ∘ packet) H j x
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.start

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.continuation : {B W : Type} →
  (p : Plan) →
    (W → B) →
      [inst : Fintype W] →
        Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
          (Q : ℕ) →
            ShellTicket.Table p →
              Cryptix.CertiAkita.Qrom.Reprogram.Slot Q →
                Lane p →
                  Cryptix.CertiAkita.Quantum.Strategy (ShellTicket.Register p W) Cryptix.CertiBlake2b.Digest64 B :=
fun {B W} p packet [Fintype W] A Q H j x =>
  Cryptix.CertiAkita.Qrom.Reprogram.strategy A Cryptix.CertiAkita.Qrom.xor Q H j x id fun x t => packet t.2.2
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.continuation

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.shot : {B W : Type} →
  (p : Plan) →
    (B → Lane p) →
      (B → ShellTicket.Oracle p → Prop) →
        [inst : Fintype W] →
          ShellTicket.Table p →
            Lane p →
              Cryptix.CertiAkita.Quantum.Strategy (ShellTicket.Register p W) Cryptix.CertiBlake2b.Digest64 B →
                Cryptix.CertiAkita.Quantum.State (ShellTicket.Register p W) → ℝ :=
fun {B W} p choose P [Fintype W] T v U ψ =>
  Cryptix.CertiFRI.Oracle.Program.avg fun d => ‖U.accept (ShellTicket.pass p choose P T v) d ψ‖ ^ 2
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.shot

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.atSlot : {B W : Type} →
  (p : Plan) →
    (W → B) →
      (B → Lane p) →
        [inst : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
            (Q : ℕ) →
              ShellTicket.Table p → Cryptix.CertiAkita.Qrom.Reprogram.Slot Q → ShellTicket.Statistic p B W → ℝ :=
fun {B W} p packet choose [Fintype W] A Q H j f =>
  ∑ v,
    ShellTicket.weight p packet choose A Q H j v *
      f H v (ShellTicket.continuation p packet A Q H j v) (ShellTicket.start p packet choose A Q H j v)
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.atSlot

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.mean : {B W : Type} →
  (p : Plan) →
    (W → B) →
      (B → Lane p) →
        [inst : Fintype W] →
          Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W →
            ℕ → ShellTicket.Statistic p B W → ℝ :=
fun {B W} p packet choose [Fintype W] A Q f =>
  Cryptix.CertiFRI.Oracle.Program.avg fun T =>
    Cryptix.CertiFRI.Oracle.Program.avg fun i => ShellTicket.atSlot p packet choose A Q T i f
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.mean

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.lane : {m : ℕ} → (p : Plan) → Site p → m ≤ 2 ^ 64 → Fin m → Lane p :=
fun {m} p v fit i => (v, Fin.castLE fit i)
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.lane

/--
info: def Cryptix.CertiAkita.Shallow.ShellTicket.window : {m : ℕ} →
  (p : Plan) → ShellTicket.Oracle p → Site p → m ≤ 2 ^ 64 → Cryptix.CertiAkita.Fp128.UnitShell.Recover.Digests m :=
fun {m} p G v fit => Vector.ofFn fun j => G ((address p) (ShellTicket.lane p v fit j))
-/
#guard_msgs (whitespace := lax) in
#print ShellTicket.window

/--
info: ShellTicket.at_lane : ∀ (p : Plan) (H : ShellTicket.Table p) (x : Lane p), ShellTicket.keys p H ((address p) x) = H x
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.at_lane

/--
info: ShellTicket.at_blake : ∀ (p : Plan), ShellTicket.keys p (blake p ∘ ⇑(address p)) = blake p
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.at_blake

/--
info: ShellTicket.at_selected : ∀ (p : Plan) (H : ShellTicket.Table p) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64),
  ShellTicket.refresh p H x d ((address p) x) = d
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.at_selected

/--
info: ShellTicket.at_other : ∀ (p : Plan) (H : ShellTicket.Table p) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64)
  {v : Lane p}, v ≠ x → ShellTicket.refresh p H x d ((address p) v) = H v
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.at_other

/--
info: ShellTicket.keys_update : ∀ (p : Plan) (H : ShellTicket.Table p) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64),
  ShellTicket.keys p (Function.update H x d) = ShellTicket.refresh p H x d
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.keys_update

/--
info: @ShellTicket.accept_eq : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) (H : ShellTicket.Table p) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.Qrom.Reprogram.accept (choose ∘ packet) (ShellTicket.event p packet P) x (Function.update H x d) =
    fun t => ShellTicket.pass p choose P H x d (packet t.2.2)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.accept_eq

/--
info: @ShellTicket.start_unit : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (H : ShellTicket.Table p)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p), ‖ShellTicket.start p packet choose A Q H j x‖ ^ 2 = 1
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.start_unit

/--
info: @ShellTicket.read_packet : ∀ {B W : Type} (p : Plan) (packet : W → B) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (H : ShellTicket.Table p)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64)
  (t : ShellTicket.Register p W), (ShellTicket.continuation p packet A Q H j x).read d t = packet t.2.2
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.read_packet

/--
info: @ShellTicket.weight_nonneg : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (H : ShellTicket.Table p)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p), 0 ≤ ShellTicket.weight p packet choose A Q H j x
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.weight_nonneg

/--
info: @ShellTicket.weight_total : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (H : ShellTicket.Table p)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q), ∑ z, ShellTicket.weight p packet choose A Q H j z = 1
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.weight_total

/--
info: ShellTicket.calls_exact : ∀ (Q : ℕ) (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q),
  Cryptix.CertiAkita.Qrom.Reprogram.calls Q j = Q
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.calls_exact

/--
info: @ShellTicket.branch_eq : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (H : ShellTicket.Table p)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q) (x : Lane p) (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiFRI.Qrom.measProb
      (Cryptix.CertiAkita.Qrom.Reprogram.accept (choose ∘ packet) (ShellTicket.event p packet P) x
        (Function.update H x d))
      (Cryptix.CertiAkita.Qrom.Reprogram.trial A Cryptix.CertiAkita.Qrom.xor Q H x d j) =
    ShellTicket.weight p packet choose A Q H j x *
      ‖(ShellTicket.continuation p packet A Q H j x).accept (ShellTicket.pass p choose P H x) d
            (ShellTicket.start p packet choose A Q H j x)‖ ^
        2
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.branch_eq

/--
info: @ShellTicket.slot_eq : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (H : ShellTicket.Table p)
  (j : Cryptix.CertiAkita.Qrom.Reprogram.Slot Q),
  (Cryptix.CertiFRI.Oracle.Program.avg fun d =>
      Cryptix.CertiAkita.Qrom.Reprogram.outcome A Cryptix.CertiAkita.Qrom.xor Q (choose ∘ packet)
        (ShellTicket.event p packet P) H d j) =
    ShellTicket.atSlot p packet choose A Q H j (ShellTicket.shot p choose P)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.slot_eq

/--
info: @ShellTicket.game_eq : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.Qrom.Reprogram.game A Cryptix.CertiAkita.Qrom.xor Q (choose ∘ packet)
      (ShellTicket.event p packet P) =
    ShellTicket.mean p packet choose A Q (ShellTicket.shot p choose P)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.game_eq

/--
info: @ShellTicket.one_shot : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (ShellTicket.event p packet P) ≤
    ↑(2 * Q + 1) ^ 2 * ShellTicket.mean p packet choose A Q (ShellTicket.shot p choose P)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.one_shot

/--
info: @ShellTicket.shot_bounds : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  0 ≤ ShellTicket.mean p packet choose A Q (ShellTicket.shot p choose P) ∧
    ShellTicket.mean p packet choose A Q (ShellTicket.shot p choose P) ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.shot_bounds

/--
info: @ShellTicket.mean_const : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) (a : ℝ),
  (ShellTicket.mean p packet choose A Q fun x x_1 x_2 x_3 => a) = a
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.mean_const

/--
info: @ShellTicket.mean_mono : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (f g : ShellTicket.Statistic p B W),
  (∀ (T : ShellTicket.Table p) (v : Lane p)
      (U : Cryptix.CertiAkita.Quantum.Strategy (ShellTicket.Register p W) Cryptix.CertiBlake2b.Digest64 B)
      (ψ : Cryptix.CertiAkita.Quantum.State (ShellTicket.Register p W)), ‖ψ‖ ^ 2 = 1 → f T v U ψ ≤ g T v U ψ) →
    ShellTicket.mean p packet choose A Q f ≤ ShellTicket.mean p packet choose A Q g
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.mean_mono

/--
info: @ShellTicket.mean_add : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (f g : ShellTicket.Statistic p B W),
  (ShellTicket.mean p packet choose A Q fun T v U ψ => f T v U ψ + g T v U ψ) =
    ShellTicket.mean p packet choose A Q f + ShellTicket.mean p packet choose A Q g
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.mean_add

/--
info: @ShellTicket.mean_scale : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (f : ShellTicket.Statistic p B W) (a : ℝ),
  (ShellTicket.mean p packet choose A Q fun T v U ψ => a * f T v U ψ) = a * ShellTicket.mean p packet choose A Q f
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.mean_scale

/--
info: @ShellTicket.mean_bounds : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (f : ShellTicket.Statistic p B W),
  (∀ (T : ShellTicket.Table p) (v : Lane p)
      (U : Cryptix.CertiAkita.Quantum.Strategy (ShellTicket.Register p W) Cryptix.CertiBlake2b.Digest64 B)
      (ψ : Cryptix.CertiAkita.Quantum.State (ShellTicket.Register p W)), ‖ψ‖ ^ 2 = 1 → 0 ≤ f T v U ψ ∧ f T v U ψ ≤ 1) →
    0 ≤ ShellTicket.mean p packet choose A Q f ∧ ShellTicket.mean p packet choose A Q f ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.mean_bounds

/--
info: @ShellTicket.of_linear : ∀ {B W : Type} (p : Plan) (packet : W → B) (choose : B → Lane p)
  (P : B → ShellTicket.Oracle p → Prop) [inst : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Lane p) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (f : ShellTicket.Statistic p B W) (a b : ℝ),
  (∀ (T : ShellTicket.Table p) (v : Lane p)
      (U : Cryptix.CertiAkita.Quantum.Strategy (ShellTicket.Register p W) Cryptix.CertiBlake2b.Digest64 B)
      (ψ : Cryptix.CertiAkita.Quantum.State (ShellTicket.Register p W)),
      ‖ψ‖ ^ 2 = 1 → ShellTicket.shot p choose P T v U ψ ≤ a * f T v U ψ + b) →
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (ShellTicket.event p packet P) ≤
      ↑(2 * Q + 1) ^ 2 * (a * ShellTicket.mean p packet choose A Q f + b)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.of_linear

/--
info: @ShellTicket.lane_injective : ∀ {m : ℕ} (p : Plan) (v : Site p) (fit : m ≤ 2 ^ 64),
  Function.Injective (ShellTicket.lane p v fit)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.lane_injective

/--
info: @ShellTicket.coordinates : ∀ {m : ℕ} (p : Plan) (v : Site p) (fit : m ≤ 2 ^ 64) (i : Fin m),
  site p ((address p) (ShellTicket.lane p v fit i)) = v ∧
    ((address p) (ShellTicket.lane p v fit i)).2.1 = Fin.castLE fit i
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.coordinates

/--
info: @ShellTicket.window_get : ∀ {m : ℕ} (p : Plan) (v : Site p) (fit : m ≤ 2 ^ 64) (i : Fin m) (G : ShellTicket.Oracle p),
  Vector.get (ShellTicket.window p G v fit) i = G ((address p) (ShellTicket.lane p v fit i))
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.window_get

/--
info: @ShellTicket.window_original : ∀ {m : ℕ} (p : Plan) (H : ShellTicket.Table p) (v : Site p) (fit : m ≤ 2 ^ 64)
  (i : Fin m), Vector.get (ShellTicket.window p (ShellTicket.keys p H) v fit) i = H (ShellTicket.lane p v fit i)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.window_original

/--
info: @ShellTicket.window_selected : ∀ {m : ℕ} (p : Plan) (H : ShellTicket.Table p) (v : Site p) (fit : m ≤ 2 ^ 64)
  (i : Fin m) (d : Cryptix.CertiBlake2b.Digest64),
  Vector.get (ShellTicket.window p (ShellTicket.refresh p H (ShellTicket.lane p v fit i) d) v fit) i = d
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.window_selected

/--
info: @ShellTicket.window_other : ∀ {m : ℕ} (p : Plan) (H : ShellTicket.Table p) (v : Site p) (fit : m ≤ 2 ^ 64) (i : Fin m)
  (d : Cryptix.CertiBlake2b.Digest64) {j : Fin m},
  j ≠ i →
    Vector.get (ShellTicket.window p (ShellTicket.refresh p H (ShellTicket.lane p v fit i) d) v fit) j =
      H (ShellTicket.lane p v fit j)
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.window_other

/--
info: @ShellTicket.window_update : ∀ {m : ℕ} (p : Plan) (H : ShellTicket.Table p) (v : Site p) (fit : m ≤ 2 ^ 64) (i : Fin m)
  (d : Cryptix.CertiBlake2b.Digest64),
  Vector.get (ShellTicket.window p (ShellTicket.refresh p H (ShellTicket.lane p v fit i) d) v fit) =
    Function.update (Vector.get (ShellTicket.window p (ShellTicket.keys p H) v fit)) i d
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.window_update

/--
info: @ShellTicket.window_blake : ∀ {m : ℕ} (p : Plan) (v : Site p) (fit : m ≤ 2 ^ 64) (i : Fin m),
  Cryptix.CertiAkita.Fp128.UnitShell.draw (atSite p v)
      (Vector.get (ShellTicket.window p (ShellTicket.keys p (blake p ∘ ⇑(address p))) v fit) i) =
    challenge p ((address p) (ShellTicket.lane p v fit i))
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.window_blake

/--
info: @ShellTicket.neighbors_iff : ∀ {m : ℕ} (p : Plan) (H : ShellTicket.Table p) (v : Site p) (fit : m ≤ 2 ^ 64) (i : Fin m)
  (d e : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.Fp128.UnitShell.Recover.neighbors (atSite p v) i
        (ShellTicket.window p (ShellTicket.refresh p H (ShellTicket.lane p v fit i) d) v fit)
        (ShellTicket.window p (ShellTicket.refresh p H (ShellTicket.lane p v fit i) e) v fit) =
      true ↔
    Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p v) d ≠ Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p v) e
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.neighbors_iff

/--
info: @ShellTicket.recover : ∀ {m n r h : ℕ} (p : Plan) (H : ShellTicket.Table p) (v : Site p) (fit : m ≤ 2 ^ 64) (i : Fin m)
  (d e : Cryptix.CertiBlake2b.Digest64)
  {A : Cryptix.CertiAkita.RingMatrix Cryptix.CertiAkita.Fp128.q (h * (atSite p v).d) r n}
  {images : Vector (Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns (atSite p v) h r) m}
  {z w : Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns (atSite p v) h n},
  0 < h →
    Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p v) d ≠ Cryptix.CertiAkita.Fp128.UnitShell.slot (atSite p v) e →
      Cryptix.CertiAkita.Fp128.UnitShell.Recover.check (atSite p v) h A images
            (ShellTicket.window p (ShellTicket.refresh p H (ShellTicket.lane p v fit i) d) v fit) z =
          true →
        Cryptix.CertiAkita.Fp128.UnitShell.Recover.check (atSite p v) h A images
              (ShellTicket.window p (ShellTicket.refresh p H (ShellTicket.lane p v fit i) e) v fit) w =
            true →
          have y := Cryptix.CertiAkita.Fp128.UnitShell.Recover.quotient (atSite p v) h d e z w;
          Cryptix.CertiAkita.Fp128.UnitShell.Recover.extract? (atSite p v) h A images i
                (ShellTicket.window p (ShellTicket.refresh p H (ShellTicket.lane p v fit i) d) v fit)
                (ShellTicket.window p (ShellTicket.refresh p H (ShellTicket.lane p v fit i) e) v fit) z w =
              some y ∧
            Cryptix.CertiAkita.Fp128.UnitShell.Recover.image A y = images.get i
-/
#guard_msgs (whitespace := lax) in
#check @ShellTicket.recover

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.at_lane' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.at_lane

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.at_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.at_blake

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.at_selected' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.at_selected

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.at_other' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.at_other

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.keys_update' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.keys_update

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.accept_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.accept_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.start_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.start_unit

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.read_packet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.read_packet

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.weight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.weight_nonneg

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.weight_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.weight_total

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.calls_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.calls_exact

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.branch_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.branch_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.slot_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.slot_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.game_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.game_eq

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.one_shot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.one_shot

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.shot_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.shot_bounds

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.mean_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.mean_const

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.mean_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.mean_mono

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.mean_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.mean_add

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.mean_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.mean_scale

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.mean_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.mean_bounds

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.of_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.of_linear

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.lane_injective' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.lane_injective

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.coordinates' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.coordinates

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.window_get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.window_get

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.window_original' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.window_original

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.window_selected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.window_selected

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.window_other' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.window_other

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.window_update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.window_update

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.window_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.window_blake

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.neighbors_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.neighbors_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellTicket.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellTicket.recover
