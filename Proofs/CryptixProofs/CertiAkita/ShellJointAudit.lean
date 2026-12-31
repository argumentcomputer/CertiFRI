import CryptixProofs.CertiAkita.ShellJointClient

/-!
# Joint recovery audit

Pin the actual record, checker and failure predicates, the repeated
measurement law, costs and theorems used to certify the three outputs.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Shallow
open Cryptix.CertiAkita.Shallow.ShellJoint
open Cryptix.CertiAkita.Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.blocks : {u : Profile} → {h m n : ℕ} → Transcript u h m n → Grid u h m n :=
fun {u} {h m n} t => Vector.ofFn fun i => Recover.quotient u h (t i).d (t i).e (t i).a (t i).b
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.blocks

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.verify : {u : Profile} →
  {h m n r : ℕ} → RingMatrix Fp128.q (h * u.d) r n → Grid u h m r → Recover.Digests m → ℕ → Transcript u h m n → Bool :=
fun {u} {h m n r} A images base height t =>
  decide (0 < h) && decide (∀ (i : Fin m), slot u (t i).d ≠ slot u (t i).e) &&
    decide
      (∀ (i : Fin m) (s : Bool), Bind.boundedCheck u h height A images ((t i).window base i s) ((t i).value s) = true)
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.verify

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Matches : {u : Profile} →
  {h m n : ℕ} → Recover.Digests m → Transcript u h m n → Grid u h m n → Prop :=
fun {u} {h m n} base t x => ∀ (i : Fin m) (s : Bool), predicts base t x i s = (t i).value s
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.Matches

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Opens : {u : Profile} →
  {h m b r : ℕ} →
    ℕ →
      (depth : ℕ) →
        RingMatrix Fp128.q (h * u.d) r (depth * b) →
          Grid u h m r → Recover.Digests m → Transcript u h m (depth * b) → Grid u h m b → Prop :=
fun {u} {h m b r} radius depth A images base t x =>
  Recover.publicImages A (ShellJoint.encode radius depth x) = images ∧ Matches base t (ShellJoint.encode radius depth x)
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.Opens

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.canonical : {u : Profile} →
  {h m b : ℕ} → ℕ → (depth : ℕ) → Grid u h m (depth * b) → Bool :=
fun {u} {h m b} radius depth y => decide (∀ (i : Fin m), Bind.recoded radius depth (Vector.get y i) = true)
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.canonical

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.recover? : {u : Profile} →
  {h m b r : ℕ} →
    ℕ →
      (depth : ℕ) →
        RingMatrix Fp128.q (h * u.d) r (depth * b) →
          Grid u h m r → Recover.Digests m → ℕ → Transcript u h m (depth * b) → Option (Grid u h m b) :=
fun {u} {h m b r} radius depth A images base height t =>
  if verify A images base height t = true then
    have y := blocks t;
    if
        (canonical radius depth y && decide (∀ (i : Fin m) (s : Bool), predicts base t y i s = (t i).value s)) =
          true then
      some (ShellJoint.decode radius depth y)
    else none
  else none
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.recover?

/--
info: structure Cryptix.CertiAkita.Shallow.ShellJoint.Layout {u : Profile} (s : ShellTicket.Rows u) : Type
number of parameters: 2
fields:
  Cryptix.CertiAkita.Shallow.ShellJoint.Layout.radius : ℕ
  Cryptix.CertiAkita.Shallow.ShellJoint.Layout.depth : ℕ
  Cryptix.CertiAkita.Shallow.ShellJoint.Layout.width : ℕ
  Cryptix.CertiAkita.Shallow.ShellJoint.Layout.shape : s.n = self.depth * self.width
  Cryptix.CertiAkita.Shallow.ShellJoint.Layout.positive : 0 < self.radius
  Cryptix.CertiAkita.Shallow.ShellJoint.Layout.room : 2 * self.radius < Fp128.q
  Cryptix.CertiAkita.Shallow.ShellJoint.Layout.cover : Fp128.q ≤ (2 * self.radius) ^ self.depth
constructor:
  Cryptix.CertiAkita.Shallow.ShellJoint.Layout.mk {u : Profile} {s : ShellTicket.Rows u} (radius depth width : ℕ)
    (shape : s.n = depth * width) (positive : 0 < radius) (room : 2 * radius < Fp128.q)
    (cover : Fp128.q ≤ (2 * radius) ^ depth) : ShellJoint.Layout s
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.Layout

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.entry : {u : Profile} →
  {s : ShellTicket.Rows u} → {Q : ℕ} → Record s Q → Pair u s.h s.n :=
fun {u} {s} {Q} z => { d := z.2.1, e := z.2.2.1, a := z.2.2.2.1, b := z.2.2.2.2 }
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.entry

/--
info: structure Cryptix.CertiAkita.Shallow.ShellJoint.Machine (p : Plan) (B W : Type) [Fintype W] : Type
number of parameters: 4
fields:
  Cryptix.CertiAkita.Shallow.ShellJoint.Machine.rows : (v : Site p) → ShellTicket.Rows (atSite p v)
  Cryptix.CertiAkita.Shallow.ShellJoint.Machine.limits : Site p → ℕ
  Cryptix.CertiAkita.Shallow.ShellJoint.Machine.choose : Fin (2 ^ 64) → B → Lane p
  Cryptix.CertiAkita.Shallow.ShellJoint.Machine.extra : B → ScalarProgram p Bool
  Cryptix.CertiAkita.Shallow.ShellJoint.Machine.value : (x : Lane p) → B → (self.rows x.1).Value
  Cryptix.CertiAkita.Shallow.ShellJoint.Machine.packet : W → B
  Cryptix.CertiAkita.Shallow.ShellJoint.Machine.prover : Qrom.Prover (Lane p) Digest64 W
  Cryptix.CertiAkita.Shallow.ShellJoint.Machine.Q : ℕ
  Cryptix.CertiAkita.Shallow.ShellJoint.Machine.Nv : ℕ
  Cryptix.CertiAkita.Shallow.ShellJoint.Machine.restore : Bool
constructor:
  Cryptix.CertiAkita.Shallow.ShellJoint.Machine.mk {p : Plan} {B W : Type} [Fintype W]
    (rows : (v : Site p) → ShellTicket.Rows (atSite p v)) (limits : Site p → ℕ) (choose : Fin (2 ^ 64) → B → Lane p)
    (extra : B → ScalarProgram p Bool) (value : (x : Lane p) → B → (rows x.1).Value) (packet : W → B)
    (prover : Qrom.Prover (Lane p) Digest64 W) (Q Nv : ℕ) (restore : Bool) : Machine p B W
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.Machine

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.test : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Machine p B W → Fin (2 ^ 64) → B → ScalarProgram p Bool :=
fun {p} {B W} [Fintype W] M j => ShellCost.rowCheck p M.rows M.limits (M.choose j) M.extra M.value
-/
#guard_msgs (whitespace := lax) in
#print Machine.test

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.Budget : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Machine p B W → Prop :=
fun {p} {B W} [Fintype W] M =>
  ∀ (j : Fin (2 ^ 64)) (b : B), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (M.test j b) M.Nv
-/
#guard_msgs (whitespace := lax) in
#print Machine.Budget

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.target : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (M : Machine p B W) → (v : Site p) → Fin (M.rows v).m → Lane p :=
fun {p} {B W} [Fintype W] M v i => ShellTicket.lane p v ⋯ i
-/
#guard_msgs (whitespace := lax) in
#print Machine.target

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.event : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Machine p B W → Site p → W → ShellTicket.Table p → Prop :=
fun {p} {B W} [Fintype W] M v w H =>
  ∀ (i : Fin (M.rows v).m),
    have x := M.target v i;
    M.choose x.2 (M.packet w) = x ∧ ShellCost.predicate (M.test x.2) (M.packet w) (ShellTicket.keys p H)
-/
#guard_msgs (whitespace := lax) in
#print Machine.event

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.acceptance : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Machine p B W → Site p → ℝ :=
fun {p} {B W} [Fintype W] M v => Qrom.probability M.prover Qrom.xor M.Q (M.event v)
-/
#guard_msgs (whitespace := lax) in
#print Machine.acceptance

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.branch : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (M : Machine p B W) → ShellTicket.Table p → (v : Site p) → Fin (M.rows v).m → Record (M.rows v) M.Q → ℝ :=
fun {p} {B W} [Fintype W] M H v i z =>
  let x := ShellTicket.lane p v ⋯ i;
  ShellCost.result M.packet (M.choose x.2) (M.test x.2) M.value M.prover M.Q M.Nv M.restore H z.1 x (entry z).d
    (entry z).e (entry z).a (entry z).b
-/
#guard_msgs (whitespace := lax) in
#print Machine.branch

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.mass : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (M : Machine p B W) → ShellTicket.Table p → (v : Site p) → Fin (M.rows v).m → Record (M.rows v) M.Q → ℝ :=
fun {p} {B W} [Fintype W] M H v i z =>
  if slot (atSite p v) (entry z).d = slot (atSite p v) (entry z).e then 0
  else
    M.branch H v i z / ↑(Fintype.card Digest64) / ↑(Fintype.card Digest64) / ↑(Fintype.card (Qrom.Reprogram.Slot M.Q))
-/
#guard_msgs (whitespace := lax) in
#print Machine.mass

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.joint : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (M : Machine p B W) → ShellTicket.Table p → (v : Site p) → M.Log v → ℝ :=
fun {p} {B W} [Fintype W] M H v z => ∏ i, M.mass H v i (z i)
-/
#guard_msgs (whitespace := lax) in
#print Machine.joint

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.collision : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (M : Machine p B W) → ShellTicket.Table p → (v : Site p) → Fin (M.rows v).m → ℝ :=
fun {p} {B W} [Fintype W] M H v i =>
  have x := M.target v i;
  Cryptix.CertiFRI.Oracle.Program.avg fun j =>
    Cryptix.CertiFRI.Oracle.Program.avg fun d =>
      have f := ShellCost.responseMass M.packet (M.choose x.2) (M.test x.2) M.value M.prover M.Q M.Nv H j x d;
      ∑ a, ∑ b, if ShellCost.validates p M.rows M.limits x a b = true then f a * f b else 0
-/
#guard_msgs (whitespace := lax) in
#print Machine.collision

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.evidence : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Machine p B W → Site p → ℝ :=
fun {p} {B W} [Fintype W] M v => ∑ i, Cryptix.CertiFRI.Oracle.Program.avg fun H => M.collision H v i
-/
#guard_msgs (whitespace := lax) in
#print Machine.evidence

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.first : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (M : Machine p B W) → ShellTicket.Table p → (v : Site p) → Fin (M.rows v).m → Record (M.rows v) M.Q → ℕ → ℝ :=
fun {p} {B W} [Fintype W] M H v i z x => Nat.brecOn x (Machine.first._f M H v i z)
-/
#guard_msgs (whitespace := lax) in
#print Machine.first

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.repeated : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (M : Machine p B W) → ShellTicket.Table p → (v : Site p) → ℕ → M.Log v → ℝ :=
fun {p} {B W} [Fintype W] M H v R a => ∏ k, M.first H v k (a k) R
-/
#guard_msgs (whitespace := lax) in
#print Machine.repeated

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.total : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → Machine p B W → Site p → ℕ → ℝ :=
fun {p} {B W} [Fintype W] M v R => Cryptix.CertiFRI.Oracle.Program.avg fun G => ∑ a, M.repeated G v R a
-/
#guard_msgs (whitespace := lax) in
#print Machine.total

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.score : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] → (M : Machine p B W) → (v : Site p) → ℕ → (ShellTicket.Table p → M.Log v → Bool) → ℝ :=
fun {p} {B W} [Fintype W] M v R test =>
  Cryptix.CertiFRI.Oracle.Program.avg fun H => ∑ a, M.repeated H v R a * flag (test H a)
-/
#guard_msgs (whitespace := lax) in
#print Machine.score

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.sourceMass : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (M : Machine p B W) → (v : Site p) → ShellJoint.Layout (M.rows v) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] M v L R =>
  M.score v R fun H a => (Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H) (M.process v L a)).1.isSome
-/
#guard_msgs (whitespace := lax) in
#print Machine.sourceMass

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.badMass : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (M : Machine p B W) → (v : Site p) → ShellJoint.Layout (M.rows v) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] M v L R =>
  M.score v R fun H a => (Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H) (M.process v L a)).2.1.isSome
-/
#guard_msgs (whitespace := lax) in
#print Machine.badMass

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.witnessMass : {p : Plan} →
  {B W : Type} → [inst : Fintype W] → (M : Machine p B W) → (v : Site p) → ShellJoint.Layout (M.rows v) → ℕ → ℝ :=
fun {p} {B W} [Fintype W] M v L R =>
  M.score v R fun H a => (Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H) (M.process v L a)).2.2.isSome
-/
#guard_msgs (whitespace := lax) in
#print Machine.witnessMass

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.bad? : {u : Profile} →
  {h m b : ℕ} → ℕ → (depth : ℕ) → Transcript u h m (depth * b) → Option (Fin m) :=
fun {u} {h m b} radius depth t =>
  List.find? (fun i => !Bind.recoded radius depth (Vector.get (blocks t) i)) (List.finRange m)
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.bad?

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.culprit? : {u : Profile} →
  {h m b r : ℕ} →
    ℕ →
      (depth : ℕ) →
        RingMatrix Fp128.q (h * u.d) r (depth * b) →
          Recover.Digests m → ℕ → Transcript u h m (depth * b) → Option (Fin m × Bool) :=
fun {u} {h m b r} radius depth A base ht t =>
  if canonical radius depth (blocks t) = true then
    List.find? (fun k => Bind.validate A (ht + Bind.foldHeight u m radius) (difference base t k.1 k.2)) (indices m)
  else none
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.culprit?

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.witness? : {u : Profile} →
  {h m b r : ℕ} →
    ℕ →
      (depth : ℕ) →
        RingMatrix Fp128.q (h * u.d) r (depth * b) →
          Recover.Digests m → ℕ → Transcript u h m (depth * b) → Option (Bind.Witness (h * u.d) (depth * b)) :=
fun {u} {h m b r} radius depth A base ht t =>
  Option.map (fun k => difference base t k.1 k.2) (culprit? radius depth A base ht t)
-/
#guard_msgs (whitespace := lax) in
#print ShellJoint.witness?

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.process : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (M : Machine p B W) →
        (v : Site p) →
          (L : ShellJoint.Layout (M.rows v)) →
            M.Log v →
              ScalarProgram p
                (Option (Grid (atSite p v) (M.rows v).h (M.rows v).m L.width) ×
                  Option (Fin (M.rows v).m) ×
                    Option (Bind.Witness ((M.rows v).h * (atSite p v).d) (L.depth * L.width))) :=
fun {p} {B W} [Fintype W] M v L a =>
  ShellTicket.readAll p (fun i => (address p) (M.target v i)) fun ds => M.report v L a (Vector.ofFn ds)
-/
#guard_msgs (whitespace := lax) in
#print Machine.process

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.report : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] →
      (M : Machine p B W) →
        (v : Site p) →
          (L : ShellJoint.Layout (M.rows v)) →
            M.Log v →
              Recover.Digests (M.rows v).m →
                Option (Grid (atSite p v) (M.rows v).h (M.rows v).m L.width) ×
                  Option (Fin (M.rows v).m) ×
                    Option (Bind.Witness ((M.rows v).h * (atSite p v).d) (L.depth * L.width)) :=
fun {p} {B W} [Fintype W] M v L a base =>
  have t := L.view (entry ∘ a);
  (recover? L.radius L.depth L.matrix (M.rows v).images base (M.limits v) t, bad? L.radius L.depth t,
    witness? L.radius L.depth L.matrix base (M.limits v) t)
-/
#guard_msgs (whitespace := lax) in
#print Machine.report

/--
info: def Cryptix.CertiAkita.Shallow.ShellJoint.Machine.trialCalls : {p : Plan} →
  {B W : Type} →
    [inst : Fintype W] → (M : Machine p B W) → (v : Site p) → Fin (M.rows v).m → Record (M.rows v) M.Q → ℕ :=
fun {p} {B W} [Fintype W] M v i z =>
  let x := M.target v i;
  have out := fun x_1 => M.value x;
  if M.restore = true then
    (ShellCost.runBoth M.packet (M.choose x.2) (M.test x.2) out M.prover M.Q M.Nv z.1 x (entry z).d (entry z).e
        (entry z).a (entry z).b).calls
  else
    (ShellCost.runLast M.packet (M.choose x.2) (M.test x.2) out M.prover M.Q M.Nv z.1 x (entry z).d (entry z).e
        (entry z).a (entry z).b).calls
-/
#guard_msgs (whitespace := lax) in
#print Machine.trialCalls

/--
info: @verify_iff : ∀ {u : Profile} {h m n r : ℕ} (A : RingMatrix Fp128.q (h * u.d) r n) (images : Grid u h m r)
  (base : Recover.Digests m) (height : ℕ) (t : Transcript u h m n),
  verify A images base height t = true ↔ Checked A images base height t
-/
#guard_msgs (whitespace := lax) in
#check @ShellJoint.verify_iff

/--
info: @Checked.verified : ∀ {u : Profile} {h m n r : ℕ} {A : RingMatrix Fp128.q (h * u.d) r n} {images : Grid u h m r}
  {base : Recover.Digests m} {height : ℕ} {t : Transcript u h m n},
  Checked A images base height t →
    ∀ (i : Fin m),
      Recover.extract? u h A images i ((t i).window base i false) ((t i).window base i true) (t i).a (t i).b =
        some (Vector.get (blocks t) i)
-/
#guard_msgs (whitespace := lax) in
#check @Checked.verified

/--
info: @Checked.opens : ∀ {u : Profile} {h m n r : ℕ} {A : RingMatrix Fp128.q (h * u.d) r n} {images : Grid u h m r}
  {base : Recover.Digests m} {height : ℕ} {t : Transcript u h m n},
  Checked A images base height t → Recover.publicImages A (blocks t) = images
-/
#guard_msgs (whitespace := lax) in
#check @Checked.opens

/--
info: @Checked.forced : ∀ {u : Profile} {h m n r : ℕ} {A : RingMatrix Fp128.q (h * u.d) r n} {images : Grid u h m r}
  {base : Recover.Digests m} {height : ℕ} {t : Transcript u h m n},
  Checked A images base height t → ∀ {x : Grid u h m n}, Matches base t x → blocks t = x
-/
#guard_msgs (whitespace := lax) in
#check @Checked.forced

/--
info: @recover_iff : ∀ {u : Profile} {h m b r radius depth : ℕ} {A : RingMatrix Fp128.q (h * u.d) r (depth * b)}
  {images : Grid u h m r} {base : Recover.Digests m} {height : ℕ} {t : Transcript u h m (depth * b)},
  0 < radius →
    Fp128.q ≤ (2 * radius) ^ depth →
      ∀ {x : Grid u h m b},
        recover? radius depth A images base height t = some x ↔
          Checked A images base height t ∧ Opens radius depth A images base t x
-/
#guard_msgs (whitespace := lax) in
#check @ShellJoint.recover_iff

/--
info: @unique : ∀ {u : Profile} {h m b r radius depth : ℕ} {A : RingMatrix Fp128.q (h * u.d) r (depth * b)}
  {images : Grid u h m r} {base : Recover.Digests m} {height : ℕ} {t : Transcript u h m (depth * b)},
  0 < radius →
    Fp128.q ≤ (2 * radius) ^ depth →
      Checked A images base height t →
        ∀ {x y : Grid u h m b}, Opens radius depth A images base t x → Opens radius depth A images base t y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @ShellJoint.unique

/--
info: @ShellJoint.failure : ∀ {u : Profile} {h m b r radius depth : ℕ} {A : RingMatrix Fp128.q (h * u.d) r (depth * b)}
  {images : Grid u h m r} {base : Recover.Digests m} {height : ℕ} {t : Transcript u h m (depth * b)},
  Checked A images base height t →
    0 < radius →
      2 * radius < Fp128.q →
        Fp128.q ≤ (2 * radius) ^ depth →
          recover? radius depth A images base height t = none →
            (¬∃ x, Opens radius depth A images base t x) ∧
              ((∃ i, Bind.recoded radius depth (Vector.get (blocks t) i) = false) ∨
                canonical radius depth (blocks t) = true ∧
                  (¬∃ x, Matches base t x) ∧
                    ∃ i s, Bind.validate A (height + Bind.foldHeight u m radius) (difference base t i s) = true)
-/
#guard_msgs (whitespace := lax) in
#check @ShellJoint.failure

/--
info: @agree_or_validate : ∀ {u : Profile} {h m b r radius depth ht ht' : ℕ} {A : RingMatrix Fp128.q (h * u.d) r (depth * b)}
  {images : Grid u h m r} {ds es : Recover.Digests m} {t t' : Transcript u h m (depth * b)},
  0 < radius →
    2 * radius < Fp128.q →
      Fp128.q ≤ (2 * radius) ^ depth →
        ∀ {x y : Grid u h m b},
          recover? radius depth A images ds ht t = some x →
            recover? radius depth A images es ht' t' = some y →
              x = y ∨
                ∃ i,
                  Bind.validate A (2 * radius - 1)
                      (Bind.difference (Vector.get (blocks t) i) (Vector.get (blocks t') i)) =
                    true
-/
#guard_msgs (whitespace := lax) in
#check @ShellJoint.agree_or_validate

/--
info: @extend : ∀ {u : Profile} {h m b r radius depth ht ht' : ℕ} {A : RingMatrix Fp128.q (h * u.d) r (depth * b)}
  {images : Grid u h m r} {ds es : Recover.Digests m} {t : Transcript u h m (depth * b)},
  0 < radius →
    2 * radius < Fp128.q →
      Checked A images ds ht t →
        canonical radius depth (blocks t) = true →
          ∀ {z : Recover.Columns u h (depth * b)},
            Bind.boundedCheck u h ht' A images es z = true →
              z = Recover.fold u h es (blocks t) ∨
                Bind.validate A (ht' + Bind.foldHeight u m radius)
                    (Bind.difference z (Recover.fold u h es (blocks t))) =
                  true
-/
#guard_msgs (whitespace := lax) in
#check @ShellJoint.extend

/--
info: @Machine.support : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (H : ShellTicket.Table p)
  (v : Site p),
  M.Budget →
    ∀ (i : Fin (M.rows v).m) (z : Record (M.rows v) M.Q),
      M.mass H v i z ≠ 0 →
        let s := M.rows v;
        have a := entry z;
        slot (atSite p v) a.d ≠ slot (atSite p v) a.e ∧
          ∀ (side : Bool),
            Bind.boundedCheck (atSite p v) s.h (M.limits v) s.A s.images (a.window (M.base H v) i side) (a.value side) =
              true
-/
#guard_msgs (whitespace := lax) in
#check @Machine.support

/--
info: @Machine.images : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (H : ShellTicket.Table p)
  (v : Site p),
  M.Budget →
    ∀ (z : M.Log v), M.joint H v z ≠ 0 → Recover.publicImages (M.rows v).A (blocks (entry ∘ z)) = (M.rows v).images
-/
#guard_msgs (whitespace := lax) in
#check @Machine.images

/--
info: @Machine.law : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p),
  M.probability v = Cryptix.CertiFRI.Oracle.Program.avg fun G => ∏ k, M.marginal G v k
-/
#guard_msgs (whitespace := lax) in
#check @Machine.law

/--
info: @Machine.event_iff : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p) (w : W)
  (H : ShellTicket.Table p),
  M.event v w H ↔
    ∀ (i : Fin (M.rows v).m),
      let x := M.target v i;
      let s := M.rows v;
      M.choose x.2 (M.packet w) = x ∧
        ShellCost.predicate M.extra (M.packet w) (ShellTicket.keys p H) ∧
          Bind.boundedCheck (atSite p v) s.h (M.limits v) s.A s.images (M.base H v) (M.value x (M.packet w)) = true
-/
#guard_msgs (whitespace := lax) in
#check @Machine.event_iff

/--
info: @Machine.coverage : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p) {η g : ℝ},
  M.Budget →
    0 < η →
      0 ≤ g →
        M.acceptance v ≤
          M.overlapRate v g +
            (↑(M.rows v).m * (ShellTicket.factor M.Q * (ShellTicket.rate + g + η)) + M.evidence v / η ^ 2)
-/
#guard_msgs (whitespace := lax) in
#check @Machine.coverage

/--
info: @Machine.joint_lower : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p) {η g : ℝ},
  M.Budget →
    0 < η →
      0 ≤ g →
        (g ^ 3) ^ (M.rows v).m *
            (M.acceptance v -
              (↑(M.rows v).m * (ShellTicket.factor M.Q * (ShellTicket.rate + g + η)) + M.evidence v / η ^ 2)) ≤
          M.probability v
-/
#guard_msgs (whitespace := lax) in
#check @Machine.joint_lower

/--
info: @Machine.amplified : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p),
  M.Budget →
    ∀ {g η : ℝ},
      0 ≤ g →
        g ≤ 1 →
          ∀ (R : ℕ),
            2 * ↑(M.rows v).m ≤ ↑R * g ^ 3 →
              0 < η →
                M.acceptance v ≤
                  ↑(M.rows v).m * (ShellTicket.factor M.Q * (ShellTicket.rate + g + η)) + M.evidence v / η ^ 2 +
                    2 * M.total v R
-/
#guard_msgs (whitespace := lax) in
#check @Machine.amplified

/--
info: @Machine.total_bounds : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p),
  M.Budget → ∀ (R : ℕ), 0 ≤ M.total v R ∧ M.total v R ≤ 1
-/
#guard_msgs (whitespace := lax) in
#check @Machine.total_bounds

/--
info: @Machine.exact_source : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p)
  (L : ShellJoint.Layout (M.rows v)) {H : ShellTicket.Table p} {a : M.Log v}
  {x : Grid (atSite p v) (M.rows v).h (M.rows v).m L.width},
  M.output v L H a = some x →
    have t := L.view (entry ∘ a);
    let s := M.rows v;
    Opens L.radius L.depth L.matrix s.images (M.base H v) t x ∧
      ∀ (y : Grid (atSite p v) (M.rows v).h s.m L.width),
        Opens L.radius L.depth L.matrix s.images (M.base H v) t y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Machine.exact_source

/--
info: @Machine.split : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p)
  (L : ShellJoint.Layout (M.rows v)) (R : ℕ),
  M.Budget → M.total v R = M.sourceMass v L R + M.badMass v L R + M.witnessMass v L R
-/
#guard_msgs (whitespace := lax) in
#check @Machine.split

/--
info: @Machine.single : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p)
  (L : ShellJoint.Layout (M.rows v)),
  M.Budget →
    ∀ {η g : ℝ},
      0 < η →
        0 ≤ g →
          (g ^ 3) ^ (M.rows v).m *
              (M.acceptance v -
                (↑(M.rows v).m * (ShellTicket.factor M.Q * (ShellTicket.rate + g + η)) + M.evidence v / η ^ 2)) ≤
            M.sourceMass v L 1 + M.badMass v L 1 + M.witnessMass v L 1
-/
#guard_msgs (whitespace := lax) in
#check @Machine.single

/--
info: @Machine.multiple : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p)
  (L : ShellJoint.Layout (M.rows v)) (R : ℕ),
  M.Budget →
    ∀ {η g : ℝ},
      0 < η →
        0 ≤ g →
          g ≤ 1 →
            2 * ↑(M.rows v).m ≤ ↑R * g ^ 3 →
              M.acceptance v ≤
                ↑(M.rows v).m * (ShellTicket.factor M.Q * (ShellTicket.rate + g + η)) + M.evidence v / η ^ 2 +
                  2 * (M.sourceMass v L R + M.badMass v L R + M.witnessMass v L R)
-/
#guard_msgs (whitespace := lax) in
#check @Machine.multiple

/--
info: @Machine.scaled : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p)
  (L : ShellJoint.Layout (M.rows v)),
  M.Budget →
    (ShellTicket.rate ^ 3) ^ (M.rows v).m *
        (M.acceptance v -
          (3 * ↑(M.rows v).m / 128 * (↑(M.Q + 1) / 2 ^ 128) ^ 2 + M.evidence v / ShellTicket.rate ^ 2)) ≤
      M.sourceMass v L 1 + M.badMass v L 1 + M.witnessMass v L 1
-/
#guard_msgs (whitespace := lax) in
#check @Machine.scaled

/--
info: @Machine.output_flags : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p)
  (L : ShellJoint.Layout (M.rows v)) (a : M.Log v) (H : ShellTicket.Table p),
  have res := Cryptix.CertiFRI.Oracle.OracleComp.run (ShellTicket.keys p H) (M.process v L a);
  res.1.isSome = M.recovered v L H a ∧ res.2.1.isSome = M.badDigits v L H a ∧ res.2.2.isSome = M.validates v L H a
-/
#guard_msgs (whitespace := lax) in
#check @Machine.output_flags

/--
info: @Machine.calls : ∀ {p : Plan} {B W : Type} [inst : Fintype W] (M : Machine p B W) (v : Site p)
  (L : ShellJoint.Layout (M.rows v)) (a : M.Log v) (H : ShellTicket.Table p) (R : ℕ) (logs : Fin R → M.Log v),
  ∑ k, ∑ i, M.trialCalls v i (logs k i) + (OracleReplay.trace (ShellTicket.keys p H) (M.process v L a)).length ≤
    R * ((M.rows v).m * ((if M.restore = true then 4 else 3) * (M.Q + M.Nv))) + (M.rows v).m
-/
#guard_msgs (whitespace := lax) in
#check @Machine.calls

/--
info: @witness_valid : ∀ {u : Profile} {h m b r : ℕ} (radius depth : ℕ) (A : RingMatrix Fp128.q (h * u.d) r (depth * b))
  (base : Recover.Digests m) (ht : ℕ) (t : Transcript u h m (depth * b)) {w : Bind.Witness (h * u.d) (depth * b)},
  witness? radius depth A base ht t = some w →
    (∃ i s, w = difference base t i s) ∧
      Bind.validate A (ht + Bind.foldHeight u m radius) w = true ∧ Bind.Relation A (ht + Bind.foldHeight u m radius) w
-/
#guard_msgs (whitespace := lax) in
#check @ShellJoint.witness_valid

/--
info: @recoding_failed : ∀ {u : Profile} {h m b : ℕ} (radius depth : ℕ) (t : Transcript u h m (depth * b)) {i : Fin m},
  bad? radius depth t = some i → Bind.recoded radius depth (Vector.get (blocks t) i) = false
-/
#guard_msgs (whitespace := lax) in
#check @ShellJoint.recoding_failed

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellJoint.verify_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Checked.verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Checked.verified

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Checked.opens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Checked.opens

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Checked.forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Checked.forced

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.recover_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellJoint.recover_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellJoint.unique

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellJoint.failure

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.agree_or_validate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellJoint.agree_or_validate

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellJoint.extend

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.support

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.images' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.images

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.law

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.event_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.event_iff

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.coverage

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.joint_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.joint_lower

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.amplified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.amplified

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.total_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.total_bounds

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.exact_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.exact_source

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.split

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.single

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.multiple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.multiple

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.scaled

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.output_flags' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.output_flags

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.Machine.calls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Machine.calls

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.witness_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellJoint.witness_valid

/--
info: 'Cryptix.CertiAkita.Shallow.ShellJoint.recoding_failed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ShellJoint.recoding_failed
