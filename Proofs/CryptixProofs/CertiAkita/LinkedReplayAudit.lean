import CryptixProofs.CertiAkita.LinkedPathBound
import CryptixProofs.CertiAkita.LinkedReplay

/-!
# Replay and query cost for a selected path

The message list, copied predecessor fields and final stream determine the
measured event and its bound.
-/

open Cryptix.CertiAkita.Qrom

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Chain.Address : Type → ℕ → Type :=
fun M k => Linked.Address M Unit k
-/
#guard_msgs (whitespace := lax) in
#print Chain.Address

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Chain.Oracle : Type → ℕ → Type :=
fun M k => Chain.Address M k → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Chain.Oracle

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Chain.Program.{u_1} : Type → ℕ → Type u_1 → Type u_1 :=
fun M k => Cryptix.CertiFRI.Oracle.OracleComp fun x => Chain.Row k
-/
#guard_msgs (whitespace := lax) in
#print Chain.Program

/--
info: def Cryptix.CertiAkita.Qrom.Chain.scalar : {M : Type} → {k : ℕ} → (Chain.Key M → Chain.Row k) → Chain.Oracle M k :=
fun {M} {k} T => Function.uncurry T ∘ ⇑Linked.lane
-/
#guard_msgs (whitespace := lax) in
#print Chain.scalar

/--
info: def Cryptix.CertiAkita.Qrom.Chain.price : ℕ → ℕ → ℝ → ℝ :=
fun Q V ε =>
  have N := Q + 1 + V;
  8 * ↑N ^ 2 * max ε (2 * ↑N / 2 ^ 512) + 2 * ↑V / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#print Chain.price

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Chain.Steps : Type → Type :=
fun M => List (Cryptix.CertiBlake2b.Digest64 → M)
-/
#guard_msgs (whitespace := lax) in
#print Chain.Steps

/--
info: def Cryptix.CertiAkita.Qrom.Chain.copied : {M : Type} → (M → Cryptix.CertiBlake2b.Digest64) → Chain.Steps M → Prop :=
fun {M} prev st => ∀ f ∈ st, ∀ (d : Cryptix.CertiBlake2b.Digest64), prev (f d) = d
-/
#guard_msgs (whitespace := lax) in
#print Chain.copied

/--
info: def Cryptix.CertiAkita.Qrom.Chain.book : {M : Type} →
  {k : ℕ} →
    Chain.Oracle M k →
      Chain.Steps M → List M → Cryptix.CertiBlake2b.Digest64 → List M × Cryptix.CertiBlake2b.Digest64 :=
fun {M} {k} F x x_1 x_2 =>
  List.brecOn (motive := fun x => List M → Cryptix.CertiBlake2b.Digest64 → List M × Cryptix.CertiBlake2b.Digest64) x
    (Chain.book._f F) x_1 x_2
-/
#guard_msgs (whitespace := lax) in
#print Chain.book

/--
info: def Cryptix.CertiAkita.Qrom.Chain.check : {M : Type} →
  {k : ℕ} → Chain.Steps M → Cryptix.CertiBlake2b.Digest64 → Chain.Program M k Unit :=
fun {M} {k} x x_1 =>
  List.brecOn (motive := fun x => Cryptix.CertiBlake2b.Digest64 → Chain.Program M k Unit) x Chain.check._f x_1
-/
#guard_msgs (whitespace := lax) in
#print Chain.check

/--
info: def Cryptix.CertiAkita.Qrom.Chain.hit : {M : Type} →
  {k : ℕ} →
    (List M → Chain.Row k → Prop) →
      {W : Type} → (W → Chain.Steps M) → Cryptix.CertiBlake2b.Digest64 → W → Chain.Oracle M k → Prop :=
fun {M} {k} test {W} fs initial w F =>
  have p := Chain.book F (fs w) [] initial;
  test p.1 fun i => F (Sum.inr (((), p.2), i))
-/
#guard_msgs (whitespace := lax) in
#print Chain.hit

/--
info: @Chain.bound : ∀ {M : Type} {k : ℕ} (prev : M → Cryptix.CertiBlake2b.Digest64) (n : ℕ)
  (test : List M → Chain.Row k → Prop) {W α : Type} [inst : Fintype W] [inst_1 : Fintype M] [inst_2 : DecidableEq M]
  (comp : W → Chain.Program M k α) (P : W → Chain.Oracle M k → Prop)
  (A : Prover (Chain.Address M k) Cryptix.CertiBlake2b.Digest64 W) (Q V : ℕ) {ε : ℝ},
  0 ≤ ε →
    (∀ (ms : List M), ms.length = n → Cryptix.CertiFRI.Oracle.FractionLE (test ms) ε) →
      (∀ (w : W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (comp w) V) →
        witnesses comp (fun w H => P w (Chain.scalar H)) (Chain.bad prev n test) →
          probability A Cryptix.CertiAkita.Qrom.xor Q P ≤ Chain.price Q V ε
-/
#guard_msgs (whitespace := lax) in
#check @Chain.bound

/--
info: @Chain.budget : ∀ {M : Type} {k : ℕ} (fs : Chain.Steps M) (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (Chain.check fs d) (List.length fs + 1)
-/
#guard_msgs (whitespace := lax) in
#check @Chain.budget

/--
info: @Chain.history : ∀ {M : Type} {k : ℕ} (prev : M → Cryptix.CertiBlake2b.Digest64) (fs : Chain.Steps M),
  Chain.copied prev fs →
    ∀ (T : Chain.Key M → Chain.Row k) (D : Chain.DB M k) (ms : List M) (d : Cryptix.CertiBlake2b.Digest64),
      Chain.path prev D ms d →
        (∀ (x : Chain.Key M) (y : Chain.Row k),
            (x, y) ∈ Cryptix.CertiAkita.OracleReplay.trace T (Chain.check fs d) → D x = some y) →
          have p := Chain.book (Chain.scalar T) fs ms d;
          Chain.path prev D p.1 p.2 ∧
            p.1.length = List.length fs + ms.length ∧ D (Chain.last p.2) = some (T (Chain.last p.2))
-/
#guard_msgs (whitespace := lax) in
#check @Chain.history

/--
info: @Chain.records : ∀ {M : Type} {k : ℕ} (prev : M → Cryptix.CertiBlake2b.Digest64) (n : ℕ)
  (test : List M → Chain.Row k → Prop) {W : Type} (fs : W → Chain.Steps M) (initial : Cryptix.CertiBlake2b.Digest64),
  (∀ (w : W), Chain.copied prev (fs w)) →
    (∀ (w : W), List.length (fs w) = n) →
      witnesses (fun w => Chain.check (fs w) initial) (fun w T => Chain.hit test fs initial w (Chain.scalar T))
        (Chain.bad prev n test)
-/
#guard_msgs (whitespace := lax) in
#check @Chain.records

/--
info: @Chain.estimate : ∀ {M : Type} {k : ℕ} (prev : M → Cryptix.CertiBlake2b.Digest64) (n : ℕ)
  (test : List M → Chain.Row k → Prop) {W : Type} (fs : W → Chain.Steps M) (initial : Cryptix.CertiBlake2b.Digest64)
  [inst : Fintype M] [inst_1 : DecidableEq M] [inst_2 : Fintype W]
  (A : Prover (Chain.Address M k) Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ) {ε : ℝ},
  0 ≤ ε →
    (∀ (ms : List M), ms.length = n → Cryptix.CertiFRI.Oracle.FractionLE (test ms) ε) →
      (∀ (w : W), Chain.copied prev (fs w)) →
        (∀ (w : W), List.length (fs w) = n) →
          probability A Cryptix.CertiAkita.Qrom.xor Q (Chain.hit test fs initial) ≤ Chain.price Q (n + 1) ε
-/
#guard_msgs (whitespace := lax) in
#check @Chain.estimate

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.bound

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.budget' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.budget

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.history' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.history

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.records' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.records

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.estimate
