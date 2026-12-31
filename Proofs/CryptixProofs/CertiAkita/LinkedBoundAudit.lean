import CryptixProofs.CertiAkita.LinkedProgress
import CryptixProofs.CertiAkita.LinkedStreamBound

/-!
# One absorption and its counter stream

The estimate covers the adaptive choice of a message and both query orders.
The scalar simulation counts the final reads.
-/

open Cryptix.CertiAkita.Qrom

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Linked.Stream : ℕ → Type :=
fun k => Fin (k + 1) → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Linked.Stream

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Linked.Site : Type → Type :=
fun I => I × Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Linked.Site

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Linked.X : Type → Type → Type :=
fun M I => M ⊕ Linked.Site I
-/
#guard_msgs (whitespace := lax) in
#print Linked.X

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Linked.DB : Type → Type → ℕ → Type :=
fun M I k => Linked.X M I → Option (Linked.Stream k)
-/
#guard_msgs (whitespace := lax) in
#print Linked.DB

/--
info: def Cryptix.CertiAkita.Qrom.Linked.child : {M I : Type} →
  {nlanes : ℕ} → (M → I) → M → Linked.Stream nlanes → Linked.Site I :=
fun {M I} {nlanes} level m u => (level m, u 0)
-/
#guard_msgs (whitespace := lax) in
#print Linked.child

/--
info: def Cryptix.CertiAkita.Qrom.Linked.clash : {M I : Type} → {nlanes : ℕ} → (M → I) → Linked.DB M I nlanes → Prop :=
fun {M I} {nlanes} level D =>
  ∃ m n u v, m ≠ n ∧ D (Sum.inl m) = some u ∧ D (Sum.inl n) = some v ∧ Linked.child level m u = Linked.child level n v
-/
#guard_msgs (whitespace := lax) in
#print Linked.clash

/--
info: def Cryptix.CertiAkita.Qrom.Linked.marked : {M I : Type} →
  {nlanes : ℕ} → (M → I) → (M → Linked.Stream nlanes → Prop) → Linked.DB M I nlanes → Prop :=
fun {M I} {nlanes} level test D =>
  ∃ m u v, D (Sum.inl m) = some u ∧ D (Sum.inr (Linked.child level m u)) = some v ∧ test m v
-/
#guard_msgs (whitespace := lax) in
#print Linked.marked

/--
info: def Cryptix.CertiAkita.Qrom.Linked.bad : {M I : Type} →
  {nlanes : ℕ} → (M → I) → (M → Linked.Stream nlanes → Prop) → Linked.DB M I nlanes → Prop :=
fun {M I} {nlanes} level test D => Linked.clash level D ∨ Linked.marked level test D
-/
#guard_msgs (whitespace := lax) in
#print Linked.bad

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Linked.Address : Type → Type → ℕ → Type :=
fun M I k => M ⊕ Linked.Site I × Fin (k + 1)
-/
#guard_msgs (whitespace := lax) in
#print Linked.Address

/--
info: def Cryptix.CertiAkita.Qrom.Linked.check : {M I W : Type} →
  {k : ℕ} → (M → I) → (W → Option M) → W → Cryptix.CertiFRI.Oracle.OracleComp (fun x => Linked.Stream k) Unit :=
fun {M I W} {k} level pick w =>
  match pick w with
  | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
  | some m =>
    Cryptix.CertiFRI.Oracle.OracleComp.queryBind (Sum.inl m) fun u =>
      Cryptix.CertiFRI.Oracle.OracleComp.queryBind (Sum.inr (Linked.child level m u)) fun x =>
        Cryptix.CertiFRI.Oracle.OracleComp.pure ()
-/
#guard_msgs (whitespace := lax) in
#print Linked.check

/--
info: def Cryptix.CertiAkita.Qrom.Linked.event : {M I W : Type} →
  {k : ℕ} → (M → I) → (M → Linked.Stream k → Prop) → (W → Option M) → W → (Linked.X M I → Linked.Stream k) → Prop :=
fun {M I W} {k} level test pick w H =>
  ∃ m, pick w = some m ∧ test m (H (Sum.inr (Linked.child level m (H (Sum.inl m)))))
-/
#guard_msgs (whitespace := lax) in
#print Linked.event

/--
info: def Cryptix.CertiAkita.Qrom.Linked.price : ℕ → ℝ → ℝ :=
fun Q ε => 8 * ↑(Q + 3) ^ 2 * max ε (↑(Q + 3) / 2 ^ 512) + 4 / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#print Linked.price

/--
info: def Cryptix.CertiAkita.Qrom.Linked.hit : {M I W : Type} →
  {k : ℕ} →
    (M → I) →
      (M → Linked.Stream k → Prop) →
        (W → Option M) → W → (Linked.Address M I k → Cryptix.CertiBlake2b.Digest64) → Prop :=
fun {M I W} {k} level test pick w H => ∃ m, pick w = some m ∧ test m fun i => H (Sum.inr ((level m, H (Sum.inl m)), i))
-/
#guard_msgs (whitespace := lax) in
#print Linked.hit

/--
info: def Cryptix.CertiAkita.Qrom.Linked.lane : {M I : Type} → {k : ℕ} → Linked.Address M I k ↪ Linked.X M I × Fin (k + 1) :=
fun {M I} {k} =>
  {
    toFun := fun x =>
      match x with
      | Sum.inl m => (Sum.inl m, 0)
      | Sum.inr (s, i) => (Sum.inr s, i),
    inj' := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Linked.lane

/--
info: @Linked.unique_parent : ∀ {M I : Type} {nlanes : ℕ} {level : M → I} {D : Linked.DB M I nlanes},
  ¬Linked.clash level D →
    ∀ {m n : M} {u v : Linked.Stream nlanes},
      D (Sum.inl m) = some u → D (Sum.inl n) = some v → Linked.child level m u = Linked.child level n v → m = n
-/
#guard_msgs (whitespace := lax) in
#check @Linked.unique_parent

/--
info: @Linked.progress_max : ∀ {M I : Type} {nlanes : ℕ} [inst : DecidableEq M] [inst_1 : DecidableEq I] [inst_2 : Fintype M]
  [inst_3 : Fintype I] (level : M → I) (test : M → Linked.Stream nlanes → Prop) {ε : ℝ},
  0 ≤ ε →
    (∀ (m : M), Cryptix.CertiFRI.Oracle.FractionLE (test m) ε) →
      ∀ (N : ℕ), Progress (Linked.bad level test) N (max ε (↑N / 2 ^ 512))
-/
#guard_msgs (whitespace := lax) in
#check @Linked.progress_max

/--
info: @Linked.budget : ∀ {M I W : Type} {k : ℕ} (level : M → I) (pick : W → Option M) (w : W),
  (Linked.check level pick w).QueryBound 2
-/
#guard_msgs (whitespace := lax) in
#check @Linked.budget

/--
info: @Linked.recorded : ∀ {M I W : Type} {k : ℕ} (level : M → I) (test : M → Linked.Stream k → Prop) (pick : W → Option M),
  witnesses (Linked.check level pick) (Linked.event level test pick) (Linked.bad level test)
-/
#guard_msgs (whitespace := lax) in
#check @Linked.recorded

/--
info: @Linked.vector : ∀ {M I W : Type} {k : ℕ} (level : M → I) (test : M → Linked.Stream k → Prop) (pick : W → Option M)
  [inst : Fintype M] [inst_1 : Fintype I] [inst_2 : Fintype W] [inst_3 : DecidableEq M] [inst_4 : DecidableEq I]
  (base : I) (Q : ℕ) {ε : ℝ},
  0 ≤ ε →
    (∀ (m : M), Cryptix.CertiFRI.Oracle.FractionLE (test m) ε) →
      ∀ (A : Prover (Linked.X M I) (Linked.Stream k) W),
        probability A (VectorOracle.operation Cryptix.CertiAkita.Qrom.xor) Q (Linked.event level test pick) ≤
          Linked.price Q ε
-/
#guard_msgs (whitespace := lax) in
#check @Linked.vector

/--
info: @Linked.scalar : ∀ {M I W : Type} {k : ℕ} (level : M → I) (test : M → Linked.Stream k → Prop) (pick : W → Option M)
  [inst : Fintype M] [inst_1 : Fintype I] [inst_2 : Fintype W] [inst_3 : DecidableEq M] [inst_4 : DecidableEq I]
  (base : I) (Q : ℕ) {ε : ℝ},
  0 ≤ ε →
    (∀ (m : M), Cryptix.CertiFRI.Oracle.FractionLE (test m) ε) →
      ∀ (A : Prover (Linked.Address M I k) Cryptix.CertiBlake2b.Digest64 W),
        probability A Cryptix.CertiAkita.Qrom.xor Q (Linked.hit level test pick) ≤ Linked.price Q ε
-/
#guard_msgs (whitespace := lax) in
#check @Linked.scalar

/--
info: 'Cryptix.CertiAkita.Qrom.Linked.unique_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Linked.unique_parent

/--
info: 'Cryptix.CertiAkita.Qrom.Linked.progress_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Linked.progress_max

/--
info: 'Cryptix.CertiAkita.Qrom.Linked.budget' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Linked.budget

/--
info: 'Cryptix.CertiAkita.Qrom.Linked.recorded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Linked.recorded

/--
info: 'Cryptix.CertiAkita.Qrom.Linked.vector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Linked.vector

/--
info: 'Cryptix.CertiAkita.Qrom.Linked.scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Linked.scalar
