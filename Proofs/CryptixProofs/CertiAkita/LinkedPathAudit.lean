import CryptixProofs.CertiAkita.LinkedPath
import CryptixProofs.CertiAkita.LinkedPathProgress

/-!
# Recorded paths and their one-query updates

These checks fix how a later absorption refers to the earlier state and how
the database records a completed chain.
-/

open Cryptix.CertiAkita.Qrom

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Chain.Row : ℕ → Type :=
fun k => Linked.Stream k
-/
#guard_msgs (whitespace := lax) in
#print Chain.Row

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Chain.Key : Type → Type :=
fun M => Linked.X M Unit
-/
#guard_msgs (whitespace := lax) in
#print Chain.Key

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Chain.DB : Type → ℕ → Type :=
fun M k => Linked.DB M Unit k
-/
#guard_msgs (whitespace := lax) in
#print Chain.DB

/--
info: def Cryptix.CertiAkita.Qrom.Chain.level : {M : Type} → M → Unit :=
fun {M} x => ()
-/
#guard_msgs (whitespace := lax) in
#print Chain.level

/--
info: def Cryptix.CertiAkita.Qrom.Chain.last : {M : Type} → Cryptix.CertiBlake2b.Digest64 → Chain.Key M :=
fun {M} d => Sum.inr ((), d)
-/
#guard_msgs (whitespace := lax) in
#print Chain.last

/--
info: def Cryptix.CertiAkita.Qrom.Chain.path : {M : Type} →
  {k : ℕ} → (M → Cryptix.CertiBlake2b.Digest64) → Chain.DB M k → List M → Cryptix.CertiBlake2b.Digest64 → Prop :=
fun {M} {k} prev D x x_1 =>
  List.brecOn (motive := fun x => Cryptix.CertiBlake2b.Digest64 → Prop) x (Chain.path._f prev D) x_1
-/
#guard_msgs (whitespace := lax) in
#print Chain.path

/--
info: def Cryptix.CertiAkita.Qrom.Chain.source : {M : Type} →
  (M → Cryptix.CertiBlake2b.Digest64) → Chain.Key M → Cryptix.CertiBlake2b.Digest64 :=
fun {M} prev x =>
  match x with
  | Sum.inl m => prev m
  | Sum.inr s => s.2
-/
#guard_msgs (whitespace := lax) in
#print Chain.source

/--
info: def Cryptix.CertiAkita.Qrom.Chain.used : {M : Type} →
  {k : ℕ} → (M → Cryptix.CertiBlake2b.Digest64) → Chain.DB M k → Chain.Row k → Prop :=
fun {M} {k} prev D u => ∃ j v, D j = some v ∧ (u 0 = Chain.source prev j ∨ u 0 = v 0)
-/
#guard_msgs (whitespace := lax) in
#print Chain.used

/--
info: def Cryptix.CertiAkita.Qrom.Chain.marked : {M : Type} →
  {k : ℕ} → (M → Cryptix.CertiBlake2b.Digest64) → ℕ → (List M → Chain.Row k → Prop) → Chain.DB M k → Prop :=
fun {M} {k} prev n test D => ∃ ms d v, ms.length = n ∧ Chain.path prev D ms d ∧ D (Chain.last d) = some v ∧ test ms v
-/
#guard_msgs (whitespace := lax) in
#print Chain.marked

/--
info: def Cryptix.CertiAkita.Qrom.Chain.bad : {M : Type} →
  {k : ℕ} → (M → Cryptix.CertiBlake2b.Digest64) → ℕ → (List M → Chain.Row k → Prop) → Chain.DB M k → Prop :=
fun {M} {k} prev n test D => Linked.clash Chain.level D ∨ Chain.marked prev n test D
-/
#guard_msgs (whitespace := lax) in
#print Chain.bad

/--
info: @Chain.mono : ∀ {M : Type} {k : ℕ} {prev : M → Cryptix.CertiBlake2b.Digest64} {D E : Chain.DB M k},
  (∀ (x : Linked.X M Unit) (u : Linked.Stream k), D x = some u → E x = some u) →
    ∀ {ms : List M} {d : Cryptix.CertiBlake2b.Digest64}, Chain.path prev D ms d → Chain.path prev E ms d
-/
#guard_msgs (whitespace := lax) in
#check @Chain.mono

/--
info: @Chain.unique : ∀ {M : Type} {k : ℕ} {prev : M → Cryptix.CertiBlake2b.Digest64} {D : Chain.DB M k},
  ¬Linked.clash Chain.level D →
    ∀ {ms ns : List M} {d : Cryptix.CertiBlake2b.Digest64},
      ms.length = ns.length → Chain.path prev D ms d → Chain.path prev D ns d → ms = ns
-/
#guard_msgs (whitespace := lax) in
#check @Chain.unique

/--
info: @Chain.ignore_child : ∀ {M : Type} {k : ℕ} {prev : M → Cryptix.CertiBlake2b.Digest64} {D : Chain.DB M k}
  [inst : DecidableEq M] {ms : List M} {d : Cryptix.CertiBlake2b.Digest64} (j : Linked.Site Unit) (v : Chain.Row k),
  Chain.path prev (Function.update D (Sum.inr j) (some v)) ms d → Chain.path prev D ms d
-/
#guard_msgs (whitespace := lax) in
#check @Chain.ignore_child

/--
info: @Chain.ignore_parent : ∀ {M : Type} {k : ℕ} {prev : M → Cryptix.CertiBlake2b.Digest64} {D : Chain.DB M k}
  [inst : DecidableEq M] (m : M) (u : Chain.Row k),
  ¬Chain.used prev D u →
    ∀ {ms : List M} {d : Cryptix.CertiBlake2b.Digest64},
      u 0 ≠ d → Chain.path prev (Function.update D (Sum.inl m) (some u)) ms d → Chain.path prev D ms d
-/
#guard_msgs (whitespace := lax) in
#check @Chain.ignore_parent

/--
info: @Chain.used_rate : ∀ {M : Type} {k : ℕ} (prev : M → Cryptix.CertiBlake2b.Digest64) [inst : Fintype M] (D : Chain.DB M k)
  {N : ℕ},
  Cryptix.CertiFRI.Qrom.dbSize D < N → Cryptix.CertiFRI.Oracle.FractionLE (Chain.used prev D) (2 * ↑N / 2 ^ 512)
-/
#guard_msgs (whitespace := lax) in
#check @Chain.used_rate

/--
info: @Chain.parent : ∀ {M : Type} {k : ℕ} {prev : M → Cryptix.CertiBlake2b.Digest64} {n : ℕ}
  {test : List M → Chain.Row k → Prop} [inst : DecidableEq M] {D : Chain.DB M k} {m : M} {u : Chain.Row k},
  ¬Chain.bad prev n test D → Chain.bad prev n test (Function.update D (Sum.inl m) (some u)) → Chain.used prev D u
-/
#guard_msgs (whitespace := lax) in
#check @Chain.parent

/--
info: @Chain.terminal : ∀ {M : Type} {k : ℕ} {prev : M → Cryptix.CertiBlake2b.Digest64} {n : ℕ}
  {test : List M → Chain.Row k → Prop} [inst : DecidableEq M] {D : Chain.DB M k} (d : Cryptix.CertiBlake2b.Digest64)
  {u : Chain.Row k},
  ¬Chain.bad prev n test D →
    Chain.bad prev n test (Function.update D (Chain.last d) (some u)) →
      ∃ ms, ms.length = n ∧ Chain.path prev D ms d ∧ test ms u
-/
#guard_msgs (whitespace := lax) in
#check @Chain.terminal

/--
info: @Chain.progress : ∀ {M : Type} {k : ℕ} (prev : M → Cryptix.CertiBlake2b.Digest64) (n : ℕ)
  (test : List M → Chain.Row k → Prop) [inst : DecidableEq M] [inst_1 : Fintype M] {ε : ℝ},
  0 ≤ ε →
    (∀ (ms : List M), ms.length = n → Cryptix.CertiFRI.Oracle.FractionLE (test ms) ε) →
      ∀ (N : ℕ), Progress (Chain.bad prev n test) N (max ε (2 * ↑N / 2 ^ 512))
-/
#guard_msgs (whitespace := lax) in
#check @Chain.progress

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.mono' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.mono

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.unique

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.ignore_child' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.ignore_child

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.ignore_parent' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.ignore_parent

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.used_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.used_rate

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.parent

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.terminal' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.terminal

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.progress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Chain.progress
