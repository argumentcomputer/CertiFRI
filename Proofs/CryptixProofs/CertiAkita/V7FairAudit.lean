import CryptixProofs.CertiAkita.V7Fair

/-!
# Subuniform complete product replies

The empty input succeeds, and a single rejected coordinate prevents
completion. The locks cover fiber counts, balanced projections,
predicate transfer and the resulting recording fairness condition.
-/

open Cryptix.CertiAkita.V7 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program

example {U C : Type} (f : U → Option C) (u : Fin 0 → U) :
    Fair.collect 0 f u = some Fin.elim0 := (Fair.collect_iff ..).mpr fun i => Fin.elim0 i

example {U C : Type} {n : ℕ} (f : U → Option C) (u : Fin n → U) (i : Fin n)
    (missing : f (u i) = none) : Fair.collect n f u = none := by
  cases eq : Fair.collect n f u with
  | none => rfl
  | some c => cases missing.symm.trans ((Fair.collect_iff ..).mp eq i)

/--
info: def Cryptix.CertiAkita.V7.Fair.collect : {U C : Type} → (n : ℕ) → (U → Option C) → (Fin n → U) → Option (Fin n → C) :=
fun {U C} n f u => if h : ∀ (i : Fin n), (f (u i)).isSome = true then some fun i => (f (u i)).get ⋯ else none
-/
#guard_msgs (whitespace := lax) in
#print Fair.collect

/--
info: def Cryptix.CertiAkita.V7.Fair.prod : {U V C D : Type} → (U → Option C) → (V → Option D) → U × V → Option (C × D) :=
fun {U V C D} f g p => do
  let c ← f p.1
  let d ← g p.2
  pure (c, d)
-/
#guard_msgs (whitespace := lax) in
#print Fair.prod

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Fair.Fiber : {U C : Type} → (U → Option C) → C → Type :=
fun {U C} f c => { u // f u = some c }
-/
#guard_msgs (whitespace := lax) in
#print Fair.Fiber

/--
info: def Cryptix.CertiAkita.V7.Fair.collectFiber : {U C : Type} →
  {n : ℕ} →
    (f : U → Option C) → (c : Fin n → C) → Fair.Fiber (Fair.collect n f) c ≃ ((i : Fin n) → Fair.Fiber f (c i)) :=
fun {U C} {n} f c =>
  { toFun := fun u i => ⟨↑u i, ⋯⟩, invFun := fun a => ⟨fun i => ↑(a i), ⋯⟩, left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Fair.collectFiber

/--
info: def Cryptix.CertiAkita.V7.Fair.prodFiber : {U V C D : Type} →
  (f : U → Option C) →
    (g : V → Option D) → (q : C × D) → Fair.Fiber (Fair.prod f g) q ≃ Fair.Fiber f q.1 × Fair.Fiber g q.2 :=
fun {U V C D} f g q =>
  { toFun := fun p => (⟨(↑p).1, ⋯⟩, ⟨(↑p).2, ⋯⟩), invFun := fun a => ⟨(↑a.1, ↑a.2), ⋯⟩, left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs (whitespace := lax) in
#print Fair.prodFiber

/--
info: def Cryptix.CertiAkita.V7.Fair.Subuniform : {U C : Type} → [Fintype U] → [Fintype C] → (U → Option C) → Prop :=
fun {U C} [Fintype U] [Fintype C] f => ∀ (c : C), FractionLE (fun u => f u = some c) (1 / ↑(Fintype.card C))
-/
#guard_msgs (whitespace := lax) in
#print Fair.Subuniform

/--
info: def Cryptix.CertiAkita.V7.Fair.hits : {U C : Type} → [Fintype U] → (U → Option C) → C → ℕ :=
fun {U C} [Fintype U] f c => Fintype.card (Fair.Fiber f c)
-/
#guard_msgs (whitespace := lax) in
#print Fair.hits

/--
info: @Fair.collect_iff : ∀ {U C : Type} {n : ℕ} (f : U → Option C) (u : Fin n → U) (c : Fin n → C),
  Fair.collect n f u = some c ↔ ∀ (i : Fin n), f (u i) = some (c i)
-/
#guard_msgs (whitespace := lax) in
#check @Fair.collect_iff

/--
info: @Fair.prod_iff : ∀ {U V C D : Type} (f : U → Option C) (g : V → Option D) (p : U × V) (q : C × D),
  Fair.prod f g p = some q ↔ f p.1 = some q.1 ∧ g p.2 = some q.2
-/
#guard_msgs (whitespace := lax) in
#check @Fair.prod_iff

/--
info: @Fair.of_avg : ∀ {U C : Type} [inst : Fintype U] [inst_1 : Fintype C] {f : U → Option C} [Nonempty U]
  [inst_3 : DecidableEq C],
  (∀ (c : C), (avg fun u => if f u = some c then 1 else 0) ≤ 1 / ↑(Fintype.card C)) → Fair.Subuniform f
-/
#guard_msgs (whitespace := lax) in
#check @Fair.of_avg

/--
info: @Fair.of_balanced : ∀ {U C : Type} [inst : Fintype U] [inst_1 : Fintype C] {g : U → C},
  Cryptix.CertiFRI.Oracle.Balanced g → Fair.Subuniform fun u => some (g u)
-/
#guard_msgs (whitespace := lax) in
#check @Fair.of_balanced

/--
info: @Fair.hits_equiv : ∀ {U V C : Type} [inst : Fintype U] {f : U → Option C} [inst_1 : Fintype V] {c : C}
  (e : Fair.Fiber f c ≃ V), Fair.hits f c = Fintype.card V
-/
#guard_msgs (whitespace := lax) in
#check @Fair.hits_equiv

/--
info: @Fair.count_iff : ∀ {U C : Type} [inst : Fintype U] [inst_1 : Fintype C] {f : U → Option C} [Nonempty C],
  Fair.Subuniform f ↔ ∀ (c : C), Fair.hits f c * Fintype.card C ≤ Fintype.card U
-/
#guard_msgs (whitespace := lax) in
#check @Fair.count_iff

/--
info: @Fair.Subuniform.collect : ∀ {U C : Type} [inst : Fintype U] [inst_1 : Fintype C] {f : U → Option C} [Nonempty C],
  Fair.Subuniform f → ∀ (n : ℕ), Fair.Subuniform (Fair.collect n f)
-/
#guard_msgs (whitespace := lax) in
#check @Fair.Subuniform.collect

/--
info: @Fair.Subuniform.prod : ∀ {U V C D : Type} [inst : Fintype U] [inst_1 : Fintype C] {f : U → Option C}
  [inst_2 : Fintype V] [inst_3 : Fintype D] [Nonempty C] [Nonempty D] {g : V → Option D},
  Fair.Subuniform f → Fair.Subuniform g → Fair.Subuniform (Fair.prod f g)
-/
#guard_msgs (whitespace := lax) in
#check @Fair.Subuniform.prod

/--
info: @Fair.Subuniform.precomp : ∀ {U V C : Type} [inst : Fintype U] [inst_1 : Fintype C] {f : U → Option C}
  [inst_2 : Fintype V] {g : V → U}, Fair.Subuniform f → Cryptix.CertiFRI.Oracle.Balanced g → Fair.Subuniform (f ∘ g)
-/
#guard_msgs (whitespace := lax) in
#check @Fair.Subuniform.precomp

/--
info: @Fair.Subuniform.padRight : ∀ {U V C : Type} [inst : Fintype U] [inst_1 : Fintype C] {f : U → Option C}
  [inst_2 : Fintype V], Fair.Subuniform f → Fair.Subuniform fun a => f a.1
-/
#guard_msgs (whitespace := lax) in
#check @Fair.Subuniform.padRight

/--
info: @Fair.Subuniform.padLeft : ∀ {U V C : Type} [inst : Fintype U] [inst_1 : Fintype C] {f : U → Option C}
  [inst_2 : Fintype V], Fair.Subuniform f → Fair.Subuniform fun a => f a.2
-/
#guard_msgs (whitespace := lax) in
#check @Fair.Subuniform.padLeft

/--
info: @Fair.Subuniform.transfer : ∀ {U C : Type} [inst : Fintype U] [inst_1 : Fintype C] {f : U → Option C} [Nonempty C],
  Fair.Subuniform f → ∀ {P : C → Prop} {ε : ℝ}, FractionLE P ε → FractionLE (fun u => ∃ c, f u = some c ∧ P c) ε
-/
#guard_msgs (whitespace := lax) in
#check @Fair.Subuniform.transfer

/--
info: @Fair.Subuniform.map : ∀ {U C D : Type} [inst : Fintype U] [inst_1 : Fintype C] {f : U → Option C} [inst_2 : Fintype D]
  [Nonempty C] {g : C → D},
  Fair.Subuniform f → Cryptix.CertiFRI.Oracle.Balanced g → Fair.Subuniform fun u => Option.map g (f u)
-/
#guard_msgs (whitespace := lax) in
#check @Fair.Subuniform.map

/--
info: @Fair.reader : ∀ {X Y : Type} [inst : Fintype Y] {fslots slots width : ℕ} (d : Recording.Reader X Y fslots slots width),
  (∀ (x : X), Fair.Subuniform (d.answer x)) → Recording.Fair d
-/
#guard_msgs (whitespace := lax) in
#check @Fair.reader

/--
info: 'Cryptix.CertiAkita.V7.Fair.collect_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.collect_iff

/--
info: 'Cryptix.CertiAkita.V7.Fair.prod_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.prod_iff

/--
info: 'Cryptix.CertiAkita.V7.Fair.of_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.of_avg

/--
info: 'Cryptix.CertiAkita.V7.Fair.of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.of_balanced

/--
info: 'Cryptix.CertiAkita.V7.Fair.hits_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.hits_equiv

/--
info: 'Cryptix.CertiAkita.V7.Fair.count_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.count_iff

/--
info: 'Cryptix.CertiAkita.V7.Fair.Subuniform.collect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.Subuniform.collect

/--
info: 'Cryptix.CertiAkita.V7.Fair.Subuniform.prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.Subuniform.prod

/--
info: 'Cryptix.CertiAkita.V7.Fair.Subuniform.precomp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.Subuniform.precomp

/--
info: 'Cryptix.CertiAkita.V7.Fair.Subuniform.padRight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.Subuniform.padRight

/--
info: 'Cryptix.CertiAkita.V7.Fair.Subuniform.padLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.Subuniform.padLeft

/--
info: 'Cryptix.CertiAkita.V7.Fair.Subuniform.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.Subuniform.transfer

/--
info: 'Cryptix.CertiAkita.V7.Fair.Subuniform.map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.Subuniform.map

/--
info: 'Cryptix.CertiAkita.V7.Fair.reader' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.reader
