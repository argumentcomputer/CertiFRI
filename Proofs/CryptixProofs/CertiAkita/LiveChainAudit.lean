import CryptixProofs.CertiAkita.LiveChain

/-! Changing an auxiliary database beside a recorded challenge chain. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.LiveChain.Domain : Type → Type → Type :=
fun A M => A ⊕ Cryptix.CertiAkita.Qrom.Chain.Key M
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.LiveChain.Domain

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.LiveChain.Table : Type → Type → ℕ → Type :=
fun A M k => Cryptix.CertiAkita.Qrom.LiveChain.Domain A M → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.LiveChain.Table

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.LiveChain.Aux : Type → ℕ → Type :=
fun A k => A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.LiveChain.Aux

/--
info: def Cryptix.CertiAkita.Qrom.LiveChain.bad : {A M : Type} →
  {k : ℕ} →
    (Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → Prop) →
      (M → Cryptix.CertiBlake2b.Digest64) →
        ℕ →
          (Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop) →
            Cryptix.CertiAkita.Qrom.LiveChain.Table A M k → Prop :=
fun {A M} {k} AuxBad prev n test D =>
  AuxBad (D ∘ Sum.inl) ∨ Cryptix.CertiAkita.Qrom.Chain.bad prev n (test (D ∘ Sum.inl)) (D ∘ Sum.inr)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.LiveChain.bad

/--
info: def Cryptix.CertiAkita.Qrom.LiveChain.change : {A M : Type} →
  {k : ℕ} →
    (Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → Prop) →
      (M → Cryptix.CertiBlake2b.Digest64) →
        ℕ →
          (Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop) →
            [DecidableEq A] →
              Cryptix.CertiAkita.Qrom.LiveChain.Aux A k →
                Cryptix.CertiAkita.Qrom.Chain.DB M k → A → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop :=
fun {A M} {k} AuxBad prev n test [DecidableEq A] D R a y =>
  have E := Function.update D a (some y);
  ¬AuxBad E ∧
    ∃ ms d v,
      ms.length = n ∧
        Cryptix.CertiAkita.Qrom.Chain.path prev R ms d ∧
          R (Cryptix.CertiAkita.Qrom.Chain.last d) = some v ∧ ¬(test E ms v ↔ test D ms v)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.LiveChain.change

/--
info: def Cryptix.CertiAkita.Qrom.LiveChain.Stable : {A M : Type} →
  {k : ℕ} →
    (Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → Prop) →
      (M → Cryptix.CertiBlake2b.Digest64) →
        ℕ →
          (Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop) →
            [DecidableEq A] → [Fintype A] → [Fintype M] → ℕ → ℝ → Prop :=
fun {A M} {k} AuxBad prev n test [DecidableEq A] [Fintype A] [Fintype M] N δ' =>
  ∀ (D : Cryptix.CertiAkita.Qrom.LiveChain.Aux A k) (R : Cryptix.CertiAkita.Qrom.Chain.DB M k) (a : A),
    Cryptix.CertiFRI.Qrom.dbSize D < N →
      Cryptix.CertiFRI.Qrom.dbSize R < N →
        D a = none →
          ¬AuxBad D →
            ¬Cryptix.CertiAkita.Qrom.Linked.clash Cryptix.CertiAkita.Qrom.Chain.level R →
              Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.Qrom.LiveChain.change AuxBad prev n test D R a) δ'
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.LiveChain.Stable

/--
info: @Cryptix.CertiAkita.Qrom.LiveChain.size : ∀ {X Z Y : Type} [inst : Fintype X] [inst_1 : Fintype Z] (D : Z → Option Y)
  {e : X → Z}, Function.Injective e → Cryptix.CertiFRI.Qrom.dbSize (D ∘ e) ≤ Cryptix.CertiFRI.Qrom.dbSize D
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.LiveChain.size

/--
info: @Cryptix.CertiAkita.Qrom.LiveChain.aux_size : ∀ {A M : Type} {k : ℕ} [inst : Fintype A] [inst_1 : Fintype M]
  (D : Cryptix.CertiAkita.Qrom.LiveChain.Table A M k),
  Cryptix.CertiFRI.Qrom.dbSize (D ∘ Sum.inl) ≤ Cryptix.CertiFRI.Qrom.dbSize D
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.LiveChain.aux_size

/--
info: @Cryptix.CertiAkita.Qrom.LiveChain.chain_size : ∀ {A M : Type} {k : ℕ} [inst : Fintype A] [inst_1 : Fintype M]
  (D : Cryptix.CertiAkita.Qrom.LiveChain.Table A M k),
  Cryptix.CertiFRI.Qrom.dbSize (D ∘ Sum.inr) ≤ Cryptix.CertiFRI.Qrom.dbSize D
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.LiveChain.chain_size

/--
info: @Cryptix.CertiAkita.Qrom.LiveChain.left_left : ∀ {A B Y : Type} [inst : DecidableEq A] [inst_1 : DecidableEq B]
  (D : A ⊕ B → Option Y) (a : A) (y : Y),
  Function.update D (Sum.inl a) (some y) ∘ Sum.inl = Function.update (D ∘ Sum.inl) a (some y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.LiveChain.left_left

/--
info: @Cryptix.CertiAkita.Qrom.LiveChain.left_right : ∀ {A B Y : Type} [inst : DecidableEq A] [inst_1 : DecidableEq B]
  (D : A ⊕ B → Option Y) (a : A) (y : Y), Function.update D (Sum.inl a) (some y) ∘ Sum.inr = D ∘ Sum.inr
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.LiveChain.left_right

/--
info: @Cryptix.CertiAkita.Qrom.LiveChain.right_left : ∀ {A B Y : Type} [inst : DecidableEq A] [inst_1 : DecidableEq B]
  (D : A ⊕ B → Option Y) (b : B) (y : Y), Function.update D (Sum.inr b) (some y) ∘ Sum.inl = D ∘ Sum.inl
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.LiveChain.right_left

/--
info: @Cryptix.CertiAkita.Qrom.LiveChain.right_right : ∀ {A B Y : Type} [inst : DecidableEq A] [inst_1 : DecidableEq B]
  (D : A ⊕ B → Option Y) (b : B) (y : Y),
  Function.update D (Sum.inr b) (some y) ∘ Sum.inr = Function.update (D ∘ Sum.inr) b (some y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.LiveChain.right_right

/--
info: @Cryptix.CertiAkita.Qrom.LiveChain.preserves : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : DecidableEq X]
  [inst_2 : Fintype Y] {B : (X → Option Y) → Prop} {N : ℕ} {δ : ℝ},
  Cryptix.CertiAkita.Qrom.Progress B N δ →
    ∀ {D : X → Option Y} {x : X}, D x = none → B D → ∀ (y : Y), B (Function.update D x (some y))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.LiveChain.preserves

/--
info: @Cryptix.CertiAkita.Qrom.LiveChain.enter_aux : ∀ {A M : Type} {k : ℕ}
  (AuxBad : Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → Prop) (prev : M → Cryptix.CertiBlake2b.Digest64) (n : ℕ)
  (test : Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  [inst : DecidableEq A] [inst_1 : Fintype A] [inst_2 : Fintype M] {N : ℕ} {δ δ' : ℝ},
  Cryptix.CertiAkita.Qrom.Progress AuxBad N δ →
    Cryptix.CertiAkita.Qrom.LiveChain.Stable AuxBad prev n test N δ' →
      ∀ {D : Cryptix.CertiAkita.Qrom.LiveChain.Aux A k} {R : Cryptix.CertiAkita.Qrom.Chain.DB M k} {a : A},
        Cryptix.CertiFRI.Qrom.dbSize D < N →
          Cryptix.CertiFRI.Qrom.dbSize R < N →
            D a = none →
              ¬(AuxBad D ∨ Cryptix.CertiAkita.Qrom.Chain.bad prev n (test D) R) →
                Cryptix.CertiFRI.Oracle.FractionLE
                  (fun y =>
                    have E := Function.update D a (some y);
                    AuxBad E ∨ Cryptix.CertiAkita.Qrom.Chain.bad prev n (test E) R)
                  (δ + δ')
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.LiveChain.enter_aux

/--
info: @Cryptix.CertiAkita.Qrom.LiveChain.leave_aux : ∀ {A M : Type} {k : ℕ}
  (AuxBad : Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → Prop) (prev : M → Cryptix.CertiBlake2b.Digest64) (n : ℕ)
  (test : Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  [inst : DecidableEq A] [inst_1 : Fintype A] [inst_2 : Fintype M] {N : ℕ} {δ δ' : ℝ},
  Cryptix.CertiAkita.Qrom.Progress AuxBad N δ →
    Cryptix.CertiAkita.Qrom.LiveChain.Stable AuxBad prev n test N δ' →
      ∀ {D : Cryptix.CertiAkita.Qrom.LiveChain.Aux A k} {R : Cryptix.CertiAkita.Qrom.Chain.DB M k} {a : A},
        Cryptix.CertiFRI.Qrom.dbSize D < N →
          Cryptix.CertiFRI.Qrom.dbSize R < N →
            D a = none →
              0 ≤ δ' →
                AuxBad D ∨ Cryptix.CertiAkita.Qrom.Chain.bad prev n (test D) R →
                  Cryptix.CertiFRI.Oracle.FractionLE
                    (fun y =>
                      have E := Function.update D a (some y);
                      ¬(AuxBad E ∨ Cryptix.CertiAkita.Qrom.Chain.bad prev n (test E) R))
                    δ'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.LiveChain.leave_aux

/--
info: @Cryptix.CertiAkita.Qrom.LiveChain.progress : ∀ {A M : Type} {k : ℕ}
  (AuxBad : Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → Prop) (prev : M → Cryptix.CertiBlake2b.Digest64) (n : ℕ)
  (test : Cryptix.CertiAkita.Qrom.LiveChain.Aux A k → List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop)
  [inst : DecidableEq A] [inst_1 : Fintype A] [inst_2 : Fintype M] {N : ℕ} {δ δ' ε : ℝ} [inst_3 : DecidableEq M],
  Cryptix.CertiAkita.Qrom.Progress AuxBad N δ →
    0 ≤ ε →
      0 ≤ δ' →
        (∀ (D : A → Option (Cryptix.CertiAkita.Qrom.Chain.Row k)),
            Cryptix.CertiFRI.Qrom.dbSize D < N →
              ¬AuxBad D → ∀ (ms : List M), ms.length = n → Cryptix.CertiFRI.Oracle.FractionLE (test D ms) ε) →
          Cryptix.CertiAkita.Qrom.LiveChain.Stable AuxBad prev n test N δ' →
            Cryptix.CertiAkita.Qrom.MutableProgress (Cryptix.CertiAkita.Qrom.LiveChain.bad AuxBad prev n test) N
              (max (δ + δ') (max ε (2 * ↑N / 2 ^ 512))) δ'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.LiveChain.progress

/--
info: 'Cryptix.CertiAkita.Qrom.LiveChain.size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.LiveChain.size

/--
info: 'Cryptix.CertiAkita.Qrom.LiveChain.aux_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.LiveChain.aux_size

/--
info: 'Cryptix.CertiAkita.Qrom.LiveChain.chain_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.LiveChain.chain_size

/--
info: 'Cryptix.CertiAkita.Qrom.LiveChain.left_left' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.LiveChain.left_left

/--
info: 'Cryptix.CertiAkita.Qrom.LiveChain.left_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.LiveChain.left_right

/--
info: 'Cryptix.CertiAkita.Qrom.LiveChain.right_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.LiveChain.right_left

/--
info: 'Cryptix.CertiAkita.Qrom.LiveChain.right_right' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.LiveChain.right_right

/--
info: 'Cryptix.CertiAkita.Qrom.LiveChain.preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.LiveChain.preserves

/--
info: 'Cryptix.CertiAkita.Qrom.LiveChain.enter_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.LiveChain.enter_aux

/--
info: 'Cryptix.CertiAkita.Qrom.LiveChain.leave_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.LiveChain.leave_aux

/--
info: 'Cryptix.CertiAkita.Qrom.LiveChain.progress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.LiveChain.progress
