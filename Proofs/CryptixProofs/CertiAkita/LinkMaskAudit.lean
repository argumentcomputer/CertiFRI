import CryptixProofs.CertiAkita.LinkResult
import CryptixProofs.CertiAkita.LinkPathSecurity

/-! Conditioning the digest rows and transferring charged queries. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.Qrom.Restriction.splice : {X D : Type} →
  (e : X ↪ D) →
    (X → Cryptix.CertiBlake2b.Digest64) →
      (Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiBlake2b.Digest64) →
        D → Cryptix.CertiBlake2b.Digest64 :=
fun {X D} e F G => Sum.elim F G ∘ ⇑(Cryptix.CertiAkita.Qrom.Restriction.partition e).symm
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Restriction.splice

/--
info: def Cryptix.CertiAkita.Qrom.Chain.Plenty : {A : Type} → [Fintype A] → (A → Prop) → Prop :=
fun {A} [Fintype A] P => Cryptix.CertiFRI.Oracle.FractionLE (fun a => ¬P a) (127 / 128)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Chain.Plenty

/--
info: def Cryptix.CertiAkita.Qrom.Chain.separates : List Cryptix.CertiBlake2b.Digest64 →
  Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.Qrom.Chain.Color → Prop :=
fun prior target color => color target = 0 ∧ ∀ d ∈ prior, color d ≠ 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Chain.separates

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Chain.Color : Type :=
Cryptix.CertiBlake2b.Digest64 → Fin 64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Chain.Color

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Chain.TerminalKey : ℕ → Type :=
fun k => Cryptix.CertiBlake2b.Digest64 × Fin (k + 1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Chain.TerminalKey

/--
info: @[reducible] def Cryptix.CertiAkita.Qrom.Chain.Frozen : ℕ → Type :=
fun k => Cryptix.CertiAkita.Qrom.Chain.TerminalKey k → Cryptix.CertiBlake2b.Digest64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Chain.Frozen

/--
info: def Cryptix.CertiAkita.Qrom.Chain.selectKey : {M : Type} →
  {k : ℕ} →
    Cryptix.CertiAkita.Qrom.Chain.Color →
      Cryptix.CertiAkita.Qrom.Chain.Address M k →
        Cryptix.CertiAkita.Qrom.Chain.Address M k ⊕ Cryptix.CertiAkita.Qrom.Chain.TerminalKey k :=
fun {M} {k} color x =>
  match x with
  | Sum.inl m => Sum.inl (Sum.inl m)
  | Sum.inr ((u, d), i) => if color d = 0 then Sum.inl (Sum.inr ((u, d), i)) else Sum.inr (d, i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Chain.selectKey

/--
info: def Cryptix.CertiAkita.Qrom.Chain.restoreKey : {M : Type} →
  {k : ℕ} →
    Cryptix.CertiAkita.Qrom.Chain.Address M k ⊕ Cryptix.CertiAkita.Qrom.Chain.TerminalKey k →
      Cryptix.CertiAkita.Qrom.Chain.Address M k :=
fun {M} {k} x =>
  match x with
  | Sum.inl x => x
  | Sum.inr (d, i) => Sum.inr (((), d), i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Chain.restoreKey

/--
info: def Cryptix.CertiAkita.Qrom.Chain.maskInput : {M : Type} →
  {k : ℕ} →
    Cryptix.CertiAkita.Qrom.Chain.Color →
      Cryptix.CertiAkita.Qrom.Chain.Address M k ↪
        Cryptix.CertiAkita.Qrom.Chain.Address M k ⊕ Cryptix.CertiAkita.Qrom.Chain.TerminalKey k :=
fun {M} {k} color =>
  { toFun := Cryptix.CertiAkita.Qrom.Chain.selectKey color,
    inj' := Cryptix.CertiAkita.Qrom.Chain.maskInput._proof_1 color }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Chain.maskInput

/--
info: def Cryptix.CertiAkita.Qrom.Chain.overlay : {M : Type} →
  {k : ℕ} →
    Cryptix.CertiAkita.Qrom.Chain.Color →
      Cryptix.CertiAkita.Qrom.Chain.Oracle M k →
        Cryptix.CertiAkita.Qrom.Chain.Frozen k → Cryptix.CertiAkita.Qrom.Chain.Oracle M k :=
fun {M} {k} color H G => Sum.elim H G ∘ ⇑(Cryptix.CertiAkita.Qrom.Chain.maskInput color)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.Qrom.Chain.overlay

/--
info: @Cryptix.CertiAkita.Qrom.Chain.mask_bound : ∀ {M W : Type} [inst : Fintype M] [inst_1 : DecidableEq M]
  [inst_2 : Fintype W] (k : ℕ)
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Qrom.Chain.Address M k) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (P : W → Cryptix.CertiAkita.Qrom.Chain.Oracle M k → Prop)
  (good : Cryptix.CertiAkita.Qrom.Chain.Color → W → Cryptix.CertiAkita.Qrom.Chain.Oracle M k → Prop) (B : ℝ),
  (∀ (w : W) (T : Cryptix.CertiAkita.Qrom.Chain.Oracle M k),
      P w T → Cryptix.CertiAkita.Qrom.Chain.Plenty fun color => good color w T) →
    (∀ (color : Cryptix.CertiAkita.Qrom.Chain.Color) (G : Cryptix.CertiAkita.Qrom.Chain.Frozen k) (U : Type)
        [inst_3 : Fintype U]
        (C : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Qrom.Chain.Address M k) Cryptix.CertiBlake2b.Digest64 U)
        (read : U → W),
        (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun u H =>
            P (read u) (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) ∧
              good color (read u) (Cryptix.CertiAkita.Qrom.Chain.overlay color H G)) ≤
          B) →
      Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q P ≤ 128 * B
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.mask_bound

/--
info: @Cryptix.CertiAkita.Qrom.Restriction.splice_on : ∀ {X D : Type} (e : X ↪ D) (F : X → Cryptix.CertiBlake2b.Digest64)
  (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiBlake2b.Digest64) (x : X),
  Cryptix.CertiAkita.Qrom.Restriction.splice e F G (e x) = F x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Restriction.splice_on

/--
info: @Cryptix.CertiAkita.Qrom.Restriction.splice_extra : ∀ {X D : Type} (e : X ↪ D) (F : X → Cryptix.CertiBlake2b.Digest64)
  (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiBlake2b.Digest64)
  (z : Cryptix.CertiAkita.Qrom.Restriction.Extra e),
  Cryptix.CertiAkita.Qrom.Restriction.splice e F G ((Cryptix.CertiAkita.Qrom.Restriction.partition e) (Sum.inr z)) = G z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Restriction.splice_extra

/--
info: @Cryptix.CertiAkita.Qrom.Restriction.splice_off : ∀ {X D : Type} (e : X ↪ D) (F : X → Cryptix.CertiBlake2b.Digest64)
  (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiBlake2b.Digest64) (d : D)
  (outside : d ∉ Set.range ⇑e), Cryptix.CertiAkita.Qrom.Restriction.splice e F G d = G ⟨d, outside⟩
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Restriction.splice_off

/--
info: @Cryptix.CertiAkita.Qrom.Restriction.ambient_bound : ∀ {X D W : Type} [inst : Fintype X] [inst_1 : Fintype D]
  [inst_2 : DecidableEq X] [inst_3 : DecidableEq D] [inst_4 : Fintype W] (e : X ↪ D)
  (A : Cryptix.CertiAkita.Qrom.Prover D Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ)
  (P : W → (D → Cryptix.CertiBlake2b.Digest64) → Prop) (B : ℝ) (x₀ : X),
  (∀ (G : Cryptix.CertiAkita.Qrom.Restriction.Extra e → Cryptix.CertiBlake2b.Digest64) (U : Type) [inst_5 : Fintype U]
      (C : Cryptix.CertiAkita.Qrom.Prover X Cryptix.CertiBlake2b.Digest64 U) (read : U → W),
      (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun u F =>
          P (read u) (Cryptix.CertiAkita.Qrom.Restriction.splice e F G)) ≤
        B) →
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q P ≤ B
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Restriction.ambient_bound

/--
info: @Cryptix.CertiAkita.Qrom.Chain.measurement_mass : ∀ {D S : Type} [inst : Fintype D] [inst_1 : Fintype S] (P : S → Prop)
  (event : D → S → Prop),
  (∀ (s : S), P s → Cryptix.CertiAkita.Qrom.Chain.Plenty fun d => event d s) →
    ∀ (ψ : Cryptix.CertiFRI.Qrom.QState S),
      ↑(Fintype.card D) * Cryptix.CertiFRI.Qrom.measProb P ψ ≤ 128 * ∑ d, Cryptix.CertiFRI.Qrom.measProb (event d) ψ
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.measurement_mass

/--
info: @Cryptix.CertiAkita.Qrom.Chain.probability_mass : ∀ {D : Type} [inst : Fintype D] {X Y W : Type} [inst_1 : Fintype X]
  [inst_2 : DecidableEq X] [inst_3 : Fintype Y] [inst_4 : Fintype W] (A : Cryptix.CertiAkita.Qrom.Prover X Y W)
  (op : Y → Equiv.Perm Y) (Q : ℕ) (P : W → (X → Y) → Prop) (event : D → W → (X → Y) → Prop),
  (∀ (w : W) (H : X → Y), P w H → Cryptix.CertiAkita.Qrom.Chain.Plenty fun d => event d w H) →
    ↑(Fintype.card D) * Cryptix.CertiAkita.Qrom.probability A op Q P ≤
      128 * ∑ d, Cryptix.CertiAkita.Qrom.probability A op Q (event d)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.probability_mass

/--
info: @Cryptix.CertiAkita.Qrom.Chain.probability_average : ∀ {D : Type} [inst : Fintype D] {X Y W : Type} [inst_1 : Fintype X]
  [inst_2 : DecidableEq X] [inst_3 : Fintype Y] [inst_4 : Fintype W] [Nonempty D]
  (A : Cryptix.CertiAkita.Qrom.Prover X Y W) (op : Y → Equiv.Perm Y) (Q : ℕ) (P : W → (X → Y) → Prop)
  (event : D → W → (X → Y) → Prop) (B : ℝ),
  (∀ (w : W) (H : X → Y), P w H → Cryptix.CertiAkita.Qrom.Chain.Plenty fun d => event d w H) →
    (∀ (d : D), Cryptix.CertiAkita.Qrom.probability A op Q (event d) ≤ B) →
      Cryptix.CertiAkita.Qrom.probability A op Q P ≤ 128 * B
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.probability_average

/--
info: @Cryptix.CertiAkita.Qrom.Chain.book_overlay : ∀ {M : Type} {k : ℕ} (color : Cryptix.CertiAkita.Qrom.Chain.Color)
  (H : Cryptix.CertiAkita.Qrom.Chain.Oracle M k) (G : Cryptix.CertiAkita.Qrom.Chain.Frozen k)
  (fs : Cryptix.CertiAkita.Qrom.Chain.Steps M) (ms : List M) (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiAkita.Qrom.Chain.book (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) fs ms d =
    Cryptix.CertiAkita.Qrom.Chain.book H fs ms d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.book_overlay

/--
info: @Cryptix.CertiAkita.Qrom.Chain.hit_overlay_red : ∀ {M W : Type} {k : ℕ}
  (test : List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop) (fs : W → Cryptix.CertiAkita.Qrom.Chain.Steps M)
  (d : Cryptix.CertiBlake2b.Digest64) (w : W) {color : Cryptix.CertiAkita.Qrom.Chain.Color}
  (H : Cryptix.CertiAkita.Qrom.Chain.Oracle M k) (G : Cryptix.CertiAkita.Qrom.Chain.Frozen k),
  color (Cryptix.CertiAkita.Qrom.Chain.book H (fs w) [] d).2 = 0 →
    (Cryptix.CertiAkita.Qrom.Chain.hit test fs d w (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) ↔
      Cryptix.CertiAkita.Qrom.Chain.hit test fs d w H)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.hit_overlay_red

/--
info: @Cryptix.CertiAkita.Qrom.Chain.hit_overlay_frozen : ∀ {M W : Type} {k : ℕ}
  (test : List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop) (fs : W → Cryptix.CertiAkita.Qrom.Chain.Steps M)
  (d : Cryptix.CertiBlake2b.Digest64) (w : W) {color : Cryptix.CertiAkita.Qrom.Chain.Color}
  (H : Cryptix.CertiAkita.Qrom.Chain.Oracle M k) (G : Cryptix.CertiAkita.Qrom.Chain.Frozen k),
  color (Cryptix.CertiAkita.Qrom.Chain.book H (fs w) [] d).2 ≠ 0 →
    (Cryptix.CertiAkita.Qrom.Chain.hit test fs d w (Cryptix.CertiAkita.Qrom.Chain.overlay color H G) ↔
      test (Cryptix.CertiAkita.Qrom.Chain.book H (fs w) [] d).1 fun i =>
        G ((Cryptix.CertiAkita.Qrom.Chain.book H (fs w) [] d).2, i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.hit_overlay_frozen

/--
info: @Cryptix.CertiAkita.Qrom.Chain.Plenty.mono : ∀ {A : Type} [inst : Fintype A] {P R : A → Prop},
  Cryptix.CertiAkita.Qrom.Chain.Plenty P → (∀ (a : A), P a → R a) → Cryptix.CertiAkita.Qrom.Chain.Plenty R
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.Plenty.mono

/--
info: @Cryptix.CertiAkita.Qrom.Chain.Plenty.mass : ∀ {A : Type} [inst : Fintype A] {P : A → Prop},
  Cryptix.CertiAkita.Qrom.Chain.Plenty P → ↑(Fintype.card A) ≤ 128 * ↑(Finset.filter P Finset.univ).card
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.Plenty.mass

/--
info: Cryptix.CertiAkita.Qrom.Chain.nonred_rate : ∀ (d : Cryptix.CertiBlake2b.Digest64),
  Cryptix.CertiFRI.Oracle.FractionLE (fun c => c d ≠ 0) (63 / 64)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.nonred_rate

/--
info: @Cryptix.CertiAkita.Qrom.Chain.both_red_rate : ∀ {target d : Cryptix.CertiBlake2b.Digest64},
  target ≠ d → Cryptix.CertiFRI.Oracle.FractionLE (fun c => c target = 0 ∧ c d = 0) (1 / 4096)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.both_red_rate

/--
info: @Cryptix.CertiAkita.Qrom.Chain.separates_plenty : ∀ {prior : List Cryptix.CertiBlake2b.Digest64}
  {target : Cryptix.CertiBlake2b.Digest64},
  prior.length ≤ 31 →
    target ∉ prior → Cryptix.CertiAkita.Qrom.Chain.Plenty (Cryptix.CertiAkita.Qrom.Chain.separates prior target)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.separates_plenty

/--
info: @Cryptix.CertiAkita.Qrom.Chain.restore_select : ∀ {M : Type} {k : ℕ} (color : Cryptix.CertiAkita.Qrom.Chain.Color),
  Function.LeftInverse Cryptix.CertiAkita.Qrom.Chain.restoreKey (Cryptix.CertiAkita.Qrom.Chain.selectKey color)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.restore_select

/--
info: @Cryptix.CertiAkita.Qrom.Chain.overlay_step : ∀ {M : Type} {k : ℕ} (color : Cryptix.CertiAkita.Qrom.Chain.Color)
  (H : Cryptix.CertiAkita.Qrom.Chain.Oracle M k) (G : Cryptix.CertiAkita.Qrom.Chain.Frozen k) (m : M),
  Cryptix.CertiAkita.Qrom.Chain.overlay color H G (Sum.inl m) = H (Sum.inl m)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.overlay_step

/--
info: @Cryptix.CertiAkita.Qrom.Chain.overlay_red : ∀ {M : Type} {k : ℕ} {color : Cryptix.CertiAkita.Qrom.Chain.Color}
  (H : Cryptix.CertiAkita.Qrom.Chain.Oracle M k) (G : Cryptix.CertiAkita.Qrom.Chain.Frozen k)
  {d : Cryptix.CertiBlake2b.Digest64},
  color d = 0 →
    ∀ (i : Fin (k + 1)),
      Cryptix.CertiAkita.Qrom.Chain.overlay color H G (Sum.inr (((), d), i)) = H (Sum.inr (((), d), i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.overlay_red

/--
info: @Cryptix.CertiAkita.Qrom.Chain.overlay_frozen : ∀ {M : Type} {k : ℕ} {color : Cryptix.CertiAkita.Qrom.Chain.Color}
  (H : Cryptix.CertiAkita.Qrom.Chain.Oracle M k) (G : Cryptix.CertiAkita.Qrom.Chain.Frozen k)
  {d : Cryptix.CertiBlake2b.Digest64},
  color d ≠ 0 → ∀ (i : Fin (k + 1)), Cryptix.CertiAkita.Qrom.Chain.overlay color H G (Sum.inr (((), d), i)) = G (d, i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.overlay_frozen

/--
info: @Cryptix.CertiAkita.Qrom.Chain.overlay_bound : ∀ {M W : Type} {k : ℕ} [inst : Fintype M] [inst_1 : DecidableEq M]
  [inst_2 : Fintype W] (color : Cryptix.CertiAkita.Qrom.Chain.Color)
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Qrom.Chain.Address M k) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (P : W → Cryptix.CertiAkita.Qrom.Chain.Oracle M k → Prop) (B : ℝ),
  (∀ (G : Cryptix.CertiAkita.Qrom.Chain.Frozen k) (U : Type) [inst_3 : Fintype U]
      (C : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Qrom.Chain.Address M k) Cryptix.CertiBlake2b.Digest64 U)
      (read : U → W),
      (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun u H =>
          P (read u) (Cryptix.CertiAkita.Qrom.Chain.overlay color H G)) ≤
        B) →
    Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q P ≤ B
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.overlay_bound

/--
info: @Cryptix.CertiAkita.Qrom.Chain.selected_records : ∀ {M W : Type} {k : ℕ} (prev : M → Cryptix.CertiBlake2b.Digest64)
  (n : ℕ) (test : List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop) (fs : W → Cryptix.CertiAkita.Qrom.Chain.Steps M)
  (start : W → Cryptix.CertiBlake2b.Digest64) (P : W → Cryptix.CertiAkita.Qrom.Chain.Oracle M k → Prop),
  (∀ (w : W), Cryptix.CertiAkita.Qrom.Chain.copied prev (fs w)) →
    (∀ (w : W), List.length (fs w) = n) →
      (∀ (w : W) (H : Cryptix.CertiAkita.Qrom.Chain.Oracle M k),
          P w H →
            have p := Cryptix.CertiAkita.Qrom.Chain.book H (fs w) [] (start w);
            ∀ (D : Cryptix.CertiAkita.Qrom.Chain.DB M k),
              Cryptix.CertiAkita.Qrom.Chain.path prev D p.1 p.2 →
                ¬Cryptix.CertiAkita.Qrom.Linked.clash Cryptix.CertiAkita.Qrom.Chain.level D →
                  test p.1 fun i => H (Sum.inr (((), p.2), i))) →
        Cryptix.CertiAkita.Qrom.witnesses (fun w => Cryptix.CertiAkita.Qrom.Chain.check (fs w) (start w))
          (fun w T => P w (Cryptix.CertiAkita.Qrom.Chain.scalar T)) (Cryptix.CertiAkita.Qrom.Chain.bad prev n test)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.selected_records

/--
info: @Cryptix.CertiAkita.Qrom.Chain.selected_bound : ∀ {M W : Type} {k : ℕ} [inst : Fintype M] [inst_1 : DecidableEq M]
  [inst_2 : Fintype W] (prev : M → Cryptix.CertiBlake2b.Digest64) (n : ℕ)
  (test : List M → Cryptix.CertiAkita.Qrom.Chain.Row k → Prop) (fs : W → Cryptix.CertiAkita.Qrom.Chain.Steps M)
  (start : W → Cryptix.CertiBlake2b.Digest64) (P : W → Cryptix.CertiAkita.Qrom.Chain.Oracle M k → Prop)
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Qrom.Chain.Address M k) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) {ε : ℝ},
  0 ≤ ε →
    (∀ (ms : List M), ms.length = n → Cryptix.CertiFRI.Oracle.FractionLE (test ms) ε) →
      (∀ (w : W), Cryptix.CertiAkita.Qrom.Chain.copied prev (fs w)) →
        (∀ (w : W), List.length (fs w) = n) →
          (∀ (w : W) (H : Cryptix.CertiAkita.Qrom.Chain.Oracle M k),
              P w H →
                have p := Cryptix.CertiAkita.Qrom.Chain.book H (fs w) [] (start w);
                ∀ (D : Cryptix.CertiAkita.Qrom.Chain.DB M k),
                  Cryptix.CertiAkita.Qrom.Chain.path prev D p.1 p.2 →
                    ¬Cryptix.CertiAkita.Qrom.Linked.clash Cryptix.CertiAkita.Qrom.Chain.level D →
                      test p.1 fun i => H (Sum.inr (((), p.2), i))) →
            Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q P ≤
              Cryptix.CertiAkita.Qrom.Chain.price Q (n + 1) ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.selected_bound

/--
info: @Cryptix.CertiAkita.Qrom.Chain.probability_union : ∀ {M W : Type} {k : ℕ} [inst : Fintype M] [inst_1 : DecidableEq M]
  [inst_2 : Fintype W]
  (A : Cryptix.CertiAkita.Qrom.Prover (Cryptix.CertiAkita.Qrom.Chain.Address M k) Cryptix.CertiBlake2b.Digest64 W)
  (Q : ℕ) (P : ℕ → W → Cryptix.CertiAkita.Qrom.Chain.Oracle M k → Prop) (n : ℕ) (cost : ℝ),
  (∀ i < n, Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q (P i) ≤ cost) →
    (Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor Q fun w H => ∃ i < n, P i w H) ≤ ↑n * cost
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.Qrom.Chain.probability_union

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.mask_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.mask_bound

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.splice_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Restriction.splice_on

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.splice_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Restriction.splice_extra

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.splice_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Restriction.splice_off

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.ambient_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Restriction.ambient_bound

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.measurement_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.measurement_mass

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.probability_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.probability_mass

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.probability_average' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.probability_average

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.book_overlay' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.book_overlay

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.hit_overlay_red' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.hit_overlay_red

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.hit_overlay_frozen' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.hit_overlay_frozen

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.Plenty.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.Plenty.mono

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.Plenty.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.Plenty.mass

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.nonred_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.nonred_rate

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.both_red_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.both_red_rate

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.separates_plenty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.separates_plenty

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.restore_select' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.restore_select

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.overlay_step' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.overlay_step

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.overlay_red' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.overlay_red

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.overlay_frozen' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.overlay_frozen

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.overlay_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.overlay_bound

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.selected_records' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.selected_records

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.selected_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.selected_bound

/--
info: 'Cryptix.CertiAkita.Qrom.Chain.probability_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.Qrom.Chain.probability_union
