import CryptixProofs.CertiAkita.OracleComplement

/-!
# Conditioning on the complement of an oracle restriction

The chain estimate may depend on the fixed complement. The transfer
preserves the ambient prover and its query count.
-/

open Cryptix.CertiAkita.Qrom

/--
info: def Cryptix.CertiAkita.Qrom.Restriction.merge : {X D Y : Type} →
  (e : X ↪ D) → (Restriction.Extra e → Y) → (X → Y) → D → Y :=
fun {X D Y} e G F => Sum.elim F G ∘ ⇑(Restriction.partition e).symm
-/
#guard_msgs (whitespace := lax) in
#print Restriction.merge

/--
info: def Cryptix.CertiAkita.Qrom.Restriction.outside : {X D Y : Type} → (e : X ↪ D) → (D → Y) → Restriction.Extra e → Y :=
fun {X D Y} e H z => H ↑z
-/
#guard_msgs (whitespace := lax) in
#print Restriction.outside

/--
info: @Restriction.merge_on : ∀ {X D Y : Type} (e : X ↪ D) (G : Restriction.Extra e → Y) (F : X → Y) (x : X),
  Restriction.merge e G F (e x) = F x
-/
#guard_msgs (whitespace := lax) in
#check @Restriction.merge_on

/--
info: @Restriction.merge_off : ∀ {X D Y : Type} (e : X ↪ D) (G : Restriction.Extra e → Y) (F : X → Y)
  (z : Restriction.Extra e), Restriction.merge e G F ↑z = G z
-/
#guard_msgs (whitespace := lax) in
#check @Restriction.merge_off

/--
info: @Restriction.merge_unique : ∀ {X D Y : Type} (e : X ↪ D) (G : Restriction.Extra e → Y) (F F' : X → Y) {z : D},
  z ∉ Set.range ⇑e → Restriction.merge e G F z = Restriction.merge e G F' z
-/
#guard_msgs (whitespace := lax) in
#check @Restriction.merge_unique

/--
info: @Restriction.outside_merge : ∀ {X D Y : Type} (e : X ↪ D) (G : Restriction.Extra e → Y) (F : X → Y),
  Restriction.outside e (Restriction.merge e G F) = G
-/
#guard_msgs (whitespace := lax) in
#check @Restriction.outside_merge

/--
info: @Restriction.conditioned : ∀ {X D Y W : Type} (e : X ↪ D) [inst : Fintype X] [inst_1 : Fintype D] [inst_2 : Fintype Y]
  [inst_3 : Fintype W] [inst_4 : DecidableEq X] [inst_5 : DecidableEq D] [Nonempty Y] (A : Prover D Y W)
  (op : Y → Equiv.Perm Y) (Q : ℕ) (P : W → (D → Y) → Prop) (c : ℝ) (x : X) (z : Restriction.Extra e),
  (∀ (G : Restriction.Extra e → Y) (U : Type) [inst_7 : Fintype U] (read : U → W) (M : Prover X Y U),
      (probability M op Q fun u F => P (read u) (Restriction.merge e G F)) ≤ c) →
    probability A op Q P ≤ c
-/
#guard_msgs (whitespace := lax) in
#check @Restriction.conditioned

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.merge_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Restriction.merge_on

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.merge_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Restriction.merge_off

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.merge_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Restriction.merge_unique

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.outside_merge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Restriction.outside_merge

/--
info: 'Cryptix.CertiAkita.Qrom.Restriction.conditioned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Restriction.conditioned
