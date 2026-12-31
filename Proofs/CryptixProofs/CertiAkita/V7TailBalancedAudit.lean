import CryptixProofs.CertiAkita.V7TailBalancedCount

/-!
# Finite final-row projection audit

Lock the exact word order and low-bit projection, the hypothesis on
the number of bits and the arithmetic and averaging statements.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Oracle

/--
info: def Cryptix.CertiAkita.V7.Tail.word : Qrom.Chain.Row 23 → Fin 192 → UInt64 :=
fun row i => V7Sample.words (Cryptix.CertiBlake2b.P3Bridge.toP3Digest ∘ row) i
-/
#guard_msgs (whitespace := lax) in
#print Tail.word

/--
info: def Cryptix.CertiAkita.V7.Tail.index : Fin 187 → Fin 192 :=
fun j => ⟨↑j + 1, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Tail.index

/--
info: def Cryptix.CertiAkita.V7.Tail.wordAt : Qrom.Chain.Row 23 → Fin 187 → UInt64 :=
fun row j => Tail.word row (Tail.index j)
-/
#guard_msgs (whitespace := lax) in
#print Tail.wordAt

/--
info: def Cryptix.CertiAkita.V7.Tail.projection : (n : ℕ) → Qrom.Chain.Row 23 → Tail.Challenges n :=
fun n row => (Fin.ofNat (2 ^ 28) (Tail.word row 0).toNat, fun j => Fin.ofNat (2 ^ n) (Tail.wordAt row j).toNat)
-/
#guard_msgs (whitespace := lax) in
#print Tail.projection

/--
info: Tail.projection_fst : ∀ (n : ℕ) (row : Qrom.Chain.Row 23), ↑(Tail.projection n row).1 = (Tail.word row 0).toNat % 2 ^ 28
-/
#guard_msgs (whitespace := lax) in
#check @Tail.projection_fst

/--
info: Tail.projection_snd : ∀ (n : ℕ) (row : Qrom.Chain.Row 23) (j : Fin 187),
  ↑((Tail.projection n row).2 j) = (Tail.wordAt row j).toNat % 2 ^ n
-/
#guard_msgs (whitespace := lax) in
#check @Tail.projection_snd

/--
info: Tail.index_injective : Function.Injective Tail.index
-/
#guard_msgs (whitespace := lax) in
#check @Tail.index_injective

/--
info: Tail.index_ne_zero : ∀ (j : Fin 187), Tail.index j ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Tail.index_ne_zero

/--
info: Tail.index_end : ∀ (j : Fin 187), ↑(Tail.index j) < 188
-/
#guard_msgs (whitespace := lax) in
#check @Tail.index_end

/--
info: Tail.balanced_word : Cryptix.CertiFRI.Oracle.Balanced Tail.word
-/
#guard_msgs (whitespace := lax) in
#check @Tail.balanced_word

/--
info: Tail.balanced_parts : Cryptix.CertiFRI.Oracle.Balanced fun row => (Tail.word row 0, Tail.wordAt row)
-/
#guard_msgs (whitespace := lax) in
#check @Tail.balanced_parts

/--
info: @Tail.low : ∀ {n : ℕ}, n ≤ 32 → Cryptix.CertiFRI.Oracle.Balanced fun w => Fin.ofNat (2 ^ n) w.toNat
-/
#guard_msgs (whitespace := lax) in
#check @Tail.low

/--
info: @Tail.balanced : ∀ {n : ℕ}, n ≤ 32 → Cryptix.CertiFRI.Oracle.Balanced (Tail.projection n)
-/
#guard_msgs (whitespace := lax) in
#check @Tail.balanced

/--
info: @Tail.fraction : ∀ {n : ℕ},
  n ≤ 32 →
    ∀ {P : Tail.Challenges n → Prop} {ε : ℝ}, FractionLE P ε → FractionLE (fun row => P (Tail.projection n row)) ε
-/
#guard_msgs (whitespace := lax) in
#check @Tail.fraction

/--
info: Tail.input_count : Fintype.card (Qrom.Chain.Row 23) = 2 ^ 12288
-/
#guard_msgs (whitespace := lax) in
#check @Tail.input_count

/--
info: Tail.output_count : ∀ (n : ℕ), Fintype.card (Tail.Challenges n) = 2 ^ (28 + 187 * n)
-/
#guard_msgs (whitespace := lax) in
#check @Tail.output_count

/--
info: @Tail.fiber_count : ∀ {n : ℕ},
  n ≤ 32 → ∀ (y : Tail.Challenges n), Fintype.card { row // Tail.projection n row = y } = 2 ^ (12288 - (28 + 187 * n))
-/
#guard_msgs (whitespace := lax) in
#check @Tail.fiber_count

/--
info: @Tail.independent : ∀ {n : ℕ},
  n ≤ 32 →
    ∀ (f : Fin (2 ^ 28) → (Fin 187 → Fin (2 ^ n)) → ℝ),
      (Program.avg fun row => f (Tail.projection n row).1 (Tail.projection n row).2) =
        Program.avg fun d => Program.avg (f d)
-/
#guard_msgs (whitespace := lax) in
#check @Tail.independent

/--
info: @Tail.atom : ∀ {n : ℕ},
  n ≤ 32 →
    ∀ (y : Tail.Challenges n),
      (Program.avg fun row => if Tail.projection n row = y then 1 else 0) = 1 / 2 ^ (28 + 187 * n)
-/
#guard_msgs (whitespace := lax) in
#check @Tail.atom

/--
info: 'Cryptix.CertiAkita.V7.Tail.projection_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.projection_fst

/--
info: 'Cryptix.CertiAkita.V7.Tail.projection_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.projection_snd

/--
info: 'Cryptix.CertiAkita.V7.Tail.index_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.index_injective

/--
info: 'Cryptix.CertiAkita.V7.Tail.index_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.index_ne_zero

/--
info: 'Cryptix.CertiAkita.V7.Tail.index_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.index_end

/--
info: 'Cryptix.CertiAkita.V7.Tail.balanced_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.balanced_word

/--
info: 'Cryptix.CertiAkita.V7.Tail.balanced_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.balanced_parts

/--
info: 'Cryptix.CertiAkita.V7.Tail.low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.low

/--
info: 'Cryptix.CertiAkita.V7.Tail.balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.balanced

/--
info: 'Cryptix.CertiAkita.V7.Tail.fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.fraction

/--
info: 'Cryptix.CertiAkita.V7.Tail.input_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.input_count

/--
info: 'Cryptix.CertiAkita.V7.Tail.output_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.output_count

/--
info: 'Cryptix.CertiAkita.V7.Tail.fiber_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.fiber_count

/--
info: 'Cryptix.CertiAkita.V7.Tail.independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.independent

/--
info: 'Cryptix.CertiAkita.V7.Tail.atom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Tail.atom
