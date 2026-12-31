import CryptixProofs.CertiAkita.ShellDeterminant

/-!
# Integer determinant and column norm bounds

These locks cover the negacyclic shift convention, the determinant
expansion bound for arbitrary finite square matrices, and the absolute
column sum identity at every positive dimension.
-/

open Cryptix.CertiAkita

/--
info: def Cryptix.CertiAkita.Separation.shift : {R : Type} →
  [CommRing R] → {n : ℕ} → (Fin n → R) → Matrix (Fin n) (Fin n) R :=
fun {R} [CommRing R] {n} a => Matrix.of fun i j => if _h : ↑j ≤ ↑i then a ⟨↑i - ↑j, ⋯⟩ else -a ⟨n + ↑i - ↑j, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Separation.shift

/--
info: @Separation.det_column_sum : ∀ {ι : Type u_1} [inst : Fintype ι] [inst_1 : DecidableEq ι] (A : Matrix ι ι ℤ),
  |A.det| ≤ ∏ j, ∑ i, |A i j|
-/
#guard_msgs (whitespace := lax) in
#check @Separation.det_column_sum

/--
info: @Separation.abs_shift_add : ∀ {d : ℕ} (a : Fin d → ℤ) (i j : Fin d), |Separation.shift a (i + j) j| = |a i|
-/
#guard_msgs (whitespace := lax) in
#check @Separation.abs_shift_add

/--
info: @Separation.column_abs_sum : ∀ {d : ℕ} [NeZero d] (a : Fin d → ℤ) (j : Fin d),
  ∑ i, |Separation.shift a i j| = ∑ i, |a i|
-/
#guard_msgs (whitespace := lax) in
#check @Separation.column_abs_sum

/--
info: @Separation.column_bound : ∀ {d : ℕ} [NeZero d] (a : Fin d → ℤ), |(Separation.shift a).det| ≤ (∑ i, |a i|) ^ d
-/
#guard_msgs (whitespace := lax) in
#check @Separation.column_bound

/--
info: 'Cryptix.CertiAkita.Separation.det_column_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.det_column_sum

/--
info: 'Cryptix.CertiAkita.Separation.abs_shift_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.abs_shift_add

/--
info: 'Cryptix.CertiAkita.Separation.column_abs_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.column_abs_sum

/--
info: 'Cryptix.CertiAkita.Separation.column_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.column_bound
