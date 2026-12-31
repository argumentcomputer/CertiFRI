import CryptixProofs.CertiAkita.SeparationDense

/-!
# Dense paired support and the negacyclic matrix criterion

Only a nonzero signed challenge difference is required. The proof
covers both quadratic components of arbitrary partial tables.
-/

open Cryptix.CertiAkita

/--
info: def Cryptix.CertiAkita.Separation.modulus : ℕ → (R : Type) → [inst : CommRing R] → Polynomial R :=
fun n R [CommRing R] => Polynomial.X ^ n + 1
-/
#guard_msgs (whitespace := lax) in
#print Separation.modulus

/--
info: def Cryptix.CertiAkita.Separation.encode : {R : Type} → [inst : CommRing R] → {n : ℕ} → (Fin n → R) → Polynomial R :=
fun {R} [CommRing R] {n} a => ∑ i, Polynomial.C (a i) * Polynomial.X ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#print Separation.encode

/--
info: def Cryptix.CertiAkita.Separation.shift : {R : Type} →
  [CommRing R] → {n : ℕ} → (Fin n → R) → Matrix (Fin n) (Fin n) R :=
fun {R} [CommRing R] {n} a => Matrix.of fun i j => if _h : ↑j ≤ ↑i then a ⟨↑i - ↑j, ⋯⟩ else -a ⟨n + ↑i - ↑j, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Separation.shift

/--
info: def Cryptix.CertiAkita.Separation.row : Polynomial Separation.K → Separation.Idx → Separation.Idx → Separation.K :=
fun p i j => (Polynomial.X ^ ↑j %ₘ p).coeff ↑i
-/
#guard_msgs (whitespace := lax) in
#print Separation.row

/--
info: def Cryptix.CertiAkita.Separation.lift : Polynomial Separation.K → Matrix Separation.Idx Separation.Idx ℤ :=
fun p => Matrix.of fun i j => if ↑i < 4 ∧ 4 ≤ ↑j then ↑(ZMod.val (Separation.row p i j)) else if i = j then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Separation.lift

/--
info: def Cryptix.CertiAkita.Separation.residue : (Separation.Idx → ℤ) → Separation.Idx → Separation.K :=
fun a i => ↑(a i)
-/
#guard_msgs (whitespace := lax) in
#print Separation.residue

/--
info: def Cryptix.CertiAkita.Separation.vec : Cryptix.CertiAkita.Poly Fp128.q 64 → Separation.Idx → Separation.K :=
fun x i => Fp128.Ext.scalar (x i)
-/
#guard_msgs (whitespace := lax) in
#print Separation.vec

/--
info: def Cryptix.CertiAkita.Separation.signed : Fp128.F → ℤ :=
fun a =>
  if (a == 0) = true then 0
  else if (a == 1) = true then 1 else if (a == -1) = true then -1 else if (a == 2) = true then 2 else -2
-/
#guard_msgs (whitespace := lax) in
#print Separation.signed

/--
info: def Cryptix.CertiAkita.Separation.diff : Vector Fp128.F 64 → Vector Fp128.F 64 → Separation.Idx → ℤ :=
fun a b i => Separation.signed (a.get i) - Separation.signed (b.get i)
-/
#guard_msgs (whitespace := lax) in
#print Separation.diff

/--
info: Separation.cyclo : ∀ (R : Type) [inst : CommRing R], Separation.modulus 64 R = Polynomial.cyclotomic 128 R
-/
#guard_msgs (whitespace := lax) in
#check @Separation.cyclo

/--
info: @Separation.at_index : ∀ {R : Type} [inst : CommRing R] {n : ℕ} (a : Fin n → R) (i : Fin n),
  (Separation.encode a).coeff ↑i = a i
-/
#guard_msgs (whitespace := lax) in
#check @Separation.at_index

/--
info: @Separation.encode_ne : ∀ {R : Type} [inst : CommRing R] {n : ℕ} {a : Fin n → R}, a ≠ 0 → Separation.encode a ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Separation.encode_ne

/--
info: @Separation.degree_lt : ∀ {R : Type} [inst : CommRing R] {n : ℕ} (a : Fin n → R) [NeZero n],
  (Separation.encode a).natDegree < n
-/
#guard_msgs (whitespace := lax) in
#check @Separation.degree_lt

/--
info: @Separation.wrap : ∀ {R : Type} [inst : CommRing R] {n : ℕ}, AdjoinRoot.root (Separation.modulus n R) ^ n = -1
-/
#guard_msgs (whitespace := lax) in
#check @Separation.wrap

/--
info: @Separation.column : ∀ {R : Type} [inst : CommRing R] {n : ℕ} [NeZero n] (a : Fin n → R) (j : Fin n),
  have φ := AdjoinRoot.mk (Separation.modulus n R);
  φ (Separation.encode fun i => Separation.shift a i j) =
    φ (Separation.encode a) * AdjoinRoot.root (Separation.modulus n R) ^ ↑j
-/
#guard_msgs (whitespace := lax) in
#check @Separation.column

/--
info: @Separation.express : ∀ {R : Type} [inst : CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R),
  Separation.encode (M.mulVec v) = ∑ j, (Separation.encode fun i => M i j) * Polynomial.C (v j)
-/
#guard_msgs (whitespace := lax) in
#check @Separation.express

/--
info: @Separation.multiply : ∀ {R : Type} [inst : CommRing R] {n : ℕ} [NeZero n] (a v : Fin n → R),
  have φ := AdjoinRoot.mk (Separation.modulus n R);
  φ (Separation.encode ((Separation.shift a).mulVec v)) = φ (Separation.encode a) * φ (Separation.encode v)
-/
#guard_msgs (whitespace := lax) in
#check @Separation.multiply

/--
info: @Separation.kills : ∀ {R : Type} [inst : CommRing R] {n : ℕ} [NeZero n] {a v : Fin n → R},
  (Separation.shift a).mulVec v = 0 → Separation.modulus n R ∣ Separation.encode a * Separation.encode v
-/
#guard_msgs (whitespace := lax) in
#check @Separation.kills

/--
info: @Separation.degree_modulus : ∀ {R : Type} [inst : CommRing R] {n : ℕ} [Nontrivial R],
  (Separation.modulus n R).natDegree = n
-/
#guard_msgs (whitespace := lax) in
#check @Separation.degree_modulus

/--
info: @Separation.proper : ∀ {R : Type} [inst : CommRing R] {n : ℕ} [NeZero n] [IsDomain R] {a : Fin n → R},
  a ≠ 0 → ¬Separation.modulus n R ∣ Separation.encode a
-/
#guard_msgs (whitespace := lax) in
#check @Separation.proper

/--
info: @Separation.nonsingular : ∀ {a : Fin 64 → ℤ}, a ≠ 0 → (Separation.shift a).det ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Separation.nonsingular

/--
info: Separation.order : orderOf (ZMod.unitOfCoprime (Fp128.q ^ 1) ⋯) = 4
-/
#guard_msgs (whitespace := lax) in
#check @Separation.order

/--
info: @Separation.quartic : ∀ {p : Polynomial Separation.K},
  p ∣ Separation.modulus 64 Separation.K → Irreducible p → p.natDegree = 4
-/
#guard_msgs (whitespace := lax) in
#check @Separation.quartic

/--
info: @Separation.column_divides : ∀ {p : Polynomial Separation.K} {a : Separation.Idx → Separation.K},
  p ∣ Separation.modulus 64 Separation.K →
    p ∣ Separation.encode a → ∀ (j : Separation.Idx), p ∣ Separation.encode fun i => Separation.shift a i j
-/
#guard_msgs (whitespace := lax) in
#check @Separation.column_divides

/--
info: @Separation.factor : ∀ {a v : Separation.Idx → Separation.K},
  v ≠ 0 →
    (Separation.shift a).mulVec v = 0 →
      ∃ p, p.Monic ∧ p.natDegree = 4 ∧ ∀ (j : Fin 64), p ∣ Separation.encode fun i => Separation.shift a i j
-/
#guard_msgs (whitespace := lax) in
#check @Separation.factor

/--
info: Separation.det_lift : ∀ (p : Polynomial Separation.K), (Separation.lift p).det = 1
-/
#guard_msgs (whitespace := lax) in
#check @Separation.det_lift

/--
info: @Separation.cast_lift : ∀ {p : Polynomial Separation.K},
  p.Monic →
    p.natDegree = 4 →
      ∀ {i : Separation.Idx}, ↑i < 4 → ∀ (j : Separation.Idx), ↑(Separation.lift p i j) = Separation.row p i j
-/
#guard_msgs (whitespace := lax) in
#check @Separation.cast_lift

/--
info: @Separation.remainder_rows : ∀ {p : Polynomial Separation.K},
  p.Monic →
    ∀ {a : Separation.Idx → Separation.K},
      p ∣ Separation.encode a → ∀ (i : Separation.Idx), ∑ j, Separation.row p i j * a j = 0
-/
#guard_msgs (whitespace := lax) in
#check @Separation.remainder_rows

/--
info: Separation.reduce_shift : ∀ (a : Separation.Idx → ℤ) (i j : Separation.Idx),
  ↑(Separation.shift a i j) = Separation.shift (Separation.residue a) i j
-/
#guard_msgs (whitespace := lax) in
#check @Separation.reduce_shift

/--
info: @Separation.row_dvd : ∀ {p : Polynomial Separation.K},
  p.Monic →
    p.natDegree = 4 →
      ∀ {a : Separation.Idx → ℤ},
        (∀ (j : Fin 64), p ∣ Separation.encode fun r => Separation.shift (Separation.residue a) r j) →
          ∀ (i j : Separation.Idx), ↑i < 4 → ↑Fp128.q ∣ (Separation.lift p * Separation.shift a) i j
-/
#guard_msgs (whitespace := lax) in
#check @Separation.row_dvd

/--
info: Separation.four_rows : ∀ (A : Matrix Separation.Idx Separation.Idx ℤ),
  (∀ (i j : Separation.Idx), ↑i < 4 → ↑Fp128.q ∣ A i j) → ↑Fp128.q ^ 4 ∣ A.det
-/
#guard_msgs (whitespace := lax) in
#check @Separation.four_rows

/--
info: @Separation.divisor : ∀ {a : Separation.Idx → ℤ} {v : Separation.Idx → Separation.K},
  v ≠ 0 → (Separation.shift (Separation.residue a)).mulVec v = 0 → ↑Fp128.q ^ 4 ∣ (Separation.shift a).det
-/
#guard_msgs (whitespace := lax) in
#check @Separation.divisor

/--
info: Separation.estimate : ∀ (A : Matrix Separation.Idx Separation.Idx ℤ),
  (∀ (i j : Separation.Idx), |A i j| ≤ 4) → |A.det| ≤ ↑(Nat.factorial 64) * 4 ^ 64
-/
#guard_msgs (whitespace := lax) in
#check @Separation.estimate

/--
info: Separation.numerical : ↑(Nat.factorial 64) * 4 ^ 64 < ↑Fp128.q ^ 4
-/
#guard_msgs (whitespace := lax) in
#check @Separation.numerical

/--
info: @Separation.cancel : ∀ {a : Separation.Idx → ℤ},
  a ≠ 0 →
    (∀ (i : Separation.Idx), |a i| ≤ 4) →
      ∀ {v : Separation.Idx → Separation.K}, (Separation.shift (Separation.residue a)).mulVec v = 0 → v = 0
-/
#guard_msgs (whitespace := lax) in
#check @Separation.cancel

/--
info: Separation.vec_injective : Function.Injective Separation.vec
-/
#guard_msgs (whitespace := lax) in
#check @Separation.vec_injective

/--
info: Separation.mul : ∀ (x y : Cryptix.CertiAkita.Poly Fp128.q 64),
  Separation.vec (x.mul y) = (Separation.shift (Separation.vec x)).mulVec (Separation.vec y)
-/
#guard_msgs (whitespace := lax) in
#check @Separation.mul

/--
info: @Separation.signed_ok : ∀ {a : Fp128.F},
  Fp128.Sparse.allowed a = true → ↑(Separation.signed a) = Fp128.Ext.scalar a ∧ |Separation.signed a| ≤ 2
-/
#guard_msgs (whitespace := lax) in
#check @Separation.signed_ok

/--
info: @Separation.at_valid : ∀ {a : Vector Fp128.F 64},
  Fp128.Sparse.Valid a →
    ∀ (i : Separation.Idx), ↑(Separation.signed (a.get i)) = Separation.vec a.get i ∧ |Separation.signed (a.get i)| ≤ 2
-/
#guard_msgs (whitespace := lax) in
#check @Separation.at_valid

/--
info: @Separation.small : ∀ {a b : Vector Fp128.F 64},
  Fp128.Sparse.Valid a → Fp128.Sparse.Valid b → ∀ (i : Separation.Idx), |Separation.diff a b i| ≤ 4
-/
#guard_msgs (whitespace := lax) in
#check @Separation.small

/--
info: @Separation.image : ∀ {a b : Vector Fp128.F 64},
  Fp128.Sparse.Valid a →
    Fp128.Sparse.Valid b → Separation.residue (Separation.diff a b) = Separation.vec a.get - Separation.vec b.get
-/
#guard_msgs (whitespace := lax) in
#check @Separation.image

/--
info: @Separation.nonzero : ∀ {a b : Vector Fp128.F 64},
  Fp128.Sparse.Valid a → Fp128.Sparse.Valid b → a ≠ b → Separation.diff a b ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Separation.nonzero

/--
info: Separation.shift_sub : ∀ (a b : Separation.Idx → Separation.K),
  Separation.shift (a - b) = Separation.shift a - Separation.shift b
-/
#guard_msgs (whitespace := lax) in
#check @Separation.shift_sub

/--
info: @Separation.unique : ∀ {a b : Vector Fp128.F 64},
  Fp128.Sparse.Valid a →
    Fp128.Sparse.Valid b →
      ∀ {x : Cryptix.CertiAkita.Poly Fp128.q 64}, (x ≠ fun x => 0) → Poly.mul a.get x = Poly.mul b.get x → a = b
-/
#guard_msgs (whitespace := lax) in
#check @Separation.unique

/--
info: @OuterAir.Paired.challenge_injective : ∀ {x : Cryptix.CertiAkita.Poly Fp128.q 64},
  (x ≠ fun x => 0) → Function.Injective fun u => Poly.mul (Fp128.Sparse.candidate ↑u).get x
-/
#guard_msgs (whitespace := lax) in
#check @OuterAir.Paired.challenge_injective

/--
info: @OuterAir.Paired.dense_separates : ∀ {a b : Fp128.QuadraticRoot.Partials}, a ≠ b → OuterAir.Paired.Separates a b
-/
#guard_msgs (whitespace := lax) in
#check @OuterAir.Paired.dense_separates

/--
info: OuterAir.Paired.never_exceptional : ∀ (g : OuterAir.Grid) (x : OuterAir.Paired.Ticket), ¬OuterAir.Paired.Exceptional g x
-/
#guard_msgs (whitespace := lax) in
#check @OuterAir.Paired.never_exceptional

/--
info: 'Cryptix.CertiAkita.Separation.cyclo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.cyclo

/--
info: 'Cryptix.CertiAkita.Separation.at_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.at_index

/--
info: 'Cryptix.CertiAkita.Separation.encode_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.encode_ne

/--
info: 'Cryptix.CertiAkita.Separation.degree_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.degree_lt

/--
info: 'Cryptix.CertiAkita.Separation.wrap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.wrap

/--
info: 'Cryptix.CertiAkita.Separation.column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.column

/--
info: 'Cryptix.CertiAkita.Separation.express' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.express

/--
info: 'Cryptix.CertiAkita.Separation.multiply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.multiply

/--
info: 'Cryptix.CertiAkita.Separation.kills' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.kills

/--
info: 'Cryptix.CertiAkita.Separation.degree_modulus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.degree_modulus

/--
info: 'Cryptix.CertiAkita.Separation.proper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.proper

/--
info: 'Cryptix.CertiAkita.Separation.nonsingular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.nonsingular

/--
info: 'Cryptix.CertiAkita.Separation.order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.order

/--
info: 'Cryptix.CertiAkita.Separation.quartic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.quartic

/--
info: 'Cryptix.CertiAkita.Separation.column_divides' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.column_divides

/--
info: 'Cryptix.CertiAkita.Separation.factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.factor

/--
info: 'Cryptix.CertiAkita.Separation.det_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.det_lift

/--
info: 'Cryptix.CertiAkita.Separation.cast_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.cast_lift

/--
info: 'Cryptix.CertiAkita.Separation.remainder_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.remainder_rows

/--
info: 'Cryptix.CertiAkita.Separation.reduce_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.reduce_shift

/--
info: 'Cryptix.CertiAkita.Separation.row_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.row_dvd

/--
info: 'Cryptix.CertiAkita.Separation.four_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.four_rows

/--
info: 'Cryptix.CertiAkita.Separation.divisor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.divisor

/--
info: 'Cryptix.CertiAkita.Separation.estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.estimate

/--
info: 'Cryptix.CertiAkita.Separation.numerical' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.numerical

/--
info: 'Cryptix.CertiAkita.Separation.cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.cancel

/--
info: 'Cryptix.CertiAkita.Separation.vec_injective' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.vec_injective

/--
info: 'Cryptix.CertiAkita.Separation.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.mul

/--
info: 'Cryptix.CertiAkita.Separation.signed_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.signed_ok

/--
info: 'Cryptix.CertiAkita.Separation.at_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.at_valid

/--
info: 'Cryptix.CertiAkita.Separation.small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.small

/--
info: 'Cryptix.CertiAkita.Separation.image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.image

/--
info: 'Cryptix.CertiAkita.Separation.nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.nonzero

/--
info: 'Cryptix.CertiAkita.Separation.shift_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.shift_sub

/--
info: 'Cryptix.CertiAkita.Separation.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.unique

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.challenge_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterAir.Paired.challenge_injective

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.dense_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterAir.Paired.dense_separates

/--
info: 'Cryptix.CertiAkita.OuterAir.Paired.never_exceptional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OuterAir.Paired.never_exceptional
