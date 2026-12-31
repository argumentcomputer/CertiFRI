import CryptixProofs.CertiAkita.ShellRecoverChecked

/-!
# Packed coordinate recovery over signed shells

These locks cover all slot and image checks, the shared inverse, the
verified output and exact recovery of honest input columns. No
assumption about the origin of the two replies is made.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.Fp128.UnitShell
  Cryptix.CertiAkita.Separation Cryptix.CertiBlake2b

/--
info: @[reducible] def Cryptix.CertiAkita.Fp128.UnitShell.Recover.Digests : ℕ → Type :=
fun m => Vector Digest64 m
-/
#guard_msgs (whitespace := lax) in
#print Recover.Digests

/--
info: @[reducible] def Cryptix.CertiAkita.Fp128.UnitShell.Recover.Columns : Profile → ℕ → ℕ → Type :=
fun p h n => Vector (Vector F (h * p.d)) n
-/
#guard_msgs (whitespace := lax) in
#print Recover.Columns

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.read : {d n : ℕ} →
  Vector (Vector F d) n → Fin n → Cryptix.CertiAkita.Poly q d :=
fun {d n} z j => (z.get j).get
-/
#guard_msgs (whitespace := lax) in
#print Recover.read

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.challenges : {m : ℕ} →
  (p : Profile) → (h : ℕ) → Recover.Digests m → Recover.Columns p h m :=
fun {m} p h ds =>
  Vector.ofFn fun i =>
    have c := draw p (Vector.get ds i);
    Vector.ofFn (Poly.embed h c.get)
-/
#guard_msgs (whitespace := lax) in
#print Recover.challenges

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.fold : {m n : ℕ} →
  (p : Profile) → (h : ℕ) → Recover.Digests m → Vector (Recover.Columns p h n) m → Recover.Columns p h n :=
fun {m n} p h ds xs =>
  have c := Recover.challenges p h ds;
  Vector.ofFn fun j => Poly.Packed.row (Recover.read c) fun i => Recover.read (xs.get i) j
-/
#guard_msgs (whitespace := lax) in
#print Recover.fold

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.image : {d n r : ℕ} →
  RingMatrix q d r n → Vector (Vector F d) n → Vector (Vector F d) r :=
fun {d n r} A z => Vector.ofFn fun j => Poly.Packed.row (A j) (Recover.read z)
-/
#guard_msgs (whitespace := lax) in
#print Recover.image

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.publicImages : {d m n r : ℕ} →
  RingMatrix q d r n → Vector (Vector (Vector F d) n) m → Vector (Vector (Vector F d) r) m :=
fun {d m n r} A xs => Vector.ofFn fun i => Recover.image A (xs.get i)
-/
#guard_msgs (whitespace := lax) in
#print Recover.publicImages

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.check : {m n r : ℕ} →
  (p : Profile) →
    (h : ℕ) →
      RingMatrix q (h * p.d) r n →
        Vector (Recover.Columns p h r) m → Recover.Digests m → Recover.Columns p h n → Bool :=
fun {m n r} p h A images ds z => Recover.image A z == Recover.fold p h ds images
-/
#guard_msgs (whitespace := lax) in
#print Recover.check

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.neighbors : {m : ℕ} →
  Profile → Fin m → Recover.Digests m → Recover.Digests m → Bool :=
fun {m} p i ds es => decide (∀ (j : Fin m), slot p (Vector.get ds j) ≠ slot p (Vector.get es j) ↔ j = i)
-/
#guard_msgs (whitespace := lax) in
#print Recover.neighbors

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.quotient : {n : ℕ} →
  (p : Profile) →
    (h : ℕ) → Digest64 → Digest64 → Recover.Columns p h n → Recover.Columns p h n → Recover.Columns p h n :=
fun {n} p h d e z w =>
  have inv := Power.inverse p (Power.delta p d e);
  have coeff := Vector.ofFn (Poly.embed h inv.get);
  Vector.ofFn fun j => Coordinate.product coeff (Coordinate.sub (Vector.get z j) (Vector.get w j))
-/
#guard_msgs (whitespace := lax) in
#print Recover.quotient

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.block? : {m n : ℕ} →
  (p : Profile) →
    (h : ℕ) →
      Fin m →
        Recover.Digests m →
          Recover.Digests m → Recover.Columns p h n → Recover.Columns p h n → Option (Recover.Columns p h n) :=
fun {m n} p h i ds es z w =>
  if 0 < h ∧ Recover.neighbors p i ds es = true then some (Recover.quotient p h (Vector.get ds i) (Vector.get es i) z w)
  else none
-/
#guard_msgs (whitespace := lax) in
#print Recover.block?

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.extract? : {m n r : ℕ} →
  (p : Profile) →
    (h : ℕ) →
      RingMatrix q (h * p.d) r n →
        Vector (Recover.Columns p h r) m →
          Fin m →
            Recover.Digests m →
              Recover.Digests m → Recover.Columns p h n → Recover.Columns p h n → Option (Recover.Columns p h n) :=
fun {m n r} p h A images i ds es z w =>
  if (Recover.check p h A images ds z && Recover.check p h A images es w) = true then Recover.block? p h i ds es z w
  else none
-/
#guard_msgs (whitespace := lax) in
#print Recover.extract?

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.combine : {m : ℕ} →
  (p : Profile) →
    (h : ℕ) → Recover.Digests m → (Fin m → Cryptix.CertiAkita.Poly q (h * p.d)) → Cryptix.CertiAkita.Poly q (h * p.d) :=
fun {m} p h ds t =>
  Poly.addRows m fun j => (Poly.column (Recover.read (Recover.challenges p h ds)) j).mul (Poly.column t j)
-/
#guard_msgs (whitespace := lax) in
#print Recover.combine

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Recover.Equations : {m n r : ℕ} →
  (p : Profile) →
    (h : ℕ) →
      RingMatrix q (h * p.d) r n →
        Vector (Recover.Columns p h r) m → Recover.Digests m → Recover.Columns p h n → Prop :=
fun {m n r} p h A images ds z =>
  ∀ (j : Fin r), Poly.action A (Recover.read z) j = Recover.combine p h ds fun i => Recover.read (images.get i) j
-/
#guard_msgs (whitespace := lax) in
#print Recover.Equations

/--
info: @Recover.neighbors_iff : ∀ {m : ℕ} (p : Profile) (i : Fin m) (ds es : Recover.Digests m),
  Recover.neighbors p i ds es = true ↔ ∀ (j : Fin m), slot p (Vector.get ds j) ≠ slot p (Vector.get es j) ↔ j = i
-/
#guard_msgs (whitespace := lax) in
#check @Recover.neighbors_iff

/--
info: @Recover.block_iff : ∀ {m n : ℕ} (p : Profile) (h : ℕ) (i : Fin m) (ds es : Recover.Digests m)
  (z w y : Recover.Columns p h n),
  Recover.block? p h i ds es z w = some y ↔
    0 < h ∧ Recover.neighbors p i ds es = true ∧ Recover.quotient p h (Vector.get ds i) (Vector.get es i) z w = y
-/
#guard_msgs (whitespace := lax) in
#check @Recover.block_iff

/--
info: @Recover.extract_iff : ∀ {m n r : ℕ} (p : Profile) (h : ℕ) (A : RingMatrix q (h * p.d) r n)
  (images : Vector (Recover.Columns p h r) m) (i : Fin m) (ds es : Recover.Digests m) (z w y : Recover.Columns p h n),
  Recover.extract? p h A images i ds es z w = some y ↔
    Recover.check p h A images ds z = true ∧
      Recover.check p h A images es w = true ∧ Recover.block? p h i ds es z w = some y
-/
#guard_msgs (whitespace := lax) in
#check @Recover.extract_iff

/--
info: @Recover.read_injective : ∀ {d n : ℕ}, Function.Injective Recover.read
-/
#guard_msgs (whitespace := lax) in
#check @Recover.read_injective

/--
info: @Recover.read_image : ∀ {d n r : ℕ} (A : RingMatrix q d r n) (z : Vector (Vector F d) n),
  Recover.read (Recover.image A z) = Poly.action A (Recover.read z)
-/
#guard_msgs (whitespace := lax) in
#check @Recover.read_image

/--
info: @Recover.read_challenge : ∀ {m : ℕ} (p : Profile) (h : ℕ) (ds : Recover.Digests m) (j : Fin m),
  Recover.read (Recover.challenges p h ds) j = Poly.embed h (draw p (Vector.get ds j)).get
-/
#guard_msgs (whitespace := lax) in
#check @Recover.read_challenge

/--
info: @Recover.read_fold : ∀ {m n : ℕ} (p : Profile) (h : ℕ) (ds : Recover.Digests m) (xs : Vector (Recover.Columns p h n) m)
  (j : Fin n), Recover.read (Recover.fold p h ds xs) j = Recover.combine p h ds fun i => Recover.read (xs.get i) j
-/
#guard_msgs (whitespace := lax) in
#check @Recover.read_fold

/--
info: @Recover.check_iff : ∀ {m n r : ℕ} (p : Profile) (h : ℕ) (A : RingMatrix q (h * p.d) r n)
  (images : Vector (Recover.Columns p h r) m) (ds : Recover.Digests m) (z : Recover.Columns p h n),
  Recover.check p h A images ds z = true ↔ Recover.Equations p h A images ds z
-/
#guard_msgs (whitespace := lax) in
#check @Recover.check_iff

/--
info: @Recover.honest_rows : ∀ {m n r : ℕ} (p : Profile) (h : ℕ) (A : RingMatrix q (h * p.d) r n)
  (xs : Vector (Recover.Columns p h n) m) (ds : Recover.Digests m),
  Recover.check p h A (Recover.publicImages A xs) ds (Recover.fold p h ds xs) = true
-/
#guard_msgs (whitespace := lax) in
#check @Recover.honest_rows

/--
info: @Recover.delta_embed : ∀ {d : ℕ} (h : ℕ) (x y : Cryptix.CertiAkita.Poly q d),
  Coordinate.delta (Poly.embed h x) (Poly.embed h y) = Poly.embed h (Coordinate.delta x y)
-/
#guard_msgs (whitespace := lax) in
#check @Recover.delta_embed

/--
info: @Recover.isolate : ∀ {d m : ℕ} (x y : ℕ → Cryptix.CertiAkita.Poly q d) (i : Fin m),
  (∀ (j : Fin m), j ≠ i → x ↑j = y ↑j) →
    Coordinate.delta (Poly.addRows m x) (Poly.addRows m y) = Coordinate.delta (x ↑i) (y ↑i)
-/
#guard_msgs (whitespace := lax) in
#check @Recover.isolate

/--
info: @Recover.read_quotient : ∀ {n : ℕ} (p : Profile) (h : ℕ) (a b : Digest64) (z w : Recover.Columns p h n),
  Recover.read (Recover.quotient p h a b z w) = fun j =>
    (Poly.embed h (Power.inverse p (Power.delta p a b)).get).mul
      (Coordinate.delta (Recover.read z j) (Recover.read w j))
-/
#guard_msgs (whitespace := lax) in
#check @Recover.read_quotient

/--
info: @Recover.off_axis : ∀ {m : ℕ} {p : Profile} {i : Fin m} {ds es : Recover.Digests m},
  Recover.neighbors p i ds es = true →
    ∀ (h : ℕ) (j : Fin m),
      j ≠ i →
        Poly.column (Recover.read (Recover.challenges p h ds)) ↑j =
          Poly.column (Recover.read (Recover.challenges p h es)) ↑j
-/
#guard_msgs (whitespace := lax) in
#check @Recover.off_axis

/--
info: @Recover.divide : ∀ {m : ℕ} {p : Profile} {i : Fin m} {ds es : Recover.Digests m} {h : ℕ},
  0 < h →
    Recover.neighbors p i ds es = true →
      ∀ (t : Fin m → Cryptix.CertiAkita.Poly q (h * p.d)),
        (Poly.embed h (Power.inverse p (Power.delta p (Vector.get ds i) (Vector.get es i))).get).mul
            (Coordinate.delta (Recover.combine p h ds t) (Recover.combine p h es t)) =
          t i
-/
#guard_msgs (whitespace := lax) in
#check @Recover.divide

/--
info: @Recover.recover_fold : ∀ {m n : ℕ} {p : Profile} {i : Fin m} {ds es : Recover.Digests m} {h : ℕ},
  0 < h →
    Recover.neighbors p i ds es = true →
      ∀ (xs : Vector (Recover.Columns p h n) m),
        Recover.quotient p h (Vector.get ds i) (Vector.get es i) (Recover.fold p h ds xs) (Recover.fold p h es xs) =
          xs.get i
-/
#guard_msgs (whitespace := lax) in
#check @Recover.recover_fold

/--
info: @Recover.quotient_image : ∀ {m n r : ℕ} {p : Profile} {h : ℕ} {i : Fin m} {ds es : Recover.Digests m}
  {A : RingMatrix q (h * p.d) r n} {images : Vector (Recover.Columns p h r) m} {z w : Recover.Columns p h n},
  0 < h →
    Recover.neighbors p i ds es = true →
      Recover.Equations p h A images ds z →
        Recover.Equations p h A images es w →
          Poly.action A (Recover.read (Recover.quotient p h (Vector.get ds i) (Vector.get es i) z w)) =
            Recover.read (images.get i)
-/
#guard_msgs (whitespace := lax) in
#check @Recover.quotient_image

/--
info: @Recover.accepted : ∀ {m n r : ℕ} {p : Profile} {h : ℕ} {i : Fin m} {ds es : Recover.Digests m}
  {A : RingMatrix q (h * p.d) r n} {images : Vector (Recover.Columns p h r) m} {z w : Recover.Columns p h n},
  0 < h →
    Recover.neighbors p i ds es = true →
      Recover.Equations p h A images ds z →
        Recover.Equations p h A images es w →
          ∃ y,
            Recover.block? p h i ds es z w = some y ∧
              Recover.extract? p h A images i ds es z w = some y ∧ Recover.image A y = images.get i
-/
#guard_msgs (whitespace := lax) in
#check @Recover.accepted

/--
info: @Recover.verified : ∀ {m n r : ℕ} {p : Profile} {h : ℕ} {i : Fin m} {ds es : Recover.Digests m}
  {A : RingMatrix q (h * p.d) r n} {images : Vector (Recover.Columns p h r) m} {z w y : Recover.Columns p h n},
  Recover.extract? p h A images i ds es z w = some y →
    0 < h ∧
      (∀ (j : Fin m), slot p (Vector.get ds j) ≠ slot p (Vector.get es j) ↔ j = i) ∧
        Recover.Equations p h A images ds z ∧
          Recover.Equations p h A images es w ∧
            Poly.action A (Recover.read y) = Recover.read (images.get i) ∧ Recover.image A y = images.get i
-/
#guard_msgs (whitespace := lax) in
#check @Recover.verified

/--
info: @Recover.outside_support : ∀ {m n : ℕ} {p : Profile} {h : ℕ} {i : Fin m} {ds es : Recover.Digests m},
  ¬(0 < h ∧ Recover.neighbors p i ds es = true) → ∀ (z w : Recover.Columns p h n), Recover.block? p h i ds es z w = none
-/
#guard_msgs (whitespace := lax) in
#check @Recover.outside_support

/--
info: @Recover.honest : ∀ {m n r : ℕ} {p : Profile} {h : ℕ} {i : Fin m} {ds es : Recover.Digests m},
  0 < h →
    Recover.neighbors p i ds es = true →
      ∀ (A : RingMatrix q (h * p.d) r n) (xs : Vector (Recover.Columns p h n) m),
        Recover.extract? p h A (Recover.publicImages A xs) i ds es (Recover.fold p h ds xs) (Recover.fold p h es xs) =
          some (xs.get i)
-/
#guard_msgs (whitespace := lax) in
#check @Recover.honest

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.neighbors_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.neighbors_iff

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.block_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.block_iff

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.extract_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.extract_iff

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.read_injective' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.read_injective

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.read_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.read_image

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.read_challenge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.read_challenge

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.read_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.read_fold

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.check_iff

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.honest_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.honest_rows

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.delta_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.delta_embed

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.isolate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.isolate

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.read_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.read_quotient

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.off_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.off_axis

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.divide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.divide

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.recover_fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.recover_fold

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.quotient_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.quotient_image

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.accepted

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.verified

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.outside_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.outside_support

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Recover.honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Recover.honest
