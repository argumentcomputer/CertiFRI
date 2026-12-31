import CryptixProofs.CertiAkita.ShellBindStage

/-!
# Binding and readout of packed shell columns

The checked signed matrix relation uses every row. The recoding failure,
response height, same-slot condition and honest source assumptions stay
explicit. No numerical probability bound is included.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128 Cryptix.CertiAkita.Fp128.UnitShell
  Cryptix.CertiAkita.Separation Cryptix.CertiBlake2b

/--
info: @[reducible] def Cryptix.CertiAkita.Fp128.UnitShell.Bind.Packed : ℕ → ℕ → Type :=
fun d n => Vector (Vector F d) n
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.Packed

/--
info: @[reducible] def Cryptix.CertiAkita.Fp128.UnitShell.Bind.Witness : ℕ → ℕ → Type :=
fun d n => Vector (Vector ℤ d) n
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.Witness

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.signed : F → ℤ :=
fun a => if ↑a ≤ q / 2 then Int.ofNat ↑a else Int.ofNat ↑a - Int.ofNat q
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.signed

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.difference : {d n : ℕ} →
  Bind.Packed d n → Bind.Packed d n → Bind.Witness d n :=
fun {d n} x y =>
  Vector.ofFn fun j => Vector.ofFn fun k => Bind.signed (Recover.read x j k) - Bind.signed (Recover.read y j k)
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.difference

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.residue : ℤ → F :=
fun x =>
  match x with
  | Int.ofNat a => Fin.ofNat q a
  | Int.negSucc a => -Fin.ofNat q (a + 1)
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.residue

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.residues : {d n : ℕ} → Bind.Witness d n → Bind.Packed d n :=
fun {d n} w => Vector.ofFn fun j => Vector.ofFn fun k => Bind.residue ((Vector.get w j).get k)
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.residues

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.zeros : (d n : ℕ) → Bind.Packed d n :=
fun d n => Vector.ofFn fun x => Vector.ofFn fun x => 0
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.zeros

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.validate : {d n r : ℕ} → RingMatrix q d r n → ℕ → Bind.Witness d n → Bool :=
fun {d n r} A bound w =>
  have z := Bind.residues w;
  (Vector.all w fun col => col.all fun a => decide (a.natAbs ≤ bound)) && z != Bind.zeros d n &&
    Recover.image A z == Bind.zeros d r
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.validate

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.fits : {d n : ℕ} → ℕ → Bind.Packed d n → Bool :=
fun {d n} height x => Vector.all x fun col => col.all fun a => decide (↑a ≤ height ∨ q ≤ ↑a + height)
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.fits

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.boundedCheck : {n r m : ℕ} →
  (p : Profile) →
    (h : ℕ) →
      ℕ →
        RingMatrix q (h * p.d) r n →
          Vector (Bind.Packed (h * p.d) r) m → Recover.Digests m → Bind.Packed (h * p.d) n → Bool :=
fun {n r m} p h height A images ds z => Bind.fits height z && Recover.check p h A images ds z
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.boundedCheck

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.foldHeight : Profile → ℕ → ℕ → ℕ :=
fun p m radius => m * p.w * radius
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.foldHeight

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.encode : {d b : ℕ} →
  ℕ → (depth : ℕ) → Bind.Packed d b → Bind.Packed d (depth * b) :=
fun {d b} radius depth x =>
  Vector.ofFn fun j => Vector.ofFn fun k => Gadget.balanced radius depth (Recover.read x ⟨↑j / depth, ⋯⟩ k) (↑j % depth)
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.encode

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.planes : {d b : ℕ} →
  (depth : ℕ) → Bind.Packed d (depth * b) → Fin b → Fin d → ℕ → F :=
fun {d b} depth y i k j => if inside : j < depth then Recover.read y ⟨depth * ↑i + j, ⋯⟩ k else 0
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.planes

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.decode : {d b : ℕ} →
  ℕ → (depth : ℕ) → Bind.Packed d (depth * b) → Bind.Packed d b :=
fun {d b} radius depth y =>
  Vector.ofFn fun i => Vector.ofFn fun k => Gadget.decode (Fin.ofNat q (2 * radius)) depth (Bind.planes depth y i k)
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.decode

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.recoded : {d b : ℕ} → ℕ → (depth : ℕ) → Bind.Packed d (depth * b) → Bool :=
fun {d b} radius depth y => Bind.encode radius depth (Bind.decode radius depth y) == y
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.recoded

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.Short : {d n : ℕ} → ℕ → Bind.Witness d n → Prop :=
fun {d n} bound w => ∀ (j : Fin n) (k : Fin d), ((Vector.get w j).get k).natAbs ≤ bound
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.Short

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.Relation : {d n r : ℕ} → RingMatrix q d r n → ℕ → Bind.Witness d n → Prop :=
fun {d n r} A bound w =>
  (∃ j k, (Vector.get w j).get k ≠ 0) ∧
    Bind.Short bound w ∧
      (Recover.read (Bind.residues w) ≠ fun x x_1 => 0) ∧
        Poly.action A (Recover.read (Bind.residues w)) = fun x x_1 => 0
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.Relation

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.Height : {d n : ℕ} → ℕ → Bind.Packed d n → Prop :=
fun {d n} height x => ∀ (j : Fin n) (k : Fin d), QuadraticResponse.Within height (Recover.read x j k)
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.Height

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.Digits : {d n : ℕ} → ℕ → Bind.Packed d n → Prop :=
fun {d n} radius x => CommitBinding.Bounded radius (Recover.read x)
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.Digits

/--
info: def Cryptix.CertiAkita.Fp128.UnitShell.Bind.asStage : (t : CommitBinding.Stage) →
  Bind.Witness t.dimension t.width → OuterAir.Paired.Pinned.MatrixWitness.Witness :=
fun t w => { stage := t, coeff := fun j k => (Vector.get w j).get k }
-/
#guard_msgs (whitespace := lax) in
#print UnitShell.Bind.asStage

/--
info: @Bind.encoded_at : ∀ {d b : ℕ} (radius depth : ℕ) (x : Bind.Packed d b) (j : Fin (depth * b)) (k : Fin d),
  Recover.read (Bind.encode radius depth x) j k =
    Gadget.balanced radius depth (Recover.read x ⟨↑j / depth, ⋯⟩ k) (↑j % depth)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.encoded_at

/--
info: @Bind.encoded_planes : ∀ {d b : ℕ} (radius depth : ℕ) (x : Bind.Packed d b) (i : Fin b) (k : Fin d),
  Bind.planes depth (Bind.encode radius depth x) i k = Gadget.balanced radius depth (Recover.read x i k)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.encoded_planes

/--
info: @Bind.decode_encode : ∀ {d b radius depth : ℕ},
  0 < radius →
    q ≤ (2 * radius) ^ depth → ∀ (x : Bind.Packed d b), Bind.decode radius depth (Bind.encode radius depth x) = x
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.decode_encode

/--
info: @Bind.recoded_iff : ∀ {d b radius depth : ℕ},
  0 < radius →
    q ≤ (2 * radius) ^ depth →
      ∀ (y : Bind.Packed d (depth * b)), Bind.recoded radius depth y = true ↔ ∃ x, Bind.encode radius depth x = y
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.recoded_iff

/--
info: Bind.residue_eq : ∀ (a : ℤ), Bind.residue a = ↑a
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.residue_eq

/--
info: @Bind.residues_at : ∀ {d n : ℕ} (w : Bind.Witness d n) (j : Fin n) (k : Fin d),
  Recover.read (Bind.residues w) j k = ↑((Vector.get w j).get k)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.residues_at

/--
info: @Bind.read_zero : ∀ {d n : ℕ}, Recover.read (Bind.zeros d n) = fun x x_1 => 0
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.read_zero

/--
info: @Bind.nonzero : ∀ {d n : ℕ} {w : Bind.Witness d n},
  (Recover.read (Bind.residues w) ≠ fun x x_1 => 0) → ∃ j k, (Vector.get w j).get k ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.nonzero

/--
info: @Bind.validate_iff : ∀ {d n r : ℕ} (A : RingMatrix q d r n) (bound : ℕ) (w : Bind.Witness d n),
  Bind.validate A bound w = true ↔ Bind.Relation A bound w
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.validate_iff

/--
info: @Bind.difference_at : ∀ {d n : ℕ} (x y : Bind.Packed d n) (j : Fin n) (k : Fin d),
  (Vector.get (Bind.difference x y) j).get k =
    OuterAir.Paired.Pinned.MatrixWitness.signed (Recover.read x j k) -
      OuterAir.Paired.Pinned.MatrixWitness.signed (Recover.read y j k)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.difference_at

/--
info: @Bind.reduce_difference : ∀ {d n : ℕ} (x y : Bind.Packed d n),
  Recover.read (Bind.residues (Bind.difference x y)) = fun j => Poly.mix (-1) (Recover.read y j) (Recover.read x j)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.reduce_difference

/--
info: @Bind.of_images : ∀ {d n r : ℕ} {A : RingMatrix q d r n} {bound : ℕ} {x y : Bind.Packed d n},
  x ≠ y →
    Recover.image A x = Recover.image A y →
      Bind.Short bound (Bind.difference x y) → Bind.Relation A bound (Bind.difference x y)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.of_images

/--
info: @Bind.fits_iff : ∀ {d n : ℕ} (height : ℕ) (x : Bind.Packed d n), Bind.fits height x = true ↔ Bind.Height height x
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.fits_iff

/--
info: @Bind.signed_bound : ∀ {height : ℕ} {a : F},
  QuadraticResponse.Within height a →
    -↑height ≤ OuterAir.Paired.Pinned.MatrixWitness.signed a ∧ OuterAir.Paired.Pinned.MatrixWitness.signed a ≤ ↑height
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.signed_bound

/--
info: @Bind.short_height : ∀ {d n a b : ℕ} {x y : Bind.Packed d n},
  Bind.Height a x → Bind.Height b y → Bind.Short (a + b) (Bind.difference x y)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.short_height

/--
info: @Bind.short_digits : ∀ {d n radius : ℕ},
  2 * radius < q →
    ∀ {x y : Bind.Packed d n},
      Bind.Digits radius x → Bind.Digits radius y → Bind.Short (2 * radius - 1) (Bind.difference x y)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.short_digits

/--
info: @Bind.digits_height : ∀ {d n radius : ℕ},
  2 * radius < q → ∀ {x : Bind.Packed d n}, Bind.Digits radius x → Bind.Height radius x
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.digits_height

/--
info: @Bind.encoded_digits : ∀ {d b radius : ℕ},
  0 < radius → ∀ (depth : ℕ) (x : Bind.Packed d b), Bind.Digits radius (Bind.encode radius depth x)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.encoded_digits

/--
info: @Bind.recoded_digits : ∀ {d b radius depth : ℕ},
  0 < radius → ∀ {x : Bind.Packed d (depth * b)}, Bind.recoded radius depth x = true → Bind.Digits radius x
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.recoded_digits

/--
info: @Bind.boundedCheck_iff : ∀ {n m r : ℕ} {p : Profile} {h : ℕ} (height : ℕ) (A : RingMatrix q (h * p.d) r n)
  (images : Vector (Bind.Packed (h * p.d) r) m) (ds : Recover.Digests m) (z : Bind.Packed (h * p.d) n),
  Bind.boundedCheck p h height A images ds z = true ↔ Bind.Height height z ∧ Recover.Equations p h A images ds z
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.boundedCheck_iff

/--
info: @Bind.same_image : ∀ {p : Profile} {h m n r : ℕ} {A : RingMatrix q (h * p.d) r n}
  {images : Vector (Bind.Packed (h * p.d) r) m} {ds es : Recover.Digests m} {z w : Bind.Packed (h * p.d) n},
  (∀ (i : Fin m), slot p (Vector.get ds i) = slot p (Vector.get es i)) →
    Recover.check p h A images ds z = true →
      Recover.check p h A images es w = true → Recover.image A z = Recover.image A w
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.same_image

/--
info: @Bind.same_slots : ∀ {p : Profile} {h m n r height : ℕ} {A : RingMatrix q (h * p.d) r n}
  {images : Vector (Bind.Packed (h * p.d) r) m} {ds es : Recover.Digests m} {z w : Bind.Packed (h * p.d) n},
  (∀ (i : Fin m), slot p (Vector.get ds i) = slot p (Vector.get es i)) →
    Bind.boundedCheck p h height A images ds z = true →
      Bind.boundedCheck p h height A images es w = true → z = w ∨ Bind.Relation A (2 * height) (Bind.difference z w)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.same_slots

/--
info: @Bind.same_challenge : ∀ {p : Profile} {h m n r height : ℕ} {A : RingMatrix q (h * p.d) r n}
  {images : Vector (Bind.Packed (h * p.d) r) m} {ds : Recover.Digests m} {z w : Bind.Packed (h * p.d) n},
  Bind.boundedCheck p h height A images ds z = true →
    Bind.boundedCheck p h height A images ds w = true → z = w ∨ Bind.Relation A (2 * height) (Bind.difference z w)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.same_challenge

/--
info: @Bind.nonunique : ∀ {p : Profile} {h m n r height : ℕ} {A : RingMatrix q (h * p.d) r n}
  {images : Vector (Bind.Packed (h * p.d) r) m} {ds : Recover.Digests m} {z w : Bind.Packed (h * p.d) n},
  Bind.boundedCheck p h height A images ds z = true →
    Bind.boundedCheck p h height A images ds w = true →
      z ≠ w → Bind.validate A (2 * height) (Bind.difference z w) = true
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.nonunique

/--
info: @Bind.raw_alternative : ∀ {p : Profile} {h m n r : ℕ} {A : RingMatrix q (h * p.d) r n}
  {images : Vector (Bind.Packed (h * p.d) r) m} {ds : Recover.Digests m} {z w : Bind.Packed (h * p.d) n} (height : ℕ),
  Recover.check p h A images ds z = true →
    Recover.check p h A images ds w = true →
      z = w ∨
        Bind.validate A (2 * height) (Bind.difference z w) = true ∨
          Bind.fits height z = false ∨ Bind.fits height w = false
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.raw_alternative

/--
info: @Bind.recovered : ∀ {p : Profile} {h m n r radius : ℕ} {ds es : Recover.Digests m} {i : Fin m}
  {images : Vector (Bind.Packed (h * p.d) r) m} {A : RingMatrix q (h * p.d) r n} {z w y x : Bind.Packed (h * p.d) n},
  2 * radius < q →
    Recover.extract? p h A images i ds es z w = some y →
      Recover.image A x = images.get i →
        Bind.Digits radius x → y = x ∨ Bind.Relation A (2 * radius - 1) (Bind.difference y x) ∨ ¬Bind.Digits radius y
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.recovered

/--
info: @Bind.recovered_height : ∀ {p : Profile} {h m n r radius : ℕ} {ds es : Recover.Digests m} {i : Fin m}
  {images : Vector (Bind.Packed (h * p.d) r) m} {A : RingMatrix q (h * p.d) r n} {z w y x : Bind.Packed (h * p.d) n}
  (height : ℕ),
  2 * radius < q →
    Recover.extract? p h A images i ds es z w = some y →
      Recover.image A x = images.get i →
        Bind.Digits radius x →
          y = x ∨ Bind.validate A (height + radius) (Bind.difference y x) = true ∨ Bind.fits height y = false
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.recovered_height

/--
info: @Bind.canonical : ∀ {p : Profile} {h m r radius depth b : ℕ} {ds es : Recover.Digests m} {i : Fin m}
  {images : Vector (Bind.Packed (h * p.d) r) m} {A : RingMatrix q (h * p.d) r (depth * b)}
  {z w y : Bind.Packed (h * p.d) (depth * b)} {source : Bind.Packed (h * p.d) b},
  0 < radius →
    2 * radius < q →
      q ≤ (2 * radius) ^ depth →
        Recover.extract? p h A images i ds es z w = some y →
          Recover.image A (Bind.encode radius depth source) = images.get i →
            Bind.recoded radius depth y = false ∨
              y = Bind.encode radius depth source ∧ Bind.decode radius depth y = source ∨
                y ≠ Bind.encode radius depth source ∧
                  Bind.recoded radius depth y = true ∧
                    Bind.Relation A (2 * radius - 1) (Bind.difference y (Bind.encode radius depth source)) ∧
                      Bind.validate A (2 * radius - 1) (Bind.difference y (Bind.encode radius depth source)) = true
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.canonical

/--
info: @Bind.checked_recovery : ∀ {p : Profile} {h m r radius depth b : ℕ} {ds es : Recover.Digests m} {i : Fin m}
  {images : Vector (Bind.Packed (h * p.d) r) m} {A : RingMatrix q (h * p.d) r (depth * b)}
  {z w y : Bind.Packed (h * p.d) (depth * b)} {source : Bind.Packed (h * p.d) b},
  0 < radius →
    2 * radius < q →
      q ≤ (2 * radius) ^ depth →
        Recover.extract? p h A images i ds es z w = some y →
          Recover.image A (Bind.encode radius depth source) = images.get i →
            Bind.recoded radius depth y = true →
              Bind.decode radius depth y ≠ source →
                Bind.validate A (2 * radius - 1) (Bind.difference y (Bind.encode radius depth source)) = true
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.checked_recovery

/--
info: @Bind.unit_product : ∀ {d radius weight : ℕ} (v : Vector F d),
  Valid weight v →
    ∀ (x : Cryptix.CertiAkita.Poly q d),
      (∀ (j : Fin d), QuadraticResponse.Within radius (x j)) →
        ∀ (k : Fin d), QuadraticResponse.Within (weight * radius) (Poly.mul v.get x k)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.unit_product

/--
info: @Bind.embedded_product : ∀ {d h radius weight : ℕ},
  0 < h →
    ∀ (v : Vector F d),
      Valid weight v →
        ∀ (x : Cryptix.CertiAkita.Poly q (h * d)),
          (∀ (j : Fin (h * d)), QuadraticResponse.Within radius (x j)) →
            ∀ (k : Fin (h * d)), QuadraticResponse.Within (weight * radius) ((Poly.embed h v.get).mul x k)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.embedded_product

/--
info: @Bind.fold_height : ∀ {n h m radius : ℕ} {p : Profile} {xs : Vector (Bind.Packed (h * p.d) n) m},
  0 < h →
    (∀ (i : Fin m), Bind.Height radius (xs.get i)) →
      ∀ (ds : Recover.Digests m), Bind.Height (Bind.foldHeight p m radius) (Recover.fold p h ds xs)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.fold_height

/--
info: @Bind.honest_bounded : ∀ {n h m r radius : ℕ} {p : Profile} {xs : Vector (Bind.Packed (h * p.d) n) m},
  0 < h →
    2 * radius < q →
      (∀ (i : Fin m), Bind.Digits radius (xs.get i)) →
        ∀ (A : RingMatrix q (h * p.d) r n) (ds : Recover.Digests m),
          Bind.boundedCheck p h (Bind.foldHeight p m radius) A (Recover.publicImages A xs) ds (Recover.fold p h ds xs) =
            true
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.honest_bounded

/--
info: @Bind.against_honest : ∀ {p : Profile} {h m n r radius : ℕ} {A : RingMatrix q (h * p.d) r n} {ds : Recover.Digests m}
  {z : Bind.Packed (h * p.d) n} {xs : Vector (Bind.Packed (h * p.d) n) m},
  0 < h →
    2 * radius < q →
      (∀ (i : Fin m), Bind.Digits radius (xs.get i)) →
        Bind.boundedCheck p h (Bind.foldHeight p m radius) A (Recover.publicImages A xs) ds z = true →
          z = Recover.fold p h ds xs ∨
            Bind.validate A (2 * Bind.foldHeight p m radius) (Bind.difference z (Recover.fold p h ds xs)) = true
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.against_honest

/--
info: Bind.stage_difference : ∀ (t : CommitBinding.Stage) (x y : Bind.Packed t.dimension t.width),
  Bind.asStage t (Bind.difference x y) =
    OuterAir.Paired.Pinned.MatrixWitness.difference t (Recover.read x) (Recover.read y)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.stage_difference

/--
info: Bind.stage_iff : ∀ (s : CommitBinding.Setup) (t : CommitBinding.Stage) (w : Bind.Witness t.dimension t.width),
  Bind.validate (OuterAir.Paired.Pinned.MatrixWitness.view s t) (OuterAir.Paired.Pinned.MatrixWitness.limit t) w =
      true ↔
    OuterAir.Paired.Pinned.MatrixWitness.Relation s (Bind.asStage t w)
-/
#guard_msgs (whitespace := lax) in
#check @UnitShell.Bind.stage_iff

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.encoded_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.encoded_at

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.encoded_planes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.encoded_planes

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.decode_encode

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.recoded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.recoded_iff

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.residue_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.residue_eq

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.residues_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.residues_at

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.read_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.read_zero

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.nonzero

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.validate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.validate_iff

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.difference_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.difference_at

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.reduce_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.reduce_difference

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.of_images' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.of_images

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.fits_iff

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.signed_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.signed_bound

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.short_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.short_height

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.short_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.short_digits

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.digits_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.digits_height

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.encoded_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.encoded_digits

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.recoded_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.recoded_digits

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.boundedCheck_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.boundedCheck_iff

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.same_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.same_image

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.same_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.same_slots

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.same_challenge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.same_challenge

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.nonunique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.nonunique

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.raw_alternative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.raw_alternative

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.recovered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.recovered

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.recovered_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.recovered_height

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.canonical

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.checked_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.checked_recovery

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.unit_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.unit_product

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.embedded_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.embedded_product

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.fold_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.fold_height

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.honest_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.honest_bounded

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.against_honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.against_honest

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.stage_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.stage_difference

/--
info: 'Cryptix.CertiAkita.Fp128.UnitShell.Bind.stage_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnitShell.Bind.stage_iff
