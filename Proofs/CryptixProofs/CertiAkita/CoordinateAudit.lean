import CryptixProofs.CertiAkita.CoordinateHonest

/-!
# Locked statements for the eight-neighbor coordinate extractor

An accepted fork yields all row equations. The original commitment
is recovered when re-encoding succeeds. Honest packed responses always
recover the original grid. These theorems take the neighbors as input.
-/

open Cryptix.CertiAkita Cryptix.CertiAkita.Fp128

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.product : {n : ℕ} → Vector F n → Vector F n → Vector F n :=
fun {n} a b =>
  have xy := Poly.Packed.encode a.get * Poly.Packed.encode b.get;
  Vector.ofFn (Poly.Packed.residue q n xy)
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.product

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.sub : {n : ℕ} → Vector F n → Vector F n → Vector F n :=
fun {n} a b => Vector.ofFn fun i => a.get i - b.get i
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.sub

/--
info: @[irreducible] def Cryptix.CertiAkita.Fp128.Coordinate.power : Coordinate.Word → ℕ → Coordinate.Word :=
fun x =>
  WellFounded.Nat.fix (fun x => x) fun a a_1 =>
    (match (motive :=
        (x : ℕ) → ((y : ℕ) → InvImage (fun x1 x2 => x1 < x2) (fun x => x) y x → Coordinate.Word) → Coordinate.Word)
        a with
      | 0 => fun x => Coordinate.unit
      | n.succ => fun x_1 =>
        let y := x_1 ((n + 1) / 2) ⋯;
        let z := Coordinate.product y y;
        if h : (n + 1) % 2 = 0 then z else Coordinate.product z x)
      a_1
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.power

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.exponent : ℕ :=
q ^ 4 - 2
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.exponent

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.inverse : Coordinate.Word → Coordinate.Word :=
fun x => Coordinate.power x Coordinate.exponent
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.inverse

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.recover : Coordinate.Word →
  Coordinate.Word → QuadraticResponse.Response → QuadraticResponse.Response → QuadraticResponse.Response :=
fun a b z w =>
  have u := Vector.ofFn (Poly.embed 8 (Vector.get (Coordinate.inverse (Coordinate.sub a b))));
  Vector.ofFn fun j => Coordinate.product u (Coordinate.sub (Vector.get z j) (Vector.get w j))
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.recover

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.block? : Fin 8 →
  QuadraticResponse.Challenges →
    QuadraticResponse.Challenges →
      QuadraticResponse.Response → QuadraticResponse.Response → Option QuadraticResponse.Response :=
fun i a b z w =>
  if ∀ (j : Fin 8), Vector.get a j ≠ Vector.get b j ↔ j = i then
    some (Coordinate.recover (Vector.get a i) (Vector.get b i) z w)
  else none
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.block?

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.apart : QuadraticResponse.Challenges → Coordinate.Neighbors → Prop :=
fun a xs => ∀ (i j : Fin 8), Vector.get a j ≠ Vector.get (Vector.get xs i).1 j ↔ j = i
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.apart

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.restore : QuadraticResponse.Challenges →
  QuadraticResponse.Response → Coordinate.Neighbors → Coordinate.Family :=
fun a z xs =>
  Vector.ofFn fun i => Coordinate.recover (Vector.get a i) (Vector.get (Vector.get xs i).1 i) z (Vector.get xs i).2
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.restore

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.restore? : QuadraticResponse.Challenges →
  QuadraticResponse.Response → Coordinate.Neighbors → Option Coordinate.Family :=
fun a z xs => if Coordinate.apart a xs then some (Coordinate.restore a z xs) else none
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.restore?

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.assemble : Coordinate.Family → OuterAir.Grid :=
fun ys =>
  Vector.ofFn fun i => position (OuterAir.FirstFold.zCols (Vector.get ys ⟨↑i / 2048, ⋯⟩)) (↑i / 512 % 4) ⟨↑i % 512, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.assemble

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.original : OuterAir.Grid → Coordinate.Family :=
fun g => Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn (innerDigits g i j)
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.original

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.canonical : Coordinate.Family → Bool :=
fun ys => decide (ys = Coordinate.original (Coordinate.assemble ys))
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.canonical

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.opening? : QuadraticResponse.Challenges →
  QuadraticResponse.Response → Coordinate.Neighbors → Option OuterAir.Grid :=
fun a z xs =>
  (Coordinate.restore? a z xs).bind fun ys =>
    have g := Coordinate.assemble ys;
    if ys = Coordinate.original g then some g else none
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.opening?

/--
info: def Cryptix.CertiAkita.Separation.represent : Cryptix.CertiAkita.Poly q 64 → Separation.Carrier :=
fun x => Separation.quotient (Separation.encode (Separation.vec x))
-/
#guard_msgs (whitespace := lax) in
#print Separation.represent

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.AtBlock : OuterAir.FirstFold.Setup →
  QuadraticRoot.Point → OuterAir.FirstFold.Opening → Fin 8 → QuadraticResponse.Response → Prop :=
fun s p o i y =>
  directImage (Poly.read (Vector.get s)) (OuterAir.FirstFold.zCols y) = Vector.get o.inputs i ∧
    ∀ (side : QuadraticRoot.Side) (k : Fin 64),
      QuadraticRoot.carrier side p (OuterAir.FirstFold.zCols y) k = side.pick (Vector.get o.partials ⟨↑i * 64 + ↑k, ⋯⟩)
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.AtBlock

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.AtAll : OuterAir.FirstFold.Setup →
  QuadraticRoot.Point → OuterAir.FirstFold.Opening → Coordinate.Family → Prop :=
fun s p o ys => ∀ (i : Fin 8), Coordinate.AtBlock s p o i (Vector.get ys i)
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.AtAll

/--
info: structure Cryptix.CertiAkita.Fp128.Coordinate.Fork (s : OuterAir.FirstFold.Setup) (cm : OuterAir.Commitment)
  (r : OuterAir.Request) (p : QuadraticRoot.Point) (o : OuterAir.FirstFold.Opening) (a : QuadraticResponse.Challenges)
  (xs : Coordinate.Neighbors) : Prop
number of parameters: 7
fields:
  Cryptix.CertiAkita.Fp128.Coordinate.Fork.live : ∀ (i : Fin 8), Sparse.Valid (Vector.get a i)
  Cryptix.CertiAkita.Fp128.Coordinate.Fork.anchor : OuterAir.FirstFold.checkRows s cm r p o a = true
  Cryptix.CertiAkita.Fp128.Coordinate.Fork.others : ∀ (i : Fin 8), Sparse.Valid (Vector.get (Vector.get xs i).1 i)
  Cryptix.CertiAkita.Fp128.Coordinate.Fork.vary : Coordinate.apart a xs
  Cryptix.CertiAkita.Fp128.Coordinate.Fork.accepted : ∀ (i : Fin 8),
      OuterAir.FirstFold.checkRows s cm r p (OuterAir.Paired.again o (Vector.get xs i).2) (Vector.get xs i).1 = true
constructor:
  Cryptix.CertiAkita.Fp128.Coordinate.Fork.mk {s : OuterAir.FirstFold.Setup} {cm : OuterAir.Commitment}
    {r : OuterAir.Request} {p : QuadraticRoot.Point} {o : OuterAir.FirstFold.Opening} {a : QuadraticResponse.Challenges}
    {xs : Coordinate.Neighbors} (live : ∀ (i : Fin 8), Sparse.Valid (Vector.get a i))
    (anchor : OuterAir.FirstFold.checkRows s cm r p o a = true)
    (others : ∀ (i : Fin 8), Sparse.Valid (Vector.get (Vector.get xs i).1 i)) (vary : Coordinate.apart a xs)
    (accepted :
      ∀ (i : Fin 8),
        OuterAir.FirstFold.checkRows s cm r p (OuterAir.Paired.again o (Vector.get xs i).2) (Vector.get xs i).1 =
          true) :
    Coordinate.Fork s cm r p o a xs
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.Fork

/--
info: def Cryptix.CertiAkita.Fp128.Coordinate.transcripts : OuterAir.Grid →
  Vector QuadraticResponse.Challenges 8 → Coordinate.Neighbors :=
fun g bs => Vector.ofFn fun i => (bs.get i, QuadraticResponse.response g (bs.get i))
-/
#guard_msgs (whitespace := lax) in
#print Coordinate.transcripts

/--
info: @Coordinate.sub_get : ∀ {n : ℕ} (a b : Vector F n) (i : Fin n), (Coordinate.sub a b).get i = a.get i - b.get i
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.sub_get

/--
info: @Coordinate.product_get : ∀ {n : ℕ} (a b : Vector F n), (Coordinate.product a b).get = Poly.mul a.get b.get
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.product_get

/--
info: Coordinate.unit_get : Vector.get Coordinate.unit = Poly.one
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.unit_get

/--
info: Coordinate.recover_get : ∀ (a b : Coordinate.Word) (z w : QuadraticResponse.Response) (j : Fin 52),
  Vector.get (Vector.get (Coordinate.recover a b z w) j) =
    (Poly.embed 8 (Vector.get (Coordinate.inverse (Coordinate.sub a b)))).mul
      (Coordinate.sub (Vector.get z j) (Vector.get w j)).get
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.recover_get

/--
info: Coordinate.block_iff : ∀ (i : Fin 8) (a b : QuadraticResponse.Challenges) (z w y : QuadraticResponse.Response),
  Coordinate.block? i a b z w = some y ↔
    (∀ (j : Fin 8), Vector.get a j ≠ Vector.get b j ↔ j = i) ∧
      Coordinate.recover (Vector.get a i) (Vector.get b i) z w = y
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.block_iff

/--
info: Coordinate.restore_iff : ∀ (a : QuadraticResponse.Challenges) (z : QuadraticResponse.Response)
  (xs : Coordinate.Neighbors) (ys : Coordinate.Family),
  Coordinate.restore? a z xs = some ys ↔ Coordinate.apart a xs ∧ Coordinate.restore a z xs = ys
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.restore_iff

/--
info: Coordinate.opening_iff : ∀ (a : QuadraticResponse.Challenges) (z : QuadraticResponse.Response)
  (xs : Coordinate.Neighbors) (g : OuterAir.Grid),
  Coordinate.opening? a z xs = some g ↔
    ∃ ys, Coordinate.restore? a z xs = some ys ∧ Coordinate.assemble ys = g ∧ Coordinate.canonical ys = true
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.opening_iff

/--
info: Coordinate.assembled_at : ∀ (ys : Coordinate.Family) (i : Fin 8) (j : Fin 4) (k : Fin 512),
  Vector.get (Coordinate.assemble ys) ⟨(↑i * 4 + ↑j) * 512 + ↑k, ⋯⟩ =
    position (OuterAir.FirstFold.zCols (Vector.get ys i)) (↑j) k
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.assembled_at

/--
info: Coordinate.original_at : ∀ (g : OuterAir.Grid) (i : Fin 8),
  OuterAir.FirstFold.zCols (Vector.get (Coordinate.original g) i) = innerDigits g i
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.original_at

/--
info: Coordinate.assemble_original : ∀ (g : OuterAir.Grid), Coordinate.assemble (Coordinate.original g) = g
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.assemble_original

/--
info: Separation.faithful : Function.Injective Separation.represent
-/
#guard_msgs (whitespace := lax) in
#check @Separation.faithful

/--
info: Separation.represent_mul : ∀ (x y : Cryptix.CertiAkita.Poly q 64),
  Separation.represent (x.mul y) = Separation.represent x * Separation.represent y
-/
#guard_msgs (whitespace := lax) in
#check @Separation.represent_mul

/--
info: Separation.root_period : AdjoinRoot.root (Separation.modulus 64 Separation.K) ^ 128 = 1
-/
#guard_msgs (whitespace := lax) in
#check @Separation.root_period

/--
info: Separation.root_fixed : AdjoinRoot.root (Separation.modulus 64 Separation.K) ^ q ^ 4 =
  AdjoinRoot.root (Separation.modulus 64 Separation.K)
-/
#guard_msgs (whitespace := lax) in
#check @Separation.root_fixed

/--
info: Separation.fixed : ∀ (x : Cryptix.CertiAkita.Poly q 64), Separation.represent x ^ q ^ 4 = Separation.represent x
-/
#guard_msgs (whitespace := lax) in
#check @Separation.fixed

/--
info: Separation.power_value : ∀ (x : Coordinate.Word) (n : ℕ),
  Separation.represent (Vector.get (Coordinate.power x n)) = Separation.represent (Vector.get x) ^ n
-/
#guard_msgs (whitespace := lax) in
#check @Separation.power_value

/--
info: Separation.extra : ∀ (x : Coordinate.Word),
  Poly.mul (Vector.get x) (Poly.mul (Vector.get (Coordinate.inverse x)) (Vector.get x)) = Vector.get x
-/
#guard_msgs (whitespace := lax) in
#check @Separation.extra

/--
info: @Separation.invert : ∀ {a b : Coordinate.Word},
  Sparse.Valid a →
    Sparse.Valid b →
      a ≠ b → Poly.mul (Vector.get (Coordinate.inverse (Coordinate.sub a b))) (Coordinate.sub a b).get = Poly.one
-/
#guard_msgs (whitespace := lax) in
#check @Separation.invert

/--
info: @Separation.invert_embedded : ∀ {a b : Coordinate.Word},
  Sparse.Valid a →
    Sparse.Valid b →
      a ≠ b →
        (Poly.embed 8 (Vector.get (Coordinate.inverse (Coordinate.sub a b)))).mul
            (Poly.embed 8 (Coordinate.sub a b).get) =
          Poly.one
-/
#guard_msgs (whitespace := lax) in
#check @Separation.invert_embedded

/--
info: @Coordinate.divide : ∀ {a b : QuadraticResponse.Challenges} {i : Fin 8},
  Sparse.Valid (Vector.get a i) →
    Sparse.Valid (Vector.get b i) →
      (∀ (j : Fin 8), Vector.get a j ≠ Vector.get b j ↔ j = i) →
        ∀ (t : ℕ → Cryptix.CertiAkita.Poly q 64),
          Poly.mul (Vector.get (Coordinate.inverse (Coordinate.sub (Vector.get a i) (Vector.get b i))))
              (Coordinate.delta (Coordinate.combine a t) (Coordinate.combine b t)) =
            t ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.divide

/--
info: @Coordinate.divideWide : ∀ {a b : QuadraticResponse.Challenges} {i : Fin 8},
  Sparse.Valid (Vector.get a i) →
    Sparse.Valid (Vector.get b i) →
      (∀ (j : Fin 8), Vector.get a j ≠ Vector.get b j ↔ j = i) →
        ∀ (t : ℕ → Cryptix.CertiAkita.Poly q 512),
          (Poly.embed 8 (Vector.get (Coordinate.inverse (Coordinate.sub (Vector.get a i) (Vector.get b i))))).mul
              (Coordinate.delta (Coordinate.combineWide a t) (Coordinate.combineWide b t)) =
            t ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.divideWide

/--
info: @Coordinate.projection : ∀ {a b : QuadraticResponse.Challenges} {i : Fin 8},
  Sparse.Valid (Vector.get a i) →
    Sparse.Valid (Vector.get b i) →
      (∀ (j : Fin 8), Vector.get a j ≠ Vector.get b j ↔ j = i) →
        ∀ (z w : QuadraticResponse.Response) (p : QuadraticRoot.Point) (side : QuadraticRoot.Side)
          (t : ℕ → Cryptix.CertiAkita.Poly q 64),
          QuadraticRoot.carrier side p (OuterAir.FirstFold.zCols z) = Coordinate.combine a t →
            QuadraticRoot.carrier side p (OuterAir.FirstFold.zCols w) = Coordinate.combine b t →
              QuadraticRoot.carrier side p
                  (OuterAir.FirstFold.zCols (Coordinate.recover (Vector.get a i) (Vector.get b i) z w)) =
                t ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.projection

/--
info: @Coordinate.inner_image : ∀ {a b : QuadraticResponse.Challenges} {i : Fin 8},
  Sparse.Valid (Vector.get a i) →
    Sparse.Valid (Vector.get b i) →
      (∀ (j : Fin 8), Vector.get a j ≠ Vector.get b j ↔ j = i) →
        ∀ (src : ℕ → F) (z w : QuadraticResponse.Response) (t : ℕ → Cryptix.CertiAkita.Poly q 512),
          directImage src (OuterAir.FirstFold.zCols z) = Vector.ofFn (Coordinate.combineWide a t) →
            directImage src (OuterAir.FirstFold.zCols w) = Vector.ofFn (Coordinate.combineWide b t) →
              directImage src (OuterAir.FirstFold.zCols (Coordinate.recover (Vector.get a i) (Vector.get b i) z w)) =
                Vector.ofFn (t ↑i)
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.inner_image

/--
info: @Coordinate.accepted : ∀ {s : OuterAir.FirstFold.Setup} {p : QuadraticRoot.Point} {o : OuterAir.FirstFold.Opening}
  {i : Fin 8} {a b : QuadraticResponse.Challenges} {w : QuadraticResponse.Response} {cm : OuterAir.Commitment}
  {r : OuterAir.Request},
  Sparse.Valid (Vector.get a i) →
    Sparse.Valid (Vector.get b i) →
      (∀ (j : Fin 8), Vector.get a j ≠ Vector.get b j ↔ j = i) →
        OuterAir.FirstFold.checkRows s cm r p o a = true →
          OuterAir.FirstFold.checkRows s cm r p (OuterAir.Paired.again o w) b = true →
            ∃ y, Coordinate.block? i a b o.z w = some y ∧ Coordinate.AtBlock s p o i y
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.accepted

/--
info: Coordinate.assembled_projection : ∀ (ys : Coordinate.Family) (i : Fin 8) (p : QuadraticRoot.Point)
  (side : QuadraticRoot.Side),
  QuadraticRoot.carrier side p (OuterAir.FirstFold.zCols (Vector.get ys i)) = fun k =>
    side.pick (QuadraticRoot.partialAt (Coordinate.assemble ys) p ↑i ↑k)
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.assembled_projection

/--
info: @Coordinate.partials : ∀ {s : OuterAir.FirstFold.Setup} {p : QuadraticRoot.Point} {o : OuterAir.FirstFold.Opening}
  {ys : Coordinate.Family}, Coordinate.AtAll s p o ys → o.partials = QuadraticRoot.partials (Coordinate.assemble ys) p
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.partials

/--
info: @Coordinate.inputs : ∀ {s : OuterAir.FirstFold.Setup} {p : QuadraticRoot.Point} {o : OuterAir.FirstFold.Opening}
  {ys : Coordinate.Family},
  Coordinate.AtAll s p o ys →
    Coordinate.canonical ys = true → o.inputs = CommitBinding.blocks s (Coordinate.assemble ys)
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.inputs

/--
info: @Coordinate.value : ∀ {s : OuterAir.FirstFold.Setup} {p : QuadraticRoot.Point} {o : OuterAir.FirstFold.Opening}
  {ys : Coordinate.Family} {cm : OuterAir.Commitment} {r : OuterAir.Request} {a : QuadraticResponse.Challenges},
  OuterAir.FirstFold.checkRows s cm r p o a = true →
    Coordinate.AtAll s p o ys →
      r.value = OuterAir.eval r.point (OuterAir.packed 9 (OuterAir.asTrace (Coordinate.assemble ys)))
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.value

/--
info: @Coordinate.commitment : ∀ {s : OuterAir.FirstFold.Setup} {p : QuadraticRoot.Point} {o : OuterAir.FirstFold.Opening}
  {ys : Coordinate.Family} {cm : OuterAir.Commitment} {r : OuterAir.Request} {a : QuadraticResponse.Challenges},
  OuterAir.FirstFold.checkRows s cm r p o a = true →
    Coordinate.AtAll s p o ys → Coordinate.canonical ys = true → commit s (Coordinate.assemble ys) = cm
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.commitment

/--
info: @Coordinate.Fork.all : ∀ {s : OuterAir.FirstFold.Setup} {cm : OuterAir.Commitment} {r : OuterAir.Request}
  {p : QuadraticRoot.Point} {o : OuterAir.FirstFold.Opening} {a : QuadraticResponse.Challenges}
  {xs : Coordinate.Neighbors}, Coordinate.Fork s cm r p o a xs → Coordinate.AtAll s p o (Coordinate.restore a o.z xs)
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.Fork.all

/--
info: @Coordinate.Fork.grid : ∀ {s : OuterAir.FirstFold.Setup} {cm : OuterAir.Commitment} {r : OuterAir.Request}
  {p : QuadraticRoot.Point} {o : OuterAir.FirstFold.Opening} {a : QuadraticResponse.Challenges}
  {xs : Coordinate.Neighbors},
  Coordinate.Fork s cm r p o a xs →
    have ys := Coordinate.restore a o.z xs;
    have g := Coordinate.assemble ys;
    Coordinate.restore? a o.z xs = some ys ∧
      o.partials = QuadraticRoot.partials g p ∧
        r.value = OuterAir.eval r.point (OuterAir.packed 9 (OuterAir.asTrace g)) ∧
          (Coordinate.canonical ys = true → commit s g = cm ∧ o.inputs = CommitBinding.blocks s g)
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.Fork.grid

/--
info: @Coordinate.Fork.opened : ∀ {s : OuterAir.FirstFold.Setup} {cm : OuterAir.Commitment} {r : OuterAir.Request}
  {p : QuadraticRoot.Point} {o : OuterAir.FirstFold.Opening} {a : QuadraticResponse.Challenges}
  {xs : Coordinate.Neighbors},
  Coordinate.Fork s cm r p o a xs →
    ∀ {g : OuterAir.Grid},
      Coordinate.opening? a o.z xs = some g →
        commit s g = cm ∧
          o.inputs = CommitBinding.blocks s g ∧
            o.partials = QuadraticRoot.partials g p ∧
              r.value = OuterAir.eval r.point (OuterAir.packed 9 (OuterAir.asTrace g))
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.Fork.opened

/--
info: @Coordinate.Fork.output_or_recode : ∀ {s : OuterAir.FirstFold.Setup} {cm : OuterAir.Commitment} {r : OuterAir.Request}
  {p : QuadraticRoot.Point} {o : OuterAir.FirstFold.Opening} {a : QuadraticResponse.Challenges}
  {xs : Coordinate.Neighbors},
  Coordinate.Fork s cm r p o a xs →
    (∃ g,
        Coordinate.opening? a o.z xs = some g ∧
          commit s g = cm ∧ r.value = OuterAir.eval r.point (OuterAir.packed 9 (OuterAir.asTrace g))) ∨
      Coordinate.opening? a o.z xs = none ∧ Coordinate.canonical (Coordinate.restore a o.z xs) = false
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.Fork.output_or_recode

/--
info: @Coordinate.recover_honest : ∀ {a b : QuadraticResponse.Challenges} {i : Fin 8} (g : OuterAir.Grid),
  Sparse.Valid (Vector.get a i) →
    Sparse.Valid (Vector.get b i) →
      (∀ (j : Fin 8), Vector.get a j ≠ Vector.get b j ↔ j = i) →
        Coordinate.recover (Vector.get a i) (Vector.get b i) (QuadraticResponse.response g a)
            (QuadraticResponse.response g b) =
          Vector.get (Coordinate.original g) i
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.recover_honest

/--
info: @Coordinate.honest : ∀ {a : QuadraticResponse.Challenges} (g : OuterAir.Grid)
  (bs : Vector QuadraticResponse.Challenges 8),
  (∀ (i : Fin 8), Sparse.Valid (Vector.get a i)) →
    (∀ (i : Fin 8), Sparse.Valid (Vector.get (bs.get i) i)) →
      (∀ (i j : Fin 8), Vector.get a j ≠ Vector.get (bs.get i) j ↔ j = i) →
        Coordinate.opening? a (QuadraticResponse.response g a) (Coordinate.transcripts g bs) = some g
-/
#guard_msgs (whitespace := lax) in
#check @Coordinate.honest

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.sub_get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.sub_get

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.product_get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.product_get

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.unit_get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.unit_get

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.recover_get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.recover_get

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.block_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.block_iff

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.restore_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.restore_iff

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.opening_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.opening_iff

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.assembled_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.assembled_at

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.original_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.original_at

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.assemble_original' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.assemble_original

/--
info: 'Cryptix.CertiAkita.Separation.faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.faithful

/--
info: 'Cryptix.CertiAkita.Separation.represent_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.represent_mul

/--
info: 'Cryptix.CertiAkita.Separation.root_period' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.root_period

/--
info: 'Cryptix.CertiAkita.Separation.root_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.root_fixed

/--
info: 'Cryptix.CertiAkita.Separation.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.fixed

/--
info: 'Cryptix.CertiAkita.Separation.power_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.power_value

/--
info: 'Cryptix.CertiAkita.Separation.extra' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.extra

/--
info: 'Cryptix.CertiAkita.Separation.invert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.invert

/--
info: 'Cryptix.CertiAkita.Separation.invert_embedded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Separation.invert_embedded

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.divide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.divide

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.divideWide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.divideWide

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.projection

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.inner_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.inner_image

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.accepted

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.assembled_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.assembled_projection

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.partials' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.partials

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.inputs

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.value

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.commitment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.commitment

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.Fork.all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.Fork.all

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.Fork.grid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.Fork.grid

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.Fork.opened' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.Fork.opened

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.Fork.output_or_recode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.Fork.output_or_recode

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.recover_honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.recover_honest

/--
info: 'Cryptix.CertiAkita.Fp128.Coordinate.honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Coordinate.honest
