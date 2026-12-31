import CryptixProofs.CertiAkita.QuadraticRootFold

/-!
# Locks for the candidate quadratic opening and its two carrier rows

These equations cover the first message on a supplied grid, before any
checks on response bounds, successor steps or challenge distribution.
-/

open Cryptix.CertiAkita.Fp128.QuadraticRoot

/--
info: def Cryptix.CertiAkita.Fp128.QuadraticRoot.Rows : (ℕ → Cryptix.CertiAkita.Fp128.F) →
  Cryptix.CertiAkita.OuterAir.Commitment →
    Cryptix.CertiAkita.OuterAir.Request →
      ByteArray →
        (Fin 8 → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q 64) →
          Point →
            (Fin 8 → LimbDigits) → Digits → (Fin 52 → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q 512) → Prop :=
fun a cm req bs c r ys x z =>
  req.point = r.coords ∧
    cm = originalPayload a ys ∧
      bs = encode (openingPayload a x) ∧
        req.value = scalar r x ∧
          (∀ (side : Side),
              carrier side r z =
                Cryptix.CertiAkita.Poly.addRows 8 fun i =>
                  (Cryptix.CertiAkita.Poly.column c i).mul fun k => side.pick (decoded x i ↑k)) ∧
            Cryptix.CertiAkita.Fp128.directImage a z =
              Vector.ofFn
                (Cryptix.CertiAkita.Poly.addRows 8 fun i =>
                  (Cryptix.CertiAkita.Poly.embed 8 (Cryptix.CertiAkita.Poly.column c i)).mul
                    (if hi : i < 8 then Cryptix.CertiAkita.Fp128.decodedInner (ys ⟨i, hi⟩) else fun x => 0))
-/
#guard_msgs (whitespace := lax) in
#print Rows

/--
info: Point.split_coords : ∀ (r : Point), r.pack ++ r.tail ++ r.pos ++ r.blocks = r.coords
-/
#guard_msgs (whitespace := lax) in
#check @Point.split_coords

/--
info: decoded_digits : ∀ (es : Partials) (b : Fin 8) (k : Fin 64), decoded (digits es) ↑b ↑k = Vector.get es ⟨↑b * 64 + ↑k, ⋯⟩
-/
#guard_msgs (whitespace := lax) in
#check @decoded_digits

/--
info: decoded_partials : ∀ (g : Cryptix.CertiAkita.OuterAir.Grid) (r : Point) (b : Fin 8) (k : Fin 64),
  decoded (digits (partials g r)) ↑b ↑k = partialAt g r ↑b ↑k
-/
#guard_msgs (whitespace := lax) in
#check @decoded_partials

/--
info: opening_direct : ∀ (s : Setup) (g : Cryptix.CertiAkita.OuterAir.Grid) (r : Point) (i : Fin 16),
  have x := digits (partials g r);
  Vector.get (opening s g r) i =
    { re := (directLimb (Cryptix.CertiAkita.Poly.read (Vector.get s)) x.re).get i,
      im := (directLimb (Cryptix.CertiAkita.Poly.read (Vector.get s)) x.im).get i }
-/
#guard_msgs (whitespace := lax) in
#check @opening_direct

/--
info: decode_iff : ∀ (b : ByteArray) (m : Message), decode? b = some m ↔ b = encode m
-/
#guard_msgs (whitespace := lax) in
#check @decode_iff

/--
info: scalar_recomposed : ∀ (g : Cryptix.CertiAkita.OuterAir.Grid) (r : Point),
  scalar r (digits (partials g r)) =
    Cryptix.CertiAkita.OuterAir.eval r.coords
      (Cryptix.CertiAkita.OuterAir.packed 9 (Cryptix.CertiAkita.OuterAir.asTrace g))
-/
#guard_msgs (whitespace := lax) in
#check @scalar_recomposed

/--
info: check_iff : ∀ (s : Setup) (g : Cryptix.CertiAkita.OuterAir.Grid) (req : Cryptix.CertiAkita.OuterAir.Request)
  (b : ByteArray),
  check s g req b = true ↔
    req.value =
        Cryptix.CertiAkita.OuterAir.eval req.point
          (Cryptix.CertiAkita.OuterAir.packed 9 (Cryptix.CertiAkita.OuterAir.asTrace g)) ∧
      ∃ r, req.point = r.coords ∧ decode? b = some (opening s g r)
-/
#guard_msgs (whitespace := lax) in
#check @check_iff

/--
info: @request_iff : ∀ {H : Cryptix.CertiAkita.OuterAir.Oracle 9} {ctx : Cryptix.CertiAkita.OuterGkr.Context}
  {cm : Cryptix.CertiAkita.OuterAir.Commitment} {pre : ByteArray} {req : Cryptix.CertiAkita.OuterAir.Request}
  (run : Cryptix.CertiAkita.OuterAir.requestWith H ctx cm pre = some req) (s : Setup)
  (g : Cryptix.CertiAkita.OuterAir.Grid) (b : ByteArray),
  check s g req b = true ↔
    req.value =
        Cryptix.CertiAkita.OuterAir.eval req.point
          (Cryptix.CertiAkita.OuterAir.packed 9 (Cryptix.CertiAkita.OuterAir.asTrace g)) ∧
      b = encode (opening s g { coords := req.point, size := ⋯ })
-/
#guard_msgs (whitespace := lax) in
#check @request_iff

/--
info: carrier_digits : ∀ (side : Side) (g : Cryptix.CertiAkita.OuterAir.Grid) (r : Point)
  (c : Fin 8 → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q 64),
  (carrier side r fun j => ((Cryptix.CertiAkita.Fp128.packedResponse g c).get j).get) =
    Cryptix.CertiAkita.Poly.addRows 8 fun b =>
      (Cryptix.CertiAkita.Poly.column c b).mul fun k => side.pick (decoded (digits (partials g r)) b ↑k)
-/
#guard_msgs (whitespace := lax) in
#check @carrier_digits

/--
info: original_payload : ∀ (s : Setup) (g : Cryptix.CertiAkita.OuterAir.Grid),
  Cryptix.CertiAkita.Fp128.commit s g = originalPayload (Cryptix.CertiAkita.Poly.read (Vector.get s)) (slices s g)
-/
#guard_msgs (whitespace := lax) in
#check @original_payload

/--
info: opening_payload : ∀ (s : Setup) (x : Digits),
  message s x = openingPayload (Cryptix.CertiAkita.Poly.read (Vector.get s)) x
-/
#guard_msgs (whitespace := lax) in
#check @opening_payload

/--
info: request_rows_iff : ∀ (s : Setup) (g : Cryptix.CertiAkita.OuterAir.Grid) {H : Cryptix.CertiAkita.OuterAir.Oracle 9}
  {ctx : Cryptix.CertiAkita.OuterGkr.Context} {pre : ByteArray} {req : Cryptix.CertiAkita.OuterAir.Request}
  (run : Cryptix.CertiAkita.OuterAir.requestWith H ctx (Cryptix.CertiAkita.Fp128.commit s g) pre = some req)
  (bs : ByteArray) (c : Fin 8 → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.Fp128.q 64),
  have r := { coords := req.point, size := ⋯ };
  check s g req bs = true ↔
    Rows (Cryptix.CertiAkita.Poly.read (Vector.get s)) (Cryptix.CertiAkita.Fp128.commit s g) req bs c r (slices s g)
      (digits (partials g r)) fun j => ((Cryptix.CertiAkita.Fp128.packedResponse g c).get j).get
-/
#guard_msgs (whitespace := lax) in
#check @request_rows_iff

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.Point.split_coords' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Point.split_coords

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.decoded_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decoded_digits

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.decoded_partials' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decoded_partials

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.opening_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms opening_direct

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decode_iff

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.scalar_recomposed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scalar_recomposed

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms check_iff

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.request_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms request_iff

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.carrier_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms carrier_digits

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.original_payload' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms original_payload

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.opening_payload' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms opening_payload

/--
info: 'Cryptix.CertiAkita.Fp128.QuadraticRoot.request_rows_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms request_rows_iff
