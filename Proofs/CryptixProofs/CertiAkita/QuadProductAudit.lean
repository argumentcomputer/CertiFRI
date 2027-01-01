import CryptixProofs.CertiAkita.QuadProduct

/-! Akita packing, trace and byte-level product checks. -/

set_option pp.proofs true
set_option pp.proofs.threshold 4096

/--
info: def Cryptix.CertiAkita.QuadProduct.stride? : ℕ → Option ℕ :=
fun x =>
  match x with
  | 256 => some 64
  | 512 => some 128
  | 1024 => some 256
  | 2048 => some 512
  | x => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.stride?

/--
info: def Cryptix.CertiAkita.QuadProduct.decode? : (n : ℕ) →
  ByteArray → Option (Vector Cryptix.CertiAkita.QuadField.E (4 * n)) :=
fun n src => do
  guard (src.size = 4 * n * 32)
  let xs ← List.mapM (fun i => Cryptix.CertiAkita.QuadField.read? src (32 * i)) (List.range (4 * n))
  if h : xs.toArray.size = 4 * n then pure (Vector.mk xs.toArray h) else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.decode?

/--
info: def Cryptix.CertiAkita.QuadProduct.leftSlots : {n : ℕ} →
  Vector Cryptix.CertiAkita.QuadField.E (4 * n) → Cryptix.CertiAkita.QuadRing.Slots n :=
fun {n} v i =>
  (v.get ⟨↑i, Cryptix.CertiAkita.QuadProduct.leftSlots._proof_3 i⟩,
    v.get ⟨n + ↑i, Cryptix.CertiAkita.QuadProduct.leftSlots._proof_4 i⟩)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.leftSlots

/--
info: def Cryptix.CertiAkita.QuadProduct.rightSlots : {n : ℕ} →
  Vector Cryptix.CertiAkita.QuadField.E (4 * n) → Cryptix.CertiAkita.QuadRing.Slots n :=
fun {n} v i =>
  (v.get ⟨2 * n + ↑i, Cryptix.CertiAkita.QuadProduct.rightSlots._proof_3 i⟩,
    v.get ⟨3 * n + ↑i, Cryptix.CertiAkita.QuadProduct.rightSlots._proof_4 i⟩)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.rightSlots

/--
info: def Cryptix.CertiAkita.QuadProduct.encodeRow : {d : ℕ} → Vector Cryptix.CertiAkita.QuadField.F d → ByteArray :=
fun {d} xs => Array.foldl (fun out x => out ++ Cryptix.CertiAkita.Fp128.le 16 ↑x) ByteArray.empty xs.toArray
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.encodeRow

/--
info: def Cryptix.CertiAkita.QuadProduct.encode : {n : ℕ} → Cryptix.CertiAkita.QuadProduct.Output n → ByteArray :=
fun {n} out =>
  Cryptix.CertiAkita.QuadProduct.encodeRow out.left ++ Cryptix.CertiAkita.QuadProduct.encodeRow out.right ++
        Cryptix.CertiAkita.QuadProduct.encodeRow out.product ++
      Cryptix.CertiAkita.QuadProduct.encodeRow out.raw ++
    Cryptix.CertiAkita.QuadField.encode out.recovered
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.encode

/--
info: def Cryptix.CertiAkita.QuadProduct.fixture? : ℕ → ByteArray → Option ByteArray :=
fun d src => do
  let n ← Cryptix.CertiAkita.QuadProduct.stride? d
  let v ← Cryptix.CertiAkita.QuadProduct.decode? n src
  if hn : 0 < n then
      have left := Cryptix.CertiAkita.QuadProduct.leftSlots v;
      have right := Cryptix.CertiAkita.QuadProduct.rightSlots v;
      have out := Cryptix.CertiAkita.QuadProduct.compute left right;
      if Cryptix.CertiAkita.QuadProduct.agrees hn left right out = true then
        some (Cryptix.CertiAkita.QuadProduct.encode out)
      else none
    else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.fixture?

/--
info: def Cryptix.CertiAkita.QuadProduct.flatten : {n : ℕ} →
  Cryptix.CertiAkita.QuadRing.Packed n → Vector Cryptix.CertiAkita.QuadField.F (4 * n) :=
fun {n} P =>
  Vector.ofFn fun i =>
    have pos := Cryptix.CertiAkita.QuadProduct.flatten._proof_2 i;
    P ⟨↑i / n, Cryptix.CertiAkita.QuadProduct.flatten._proof_3 i pos⟩
      ⟨↑i % n, Cryptix.CertiAkita.QuadProduct.flatten._proof_4 i pos⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.flatten

/--
info: def Cryptix.CertiAkita.QuadProduct.sigmaNeg : {d : ℕ} →
  Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d :=
fun {d} Q j => if h : ↑j = 0 then Q j else -Q ⟨d - ↑j, Cryptix.CertiAkita.QuadProduct.sigmaNeg._proof_2 j h⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.sigmaNeg

/--
info: def Cryptix.CertiAkita.QuadProduct.multiply : {d : ℕ} →
  Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d →
    Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d → Vector Cryptix.CertiAkita.QuadField.F d :=
fun {d} P Q =>
  have packed := Cryptix.CertiAkita.Poly.Packed.encode Q * Cryptix.CertiAkita.Poly.Packed.encode P;
  Vector.ofFn (Cryptix.CertiAkita.Poly.Packed.residue Cryptix.CertiAkita.QuadField.p d packed)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.multiply

/--
info: def Cryptix.CertiAkita.QuadProduct.product : {d : ℕ} →
  Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d →
    Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d → Vector Cryptix.CertiAkita.QuadField.F d :=
fun {d} P Q => Cryptix.CertiAkita.QuadProduct.multiply P (Cryptix.CertiAkita.QuadProduct.sigmaNeg Q)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.product

/--
info: def Cryptix.CertiAkita.QuadProduct.project : {n : ℕ} →
  0 < n → Vector Cryptix.CertiAkita.QuadField.F (4 * n) → Cryptix.CertiAkita.QuadField.E :=
fun {n} hn C =>
  { re := C.get ⟨0, Cryptix.CertiAkita.QuadProduct.project._proof_4 hn⟩,
    im :=
      (C.get ⟨n, Cryptix.CertiAkita.QuadProduct.project._proof_5 hn⟩ -
          C.get ⟨3 * n, Cryptix.CertiAkita.QuadProduct.project._proof_6 hn⟩) *
        Cryptix.CertiAkita.QuadField.half }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.project

/--
info: def Cryptix.CertiAkita.QuadProduct.scaled : (n : ℕ) →
  Cryptix.CertiAkita.QuadField.E → Vector Cryptix.CertiAkita.QuadField.F (4 * n) :=
fun n z =>
  have scale := Fin.ofNat Cryptix.CertiAkita.QuadField.p (2 * n);
  Vector.ofFn fun k =>
    scale * (((if ↑k = 0 then z.re else 0) + if ↑k = n then z.im else 0) - if ↑k = 3 * n then z.im else 0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.scaled

/--
info: structure Cryptix.CertiAkita.QuadProduct.Output (n : ℕ) : Type
number of parameters: 1
fields:
  Cryptix.CertiAkita.QuadProduct.Output.left : Vector Cryptix.CertiAkita.QuadField.F (4 * n)
  Cryptix.CertiAkita.QuadProduct.Output.right : Vector Cryptix.CertiAkita.QuadField.F (4 * n)
  Cryptix.CertiAkita.QuadProduct.Output.product : Vector Cryptix.CertiAkita.QuadField.F (4 * n)
  Cryptix.CertiAkita.QuadProduct.Output.raw : Vector Cryptix.CertiAkita.QuadField.F (4 * n)
  Cryptix.CertiAkita.QuadProduct.Output.recovered : Cryptix.CertiAkita.QuadField.E
constructor:
  Cryptix.CertiAkita.QuadProduct.Output.mk {n : ℕ}
    (left right product raw : Vector Cryptix.CertiAkita.QuadField.F (4 * n))
    (recovered : Cryptix.CertiAkita.QuadField.E) : Cryptix.CertiAkita.QuadProduct.Output n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.Output

/--
info: def Cryptix.CertiAkita.QuadProduct.compute : {n : ℕ} →
  Cryptix.CertiAkita.QuadRing.Slots n → Cryptix.CertiAkita.QuadRing.Slots n → Cryptix.CertiAkita.QuadProduct.Output n :=
fun {n} V W =>
  have L := Cryptix.CertiAkita.QuadRing.psi V;
  have R := Cryptix.CertiAkita.QuadRing.psi W;
  have left := Cryptix.CertiAkita.QuadProduct.flatten L;
  have right := Cryptix.CertiAkita.QuadProduct.flatten R;
  have direct := Cryptix.CertiAkita.QuadRing.dot V W;
  { left := left, right := right, product := Cryptix.CertiAkita.QuadProduct.product left.get right.get,
    raw := Cryptix.CertiAkita.QuadProduct.scaled n direct, recovered := Cryptix.CertiAkita.QuadRing.recover L R }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.compute

/--
info: def Cryptix.CertiAkita.QuadProduct.agrees : {n : ℕ} →
  0 < n →
    Cryptix.CertiAkita.QuadRing.Slots n →
      Cryptix.CertiAkita.QuadRing.Slots n → Cryptix.CertiAkita.QuadProduct.Output n → Bool :=
fun {n} hn V W out =>
  out.recovered == Cryptix.CertiAkita.QuadRing.dot V W &&
    Cryptix.CertiAkita.QuadProduct.project hn out.product == out.recovered
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.agrees

/--
info: structure Cryptix.CertiAkita.QuadProduct.Receipt (d : ℕ) (src wire : ByteArray) (n : ℕ)
  (v : Vector Cryptix.CertiAkita.QuadField.E (4 * n)) (out : Cryptix.CertiAkita.QuadProduct.Output n) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.QuadProduct.Receipt.selected : Cryptix.CertiAkita.QuadProduct.stride? d = some n
  Cryptix.CertiAkita.QuadProduct.Receipt.dimension : d = 4 * n
  Cryptix.CertiAkita.QuadProduct.Receipt.positive : 0 < n
  Cryptix.CertiAkita.QuadProduct.Receipt.power : ∃ s, n = 2 ^ s
  Cryptix.CertiAkita.QuadProduct.Receipt.inputSize : src.size = d * 32
  Cryptix.CertiAkita.QuadProduct.Receipt.coordinates : ∀ (i : Fin (4 * n)),
      src.extract (32 * ↑i) (32 * ↑i + 32) = Cryptix.CertiAkita.QuadField.encode (v.get i)
  Cryptix.CertiAkita.QuadProduct.Receipt.outputSize : wire.size = d * 64 + 32
  Cryptix.CertiAkita.QuadProduct.Receipt.encoded : Cryptix.CertiAkita.QuadProduct.encode out = wire
  Cryptix.CertiAkita.QuadProduct.Receipt.left : Cryptix.CertiAkita.QuadProduct.lift out.left.get =
      Cryptix.CertiAkita.QuadTrace.flatten
        (Cryptix.CertiAkita.QuadTrace.psi
          (Cryptix.CertiAkita.QuadTrace.liftSlots (Cryptix.CertiAkita.QuadProduct.leftSlots v)))
  Cryptix.CertiAkita.QuadProduct.Receipt.right : Cryptix.CertiAkita.QuadProduct.lift out.right.get =
      Cryptix.CertiAkita.QuadTrace.flatten
        (Cryptix.CertiAkita.QuadTrace.psi
          (Cryptix.CertiAkita.QuadTrace.liftSlots (Cryptix.CertiAkita.QuadProduct.rightSlots v)))
  Cryptix.CertiAkita.QuadProduct.Receipt.product : Cryptix.CertiAkita.QuadProduct.lift out.product.get =
      Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadProduct.lift out.left.get)
        (Cryptix.CertiAkita.QuadTrace.sigmaNeg (Cryptix.CertiAkita.QuadProduct.lift out.right.get))
  Cryptix.CertiAkita.QuadProduct.Receipt.raw : Cryptix.CertiAkita.QuadProduct.lift out.raw.get =
      Cryptix.CertiAkita.QuadTrace.rawTrace (Cryptix.CertiAkita.QuadProduct.lift out.product.get)
  Cryptix.CertiAkita.QuadProduct.Receipt.recovered : Cryptix.CertiAkita.QuadField.model out.recovered =
      Cryptix.CertiAkita.QuadTrace.dot
        (Cryptix.CertiAkita.QuadTrace.liftSlots (Cryptix.CertiAkita.QuadProduct.leftSlots v))
        (Cryptix.CertiAkita.QuadTrace.liftSlots (Cryptix.CertiAkita.QuadProduct.rightSlots v))
  Cryptix.CertiAkita.QuadProduct.Receipt.real : out.recovered.re =
      out.product.get
        ⟨0,
          Decidable.byContradiction fun a =>
            Cryptix.CertiAkita.QuadProduct.Receipt._proof_1 d src wire n self.positive self.power a⟩
  Cryptix.CertiAkita.QuadProduct.Receipt.imag : out.recovered.im =
      (out.product.get
            ⟨n,
              Decidable.byContradiction fun a =>
                Cryptix.CertiAkita.QuadProduct.Receipt._proof_2 d src wire n self.positive self.power a⟩ -
          out.product.get
            ⟨3 * n,
              Decidable.byContradiction fun a =>
                Cryptix.CertiAkita.QuadProduct.Receipt._proof_3 d src wire n self.positive self.power a⟩) *
        Cryptix.CertiAkita.QuadField.half
constructor:
  Cryptix.CertiAkita.QuadProduct.Receipt.mk {d : ℕ} {src wire : ByteArray} {n : ℕ}
    {v : Vector Cryptix.CertiAkita.QuadField.E (4 * n)} {out : Cryptix.CertiAkita.QuadProduct.Output n}
    (selected : Cryptix.CertiAkita.QuadProduct.stride? d = some n) (dimension : d = 4 * n) (positive : 0 < n)
    (power : ∃ s, n = 2 ^ s) (inputSize : src.size = d * 32)
    (coordinates :
      ∀ (i : Fin (4 * n)), src.extract (32 * ↑i) (32 * ↑i + 32) = Cryptix.CertiAkita.QuadField.encode (v.get i))
    (outputSize : wire.size = d * 64 + 32) (encoded : Cryptix.CertiAkita.QuadProduct.encode out = wire)
    (left :
      Cryptix.CertiAkita.QuadProduct.lift out.left.get =
        Cryptix.CertiAkita.QuadTrace.flatten
          (Cryptix.CertiAkita.QuadTrace.psi
            (Cryptix.CertiAkita.QuadTrace.liftSlots (Cryptix.CertiAkita.QuadProduct.leftSlots v))))
    (right :
      Cryptix.CertiAkita.QuadProduct.lift out.right.get =
        Cryptix.CertiAkita.QuadTrace.flatten
          (Cryptix.CertiAkita.QuadTrace.psi
            (Cryptix.CertiAkita.QuadTrace.liftSlots (Cryptix.CertiAkita.QuadProduct.rightSlots v))))
    (product :
      Cryptix.CertiAkita.QuadProduct.lift out.product.get =
        Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadProduct.lift out.left.get)
          (Cryptix.CertiAkita.QuadTrace.sigmaNeg (Cryptix.CertiAkita.QuadProduct.lift out.right.get)))
    (raw :
      Cryptix.CertiAkita.QuadProduct.lift out.raw.get =
        Cryptix.CertiAkita.QuadTrace.rawTrace (Cryptix.CertiAkita.QuadProduct.lift out.product.get))
    (recovered :
      Cryptix.CertiAkita.QuadField.model out.recovered =
        Cryptix.CertiAkita.QuadTrace.dot
          (Cryptix.CertiAkita.QuadTrace.liftSlots (Cryptix.CertiAkita.QuadProduct.leftSlots v))
          (Cryptix.CertiAkita.QuadTrace.liftSlots (Cryptix.CertiAkita.QuadProduct.rightSlots v)))
    (real :
      out.recovered.re =
        out.product.get
          ⟨0,
            Decidable.byContradiction fun a =>
              Cryptix.CertiAkita.QuadProduct.Receipt._proof_1 d src wire n positive power a⟩)
    (imag :
      out.recovered.im =
        (out.product.get
              ⟨n,
                Decidable.byContradiction fun a =>
                  Cryptix.CertiAkita.QuadProduct.Receipt._proof_2 d src wire n positive power a⟩ -
            out.product.get
              ⟨3 * n,
                Decidable.byContradiction fun a =>
                  Cryptix.CertiAkita.QuadProduct.Receipt._proof_3 d src wire n positive power a⟩) *
          Cryptix.CertiAkita.QuadField.half) :
    Cryptix.CertiAkita.QuadProduct.Receipt d src wire n v out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.Receipt

/--
info: def Cryptix.CertiAkita.QuadProduct.lift : {d : ℕ} →
  Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d → Fin d → Cryptix.CertiAkita.QuadField.K :=
fun {d} x i => Cryptix.CertiAkita.QuadField.scalar (x i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadProduct.lift

/--
info: def Cryptix.CertiAkita.QuadTrace.shiftBlock.{u_1} : {F : Type u_1} →
  [Field F] → {n : ℕ} → Cryptix.CertiAkita.QuadTrace.Packed F n → Fin 4 → Fin 4 → Fin n → F :=
fun {F} [Field F] {n} P k a i =>
  if h : ↑a + ↑k < 4 then P ⟨↑a + ↑k, h⟩ i
  else -P ⟨↑a + ↑k - 4, Cryptix.CertiAkita.QuadTrace.shiftBlock._proof_2 k a h⟩ i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.shiftBlock

/--
info: def Cryptix.CertiAkita.QuadTrace.lane.{u_1} : {F : Type u_1} →
  [Field F] →
    {n : ℕ} → Cryptix.CertiAkita.QuadTrace.Packed F n → Cryptix.CertiAkita.QuadTrace.Packed F n → Fin 4 → Fin n → F :=
fun {F} [Field F] {n} P Q k i => ∑ a, Cryptix.CertiAkita.QuadTrace.shiftBlock P k a i * Q a i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.lane

/--
info: def Cryptix.CertiAkita.QuadTrace.coeff.{u_1} : {F : Type u_1} →
  [Field F] → {n : ℕ} → Cryptix.CertiAkita.QuadTrace.Packed F n → Cryptix.CertiAkita.QuadTrace.Packed F n → Fin 4 → F :=
fun {F} [Field F] {n} P Q k => ∑ i, Cryptix.CertiAkita.QuadTrace.lane P Q k i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.coeff

/--
info: def Cryptix.CertiAkita.QuadTrace.normalized.{u_1} : {F : Type u_1} →
  [inst : Field F] →
    {n : ℕ} →
      Cryptix.CertiAkita.QuadTrace.Packed F n →
        Cryptix.CertiAkita.QuadTrace.Packed F n → Cryptix.CertiAkita.QuadTrace.E F :=
fun {F} [Field F] {n} P Q =>
  { re := Cryptix.CertiAkita.QuadTrace.coeff P Q 0,
    im := (Cryptix.CertiAkita.QuadTrace.coeff P Q 1 - Cryptix.CertiAkita.QuadTrace.coeff P Q 3) / 2 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.normalized

/--
info: def Cryptix.CertiAkita.QuadTrace.opposite : {D : ℕ} → Fin D → Fin D :=
fun {D} j => if h : ↑j = 0 then j else ⟨D - ↑j, Cryptix.CertiAkita.QuadTrace.opposite._proof_2 j h⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.opposite

/--
info: def Cryptix.CertiAkita.QuadTrace.sigmaNeg.{u_1} : {D : ℕ} → {F : Type u_1} → [CommRing F] → (Fin D → F) → Fin D → F :=
fun {D} {F} [CommRing F] Q j => if ↑j = 0 then Q j else -Q (Cryptix.CertiAkita.QuadTrace.opposite j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.sigmaNeg

/--
info: def Cryptix.CertiAkita.QuadTrace.convolutionTerm.{u_1} : {D : ℕ} →
  {F : Type u_1} → [CommRing F] → (Fin D → F) → (Fin D → F) → Fin D → Fin D → F :=
fun {D} {F} [CommRing F] P Q k j =>
  if h : ↑j ≤ ↑k then P ⟨↑k - ↑j, Cryptix.CertiAkita.QuadTrace.convolutionTerm._proof_3 k j h⟩ * Q j
  else -(P ⟨D + ↑k - ↑j, Cryptix.CertiAkita.QuadTrace.convolutionTerm._proof_4 k j h⟩ * Q j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.convolutionTerm

/--
info: def Cryptix.CertiAkita.QuadTrace.convolution.{u_1} : {D : ℕ} →
  {F : Type u_1} → [CommRing F] → (Fin D → F) → (Fin D → F) → Fin D → F :=
fun {D} {F} [CommRing F] P Q k => ∑ j, Cryptix.CertiAkita.QuadTrace.convolutionTerm P Q k j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.convolution

/--
info: def Cryptix.CertiAkita.QuadTrace.shifted.{u_1} : {D : ℕ} →
  {F : Type u_1} → [CommRing F] → (Fin D → F) → Fin D → Fin D → F :=
fun {D} {F} [CommRing F] P k j =>
  if h : ↑j + ↑k < D then P ⟨↑j + ↑k, h⟩ else -P ⟨↑j + ↑k - D, Cryptix.CertiAkita.QuadTrace.shifted._proof_2 k j h⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.shifted

/--
info: @[reducible] def Cryptix.CertiAkita.QuadTrace.E.{u_1} : (F : Type u_1) → [Field F] → Type u_1 :=
fun F [Field F] => QuadraticAlgebra F 2 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.E

/--
info: @[reducible] def Cryptix.CertiAkita.QuadTrace.Slots.{u_1} : (F : Type u_1) → [Field F] → ℕ → Type u_1 :=
fun F [Field F] n => Fin n → Cryptix.CertiAkita.QuadTrace.E F × Cryptix.CertiAkita.QuadTrace.E F
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.Slots

/--
info: @[reducible] def Cryptix.CertiAkita.QuadTrace.Packed.{u_1} : Type u_1 → ℕ → Type u_1 :=
fun F n => Fin 4 → Fin n → F
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.Packed

/--
info: def Cryptix.CertiAkita.QuadTrace.psi.{u_1} : {F : Type u_1} →
  [inst : Field F] → {n : ℕ} → Cryptix.CertiAkita.QuadTrace.Slots F n → Cryptix.CertiAkita.QuadTrace.Packed F n :=
fun {F} [Field F] {n} L k i =>
  match ↑k with
  | 0 => (L i).1.re
  | 1 => (L i).1.im + (L i).2.im
  | 2 => (L i).2.re
  | x => (L i).2.im - (L i).1.im
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.psi

/--
info: def Cryptix.CertiAkita.QuadTrace.decode.{u_1} : {F : Type u_1} →
  [inst : Field F] → {n : ℕ} → Cryptix.CertiAkita.QuadTrace.Packed F n → Cryptix.CertiAkita.QuadTrace.Slots F n :=
fun {F} [Field F] {n} P i => ({ re := P 0 i, im := (P 1 i - P 3 i) / 2 }, { re := P 2 i, im := (P 1 i + P 3 i) / 2 })
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.decode

/--
info: def Cryptix.CertiAkita.QuadTrace.dot.{u_1} : {F : Type u_1} →
  [inst : Field F] →
    {n : ℕ} →
      Cryptix.CertiAkita.QuadTrace.Slots F n →
        Cryptix.CertiAkita.QuadTrace.Slots F n → Cryptix.CertiAkita.QuadTrace.E F :=
fun {F} [Field F] {n} L R => ∑ i, ((L i).1 * (R i).1 + (L i).2 * (R i).2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.dot

/--
info: def Cryptix.CertiAkita.QuadTrace.recover.{u_1} : {F : Type u_1} →
  [inst : Field F] →
    {n : ℕ} →
      Cryptix.CertiAkita.QuadTrace.Packed F n →
        Cryptix.CertiAkita.QuadTrace.Packed F n → Cryptix.CertiAkita.QuadTrace.E F :=
fun {F} [Field F] {n} P Q =>
  Cryptix.CertiAkita.QuadTrace.dot (Cryptix.CertiAkita.QuadTrace.decode P) (Cryptix.CertiAkita.QuadTrace.decode Q)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.recover

/--
info: def Cryptix.CertiAkita.QuadTrace.packing.{u_1} : {F : Type u_1} →
  [inst : Field F] →
    2 ≠ 0 → (n : ℕ) → Cryptix.CertiAkita.QuadTrace.Slots F n ≃ Cryptix.CertiAkita.QuadTrace.Packed F n :=
fun {F} [Field F] two n =>
  { toFun := Cryptix.CertiAkita.QuadTrace.psi, invFun := Cryptix.CertiAkita.QuadTrace.decode,
    left_inv := Cryptix.CertiAkita.QuadTrace.decode_psi two, right_inv := Cryptix.CertiAkita.QuadTrace.psi_decode two }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.packing

/--
info: def Cryptix.CertiAkita.QuadTrace.embed.{u_1} : {F : Type u_1} →
  [inst : Field F] → {n : ℕ} → Cryptix.CertiAkita.QuadTrace.E F → Fin (4 * n) → F :=
fun {F} [Field F] {n} x j =>
  ((if ↑j = 0 then x.re else 0) + if ↑j = n then x.im else 0) - if ↑j = 3 * n then x.im else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.embed

/--
info: def Cryptix.CertiAkita.QuadTrace.liftSlots : {n : ℕ} →
  Cryptix.CertiAkita.QuadRing.Slots n → Cryptix.CertiAkita.QuadTrace.Slots Cryptix.CertiAkita.QuadField.K n :=
fun {n} v i => (Cryptix.CertiAkita.QuadField.model (v i).1, Cryptix.CertiAkita.QuadField.model (v i).2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.liftSlots

/--
info: def Cryptix.CertiAkita.QuadTrace.liftPacked : {n : ℕ} →
  Cryptix.CertiAkita.QuadRing.Packed n → Cryptix.CertiAkita.QuadTrace.Packed Cryptix.CertiAkita.QuadField.K n :=
fun {n} P a i => Cryptix.CertiAkita.QuadField.scalar (P a i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.liftPacked

/--
info: def Cryptix.CertiAkita.QuadTrace.blockIndex : {n : ℕ} → Fin 4 → Fin n → Fin (4 * n) :=
fun {n} a i => finProdFinEquiv (a, i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.blockIndex

/--
info: def Cryptix.CertiAkita.QuadTrace.offset : {n : ℕ} → 0 < n → Fin 4 → Fin (4 * n) :=
fun {n} hn k => ⟨↑k * n, Cryptix.CertiAkita.QuadTrace.offset._proof_1 hn k⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.offset

/--
info: def Cryptix.CertiAkita.QuadTrace.blocks.{u_1} : {F : Type u_1} →
  {n : ℕ} → (Fin (4 * n) → F) → Cryptix.CertiAkita.QuadTrace.Packed F n :=
fun {F} {n} P a i => P (Cryptix.CertiAkita.QuadTrace.blockIndex a i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.blocks

/--
info: def Cryptix.CertiAkita.QuadTrace.flatten.{u_1} : {F : Type u_1} →
  {n : ℕ} → Cryptix.CertiAkita.QuadTrace.Packed F n → Fin (4 * n) → F :=
fun {F} {n} P j =>
  have p := finProdFinEquiv.symm j;
  P p.1 p.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.flatten

/--
info: def Cryptix.CertiAkita.QuadTrace.project.{u_1} : {F : Type u_1} →
  {n : ℕ} → [inst : Field F] → 0 < n → (Fin (4 * n) → F) → Cryptix.CertiAkita.QuadTrace.E F :=
fun {F} {n} [Field F] hn C =>
  { re := C (Cryptix.CertiAkita.QuadTrace.offset hn 0),
    im := (C (Cryptix.CertiAkita.QuadTrace.offset hn 1) - C (Cryptix.CertiAkita.QuadTrace.offset hn 3)) / 2 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.project

/--
info: def Cryptix.CertiAkita.QuadTrace.monomial.{u_1} : {F : Type u_1} → [Field F] → {n : ℕ} → ℕ → Fin (4 * n) → F :=
fun {F} [Field F] {n} e k => (if ↑k = e % (8 * n) then 1 else 0) - if ↑k + 4 * n = e % (8 * n) then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.monomial

/--
info: def Cryptix.CertiAkita.QuadTrace.sigma.{u_1} : {F : Type u_1} →
  [Field F] → {n : ℕ} → ℕ → (Fin (4 * n) → F) → Fin (4 * n) → F :=
fun {F} [Field F] {n} e C k => ∑ i, C i * Cryptix.CertiAkita.QuadTrace.monomial (e * ↑i) k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.sigma

/--
info: def Cryptix.CertiAkita.QuadTrace.rawTrace.{u_1} : {F : Type u_1} →
  [Field F] → {n : ℕ} → (Fin (4 * n) → F) → Fin (4 * n) → F :=
fun {F} [Field F] {n} C k =>
  ∑ j,
    (Cryptix.CertiAkita.QuadTrace.sigma (8 * ↑j + 1) C k +
      Cryptix.CertiAkita.QuadTrace.sigma (8 * ↑j + (8 * n - 1)) C k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.rawTrace

/--
info: def Cryptix.CertiAkita.QuadTrace.scaleTrace.{u_1} : {F : Type u_1} →
  [Field F] → {n : ℕ} → (Fin (4 * n) → F) → 0 < n → Fin (4 * n) → F :=
fun {F} [Field F] {n} C hn k =>
  ↑(2 * n) * Cryptix.CertiAkita.QuadTrace.embed (Cryptix.CertiAkita.QuadTrace.project hn C) k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.scaleTrace

/--
info: def Cryptix.CertiAkita.QuadTrace.rawBasis.{u_1} : {F : Type u_1} → [Field F] → {n : ℕ} → ℕ → Fin (4 * n) → F :=
fun {F} [Field F] {n} i k =>
  ∑ j,
    (Cryptix.CertiAkita.QuadTrace.monomial ((8 * ↑j + 1) * i) k +
      Cryptix.CertiAkita.QuadTrace.monomial ((8 * ↑j + (8 * n - 1)) * i) k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.rawBasis

/--
info: def Cryptix.CertiAkita.QuadTrace.mask.{u_1} : {F : Type u_1} → [Field F] → {n : ℕ} → Fin (4 * n) → ℕ → F :=
fun {F} [Field F] {n} k d => if ↑k = d then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadTrace.mask

/--
info: Cryptix.CertiAkita.QuadProduct.fixture_iff : ∀ (d : ℕ) (src wire : ByteArray),
  Cryptix.CertiAkita.QuadProduct.fixture? d src = some wire ↔
    ∃ n,
      Cryptix.CertiAkita.QuadProduct.stride? d = some n ∧
        ∃ v,
          (src.size = 4 * n * 32 ∧
              ∀ (i : Fin (4 * n)),
                src.extract (32 * ↑i) (32 * ↑i + 32) = Cryptix.CertiAkita.QuadField.encode (v.get i)) ∧
            Cryptix.CertiAkita.QuadProduct.encode
                (Cryptix.CertiAkita.QuadProduct.compute (Cryptix.CertiAkita.QuadProduct.leftSlots v)
                  (Cryptix.CertiAkita.QuadProduct.rightSlots v)) =
              wire
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.fixture_iff

/--
info: @Cryptix.CertiAkita.QuadProduct.fixture_valid : ∀ {d : ℕ} {src wire : ByteArray},
  Cryptix.CertiAkita.QuadProduct.fixture? d src = some wire →
    ∃ n v out, Cryptix.CertiAkita.QuadProduct.Receipt d src wire n v out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.fixture_valid

/--
info: @Cryptix.CertiAkita.QuadProduct.stride_spec : ∀ {d n : ℕ},
  Cryptix.CertiAkita.QuadProduct.stride? d = some n → d = 4 * n ∧ 0 < n ∧ ∃ s, n = 2 ^ s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.stride_spec

/--
info: Cryptix.CertiAkita.QuadProduct.decode_iff : ∀ (n : ℕ) (src : ByteArray)
  (v : Vector Cryptix.CertiAkita.QuadField.E (4 * n)),
  Cryptix.CertiAkita.QuadProduct.decode? n src = some v ↔
    src.size = 4 * n * 32 ∧
      ∀ (i : Fin (4 * n)), src.extract (32 * ↑i) (32 * ↑i + 32) = Cryptix.CertiAkita.QuadField.encode (v.get i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.decode_iff

/--
info: @Cryptix.CertiAkita.QuadProduct.encodeRow_size : ∀ {d : ℕ} (xs : Vector Cryptix.CertiAkita.QuadField.F d),
  (Cryptix.CertiAkita.QuadProduct.encodeRow xs).size = 16 * d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.encodeRow_size

/--
info: @Cryptix.CertiAkita.QuadProduct.encodeRow_at : ∀ {d : ℕ} (xs : Vector Cryptix.CertiAkita.QuadField.F d) (i : Fin d),
  (Cryptix.CertiAkita.QuadProduct.encodeRow xs).extract (16 * ↑i) (16 * ↑i + 16) =
    Cryptix.CertiAkita.Fp128.le 16 ↑(xs.get i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.encodeRow_at

/--
info: @Cryptix.CertiAkita.QuadProduct.encode_size : ∀ {n : ℕ} (out : Cryptix.CertiAkita.QuadProduct.Output n),
  (Cryptix.CertiAkita.QuadProduct.encode out).size = 4 * n * 64 + 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.encode_size

/--
info: @Cryptix.CertiAkita.QuadProduct.flatten_at : ∀ {n : ℕ} (P : Cryptix.CertiAkita.QuadRing.Packed n) (a : Fin 4)
  (i : Fin n), (Cryptix.CertiAkita.QuadProduct.flatten P).get (Cryptix.CertiAkita.QuadTrace.blockIndex a i) = P a i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.flatten_at

/--
info: @Cryptix.CertiAkita.QuadProduct.model_flatten : ∀ {n : ℕ} (P : Cryptix.CertiAkita.QuadRing.Packed n),
  Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.flatten P).get =
    Cryptix.CertiAkita.QuadTrace.flatten (Cryptix.CertiAkita.QuadTrace.liftPacked P)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.model_flatten

/--
info: @Cryptix.CertiAkita.QuadProduct.model_project : ∀ {n : ℕ} (hn : 0 < n)
  (C : Vector Cryptix.CertiAkita.QuadField.F (4 * n)),
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadProduct.project hn C) =
    Cryptix.CertiAkita.QuadTrace.project hn (Cryptix.CertiAkita.QuadProduct.lift C.get)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.model_project

/--
info: Cryptix.CertiAkita.QuadProduct.model_scaled : ∀ (n : ℕ) (z : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.scaled n z).get = fun k =>
    ↑(2 * n) * Cryptix.CertiAkita.QuadTrace.embed (Cryptix.CertiAkita.QuadField.model z) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.model_scaled

/--
info: @Cryptix.CertiAkita.QuadProduct.compute_left : ∀ {n : ℕ} (V W : Cryptix.CertiAkita.QuadRing.Slots n),
  Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.compute V W).left.get =
    Cryptix.CertiAkita.QuadTrace.flatten (Cryptix.CertiAkita.QuadTrace.psi (Cryptix.CertiAkita.QuadTrace.liftSlots V))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.compute_left

/--
info: @Cryptix.CertiAkita.QuadProduct.compute_right : ∀ {n : ℕ} (V W : Cryptix.CertiAkita.QuadRing.Slots n),
  Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.compute V W).right.get =
    Cryptix.CertiAkita.QuadTrace.flatten (Cryptix.CertiAkita.QuadTrace.psi (Cryptix.CertiAkita.QuadTrace.liftSlots W))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.compute_right

/--
info: @Cryptix.CertiAkita.QuadProduct.compute_product : ∀ {n : ℕ} (V W : Cryptix.CertiAkita.QuadRing.Slots n),
  Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.compute V W).product.get =
    Cryptix.CertiAkita.QuadTrace.convolution
      (Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.compute V W).left.get)
      (Cryptix.CertiAkita.QuadTrace.sigmaNeg
        (Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.compute V W).right.get))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.compute_product

/--
info: @Cryptix.CertiAkita.QuadProduct.compute_recovered : ∀ {n : ℕ} (V W : Cryptix.CertiAkita.QuadRing.Slots n),
  (Cryptix.CertiAkita.QuadProduct.compute V W).recovered = Cryptix.CertiAkita.QuadRing.dot V W
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.compute_recovered

/--
info: @Cryptix.CertiAkita.QuadProduct.compute_project : ∀ {n : ℕ} (hn : 0 < n) (V W : Cryptix.CertiAkita.QuadRing.Slots n),
  Cryptix.CertiAkita.QuadProduct.project hn (Cryptix.CertiAkita.QuadProduct.compute V W).product =
    (Cryptix.CertiAkita.QuadProduct.compute V W).recovered
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.compute_project

/--
info: @Cryptix.CertiAkita.QuadProduct.compute_raw : ∀ {n : ℕ},
  0 < n →
    (∃ s, n = 2 ^ s) →
      ∀ (V W : Cryptix.CertiAkita.QuadRing.Slots n),
        Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.compute V W).raw.get =
          Cryptix.CertiAkita.QuadTrace.rawTrace
            (Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.compute V W).product.get)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.compute_raw

/--
info: @Cryptix.CertiAkita.QuadProduct.compute_coordinates : ∀ {n : ℕ} (hn : 0 < n)
  (V W : Cryptix.CertiAkita.QuadRing.Slots n),
  have out := Cryptix.CertiAkita.QuadProduct.compute V W;
  out.recovered.re =
      out.product.get
        ⟨0, Decidable.byContradiction fun a => Cryptix.CertiAkita.QuadProduct.compute_coordinates._proof_1 hn a⟩ ∧
    out.recovered.im =
      (out.product.get
            ⟨n, Decidable.byContradiction fun a => Cryptix.CertiAkita.QuadProduct.compute_coordinates._proof_2 hn a⟩ -
          out.product.get
            ⟨3 * n,
              Decidable.byContradiction fun a => Cryptix.CertiAkita.QuadProduct.compute_coordinates._proof_3 hn a⟩) *
        Cryptix.CertiAkita.QuadField.half
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.compute_coordinates

/--
info: @Cryptix.CertiAkita.QuadProduct.compute_agrees : ∀ {n : ℕ} (hn : 0 < n) (V W : Cryptix.CertiAkita.QuadRing.Slots n),
  Cryptix.CertiAkita.QuadProduct.agrees hn V W (Cryptix.CertiAkita.QuadProduct.compute V W) = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.compute_agrees

/--
info: @Cryptix.CertiAkita.QuadProduct.mul_convolution : ∀ {d : ℕ}
  (P Q : Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d),
  Cryptix.CertiAkita.QuadProduct.lift (Q.mul P) =
    Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadProduct.lift P)
      (Cryptix.CertiAkita.QuadProduct.lift Q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.mul_convolution

/--
info: @Cryptix.CertiAkita.QuadProduct.model_sigmaNeg : ∀ {d : ℕ}
  (Q : Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d),
  Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.sigmaNeg Q) =
    Cryptix.CertiAkita.QuadTrace.sigmaNeg (Cryptix.CertiAkita.QuadProduct.lift Q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.model_sigmaNeg

/--
info: @Cryptix.CertiAkita.QuadProduct.get_vector : ∀ {d : ℕ} (f : Fin d → Cryptix.CertiAkita.QuadField.F) (i : Fin d),
  (Vector.ofFn f).get i = f i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.get_vector

/--
info: @Cryptix.CertiAkita.QuadProduct.multiply_eq : ∀ {d : ℕ}
  (P Q : Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d),
  (Cryptix.CertiAkita.QuadProduct.multiply P Q).get = Q.mul P
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.multiply_eq

/--
info: @Cryptix.CertiAkita.QuadProduct.model_multiply : ∀ {d : ℕ}
  (P Q : Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d),
  Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.multiply P Q).get =
    Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadProduct.lift P)
      (Cryptix.CertiAkita.QuadProduct.lift Q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.model_multiply

/--
info: @Cryptix.CertiAkita.QuadProduct.model_product : ∀ {d : ℕ}
  (P Q : Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d),
  Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadProduct.product P Q).get =
    Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadProduct.lift P)
      (Cryptix.CertiAkita.QuadTrace.sigmaNeg (Cryptix.CertiAkita.QuadProduct.lift Q))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadProduct.model_product

/--
info: @Cryptix.CertiAkita.QuadTrace.psi_zero : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (L : Cryptix.CertiAkita.QuadTrace.Slots F n) (i : Fin n), Cryptix.CertiAkita.QuadTrace.psi L 0 i = (L i).1.re
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.psi_zero

/--
info: @Cryptix.CertiAkita.QuadTrace.psi_one : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (L : Cryptix.CertiAkita.QuadTrace.Slots F n) (i : Fin n),
  Cryptix.CertiAkita.QuadTrace.psi L 1 i = (L i).1.im + (L i).2.im
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.psi_one

/--
info: @Cryptix.CertiAkita.QuadTrace.psi_two : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (L : Cryptix.CertiAkita.QuadTrace.Slots F n) (i : Fin n), Cryptix.CertiAkita.QuadTrace.psi L 2 i = (L i).2.re
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.psi_two

/--
info: @Cryptix.CertiAkita.QuadTrace.psi_three : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (L : Cryptix.CertiAkita.QuadTrace.Slots F n) (i : Fin n),
  Cryptix.CertiAkita.QuadTrace.psi L 3 i = (L i).2.im - (L i).1.im
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.psi_three

/--
info: @Cryptix.CertiAkita.QuadTrace.lane_zero : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (P Q : Cryptix.CertiAkita.QuadTrace.Packed F n) (i : Fin n),
  Cryptix.CertiAkita.QuadTrace.lane P Q 0 i = P 0 i * Q 0 i + P 1 i * Q 1 i + P 2 i * Q 2 i + P 3 i * Q 3 i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.lane_zero

/--
info: @Cryptix.CertiAkita.QuadTrace.lane_one : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (P Q : Cryptix.CertiAkita.QuadTrace.Packed F n) (i : Fin n),
  Cryptix.CertiAkita.QuadTrace.lane P Q 1 i = P 1 i * Q 0 i + P 2 i * Q 1 i + P 3 i * Q 2 i + -P 0 i * Q 3 i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.lane_one

/--
info: @Cryptix.CertiAkita.QuadTrace.lane_two : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (P Q : Cryptix.CertiAkita.QuadTrace.Packed F n) (i : Fin n),
  Cryptix.CertiAkita.QuadTrace.lane P Q 2 i = P 2 i * Q 0 i + P 3 i * Q 1 i + -P 0 i * Q 2 i + -P 1 i * Q 3 i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.lane_two

/--
info: @Cryptix.CertiAkita.QuadTrace.lane_three : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (P Q : Cryptix.CertiAkita.QuadTrace.Packed F n) (i : Fin n),
  Cryptix.CertiAkita.QuadTrace.lane P Q 3 i = P 3 i * Q 0 i + -P 0 i * Q 1 i + -P 1 i * Q 2 i + -P 2 i * Q 3 i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.lane_three

/--
info: @Cryptix.CertiAkita.QuadTrace.lane_real : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (L R : Cryptix.CertiAkita.QuadTrace.Slots F n) (i : Fin n),
  Cryptix.CertiAkita.QuadTrace.lane (Cryptix.CertiAkita.QuadTrace.psi L) (Cryptix.CertiAkita.QuadTrace.psi R) 0 i =
    ((L i).1 * (R i).1 + (L i).2 * (R i).2).re
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.lane_real

/--
info: @Cryptix.CertiAkita.QuadTrace.lane_imag : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (L R : Cryptix.CertiAkita.QuadTrace.Slots F n) (i : Fin n),
  Cryptix.CertiAkita.QuadTrace.lane (Cryptix.CertiAkita.QuadTrace.psi L) (Cryptix.CertiAkita.QuadTrace.psi R) 1 i -
      Cryptix.CertiAkita.QuadTrace.lane (Cryptix.CertiAkita.QuadTrace.psi L) (Cryptix.CertiAkita.QuadTrace.psi R) 3 i =
    ((L i).1 * (R i).1 + (L i).2 * (R i).2).im * 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.lane_imag

/--
info: @Cryptix.CertiAkita.QuadTrace.coeff_real : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (L R : Cryptix.CertiAkita.QuadTrace.Slots F n),
  Cryptix.CertiAkita.QuadTrace.coeff (Cryptix.CertiAkita.QuadTrace.psi L) (Cryptix.CertiAkita.QuadTrace.psi R) 0 =
    (Cryptix.CertiAkita.QuadTrace.dot L R).re
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.coeff_real

/--
info: @Cryptix.CertiAkita.QuadTrace.coeff_imag : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (L R : Cryptix.CertiAkita.QuadTrace.Slots F n),
  Cryptix.CertiAkita.QuadTrace.coeff (Cryptix.CertiAkita.QuadTrace.psi L) (Cryptix.CertiAkita.QuadTrace.psi R) 1 -
      Cryptix.CertiAkita.QuadTrace.coeff (Cryptix.CertiAkita.QuadTrace.psi L) (Cryptix.CertiAkita.QuadTrace.psi R) 3 =
    (Cryptix.CertiAkita.QuadTrace.dot L R).im * 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.coeff_imag

/--
info: @Cryptix.CertiAkita.QuadTrace.normalized_psi : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  2 ≠ 0 →
    ∀ (L R : Cryptix.CertiAkita.QuadTrace.Slots F n),
      Cryptix.CertiAkita.QuadTrace.normalized (Cryptix.CertiAkita.QuadTrace.psi L)
          (Cryptix.CertiAkita.QuadTrace.psi R) =
        Cryptix.CertiAkita.QuadTrace.dot L R
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.normalized_psi

/--
info: @Cryptix.CertiAkita.QuadTrace.normalized_eq_recover : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  2 ≠ 0 →
    ∀ (P Q : Cryptix.CertiAkita.QuadTrace.Packed F n),
      Cryptix.CertiAkita.QuadTrace.normalized P Q = Cryptix.CertiAkita.QuadTrace.recover P Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.normalized_eq_recover

/--
info: @Cryptix.CertiAkita.QuadTrace.opposite_twice : ∀ {D : ℕ} (j : Fin D),
  Cryptix.CertiAkita.QuadTrace.opposite (Cryptix.CertiAkita.QuadTrace.opposite j) = j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.opposite_twice

/--
info: @Cryptix.CertiAkita.QuadTrace.sigmaNeg_twice : ∀ {D : ℕ} {F : Type u_1} [inst : CommRing F] (Q : Fin D → F),
  Cryptix.CertiAkita.QuadTrace.sigmaNeg (Cryptix.CertiAkita.QuadTrace.sigmaNeg Q) = Q
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.sigmaNeg_twice

/--
info: @Cryptix.CertiAkita.QuadTrace.inverse_term : ∀ {D : ℕ} {F : Type u_1} [inst : CommRing F] (P Q : Fin D → F)
  (k j : Fin D),
  Cryptix.CertiAkita.QuadTrace.convolutionTerm P (Cryptix.CertiAkita.QuadTrace.sigmaNeg Q) k
      (Cryptix.CertiAkita.QuadTrace.opposite j) =
    Cryptix.CertiAkita.QuadTrace.shifted P k j * Q j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.inverse_term

/--
info: @Cryptix.CertiAkita.QuadTrace.convolution_inverse : ∀ {D : ℕ} {F : Type u_1} [inst : CommRing F] (P Q : Fin D → F)
  (k : Fin D),
  Cryptix.CertiAkita.QuadTrace.convolution P (Cryptix.CertiAkita.QuadTrace.sigmaNeg Q) k =
    ∑ j, Cryptix.CertiAkita.QuadTrace.shifted P k j * Q j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.convolution_inverse

/--
info: @Cryptix.CertiAkita.QuadTrace.decode_psi : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  2 ≠ 0 →
    ∀ (L : Cryptix.CertiAkita.QuadTrace.Slots F n),
      Cryptix.CertiAkita.QuadTrace.decode (Cryptix.CertiAkita.QuadTrace.psi L) = L
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.decode_psi

/--
info: @Cryptix.CertiAkita.QuadTrace.psi_decode : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  2 ≠ 0 →
    ∀ (P : Cryptix.CertiAkita.QuadTrace.Packed F n),
      Cryptix.CertiAkita.QuadTrace.psi (Cryptix.CertiAkita.QuadTrace.decode P) = P
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.psi_decode

/--
info: @Cryptix.CertiAkita.QuadTrace.recover_psi : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  2 ≠ 0 →
    ∀ (L R : Cryptix.CertiAkita.QuadTrace.Slots F n),
      Cryptix.CertiAkita.QuadTrace.recover (Cryptix.CertiAkita.QuadTrace.psi L) (Cryptix.CertiAkita.QuadTrace.psi R) =
        Cryptix.CertiAkita.QuadTrace.dot L R
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.recover_psi

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_unit : ∀ {F : Type u_1} [inst : Field F] (n : ℕ),
  Cryptix.CertiAkita.QuadTrace.embed 1 = fun j => if ↑j = 0 then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_unit

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_add : ∀ {F : Type u_1} [inst : Field F] (n : ℕ)
  (x y : Cryptix.CertiAkita.QuadTrace.E F),
  Cryptix.CertiAkita.QuadTrace.embed (x + y) =
    Cryptix.CertiAkita.QuadTrace.embed x + Cryptix.CertiAkita.QuadTrace.embed y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_add

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_mul_offset : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (hn : 0 < n)
  (x y : Cryptix.CertiAkita.QuadTrace.E F) (k : Fin 4),
  Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadTrace.embed x) (Cryptix.CertiAkita.QuadTrace.embed y)
      (Cryptix.CertiAkita.QuadTrace.offset hn k) =
    Cryptix.CertiAkita.QuadTrace.embed (x * y) (Cryptix.CertiAkita.QuadTrace.offset hn k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_mul_offset

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_mul_off : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  0 < n →
    ∀ (x y : Cryptix.CertiAkita.QuadTrace.E F) (k : Fin 4) (i : Fin n),
      ↑i ≠ 0 →
        Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadTrace.embed x)
            (Cryptix.CertiAkita.QuadTrace.embed y) (Cryptix.CertiAkita.QuadTrace.blockIndex k i) =
          0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_mul_off

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_mul : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  0 < n →
    ∀ (x y : Cryptix.CertiAkita.QuadTrace.E F),
      Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadTrace.embed x)
          (Cryptix.CertiAkita.QuadTrace.embed y) =
        Cryptix.CertiAkita.QuadTrace.embed (x * y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_mul

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_zero : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (hn : 0 < n)
  (x : Cryptix.CertiAkita.QuadTrace.E F),
  Cryptix.CertiAkita.QuadTrace.embed x (Cryptix.CertiAkita.QuadTrace.offset hn 0) = x.re
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_zero

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_one : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (hn : 0 < n)
  (x : Cryptix.CertiAkita.QuadTrace.E F),
  Cryptix.CertiAkita.QuadTrace.embed x (Cryptix.CertiAkita.QuadTrace.offset hn 1) = x.im
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_one

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_three : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (hn : 0 < n)
  (x : Cryptix.CertiAkita.QuadTrace.E F),
  Cryptix.CertiAkita.QuadTrace.embed x (Cryptix.CertiAkita.QuadTrace.offset hn 3) = -x.im
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_three

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_off : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (x : Cryptix.CertiAkita.QuadTrace.E F) (j : Fin (4 * n)),
  ↑j ≠ 0 → ↑j ≠ n → ↑j ≠ 3 * n → Cryptix.CertiAkita.QuadTrace.embed x j = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_off

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_two : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (hn : 0 < n)
  (x : Cryptix.CertiAkita.QuadTrace.E F),
  Cryptix.CertiAkita.QuadTrace.embed x (Cryptix.CertiAkita.QuadTrace.offset hn 2) = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_two

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_injective : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  0 < n → Function.Injective Cryptix.CertiAkita.QuadTrace.embed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_injective

/--
info: @Cryptix.CertiAkita.QuadTrace.project_embed : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (hn : 0 < n),
  2 ≠ 0 →
    ∀ (x : Cryptix.CertiAkita.QuadTrace.E F),
      Cryptix.CertiAkita.QuadTrace.project hn (Cryptix.CertiAkita.QuadTrace.embed x) = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.project_embed

/--
info: @Cryptix.CertiAkita.QuadTrace.sigma_embed : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  0 < n →
    ∀ (x : Cryptix.CertiAkita.QuadTrace.E F),
      Cryptix.CertiAkita.QuadTrace.sigmaNeg (Cryptix.CertiAkita.QuadTrace.embed x) =
        Cryptix.CertiAkita.QuadTrace.embed x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.sigma_embed

/--
info: @Cryptix.CertiAkita.QuadTrace.embed_residue : ∀ {F : Type u_1} [inst : Field F] {n : ℕ}
  (x : Cryptix.CertiAkita.QuadTrace.E F) (a : Fin 4) (i : Fin n),
  ↑i ≠ 0 → Cryptix.CertiAkita.QuadTrace.blocks (Cryptix.CertiAkita.QuadTrace.embed x) a i = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.embed_residue

/--
info: @Cryptix.CertiAkita.QuadTrace.liftSlots_injective : ∀ {n : ℕ}, Function.Injective Cryptix.CertiAkita.QuadTrace.liftSlots
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.liftSlots_injective

/--
info: @Cryptix.CertiAkita.QuadTrace.liftPacked_injective : ∀ {n : ℕ},
  Function.Injective Cryptix.CertiAkita.QuadTrace.liftPacked
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.liftPacked_injective

/--
info: @Cryptix.CertiAkita.QuadTrace.model_psi : ∀ {n : ℕ} (v : Cryptix.CertiAkita.QuadRing.Slots n),
  Cryptix.CertiAkita.QuadTrace.liftPacked (Cryptix.CertiAkita.QuadRing.psi v) =
    Cryptix.CertiAkita.QuadTrace.psi (Cryptix.CertiAkita.QuadTrace.liftSlots v)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.model_psi

/--
info: @Cryptix.CertiAkita.QuadTrace.model_decode : ∀ {n : ℕ} (P : Cryptix.CertiAkita.QuadRing.Packed n),
  Cryptix.CertiAkita.QuadTrace.liftSlots (Cryptix.CertiAkita.QuadRing.decode P) =
    Cryptix.CertiAkita.QuadTrace.decode (Cryptix.CertiAkita.QuadTrace.liftPacked P)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.model_decode

/--
info: @Cryptix.CertiAkita.QuadTrace.model_dot : ∀ {n : ℕ} (v w : Cryptix.CertiAkita.QuadRing.Slots n),
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadRing.dot v w) =
    Cryptix.CertiAkita.QuadTrace.dot (Cryptix.CertiAkita.QuadTrace.liftSlots v)
      (Cryptix.CertiAkita.QuadTrace.liftSlots w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.model_dot

/--
info: @Cryptix.CertiAkita.QuadTrace.model_recover : ∀ {n : ℕ} (P Q : Cryptix.CertiAkita.QuadRing.Packed n),
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadRing.recover P Q) =
    Cryptix.CertiAkita.QuadTrace.recover (Cryptix.CertiAkita.QuadTrace.liftPacked P)
      (Cryptix.CertiAkita.QuadTrace.liftPacked Q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.model_recover

/--
info: @Cryptix.CertiAkita.QuadTrace.exec_decode_psi : ∀ {n : ℕ} (v : Cryptix.CertiAkita.QuadRing.Slots n),
  Cryptix.CertiAkita.QuadRing.decode (Cryptix.CertiAkita.QuadRing.psi v) = v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.exec_decode_psi

/--
info: @Cryptix.CertiAkita.QuadTrace.exec_psi_decode : ∀ {n : ℕ} (P : Cryptix.CertiAkita.QuadRing.Packed n),
  Cryptix.CertiAkita.QuadRing.psi (Cryptix.CertiAkita.QuadRing.decode P) = P
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.exec_psi_decode

/--
info: @Cryptix.CertiAkita.QuadTrace.exec_recover_psi : ∀ {n : ℕ} (v w : Cryptix.CertiAkita.QuadRing.Slots n),
  Cryptix.CertiAkita.QuadRing.recover (Cryptix.CertiAkita.QuadRing.psi v) (Cryptix.CertiAkita.QuadRing.psi w) =
    Cryptix.CertiAkita.QuadRing.dot v w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.exec_recover_psi

/--
info: @Cryptix.CertiAkita.QuadTrace.model_recover_flat : ∀ {n : ℕ} (hn : 0 < n) (P Q : Cryptix.CertiAkita.QuadRing.Packed n),
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadRing.recover P Q) =
    Cryptix.CertiAkita.QuadTrace.project hn
      (Cryptix.CertiAkita.QuadTrace.convolution
        (Cryptix.CertiAkita.QuadTrace.flatten (Cryptix.CertiAkita.QuadTrace.liftPacked P))
        (Cryptix.CertiAkita.QuadTrace.sigmaNeg
          (Cryptix.CertiAkita.QuadTrace.flatten (Cryptix.CertiAkita.QuadTrace.liftPacked Q))))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.model_recover_flat

/--
info: @Cryptix.CertiAkita.QuadTrace.model_psi_trace : ∀ {n : ℕ} (hn : 0 < n) (v w : Cryptix.CertiAkita.QuadRing.Slots n),
  Cryptix.CertiAkita.QuadTrace.project hn
      (Cryptix.CertiAkita.QuadTrace.convolution
        (Cryptix.CertiAkita.QuadTrace.flatten
          (Cryptix.CertiAkita.QuadTrace.liftPacked (Cryptix.CertiAkita.QuadRing.psi v)))
        (Cryptix.CertiAkita.QuadTrace.sigmaNeg
          (Cryptix.CertiAkita.QuadTrace.flatten
            (Cryptix.CertiAkita.QuadTrace.liftPacked (Cryptix.CertiAkita.QuadRing.psi w))))) =
    Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadRing.dot v w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.model_psi_trace

/--
info: @Cryptix.CertiAkita.QuadTrace.blockIndex_val : ∀ {n : ℕ} (a : Fin 4) (i : Fin n),
  ↑(Cryptix.CertiAkita.QuadTrace.blockIndex a i) = ↑a * n + ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.blockIndex_val

/--
info: @Cryptix.CertiAkita.QuadTrace.offset_val : ∀ {n : ℕ} (hn : 0 < n) (k : Fin 4),
  ↑(Cryptix.CertiAkita.QuadTrace.offset hn k) = ↑k * n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.offset_val

/--
info: @Cryptix.CertiAkita.QuadTrace.flatten_index : ∀ {F : Type u_1} {n : ℕ} (P : Cryptix.CertiAkita.QuadTrace.Packed F n)
  (a : Fin 4) (i : Fin n), Cryptix.CertiAkita.QuadTrace.flatten P (Cryptix.CertiAkita.QuadTrace.blockIndex a i) = P a i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.flatten_index

/--
info: @Cryptix.CertiAkita.QuadTrace.blocks_flatten : ∀ {F : Type u_1} {n : ℕ} (P : Cryptix.CertiAkita.QuadTrace.Packed F n),
  Cryptix.CertiAkita.QuadTrace.blocks (Cryptix.CertiAkita.QuadTrace.flatten P) = P
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.blocks_flatten

/--
info: @Cryptix.CertiAkita.QuadTrace.flatten_blocks : ∀ {F : Type u_1} {n : ℕ} (P : Fin (4 * n) → F),
  Cryptix.CertiAkita.QuadTrace.flatten (Cryptix.CertiAkita.QuadTrace.blocks P) = P
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.flatten_blocks

/--
info: @Cryptix.CertiAkita.QuadTrace.shift_flat : ∀ {F : Type u_1} {n : ℕ} [inst : Field F] (hn : 0 < n) (P : Fin (4 * n) → F)
  (k a : Fin 4) (i : Fin n),
  Cryptix.CertiAkita.QuadTrace.shifted P (Cryptix.CertiAkita.QuadTrace.offset hn k)
      (Cryptix.CertiAkita.QuadTrace.blockIndex a i) =
    Cryptix.CertiAkita.QuadTrace.shiftBlock (Cryptix.CertiAkita.QuadTrace.blocks P) k a i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.shift_flat

/--
info: @Cryptix.CertiAkita.QuadTrace.coeff_flat : ∀ {F : Type u_1} {n : ℕ} [inst : Field F] (hn : 0 < n)
  (P Q : Fin (4 * n) → F) (k : Fin 4),
  Cryptix.CertiAkita.QuadTrace.coeff (Cryptix.CertiAkita.QuadTrace.blocks P) (Cryptix.CertiAkita.QuadTrace.blocks Q) k =
    Cryptix.CertiAkita.QuadTrace.convolution P (Cryptix.CertiAkita.QuadTrace.sigmaNeg Q)
      (Cryptix.CertiAkita.QuadTrace.offset hn k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.coeff_flat

/--
info: @Cryptix.CertiAkita.QuadTrace.project_eq : ∀ {F : Type u_1} {n : ℕ} [inst : Field F] (hn : 0 < n)
  (P Q : Fin (4 * n) → F),
  Cryptix.CertiAkita.QuadTrace.project hn
      (Cryptix.CertiAkita.QuadTrace.convolution P (Cryptix.CertiAkita.QuadTrace.sigmaNeg Q)) =
    Cryptix.CertiAkita.QuadTrace.normalized (Cryptix.CertiAkita.QuadTrace.blocks P)
      (Cryptix.CertiAkita.QuadTrace.blocks Q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.project_eq

/--
info: @Cryptix.CertiAkita.QuadTrace.normalized_flat : ∀ {F : Type u_1} {n : ℕ} [inst : Field F] (hn : 0 < n),
  2 ≠ 0 →
    ∀ (P Q : Fin (4 * n) → F),
      Cryptix.CertiAkita.QuadTrace.project hn
          (Cryptix.CertiAkita.QuadTrace.convolution P (Cryptix.CertiAkita.QuadTrace.sigmaNeg Q)) =
        Cryptix.CertiAkita.QuadTrace.recover (Cryptix.CertiAkita.QuadTrace.blocks P)
          (Cryptix.CertiAkita.QuadTrace.blocks Q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.normalized_flat

/--
info: @Cryptix.CertiAkita.QuadTrace.project_psi : ∀ {F : Type u_1} {n : ℕ} [inst : Field F] (hn : 0 < n),
  2 ≠ 0 →
    ∀ (L R : Cryptix.CertiAkita.QuadTrace.Slots F n),
      Cryptix.CertiAkita.QuadTrace.project hn
          (Cryptix.CertiAkita.QuadTrace.convolution
            (Cryptix.CertiAkita.QuadTrace.flatten (Cryptix.CertiAkita.QuadTrace.psi L))
            (Cryptix.CertiAkita.QuadTrace.sigmaNeg
              (Cryptix.CertiAkita.QuadTrace.flatten (Cryptix.CertiAkita.QuadTrace.psi R)))) =
        Cryptix.CertiAkita.QuadTrace.dot L R
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.project_psi

/--
info: @Cryptix.CertiAkita.QuadTrace.trace_coordinates : ∀ {F : Type u_1} {n : ℕ} [inst : Field F] (hn : 0 < n),
  2 ≠ 0 →
    ∀ (P Q : Fin (4 * n) → F),
      have C := Cryptix.CertiAkita.QuadTrace.convolution P (Cryptix.CertiAkita.QuadTrace.sigmaNeg Q);
      have z :=
        Cryptix.CertiAkita.QuadTrace.recover (Cryptix.CertiAkita.QuadTrace.blocks P)
          (Cryptix.CertiAkita.QuadTrace.blocks Q);
      z.re = C ⟨0, Decidable.byContradiction fun a => Cryptix.CertiAkita.QuadTrace.trace_coordinates._proof_1 hn a⟩ ∧
        z.im =
          (C ⟨n, Decidable.byContradiction fun a => Cryptix.CertiAkita.QuadTrace.trace_coordinates._proof_2 hn a⟩ -
              C
                ⟨3 * n,
                  Decidable.byContradiction fun a => Cryptix.CertiAkita.QuadTrace.trace_coordinates._proof_3 hn a⟩) /
            2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.trace_coordinates

/--
info: @Cryptix.CertiAkita.QuadTrace.raw_support : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (hn : 0 < n),
  (∃ s, n = 2 ^ s) →
    2 ≠ 0 →
      ∀ (C : Fin (4 * n) → F) (k : Fin (4 * n)),
        Cryptix.CertiAkita.QuadTrace.rawTrace C k =
          ∑ a,
            C (Cryptix.CertiAkita.QuadTrace.offset hn a) *
              Cryptix.CertiAkita.QuadTrace.rawBasis (↑(Cryptix.CertiAkita.QuadTrace.offset hn a)) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.raw_support

/--
info: @Cryptix.CertiAkita.QuadTrace.raw_eq_scale : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (hn : 0 < n),
  (∃ s, n = 2 ^ s) →
    2 ≠ 0 →
      ∀ (C : Fin (4 * n) → F), Cryptix.CertiAkita.QuadTrace.rawTrace C = Cryptix.CertiAkita.QuadTrace.scaleTrace C hn
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.raw_eq_scale

/--
info: @Cryptix.CertiAkita.QuadTrace.raw_psi : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  0 < n →
    (∃ s, n = 2 ^ s) →
      2 ≠ 0 →
        ∀ (L R : Cryptix.CertiAkita.QuadTrace.Slots F n),
          Cryptix.CertiAkita.QuadTrace.rawTrace
              (Cryptix.CertiAkita.QuadTrace.convolution
                (Cryptix.CertiAkita.QuadTrace.flatten (Cryptix.CertiAkita.QuadTrace.psi L))
                (Cryptix.CertiAkita.QuadTrace.sigmaNeg
                  (Cryptix.CertiAkita.QuadTrace.flatten (Cryptix.CertiAkita.QuadTrace.psi R)))) =
            fun k => ↑(2 * n) * Cryptix.CertiAkita.QuadTrace.embed (Cryptix.CertiAkita.QuadTrace.dot L R) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.raw_psi

/--
info: @Cryptix.CertiAkita.QuadTrace.scale_ne_zero : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  (∃ s, n = 2 ^ s) → 2 ≠ 0 → ↑(2 * n) ≠ 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.scale_ne_zero

/--
info: @Cryptix.CertiAkita.QuadTrace.raw_check_iff : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (hn : 0 < n),
  (∃ s, n = 2 ^ s) →
    2 ≠ 0 →
      ∀ (C : Fin (4 * n) → F) (z : Cryptix.CertiAkita.QuadTrace.E F),
        (Cryptix.CertiAkita.QuadTrace.rawTrace C = fun k => ↑(2 * n) * Cryptix.CertiAkita.QuadTrace.embed z k) ↔
          Cryptix.CertiAkita.QuadTrace.project hn C = z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.raw_check_iff

/--
info: Cryptix.CertiAkita.QuadTrace.half_shift : ∀ (s i : ℕ), ¬2 ^ s ∣ i → ∃ t u, 8 * ↑t * i = 4 * 2 ^ s + 8 * 2 ^ s * u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.half_shift

/--
info: @Cryptix.CertiAkita.QuadTrace.translate_exponent : ∀ {n : ℕ} {t : Fin n} {i u : ℕ},
  8 * ↑t * i = 4 * n + 8 * n * u → ∀ (j : Fin n) (c : ℕ), (8 * ↑(j + t) + c) * i ≡ (8 * ↑j + c) * i + 4 * n [MOD 8 * n]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.translate_exponent

/--
info: @Cryptix.CertiAkita.QuadTrace.phase_zero : ∀ {n : ℕ} {F : Type u_1} [inst : Field F],
  0 < n →
    (∃ s, n = 2 ^ s) →
      2 ≠ 0 →
        ∀ (i c : ℕ), ¬n ∣ i → ∀ (k : Fin (4 * n)), ∑ j, Cryptix.CertiAkita.QuadTrace.monomial ((8 * ↑j + c) * i) k = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.phase_zero

/--
info: @Cryptix.CertiAkita.QuadTrace.rawBasis_zero_of_not_dvd : ∀ {n : ℕ} {F : Type u_1} [inst : Field F],
  0 < n →
    (∃ s, n = 2 ^ s) → 2 ≠ 0 → ∀ (i : ℕ), ¬n ∣ i → ∀ (k : Fin (4 * n)), Cryptix.CertiAkita.QuadTrace.rawBasis i k = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.rawBasis_zero_of_not_dvd

/--
info: @Cryptix.CertiAkita.QuadTrace.raw_sum : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (C : Fin (4 * n) → F)
  (k : Fin (4 * n)), Cryptix.CertiAkita.QuadTrace.rawTrace C k = ∑ i, C i * Cryptix.CertiAkita.QuadTrace.rawBasis (↑i) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.raw_sum

/--
info: @Cryptix.CertiAkita.QuadTrace.monomial_mod : ∀ {F : Type u_1} [inst : Field F] {n a b : ℕ} (k : Fin (4 * n)),
  a ≡ b [MOD 8 * n] → Cryptix.CertiAkita.QuadTrace.monomial a k = Cryptix.CertiAkita.QuadTrace.monomial b k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.monomial_mod

/--
info: @Cryptix.CertiAkita.QuadTrace.monomial_low : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (k : Fin (4 * n)) {e : ℕ},
  e < 4 * n → Cryptix.CertiAkita.QuadTrace.monomial e k = if ↑k = e then 1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.monomial_low

/--
info: @Cryptix.CertiAkita.QuadTrace.monomial_flip : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (e : ℕ) (k : Fin (4 * n)),
  Cryptix.CertiAkita.QuadTrace.monomial (e + 4 * n) k = -Cryptix.CertiAkita.QuadTrace.monomial e k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.monomial_flip

/--
info: @Cryptix.CertiAkita.QuadTrace.phase_multiple : ∀ {F : Type u_1} [inst : Field F] {n : ℕ} (j c a : ℕ) (k : Fin (4 * n)),
  Cryptix.CertiAkita.QuadTrace.monomial ((8 * j + c) * (a * n)) k = Cryptix.CertiAkita.QuadTrace.monomial (c * a * n) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.phase_multiple

/--
info: @Cryptix.CertiAkita.QuadTrace.raw_multiple : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  0 < n →
    ∀ (a : ℕ) (k : Fin (4 * n)),
      Cryptix.CertiAkita.QuadTrace.rawBasis (a * n) k =
        ↑n * (Cryptix.CertiAkita.QuadTrace.monomial (a * n) k + Cryptix.CertiAkita.QuadTrace.monomial (7 * a * n) k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.raw_multiple

/--
info: @Cryptix.CertiAkita.QuadTrace.raw_zero : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  0 < n →
    ∀ (k : Fin (4 * n)),
      Cryptix.CertiAkita.QuadTrace.rawBasis 0 k =
        ↑n * (Cryptix.CertiAkita.QuadTrace.mask k 0 + Cryptix.CertiAkita.QuadTrace.mask k 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.raw_zero

/--
info: @Cryptix.CertiAkita.QuadTrace.raw_one : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  0 < n →
    ∀ (k : Fin (4 * n)),
      Cryptix.CertiAkita.QuadTrace.rawBasis n k =
        ↑n * (Cryptix.CertiAkita.QuadTrace.mask k n - Cryptix.CertiAkita.QuadTrace.mask k (3 * n))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.raw_one

/--
info: @Cryptix.CertiAkita.QuadTrace.raw_two : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  0 < n → ∀ (k : Fin (4 * n)), Cryptix.CertiAkita.QuadTrace.rawBasis (2 * n) k = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.raw_two

/--
info: @Cryptix.CertiAkita.QuadTrace.raw_three : ∀ {F : Type u_1} [inst : Field F] {n : ℕ},
  0 < n →
    ∀ (k : Fin (4 * n)),
      Cryptix.CertiAkita.QuadTrace.rawBasis (3 * n) k =
        ↑n * (Cryptix.CertiAkita.QuadTrace.mask k (3 * n) - Cryptix.CertiAkita.QuadTrace.mask k n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadTrace.raw_three

/--
info: 'Cryptix.CertiAkita.QuadProduct.fixture_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.fixture_iff

/--
info: 'Cryptix.CertiAkita.QuadProduct.fixture_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.fixture_valid

/--
info: 'Cryptix.CertiAkita.QuadProduct.stride_spec' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.stride_spec

/--
info: 'Cryptix.CertiAkita.QuadProduct.decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.decode_iff

/--
info: 'Cryptix.CertiAkita.QuadProduct.encodeRow_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.encodeRow_size

/--
info: 'Cryptix.CertiAkita.QuadProduct.encodeRow_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.encodeRow_at

/--
info: 'Cryptix.CertiAkita.QuadProduct.encode_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.encode_size

/--
info: 'Cryptix.CertiAkita.QuadProduct.flatten_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.flatten_at

/--
info: 'Cryptix.CertiAkita.QuadProduct.model_flatten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.model_flatten

/--
info: 'Cryptix.CertiAkita.QuadProduct.model_project' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.model_project

/--
info: 'Cryptix.CertiAkita.QuadProduct.model_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.model_scaled

/--
info: 'Cryptix.CertiAkita.QuadProduct.compute_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.compute_left

/--
info: 'Cryptix.CertiAkita.QuadProduct.compute_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.compute_right

/--
info: 'Cryptix.CertiAkita.QuadProduct.compute_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.compute_product

/--
info: 'Cryptix.CertiAkita.QuadProduct.compute_recovered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.compute_recovered

/--
info: 'Cryptix.CertiAkita.QuadProduct.compute_project' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.compute_project

/--
info: 'Cryptix.CertiAkita.QuadProduct.compute_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.compute_raw

/--
info: 'Cryptix.CertiAkita.QuadProduct.compute_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.compute_coordinates

/--
info: 'Cryptix.CertiAkita.QuadProduct.compute_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.compute_agrees

/--
info: 'Cryptix.CertiAkita.QuadProduct.mul_convolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.mul_convolution

/--
info: 'Cryptix.CertiAkita.QuadProduct.model_sigmaNeg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.model_sigmaNeg

/--
info: 'Cryptix.CertiAkita.QuadProduct.get_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.get_vector

/--
info: 'Cryptix.CertiAkita.QuadProduct.multiply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.multiply_eq

/--
info: 'Cryptix.CertiAkita.QuadProduct.model_multiply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.model_multiply

/--
info: 'Cryptix.CertiAkita.QuadProduct.model_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadProduct.model_product

/--
info: 'Cryptix.CertiAkita.QuadTrace.psi_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.psi_zero

/--
info: 'Cryptix.CertiAkita.QuadTrace.psi_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.psi_one

/--
info: 'Cryptix.CertiAkita.QuadTrace.psi_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.psi_two

/--
info: 'Cryptix.CertiAkita.QuadTrace.psi_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.psi_three

/--
info: 'Cryptix.CertiAkita.QuadTrace.lane_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.lane_zero

/--
info: 'Cryptix.CertiAkita.QuadTrace.lane_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.lane_one

/--
info: 'Cryptix.CertiAkita.QuadTrace.lane_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.lane_two

/--
info: 'Cryptix.CertiAkita.QuadTrace.lane_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.lane_three

/--
info: 'Cryptix.CertiAkita.QuadTrace.lane_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.lane_real

/--
info: 'Cryptix.CertiAkita.QuadTrace.lane_imag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.lane_imag

/--
info: 'Cryptix.CertiAkita.QuadTrace.coeff_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.coeff_real

/--
info: 'Cryptix.CertiAkita.QuadTrace.coeff_imag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.coeff_imag

/--
info: 'Cryptix.CertiAkita.QuadTrace.normalized_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.normalized_psi

/--
info: 'Cryptix.CertiAkita.QuadTrace.normalized_eq_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.normalized_eq_recover

/--
info: 'Cryptix.CertiAkita.QuadTrace.opposite_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.opposite_twice

/--
info: 'Cryptix.CertiAkita.QuadTrace.sigmaNeg_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.sigmaNeg_twice

/--
info: 'Cryptix.CertiAkita.QuadTrace.inverse_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.inverse_term

/--
info: 'Cryptix.CertiAkita.QuadTrace.convolution_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.convolution_inverse

/--
info: 'Cryptix.CertiAkita.QuadTrace.decode_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.decode_psi

/--
info: 'Cryptix.CertiAkita.QuadTrace.psi_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.psi_decode

/--
info: 'Cryptix.CertiAkita.QuadTrace.recover_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.recover_psi

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_unit

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_add

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_mul_offset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_mul_offset

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_mul_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_mul_off

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_mul

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_zero

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_one

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_three

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_off

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_two

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_injective

/--
info: 'Cryptix.CertiAkita.QuadTrace.project_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.project_embed

/--
info: 'Cryptix.CertiAkita.QuadTrace.sigma_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.sigma_embed

/--
info: 'Cryptix.CertiAkita.QuadTrace.embed_residue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.embed_residue

/--
info: 'Cryptix.CertiAkita.QuadTrace.liftSlots_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.liftSlots_injective

/--
info: 'Cryptix.CertiAkita.QuadTrace.liftPacked_injective' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.liftPacked_injective

/--
info: 'Cryptix.CertiAkita.QuadTrace.model_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.model_psi

/--
info: 'Cryptix.CertiAkita.QuadTrace.model_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.model_decode

/--
info: 'Cryptix.CertiAkita.QuadTrace.model_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.model_dot

/--
info: 'Cryptix.CertiAkita.QuadTrace.model_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.model_recover

/--
info: 'Cryptix.CertiAkita.QuadTrace.exec_decode_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.exec_decode_psi

/--
info: 'Cryptix.CertiAkita.QuadTrace.exec_psi_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.exec_psi_decode

/--
info: 'Cryptix.CertiAkita.QuadTrace.exec_recover_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.exec_recover_psi

/--
info: 'Cryptix.CertiAkita.QuadTrace.model_recover_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.model_recover_flat

/--
info: 'Cryptix.CertiAkita.QuadTrace.model_psi_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.model_psi_trace

/--
info: 'Cryptix.CertiAkita.QuadTrace.blockIndex_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.blockIndex_val

/--
info: 'Cryptix.CertiAkita.QuadTrace.offset_val' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.offset_val

/--
info: 'Cryptix.CertiAkita.QuadTrace.flatten_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.flatten_index

/--
info: 'Cryptix.CertiAkita.QuadTrace.blocks_flatten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.blocks_flatten

/--
info: 'Cryptix.CertiAkita.QuadTrace.flatten_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.flatten_blocks

/--
info: 'Cryptix.CertiAkita.QuadTrace.shift_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.shift_flat

/--
info: 'Cryptix.CertiAkita.QuadTrace.coeff_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.coeff_flat

/--
info: 'Cryptix.CertiAkita.QuadTrace.project_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.project_eq

/--
info: 'Cryptix.CertiAkita.QuadTrace.normalized_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.normalized_flat

/--
info: 'Cryptix.CertiAkita.QuadTrace.project_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.project_psi

/--
info: 'Cryptix.CertiAkita.QuadTrace.trace_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.trace_coordinates

/--
info: 'Cryptix.CertiAkita.QuadTrace.raw_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.raw_support

/--
info: 'Cryptix.CertiAkita.QuadTrace.raw_eq_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.raw_eq_scale

/--
info: 'Cryptix.CertiAkita.QuadTrace.raw_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.raw_psi

/--
info: 'Cryptix.CertiAkita.QuadTrace.scale_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.scale_ne_zero

/--
info: 'Cryptix.CertiAkita.QuadTrace.raw_check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.raw_check_iff

/--
info: 'Cryptix.CertiAkita.QuadTrace.half_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.half_shift

/--
info: 'Cryptix.CertiAkita.QuadTrace.translate_exponent' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.translate_exponent

/--
info: 'Cryptix.CertiAkita.QuadTrace.phase_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.phase_zero

/--
info: 'Cryptix.CertiAkita.QuadTrace.rawBasis_zero_of_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.rawBasis_zero_of_not_dvd

/--
info: 'Cryptix.CertiAkita.QuadTrace.raw_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.raw_sum

/--
info: 'Cryptix.CertiAkita.QuadTrace.monomial_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.monomial_mod

/--
info: 'Cryptix.CertiAkita.QuadTrace.monomial_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.monomial_low

/--
info: 'Cryptix.CertiAkita.QuadTrace.monomial_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.monomial_flip

/--
info: 'Cryptix.CertiAkita.QuadTrace.phase_multiple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.phase_multiple

/--
info: 'Cryptix.CertiAkita.QuadTrace.raw_multiple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.raw_multiple

/--
info: 'Cryptix.CertiAkita.QuadTrace.raw_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.raw_zero

/--
info: 'Cryptix.CertiAkita.QuadTrace.raw_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.raw_one

/--
info: 'Cryptix.CertiAkita.QuadTrace.raw_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.raw_two

/--
info: 'Cryptix.CertiAkita.QuadTrace.raw_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadTrace.raw_three
