import CryptixProofs.CertiAkita.QuadFoldHonest

/-! The two p275 matrix images, recomposition and binding alternatives. -/

set_option pp.proofs true
set_option pp.proofs.threshold 4096

/--
info: def Cryptix.CertiAkita.QuadCompress.matrix : Array Cryptix.CertiAkita.QuadField.F →
  (d n : ℕ) → Cryptix.CertiAkita.RingMatrix Cryptix.CertiAkita.QuadField.p d 1 n :=
fun setup d n => Cryptix.CertiAkita.Poly.setupMatrix (fun i => setup.getD i 0) d 1 n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCompress.matrix

/--
info: def Cryptix.CertiAkita.QuadCompress.digits : {m : ℕ} →
  [NeZero m] →
    (d n : ℕ) →
      Vector Cryptix.CertiAkita.QuadField.F m → Fin n → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d :=
fun {m} [NeZero m] d n x j k =>
  let addr := ↑j * d + ↑k;
  have slot := ⟨addr % m, Cryptix.CertiAkita.QuadCompress.digits._proof_1 d n j k⟩;
  Cryptix.CertiAkita.Gadget.binary 128 (x.get slot) (addr / m)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCompress.digits

/--
info: def Cryptix.CertiAkita.QuadCompress.row : {m : ℕ} →
  [NeZero m] →
    Array Cryptix.CertiAkita.QuadField.F →
      (d : ℕ) → ℕ → Vector Cryptix.CertiAkita.QuadField.F m → Vector Cryptix.CertiAkita.QuadField.F d :=
fun {m} [NeZero m] setup d n x =>
  Cryptix.CertiAkita.Poly.Packed.row (Cryptix.CertiAkita.QuadCompress.matrix setup d n 0)
    (Cryptix.CertiAkita.QuadCompress.digits d n x)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCompress.row

/--
info: def Cryptix.CertiAkita.QuadCompress.first : Array Cryptix.CertiAkita.QuadField.F →
  Vector Cryptix.CertiAkita.QuadField.F 256 → Vector Cryptix.CertiAkita.QuadField.F 32 :=
fun setup raw => Cryptix.CertiAkita.QuadCompress.row setup 32 1024 raw
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCompress.first

/--
info: def Cryptix.CertiAkita.QuadCompress.second : Array Cryptix.CertiAkita.QuadField.F →
  Vector Cryptix.CertiAkita.QuadField.F 32 → Vector Cryptix.CertiAkita.QuadField.F 16 :=
fun setup mid => Cryptix.CertiAkita.QuadCompress.row setup 16 256 mid
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCompress.second

/--
info: def Cryptix.CertiAkita.QuadCompress.compress : Array Cryptix.CertiAkita.QuadField.F →
  Vector Cryptix.CertiAkita.QuadField.F 256 → Vector Cryptix.CertiAkita.QuadField.F 16 :=
fun setup raw => Cryptix.CertiAkita.QuadCompress.second setup (Cryptix.CertiAkita.QuadCompress.first setup raw)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCompress.compress

/--
info: def Cryptix.CertiAkita.QuadCompress.compress? : Array Cryptix.CertiAkita.QuadField.F →
  Vector Cryptix.CertiAkita.QuadField.F 256 → Option (Vector Cryptix.CertiAkita.QuadField.F 16) :=
fun setup raw => if 32768 ≤ setup.size then some (Cryptix.CertiAkita.QuadCompress.compress setup raw) else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCompress.compress?

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.digit : Cryptix.CertiAkita.QuadField.F → ℕ → Cryptix.CertiAkita.QuadField.F :=
fun x i => Cryptix.CertiAkita.Gadget.balanced 32768 8 x i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.digit

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.matrix : Array Cryptix.CertiAkita.QuadField.F →
  (d width : ℕ) → Cryptix.CertiAkita.RingMatrix Cryptix.CertiAkita.QuadField.p d 1 (8 * width) :=
fun setup d width x j k => setup.getD (↑j * d + ↑k) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.matrix

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.digits : Array Cryptix.CertiAkita.QuadField.F →
  (d width : ℕ) → ℕ → Fin (8 * width) → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d :=
fun v d width start j k => Cryptix.CertiAkita.QuadMatrixCommit.digit (v.getD ((start + ↑j / 8) * d + ↑k) 0) (↑j % 8)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.digits

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.row : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → (d : ℕ) → ℕ → ℕ → Vector Cryptix.CertiAkita.QuadField.F d :=
fun setup v d width start =>
  Cryptix.CertiAkita.Poly.Packed.row (Cryptix.CertiAkita.QuadMatrixCommit.matrix setup d width 0)
    (Cryptix.CertiAkita.QuadMatrixCommit.digits v d width start)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.row

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.inner : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → ℕ → ℕ → Vector Cryptix.CertiAkita.QuadField.F 1024 :=
fun setup cells m block => Cryptix.CertiAkita.QuadMatrixCommit.row setup cells 1024 m (block * m)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.inner

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.images : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → ℕ → ℕ → Array Cryptix.CertiAkita.QuadField.F :=
fun setup cells m n => (Vector.ofFn fun b => Cryptix.CertiAkita.QuadMatrixCommit.inner setup cells m ↑b).flatten.toArray
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.images

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.outer : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → ℕ → Vector Cryptix.CertiAkita.QuadField.F 256 :=
fun setup imgs n => Cryptix.CertiAkita.QuadMatrixCommit.row setup imgs 256 (4 * n) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.outer

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.inner? : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → ℕ → ℕ → Option (Array Cryptix.CertiAkita.QuadField.F) :=
fun setup cells m block =>
  if 0 < m ∧ 8 * m * 1024 ≤ setup.size then some (Cryptix.CertiAkita.QuadMatrixCommit.inner setup cells m block).toArray
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.inner?

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.outer? : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → ℕ → Option (Array Cryptix.CertiAkita.QuadField.F) :=
fun setup imgs n =>
  if 0 < n ∧ 8 * (4 * n) * 256 ≤ setup.size ∧ imgs.size = n * 1024 then
    some (Cryptix.CertiAkita.QuadMatrixCommit.outer setup imgs n).toArray
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.outer?

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.commit? : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → ℕ → ℕ → Option (Array Cryptix.CertiAkita.QuadField.F) :=
fun setup cells m n =>
  if 0 < m ∧ 0 < n ∧ 8 * m * 1024 ≤ setup.size ∧ 8 * (4 * n) * 256 ≤ setup.size ∧ cells.size ≤ n * m * 1024 then
    some
      (Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n)
          n).toArray
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.commit?

/--
info: def Cryptix.CertiAkita.QuadCompress.Disagreement : Array Cryptix.CertiAkita.QuadField.F →
  ℕ →
    ℕ →
      {m : ℕ} → [NeZero m] → Vector Cryptix.CertiAkita.QuadField.F m → Vector Cryptix.CertiAkita.QuadField.F m → Prop :=
fun setup d n {m} [NeZero m] x y =>
  (∃ j k, Cryptix.CertiAkita.QuadCompress.digits d n x j k ≠ Cryptix.CertiAkita.QuadCompress.digits d n y j k) ∧
    Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.QuadCompress.matrix setup d n)
        (Cryptix.CertiAkita.QuadCompress.digits d n x) 0 =
      Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.QuadCompress.matrix setup d n)
        (Cryptix.CertiAkita.QuadCompress.digits d n y) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCompress.Disagreement

/--
info: def Cryptix.CertiAkita.QuadCompress.Collision : Array Cryptix.CertiAkita.QuadField.F →
  Vector Cryptix.CertiAkita.QuadField.F 256 → Vector Cryptix.CertiAkita.QuadField.F 256 → Prop :=
fun setup x y =>
  Cryptix.CertiAkita.QuadCompress.Disagreement setup 32 1024 x y ∨
    Cryptix.CertiAkita.QuadCompress.Disagreement setup 16 256 (Cryptix.CertiAkita.QuadCompress.first setup x)
      (Cryptix.CertiAkita.QuadCompress.first setup y)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCompress.Collision

/--
info: def Cryptix.CertiAkita.QuadCompress.position : {m d n : ℕ} → n * d = 128 * m → Fin 128 × Fin m ≃ Fin n × Fin d :=
fun {m d n} shape =>
  (finProdFinEquiv.trans (finCongr (Cryptix.CertiAkita.QuadCompress.position._proof_1 shape))).trans
    finProdFinEquiv.symm
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCompress.position

/--
info: def Cryptix.CertiAkita.QuadCompress.formula : {m d : ℕ} →
  [NeZero m] →
    Array Cryptix.CertiAkita.QuadField.F →
      ℕ → Vector Cryptix.CertiAkita.QuadField.F m → Fin d → Cryptix.CertiAkita.QuadField.K :=
fun {m d} [NeZero m] setup n x k =>
  ∑ j,
    Cryptix.CertiAkita.QuadTrace.convolution
      (Cryptix.CertiAkita.QuadProduct.lift (Cryptix.CertiAkita.QuadCompress.digits d n x j))
      (fun r => Cryptix.CertiAkita.QuadField.scalar (setup.getD (↑j * d + ↑r) 0)) k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadCompress.formula

/--
info: structure Cryptix.CertiAkita.QuadMatrixCommit.Equations (setup cells : Array Cryptix.CertiAkita.QuadField.F) (m n : ℕ)
  (out : Array Cryptix.CertiAkita.QuadField.F) (T : Fin n → Fin 1024 → Cryptix.CertiAkita.QuadField.F) : Prop
number of parameters: 6
fields:
  Cryptix.CertiAkita.QuadMatrixCommit.Equations.first : ∀ (b : Fin n) (k : Fin 1024),
      Cryptix.CertiAkita.QuadField.scalar (T b k) = Cryptix.CertiAkita.QuadMatrixCommit.innerValue setup cells m (↑b) k
  Cryptix.CertiAkita.QuadMatrixCommit.Equations.second : ∀ (k : Fin 256),
      Option.map Cryptix.CertiAkita.QuadField.scalar out[↑k]? =
        some (Cryptix.CertiAkita.QuadMatrixCommit.outerValue setup T k)
constructor:
  Cryptix.CertiAkita.QuadMatrixCommit.Equations.mk {setup cells : Array Cryptix.CertiAkita.QuadField.F} {m n : ℕ}
    {out : Array Cryptix.CertiAkita.QuadField.F} {T : Fin n → Fin 1024 → Cryptix.CertiAkita.QuadField.F}
    (first :
      ∀ (b : Fin n) (k : Fin 1024),
        Cryptix.CertiAkita.QuadField.scalar (T b k) =
          Cryptix.CertiAkita.QuadMatrixCommit.innerValue setup cells m (↑b) k)
    (second :
      ∀ (k : Fin 256),
        Option.map Cryptix.CertiAkita.QuadField.scalar out[↑k]? =
          some (Cryptix.CertiAkita.QuadMatrixCommit.outerValue setup T k)) :
    Cryptix.CertiAkita.QuadMatrixCommit.Equations setup cells m n out T
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.Equations

/--
info: structure Cryptix.CertiAkita.QuadMatrixCommit.Receipt (setup cells : Array Cryptix.CertiAkita.QuadField.F) (m n : ℕ)
  (out : Array Cryptix.CertiAkita.QuadField.F) : Prop
number of parameters: 5
fields:
  Cryptix.CertiAkita.QuadMatrixCommit.Receipt.shape : Cryptix.CertiAkita.QuadMatrixCommit.Shape setup cells m n
  Cryptix.CertiAkita.QuadMatrixCommit.Receipt.size : out.size = 256
  Cryptix.CertiAkita.QuadMatrixCommit.Receipt.rows : ∃ T,
      Cryptix.CertiAkita.QuadMatrixCommit.Equations setup cells m n out T
constructor:
  Cryptix.CertiAkita.QuadMatrixCommit.Receipt.mk {setup cells : Array Cryptix.CertiAkita.QuadField.F} {m n : ℕ}
    {out : Array Cryptix.CertiAkita.QuadField.F} (shape : Cryptix.CertiAkita.QuadMatrixCommit.Shape setup cells m n)
    (size : out.size = 256) (rows : ∃ T, Cryptix.CertiAkita.QuadMatrixCommit.Equations setup cells m n out T) :
    Cryptix.CertiAkita.QuadMatrixCommit.Receipt setup cells m n out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.Receipt

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.Collision : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → Array Cryptix.CertiAkita.QuadField.F → ℕ → ℕ → Prop :=
fun setup x y m n =>
  (∃ b,
      Cryptix.CertiAkita.QuadMatrixCommit.digits x 1024 m (↑b * m) ≠
          Cryptix.CertiAkita.QuadMatrixCommit.digits y 1024 m (↑b * m) ∧
        Cryptix.CertiAkita.QuadMatrixCommit.inner setup x m ↑b =
          Cryptix.CertiAkita.QuadMatrixCommit.inner setup y m ↑b) ∨
    Cryptix.CertiAkita.QuadMatrixCommit.digits (Cryptix.CertiAkita.QuadMatrixCommit.images setup x m n) 256 (4 * n) 0 ≠
        Cryptix.CertiAkita.QuadMatrixCommit.digits (Cryptix.CertiAkita.QuadMatrixCommit.images setup y m n) 256 (4 * n)
          0 ∧
      Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup x m n) n =
        Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup y m n) n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.Collision

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.signed : Cryptix.CertiAkita.QuadField.F → Fin 8 → ℤ :=
fun x i => ZMod.valMinAbs (Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadMatrixCommit.digit x ↑i))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.signed

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.term : {d : ℕ} →
  Array Cryptix.CertiAkita.QuadField.F →
    ℕ → Fin 8 → (Fin d → Cryptix.CertiAkita.QuadField.F) → Fin d → Cryptix.CertiAkita.QuadField.K :=
fun {d} setup j i v k =>
  Cryptix.CertiAkita.QuadTrace.convolution (fun r => ↑(Cryptix.CertiAkita.QuadMatrixCommit.signed (v r) i))
    (fun r => Cryptix.CertiAkita.QuadField.scalar (setup.getD ((8 * j + ↑i) * d + ↑r) 0)) k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.term

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.innerValue : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → ℕ → ℕ → Fin 1024 → Cryptix.CertiAkita.QuadField.K :=
fun setup cells m block k =>
  ∑ j,
    ∑ i, Cryptix.CertiAkita.QuadMatrixCommit.term setup (↑j) i (fun r => cells.getD ((block * m + ↑j) * 1024 + ↑r) 0) k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.innerValue

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.outerValue : {n : ℕ} →
  Array Cryptix.CertiAkita.QuadField.F →
    (Fin n → Fin 1024 → Cryptix.CertiAkita.QuadField.F) → Fin 256 → Cryptix.CertiAkita.QuadField.K :=
fun {n} setup T k =>
  ∑ b,
    ∑ s,
      ∑ i,
        Cryptix.CertiAkita.QuadMatrixCommit.term setup (4 * ↑b + ↑s) i
          (fun r => T b (Cryptix.CertiAkita.QuadMatrixCommit.within s r)) k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.outerValue

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.table : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → ℕ → (n : ℕ) → Fin n → Fin 1024 → Cryptix.CertiAkita.QuadField.F :=
fun setup cells m n b k => (Cryptix.CertiAkita.QuadMatrixCommit.inner setup cells m ↑b)[↑k]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.table

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.slot : {w : ℕ} → Fin w → Fin 8 → Fin (8 * w) :=
fun {w} j i => ⟨8 * ↑j + ↑i, Cryptix.CertiAkita.QuadMatrixCommit.slot._proof_2 j i⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.slot

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.slots : (w : ℕ) → Fin w × Fin 8 ≃ Fin (8 * w) :=
fun w =>
  { toFun := fun x => Cryptix.CertiAkita.QuadMatrixCommit.slot x.1 x.2,
    invFun := fun a =>
      (⟨↑a / 8, Cryptix.CertiAkita.QuadMatrixCommit.slots._proof_6 w a⟩,
        ⟨↑a % 8, Cryptix.CertiAkita.QuadMatrixCommit.slots._proof_7 w a⟩),
    left_inv := Cryptix.CertiAkita.QuadMatrixCommit.slots._proof_10 w,
    right_inv := Cryptix.CertiAkita.QuadMatrixCommit.slots._proof_11 w }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.slots

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.grid : (m n : ℕ) → (Fin n × Fin m) × Fin 1024 ≃ Fin (n * m * 1024) :=
fun m n => (finProdFinEquiv.prodCongr (Equiv.refl (Fin 1024))).trans finProdFinEquiv
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.grid

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.native : {n : ℕ} → Fin n → Fin 4 → Fin (4 * n) :=
fun {n} b s => ⟨4 * ↑b + ↑s, Cryptix.CertiAkita.QuadMatrixCommit.native._proof_2 b s⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.native

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.natives : (n : ℕ) → Fin n × Fin 4 ≃ Fin (4 * n) :=
fun n =>
  { toFun := fun x => Cryptix.CertiAkita.QuadMatrixCommit.native x.1 x.2,
    invFun := fun a =>
      (⟨↑a / 4, Cryptix.CertiAkita.QuadMatrixCommit.natives._proof_6 n a⟩,
        ⟨↑a % 4, Cryptix.CertiAkita.QuadMatrixCommit.natives._proof_7 n a⟩),
    left_inv := Cryptix.CertiAkita.QuadMatrixCommit.natives._proof_10 n,
    right_inv := Cryptix.CertiAkita.QuadMatrixCommit.natives._proof_11 n }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.natives

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.within : Fin 4 → Fin 256 → Fin 1024 :=
fun s k => ⟨↑s * 256 + ↑k, Cryptix.CertiAkita.QuadMatrixCommit.within._proof_2 s k⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.within

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.Shape : Array Cryptix.CertiAkita.QuadField.F →
  Array Cryptix.CertiAkita.QuadField.F → ℕ → ℕ → Prop :=
fun setup cells m n =>
  0 < m ∧ 0 < n ∧ 8 * m * 1024 ≤ setup.size ∧ 8 * (4 * n) * 256 ≤ setup.size ∧ cells.size ≤ n * m * 1024
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.Shape

/--
info: def Cryptix.CertiAkita.QuadMatrixCommit.padded : Array Cryptix.CertiAkita.QuadField.F →
  ℕ → Array Cryptix.CertiAkita.QuadField.F :=
fun cells len => Array.ofFn fun i => cells.getD (↑i) 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadMatrixCommit.padded

/--
info: @Cryptix.CertiAkita.QuadCompress.row_disagreement : ∀ {setup : Array Cryptix.CertiAkita.QuadField.F} {m d n : ℕ}
  [inst : NeZero m] {x y : Vector Cryptix.CertiAkita.QuadField.F m},
  n * d = 128 * m →
    x ≠ y →
      Cryptix.CertiAkita.QuadCompress.row setup d n x = Cryptix.CertiAkita.QuadCompress.row setup d n y →
        Cryptix.CertiAkita.QuadCompress.Disagreement setup d n x y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.row_disagreement

/--
info: @Cryptix.CertiAkita.QuadCompress.binding : ∀ {setup : Array Cryptix.CertiAkita.QuadField.F}
  {x y : Vector Cryptix.CertiAkita.QuadField.F 256},
  x ≠ y →
    Cryptix.CertiAkita.QuadCompress.compress setup x = Cryptix.CertiAkita.QuadCompress.compress setup y →
      Cryptix.CertiAkita.QuadCompress.Collision setup x y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.binding

/--
info: @Cryptix.CertiAkita.QuadCompress.identical_or_collision : ∀ {setup : Array Cryptix.CertiAkita.QuadField.F}
  {x y : Vector Cryptix.CertiAkita.QuadField.F 256},
  Cryptix.CertiAkita.QuadCompress.compress setup x = Cryptix.CertiAkita.QuadCompress.compress setup y →
    x = y ∨ Cryptix.CertiAkita.QuadCompress.Collision setup x y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.identical_or_collision

/--
info: @Cryptix.CertiAkita.QuadCompress.binding_bytes : ∀ {setup : Array Cryptix.CertiAkita.QuadField.F}
  {x y : Vector Cryptix.CertiAkita.QuadField.F 256},
  x ≠ y →
    Cryptix.CertiAkita.QuadProduct.encodeRow (Cryptix.CertiAkita.QuadCompress.compress setup x) =
        Cryptix.CertiAkita.QuadProduct.encodeRow (Cryptix.CertiAkita.QuadCompress.compress setup y) →
      Cryptix.CertiAkita.QuadCompress.Collision setup x y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.binding_bytes

/--
info: @Cryptix.CertiAkita.QuadCompress.commitment_binding_bytes : ∀ {setup : Array Cryptix.CertiAkita.QuadField.F} {m n : ℕ}
  {cells other : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadMatrixCommit.padded cells (n * m * 1024) ≠
      Cryptix.CertiAkita.QuadMatrixCommit.padded other (n * m * 1024) →
    Cryptix.CertiAkita.QuadProduct.encodeRow
          (Cryptix.CertiAkita.QuadCompress.compress setup
            (Cryptix.CertiAkita.QuadMatrixCommit.outer setup
              (Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n) n)) =
        Cryptix.CertiAkita.QuadProduct.encodeRow
          (Cryptix.CertiAkita.QuadCompress.compress setup
            (Cryptix.CertiAkita.QuadMatrixCommit.outer setup
              (Cryptix.CertiAkita.QuadMatrixCommit.images setup other m n) n)) →
      Cryptix.CertiAkita.QuadMatrixCommit.Collision setup cells other m n ∨
        Cryptix.CertiAkita.QuadCompress.Collision setup
          (Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n)
            n)
          (Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup other m n)
            n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.commitment_binding_bytes

/--
info: Cryptix.CertiAkita.QuadCompress.negative_bit : ∀ (x : Cryptix.CertiAkita.QuadField.F) (i : Fin 128),
  Cryptix.CertiAkita.Gadget.binary 128 x ↑i = if (↑(-x)).testBit ↑i = true then -1 else 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.negative_bit

/--
info: Cryptix.CertiAkita.QuadCompress.decode : ∀ (x : Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.Gadget.decode (Fin.ofNat Cryptix.CertiAkita.QuadField.p 2) 128
      (Cryptix.CertiAkita.Gadget.binary 128 x) =
    x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.decode

/--
info: Cryptix.CertiAkita.QuadCompress.recompose : ∀ (x : Cryptix.CertiAkita.QuadField.F),
  ∑ i, 2 ^ ↑i * Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.Gadget.binary 128 x ↑i) =
    Cryptix.CertiAkita.QuadField.scalar x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.recompose

/--
info: @Cryptix.CertiAkita.QuadCompress.position_val : ∀ {m d n : ℕ} (shape : n * d = 128 * m) (i : Fin 128) (r : Fin m),
  ↑((Cryptix.CertiAkita.QuadCompress.position shape) (i, r)).1 * d +
      ↑((Cryptix.CertiAkita.QuadCompress.position shape) (i, r)).2 =
    ↑i * m + ↑r
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.position_val

/--
info: @Cryptix.CertiAkita.QuadCompress.digits_eq : ∀ {m d n : ℕ} [inst : NeZero m] (shape : n * d = 128 * m)
  (x : Vector Cryptix.CertiAkita.QuadField.F m) (i : Fin 128) (r : Fin m),
  Cryptix.CertiAkita.QuadCompress.digits d n x ((Cryptix.CertiAkita.QuadCompress.position shape) (i, r)).1
      ((Cryptix.CertiAkita.QuadCompress.position shape) (i, r)).2 =
    Cryptix.CertiAkita.Gadget.binary 128 (x.get r) ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.digits_eq

/--
info: @Cryptix.CertiAkita.QuadCompress.digits_mem : ∀ {m d n : ℕ} [inst : NeZero m]
  (x : Vector Cryptix.CertiAkita.QuadField.F m) (j : Fin n) (k : Fin d),
  Cryptix.CertiAkita.QuadCompress.digits d n x j k = 0 ∨ Cryptix.CertiAkita.QuadCompress.digits d n x j k = -1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.digits_mem

/--
info: @Cryptix.CertiAkita.QuadCompress.digits_recompose : ∀ {m d n : ℕ} [inst : NeZero m] (shape : n * d = 128 * m)
  (x : Vector Cryptix.CertiAkita.QuadField.F m) (r : Fin m),
  ∑ i,
      2 ^ ↑i *
        Cryptix.CertiAkita.QuadField.scalar
          (Cryptix.CertiAkita.QuadCompress.digits d n x ((Cryptix.CertiAkita.QuadCompress.position shape) (i, r)).1
            ((Cryptix.CertiAkita.QuadCompress.position shape) (i, r)).2) =
    Cryptix.CertiAkita.QuadField.scalar (x.get r)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.digits_recompose

/--
info: @Cryptix.CertiAkita.QuadCompress.digits_injective : ∀ {m d n : ℕ} [inst : NeZero m],
  n * d = 128 * m → Function.Injective (Cryptix.CertiAkita.QuadCompress.digits d n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.digits_injective

/--
info: @Cryptix.CertiAkita.QuadCompress.matrix_eq : ∀ {d n : ℕ} (setup : Array Cryptix.CertiAkita.QuadField.F) (j : Fin n)
  (k : Fin d), Cryptix.CertiAkita.QuadCompress.matrix setup d n 0 j k = setup.getD (↑j * d + ↑k) 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.matrix_eq

/--
info: @Cryptix.CertiAkita.QuadCompress.matrix_read : ∀ {d n : ℕ} {setup : Array Cryptix.CertiAkita.QuadField.F},
  n * d ≤ setup.size →
    ∀ (j : Fin n) (k : Fin d), setup[↑j * d + ↑k]? = some (Cryptix.CertiAkita.QuadCompress.matrix setup d n 0 j k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.matrix_read

/--
info: Cryptix.CertiAkita.QuadCompress.shared : ∀ (setup : Array Cryptix.CertiAkita.QuadField.F) (j : Fin 1024) (k : Fin 32)
  (a : Fin 256) (b : Fin 16),
  ↑j * 32 + ↑k = ↑a * 16 + ↑b →
    Cryptix.CertiAkita.QuadCompress.matrix setup 32 1024 0 j k =
      Cryptix.CertiAkita.QuadCompress.matrix setup 16 256 0 a b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.shared

/--
info: @Cryptix.CertiAkita.QuadCompress.compress_prefix : ∀ {setup other : Array Cryptix.CertiAkita.QuadField.F}
  (x : Vector Cryptix.CertiAkita.QuadField.F 256),
  (∀ i < 32768, setup.getD i 0 = other.getD i 0) →
    Cryptix.CertiAkita.QuadCompress.compress setup x = Cryptix.CertiAkita.QuadCompress.compress other x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.compress_prefix

/--
info: Cryptix.CertiAkita.QuadCompress.accepted : ∀ (setup : Array Cryptix.CertiAkita.QuadField.F)
  (x : Vector Cryptix.CertiAkita.QuadField.F 256) (out : Vector Cryptix.CertiAkita.QuadField.F 16),
  Cryptix.CertiAkita.QuadCompress.compress? setup x = some out ↔
    32768 ≤ setup.size ∧ Cryptix.CertiAkita.QuadCompress.compress setup x = out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.accepted

/--
info: @Cryptix.CertiAkita.QuadCompress.row_action : ∀ {m d : ℕ} [inst : NeZero m]
  (setup : Array Cryptix.CertiAkita.QuadField.F) (n : ℕ) (x : Vector Cryptix.CertiAkita.QuadField.F m) (k : Fin d),
  (Cryptix.CertiAkita.QuadCompress.row setup d n x)[↑k] =
    Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.QuadCompress.matrix setup d n)
      (Cryptix.CertiAkita.QuadCompress.digits d n x) 0 k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.row_action

/--
info: @Cryptix.CertiAkita.QuadCompress.row_formula : ∀ {m d : ℕ} [inst : NeZero m]
  (setup : Array Cryptix.CertiAkita.QuadField.F) (n : ℕ) (x : Vector Cryptix.CertiAkita.QuadField.F m) (k : Fin d),
  Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadCompress.row setup d n x)[↑k] =
    Cryptix.CertiAkita.QuadCompress.formula setup n x k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.row_formula

/--
info: Cryptix.CertiAkita.QuadCompress.first_formula : ∀ (setup : Array Cryptix.CertiAkita.QuadField.F)
  (x : Vector Cryptix.CertiAkita.QuadField.F 256) (k : Fin 32),
  Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadCompress.first setup x)[↑k] =
    Cryptix.CertiAkita.QuadCompress.formula setup 1024 x k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.first_formula

/--
info: Cryptix.CertiAkita.QuadCompress.second_formula : ∀ (setup : Array Cryptix.CertiAkita.QuadField.F)
  (x : Vector Cryptix.CertiAkita.QuadField.F 32) (k : Fin 16),
  Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadCompress.second setup x)[↑k] =
    Cryptix.CertiAkita.QuadCompress.formula setup 256 x k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.second_formula

/--
info: Cryptix.CertiAkita.QuadCompress.compress_formula : ∀ (setup : Array Cryptix.CertiAkita.QuadField.F)
  (x : Vector Cryptix.CertiAkita.QuadField.F 256) (k : Fin 16),
  Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadCompress.compress setup x)[↑k] =
    Cryptix.CertiAkita.QuadCompress.formula setup 256 (Cryptix.CertiAkita.QuadCompress.first setup x) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadCompress.compress_formula

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.Equations.unique : ∀ {setup cells out : Array Cryptix.CertiAkita.QuadField.F}
  {m n : ℕ} {T : Fin n → Fin 1024 → Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadMatrixCommit.Equations setup cells m n out T →
    T = Cryptix.CertiAkita.QuadMatrixCommit.table setup cells m n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.Equations.unique

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.computed : ∀ (setup cells : Array Cryptix.CertiAkita.QuadField.F) (m n : ℕ),
  Cryptix.CertiAkita.QuadMatrixCommit.Equations setup cells m n
    (Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n)
        n).toArray
    (Cryptix.CertiAkita.QuadMatrixCommit.table setup cells m n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.computed

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.Equations.output : ∀ {setup cells out : Array Cryptix.CertiAkita.QuadField.F}
  {m n : ℕ} {T : Fin n → Fin 1024 → Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadMatrixCommit.Equations setup cells m n out T →
    out.size = 256 →
      (Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n)
            n).toArray =
        out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.Equations.output

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.commit?_iff : ∀ (setup cells : Array Cryptix.CertiAkita.QuadField.F) (m n : ℕ)
  (out : Array Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadMatrixCommit.commit? setup cells m n = some out ↔
    Cryptix.CertiAkita.QuadMatrixCommit.Receipt setup cells m n out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.commit?_iff

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.encodeRow_injective : ∀ {d : ℕ},
  Function.Injective Cryptix.CertiAkita.QuadProduct.encodeRow
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.encodeRow_injective

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.padded_eq_iff : ∀ {x y : Array Cryptix.CertiAkita.QuadField.F} {len : ℕ},
  x.size = y.size →
    x.size ≤ len →
      (Cryptix.CertiAkita.QuadMatrixCommit.padded x len = Cryptix.CertiAkita.QuadMatrixCommit.padded y len ↔ x = y)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.padded_eq_iff

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.digits_value : ∀ {d w : ℕ} {x y : Array Cryptix.CertiAkita.QuadField.F}
  {start : ℕ},
  Cryptix.CertiAkita.QuadMatrixCommit.digits x d w start = Cryptix.CertiAkita.QuadMatrixCommit.digits y d w start →
    ∀ (j : Fin w) (k : Fin d), x.getD ((start + ↑j) * d + ↑k) 0 = y.getD ((start + ↑j) * d + ↑k) 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.digits_value

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.source_eq : ∀ {m n : ℕ} {x y : Array Cryptix.CertiAkita.QuadField.F},
  (∀ (b : Fin n),
      Cryptix.CertiAkita.QuadMatrixCommit.digits x 1024 m (↑b * m) =
        Cryptix.CertiAkita.QuadMatrixCommit.digits y 1024 m (↑b * m)) →
    Cryptix.CertiAkita.QuadMatrixCommit.padded x (n * m * 1024) =
      Cryptix.CertiAkita.QuadMatrixCommit.padded y (n * m * 1024)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.source_eq

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.images_eq : ∀ {m n : ℕ} {setup x y : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadMatrixCommit.digits (Cryptix.CertiAkita.QuadMatrixCommit.images setup x m n) 256 (4 * n) 0 =
      Cryptix.CertiAkita.QuadMatrixCommit.digits (Cryptix.CertiAkita.QuadMatrixCommit.images setup y m n) 256 (4 * n)
        0 →
    Cryptix.CertiAkita.QuadMatrixCommit.images setup x m n = Cryptix.CertiAkita.QuadMatrixCommit.images setup y m n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.images_eq

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.inner_eq : ∀ {m n : ℕ} {setup x y : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadMatrixCommit.images setup x m n = Cryptix.CertiAkita.QuadMatrixCommit.images setup y m n →
    ∀ (b : Fin n),
      Cryptix.CertiAkita.QuadMatrixCommit.inner setup x m ↑b = Cryptix.CertiAkita.QuadMatrixCommit.inner setup y m ↑b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.inner_eq

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.binding : ∀ {m n : ℕ} {setup x y : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadMatrixCommit.padded x (n * m * 1024) ≠
      Cryptix.CertiAkita.QuadMatrixCommit.padded y (n * m * 1024) →
    Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup x m n) n =
        Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup y m n) n →
      Cryptix.CertiAkita.QuadMatrixCommit.Collision setup x y m n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.binding

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.binding_bytes : ∀ {m n : ℕ} {setup x y : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadMatrixCommit.padded x (n * m * 1024) ≠
      Cryptix.CertiAkita.QuadMatrixCommit.padded y (n * m * 1024) →
    Cryptix.CertiAkita.QuadProduct.encodeRow
          (Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup x m n) n) =
        Cryptix.CertiAkita.QuadProduct.encodeRow
          (Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup y m n) n) →
      Cryptix.CertiAkita.QuadMatrixCommit.Collision setup x y m n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.binding_bytes

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.signed_cast : ∀ (x : Cryptix.CertiAkita.QuadField.F) (i : Fin 8),
  ↑(Cryptix.CertiAkita.QuadMatrixCommit.signed x i) =
    Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadMatrixCommit.digit x ↑i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.signed_cast

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.signed_bound : ∀ (x : Cryptix.CertiAkita.QuadField.F) (i : Fin 8),
  -32768 ≤ Cryptix.CertiAkita.QuadMatrixCommit.signed x i ∧ Cryptix.CertiAkita.QuadMatrixCommit.signed x i ≤ 32767
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.signed_bound

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.digit_zero : ∀ (i : Fin 8), Cryptix.CertiAkita.QuadMatrixCommit.digit 0 ↑i = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.digit_zero

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.digit_past : ∀ (x : Cryptix.CertiAkita.QuadField.F) {i : ℕ},
  8 ≤ i → Cryptix.CertiAkita.QuadMatrixCommit.digit x i = 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.digit_past

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.decode_digit : ∀ (x : Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.Gadget.decode (Fin.ofNat Cryptix.CertiAkita.QuadField.p 65536) 8
      (Cryptix.CertiAkita.QuadMatrixCommit.digit x) =
    x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.decode_digit

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.recompose : ∀ (x : Cryptix.CertiAkita.QuadField.F),
  ∑ i, 65536 ^ ↑i * ↑(Cryptix.CertiAkita.QuadMatrixCommit.signed x i) = Cryptix.CertiAkita.QuadField.scalar x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.recompose

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.action_field : ∀ {d w : ℕ}
  (a : Cryptix.CertiAkita.RingMatrix Cryptix.CertiAkita.QuadField.p d 1 w)
  (x : Fin w → Cryptix.CertiAkita.Poly Cryptix.CertiAkita.QuadField.p d) (k : Fin d),
  Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.Poly.action a x 0 k) =
    ∑ j,
      Cryptix.CertiAkita.QuadTrace.convolution (Cryptix.CertiAkita.QuadProduct.lift (x j))
        (Cryptix.CertiAkita.QuadProduct.lift (a 0 j)) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.action_field

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.row_formula : ∀ {d : ℕ} (setup v : Array Cryptix.CertiAkita.QuadField.F)
  (w start : ℕ) (k : Fin d),
  Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadMatrixCommit.row setup v d w start)[↑k] =
    ∑ j, ∑ i, Cryptix.CertiAkita.QuadMatrixCommit.term setup (↑j) i (fun r => v.getD ((start + ↑j) * d + ↑r) 0) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.row_formula

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.inner_formula : ∀ (setup cells : Array Cryptix.CertiAkita.QuadField.F) (m block : ℕ)
  (k : Fin 1024),
  Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadMatrixCommit.inner setup cells m block)[↑k] =
    Cryptix.CertiAkita.QuadMatrixCommit.innerValue setup cells m block k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.inner_formula

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.outer_formula : ∀ (setup cells : Array Cryptix.CertiAkita.QuadField.F) (m n : ℕ)
  (k : Fin 256),
  Cryptix.CertiAkita.QuadField.scalar
      (Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n)
          n)[↑k] =
    Cryptix.CertiAkita.QuadMatrixCommit.outerValue setup (Cryptix.CertiAkita.QuadMatrixCommit.table setup cells m n) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.outer_formula

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.digits_eq : ∀ {d w : ℕ} (v : Array Cryptix.CertiAkita.QuadField.F) (start : ℕ)
  (j : Fin w) (i : Fin 8) (k : Fin d),
  Cryptix.CertiAkita.QuadMatrixCommit.digits v d w start (Cryptix.CertiAkita.QuadMatrixCommit.slot j i) k =
    Cryptix.CertiAkita.QuadMatrixCommit.digit (v.getD ((start + ↑j) * d + ↑k) 0) ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.digits_eq

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.digits_bound : ∀ {d w : ℕ} (v : Array Cryptix.CertiAkita.QuadField.F) (start : ℕ)
  (j : Fin (8 * w)) (k : Fin d),
  -32768 ≤
      ZMod.valMinAbs
        (Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadMatrixCommit.digits v d w start j k)) ∧
    ZMod.valMinAbs (Cryptix.CertiAkita.QuadField.scalar (Cryptix.CertiAkita.QuadMatrixCommit.digits v d w start j k)) ≤
      32767
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.digits_bound

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.digits_recompose : ∀ {d w : ℕ} (v : Array Cryptix.CertiAkita.QuadField.F)
  (start : ℕ) (j : Fin w) (k : Fin d),
  ∑ i,
      65536 ^ ↑i *
        Cryptix.CertiAkita.QuadField.scalar
          (Cryptix.CertiAkita.QuadMatrixCommit.digits v d w start (Cryptix.CertiAkita.QuadMatrixCommit.slot j i) k) =
    Cryptix.CertiAkita.QuadField.scalar (v.getD ((start + ↑j) * d + ↑k) 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.digits_recompose

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.matrix_eq : ∀ (setup : Array Cryptix.CertiAkita.QuadField.F) (d w : ℕ),
  Cryptix.CertiAkita.QuadMatrixCommit.matrix setup d w =
    Cryptix.CertiAkita.Poly.setupMatrix (fun i => setup.getD i 0) d 1 (8 * w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.matrix_eq

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.matrix_read : ∀ {d w : ℕ} (setup : Array Cryptix.CertiAkita.QuadField.F),
  8 * w * d ≤ setup.size →
    ∀ (j : Fin (8 * w)) (k : Fin d),
      setup[↑j * d + ↑k]? = some (Cryptix.CertiAkita.QuadMatrixCommit.matrix setup d w 0 j k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.matrix_read

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.grid_index : ∀ {m n : ℕ} (b : Fin n) (j : Fin m) (k : Fin 1024),
  ↑((Cryptix.CertiAkita.QuadMatrixCommit.grid m n) ((b, j), k)) = (↑b * m + ↑j) * 1024 + ↑k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.grid_index

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.active_address : ∀ {m n : ℕ} (cells : Array Cryptix.CertiAkita.QuadField.F),
  cells.size ≤ n * m * 1024 → ∀ (i : Fin cells.size), ∃! a, (↑a.1.1 * m + ↑a.1.2) * 1024 + ↑a.2 = ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.active_address

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.inner_active : ∀ {m : ℕ} (cells : Array Cryptix.CertiAkita.QuadField.F) (block : ℕ)
  (j : Fin m) (k : Fin 1024) (live : (block * m + ↑j) * 1024 + ↑k < cells.size) (i : Fin 8),
  Cryptix.CertiAkita.QuadMatrixCommit.digits cells 1024 m (block * m) (Cryptix.CertiAkita.QuadMatrixCommit.slot j i) k =
    Cryptix.CertiAkita.QuadMatrixCommit.digit cells[(block * m + ↑j) * 1024 + ↑k] ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.inner_active

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.inner_padding : ∀ {m : ℕ} (cells : Array Cryptix.CertiAkita.QuadField.F)
  (block : ℕ) (j : Fin m) (k : Fin 1024),
  cells.size ≤ (block * m + ↑j) * 1024 + ↑k →
    ∀ (i : Fin 8),
      Cryptix.CertiAkita.QuadMatrixCommit.digits cells 1024 m (block * m) (Cryptix.CertiAkita.QuadMatrixCommit.slot j i)
          k =
        0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.inner_padding

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.shared : ∀ {m n : ℕ} (setup : Array Cryptix.CertiAkita.QuadField.F)
  (j : Fin (8 * m)) (l : Fin (8 * (4 * n))) (s : Fin 4) (k : Fin 256),
  ↑l = 4 * ↑j + ↑s →
    Cryptix.CertiAkita.QuadMatrixCommit.matrix setup 1024 m 0 j (Cryptix.CertiAkita.QuadMatrixCommit.within s k) =
      Cryptix.CertiAkita.QuadMatrixCommit.matrix setup 256 (4 * n) 0 l k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.shared

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.row_eq : ∀ {d w : ℕ} (setup v : Array Cryptix.CertiAkita.QuadField.F) (start : ℕ)
  (k : Fin d),
  (Cryptix.CertiAkita.QuadMatrixCommit.row setup v d w start)[↑k] =
    Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.QuadMatrixCommit.matrix setup d w)
      (Cryptix.CertiAkita.QuadMatrixCommit.digits v d w start) 0 k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.row_eq

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.row_at : ∀ {d w : ℕ} (setup v : Array Cryptix.CertiAkita.QuadField.F) (start : ℕ)
  (k : Fin d),
  (Cryptix.CertiAkita.QuadMatrixCommit.row setup v d w start).toArray[↑k]? =
    some
      (Cryptix.CertiAkita.Poly.action (Cryptix.CertiAkita.QuadMatrixCommit.matrix setup d w)
        (Cryptix.CertiAkita.QuadMatrixCommit.digits v d w start) 0 k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.row_at

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.images_size : ∀ (setup cells : Array Cryptix.CertiAkita.QuadField.F) (m n : ℕ),
  (Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n).size = n * 1024
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.images_size

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.images_at : ∀ {n : ℕ} (setup cells : Array Cryptix.CertiAkita.QuadField.F) (m : ℕ)
  (b : Fin n) (k : Fin 1024),
  (Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n)[↑b * 1024 + ↑k]? =
    some (Cryptix.CertiAkita.QuadMatrixCommit.inner setup cells m ↑b)[↑k]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.images_at

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.outer_digit : ∀ {n : ℕ} (setup cells : Array Cryptix.CertiAkita.QuadField.F)
  (m : ℕ) (b : Fin n) (s : Fin 4) (i : Fin 8) (k : Fin 256),
  Cryptix.CertiAkita.QuadMatrixCommit.digits (Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n) 256 (4 * n) 0
      (Cryptix.CertiAkita.QuadMatrixCommit.slot (Cryptix.CertiAkita.QuadMatrixCommit.native b s) i) k =
    Cryptix.CertiAkita.QuadMatrixCommit.digit
      (Cryptix.CertiAkita.QuadMatrixCommit.inner setup cells m ↑b)[↑(Cryptix.CertiAkita.QuadMatrixCommit.within s k)] ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.outer_digit

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.inner?_iff : ∀ (setup cells : Array Cryptix.CertiAkita.QuadField.F) (m b : ℕ)
  (out : Array Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadMatrixCommit.inner? setup cells m b = some out ↔
    (0 < m ∧ 8 * m * 1024 ≤ setup.size) ∧ (Cryptix.CertiAkita.QuadMatrixCommit.inner setup cells m b).toArray = out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.inner?_iff

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.outer?_iff : ∀ (setup imgs : Array Cryptix.CertiAkita.QuadField.F) (n : ℕ)
  (out : Array Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadMatrixCommit.outer? setup imgs n = some out ↔
    (0 < n ∧ 8 * (4 * n) * 256 ≤ setup.size ∧ imgs.size = n * 1024) ∧
      (Cryptix.CertiAkita.QuadMatrixCommit.outer setup imgs n).toArray = out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.outer?_iff

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.accepted : ∀ (setup cells : Array Cryptix.CertiAkita.QuadField.F) (m n : ℕ)
  (out : Array Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadMatrixCommit.commit? setup cells m n = some out ↔
    Cryptix.CertiAkita.QuadMatrixCommit.Shape setup cells m n ∧
      (Cryptix.CertiAkita.QuadMatrixCommit.outer setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n)
            n).toArray =
        out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.accepted

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.stages : ∀ {setup cells out : Array Cryptix.CertiAkita.QuadField.F} {m n : ℕ},
  Cryptix.CertiAkita.QuadMatrixCommit.commit? setup cells m n = some out →
    (∀ (b : Fin n),
        Cryptix.CertiAkita.QuadMatrixCommit.inner? setup cells m ↑b =
          some (Cryptix.CertiAkita.QuadMatrixCommit.inner setup cells m ↑b).toArray) ∧
      Cryptix.CertiAkita.QuadMatrixCommit.outer? setup (Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n) n =
        some out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.stages

/--
info: Cryptix.CertiAkita.QuadMatrixCommit.padded_size : ∀ (cells : Array Cryptix.CertiAkita.QuadField.F) (len : ℕ),
  (Cryptix.CertiAkita.QuadMatrixCommit.padded cells len).size = len
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.padded_size

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.padded_at : ∀ {cells : Array Cryptix.CertiAkita.QuadField.F} {len : ℕ},
  cells.size ≤ len → ∀ (i : ℕ), (Cryptix.CertiAkita.QuadMatrixCommit.padded cells len).getD i 0 = cells.getD i 0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.padded_at

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.images_padded : ∀ {cells : Array Cryptix.CertiAkita.QuadField.F} {len : ℕ},
  cells.size ≤ len →
    ∀ (setup : Array Cryptix.CertiAkita.QuadField.F) (m n : ℕ),
      Cryptix.CertiAkita.QuadMatrixCommit.images setup (Cryptix.CertiAkita.QuadMatrixCommit.padded cells len) m n =
        Cryptix.CertiAkita.QuadMatrixCommit.images setup cells m n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.images_padded

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.commit_padded : ∀ {cells : Array Cryptix.CertiAkita.QuadField.F} {m n : ℕ},
  cells.size ≤ n * m * 1024 →
    ∀ (setup : Array Cryptix.CertiAkita.QuadField.F),
      Cryptix.CertiAkita.QuadMatrixCommit.commit? setup
          (Cryptix.CertiAkita.QuadMatrixCommit.padded cells (n * m * 1024)) m n =
        Cryptix.CertiAkita.QuadMatrixCommit.commit? setup cells m n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.commit_padded

/--
info: @Cryptix.CertiAkita.QuadMatrixCommit.commit_prefix : ∀ {setup other : Array Cryptix.CertiAkita.QuadField.F}
  (cells : Array Cryptix.CertiAkita.QuadField.F) (m n : ℕ),
  max (8 * m * 1024) (8 * (4 * n) * 256) ≤ setup.size →
    max (8 * m * 1024) (8 * (4 * n) * 256) ≤ other.size →
      (∀ i < max (8 * m * 1024) (8 * (4 * n) * 256), setup.getD i 0 = other.getD i 0) →
        Cryptix.CertiAkita.QuadMatrixCommit.commit? setup cells m n =
          Cryptix.CertiAkita.QuadMatrixCommit.commit? other cells m n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadMatrixCommit.commit_prefix

/--
info: 'Cryptix.CertiAkita.QuadCompress.row_disagreement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.row_disagreement

/--
info: 'Cryptix.CertiAkita.QuadCompress.binding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.binding

/--
info: 'Cryptix.CertiAkita.QuadCompress.identical_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.identical_or_collision

/--
info: 'Cryptix.CertiAkita.QuadCompress.binding_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.binding_bytes

/--
info: 'Cryptix.CertiAkita.QuadCompress.commitment_binding_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.commitment_binding_bytes

/--
info: 'Cryptix.CertiAkita.QuadCompress.negative_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.negative_bit

/--
info: 'Cryptix.CertiAkita.QuadCompress.decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.decode

/--
info: 'Cryptix.CertiAkita.QuadCompress.recompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.recompose

/--
info: 'Cryptix.CertiAkita.QuadCompress.position_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.position_val

/--
info: 'Cryptix.CertiAkita.QuadCompress.digits_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.digits_eq

/--
info: 'Cryptix.CertiAkita.QuadCompress.digits_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.digits_mem

/--
info: 'Cryptix.CertiAkita.QuadCompress.digits_recompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.digits_recompose

/--
info: 'Cryptix.CertiAkita.QuadCompress.digits_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.digits_injective

/--
info: 'Cryptix.CertiAkita.QuadCompress.matrix_eq' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.matrix_eq

/--
info: 'Cryptix.CertiAkita.QuadCompress.matrix_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.matrix_read

/--
info: 'Cryptix.CertiAkita.QuadCompress.shared' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.shared

/--
info: 'Cryptix.CertiAkita.QuadCompress.compress_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.compress_prefix

/--
info: 'Cryptix.CertiAkita.QuadCompress.accepted' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.accepted

/--
info: 'Cryptix.CertiAkita.QuadCompress.row_action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.row_action

/--
info: 'Cryptix.CertiAkita.QuadCompress.row_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.row_formula

/--
info: 'Cryptix.CertiAkita.QuadCompress.first_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.first_formula

/--
info: 'Cryptix.CertiAkita.QuadCompress.second_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.second_formula

/--
info: 'Cryptix.CertiAkita.QuadCompress.compress_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadCompress.compress_formula

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.Equations.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.Equations.unique

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.computed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.computed

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.Equations.output' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.Equations.output

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.commit?_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.commit?_iff

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.encodeRow_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.encodeRow_injective

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.padded_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.padded_eq_iff

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.digits_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.digits_value

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.source_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.source_eq

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.images_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.images_eq

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.inner_eq

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.binding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.binding

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.binding_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.binding_bytes

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.signed_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.signed_cast

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.signed_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.signed_bound

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.digit_zero' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.digit_zero

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.digit_past' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.digit_past

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.decode_digit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.decode_digit

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.recompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.recompose

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.action_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.action_field

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.row_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.row_formula

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.inner_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.inner_formula

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.outer_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.outer_formula

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.digits_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.digits_eq

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.digits_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.digits_bound

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.digits_recompose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.digits_recompose

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.matrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.matrix_eq

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.matrix_read' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.matrix_read

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.grid_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.grid_index

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.active_address' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.active_address

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.inner_active' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.inner_active

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.inner_padding' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.inner_padding

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.shared

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.row_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.row_eq

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.row_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.row_at

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.images_size' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.images_size

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.images_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.images_at

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.outer_digit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.outer_digit

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.inner?_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.inner?_iff

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.outer?_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.outer?_iff

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.accepted' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.accepted

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.stages' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.stages

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.padded_size' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.padded_size

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.padded_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.padded_at

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.images_padded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.images_padded

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.commit_padded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.commit_padded

/--
info: 'Cryptix.CertiAkita.QuadMatrixCommit.commit_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadMatrixCommit.commit_prefix
