import CryptixProofs.CertiAkita.BookComplete

/-! BLAKE2b sponge, work checks and sparse decoding. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.BookSparse.decode? : ℕ → ByteArray → Option (Array Cryptix.CertiAkita.BookSparse.Challenge) :=
fun n bytes =>
  if n = 30 ∧ bytes.size = 16512 then some (Array.ofFn fun i => Cryptix.CertiAkita.BookSparse.candidate30 bytes ↑i)
  else
    if n = 28 ∧ bytes.size = 8192 then some (Array.ofFn fun i => Cryptix.CertiAkita.BookSparse.candidate28 bytes ↑i)
    else
      if n = 32 ∧ bytes.size = 33024 then some (Array.ofFn fun i => Cryptix.CertiAkita.BookSparse.candidate30 bytes ↑i)
      else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.decode?

/--
info: def Cryptix.CertiAkita.BookSparse.bitAt : ByteArray → ℕ → Bool :=
fun bs j => (bs[j / 8]?.getD 0).toNat.testBit (j % 8)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.bitAt

/--
info: structure Cryptix.CertiAkita.BookSparse.Challenge : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookSparse.Challenge.row : Array Cryptix.CertiAkita.Fp128.F
constructor:
  private Cryptix.CertiAkita.BookSparse.Challenge.mk✝ (row : Array Cryptix.CertiAkita.Fp128.F) :
    Cryptix.CertiAkita.BookSparse.Challenge
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Challenge

/--
info: def Cryptix.CertiAkita.BookSparse.Challenge.positions : Cryptix.CertiAkita.BookSparse.Challenge → Array ℕ :=
fun c =>
  (Cryptix.CertiAkita.BookSparse.Challenge.positionsOf✝ c.row Cryptix.CertiAkita.Fp128.Sparse.isUnit ++
      Cryptix.CertiAkita.BookSparse.Challenge.positionsOf✝ c.row Cryptix.CertiAkita.Fp128.Sparse.isDouble).toArray
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Challenge.positions

/--
info: def Cryptix.CertiAkita.BookSparse.Challenge.signed : Cryptix.CertiAkita.Fp128.F → ℤ :=
fun x => if x = 1 then 1 else if x = -1 then -1 else if x = 2 then 2 else if x = -2 then -2 else 0
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Challenge.signed

/--
info: def Cryptix.CertiAkita.BookSparse.Challenge.coeffs : Cryptix.CertiAkita.BookSparse.Challenge → Array ℤ :=
fun c => Array.map (fun i => Cryptix.CertiAkita.BookSparse.Challenge.signed (c.row[i]?.getD 0)) c.positions
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Challenge.coeffs

/--
info: def Cryptix.CertiAkita.BookSparse.Challenge.dense : Cryptix.CertiAkita.BookSparse.Challenge →
  ℕ → Array Cryptix.CertiAkita.Fp128.F :=
fun c d => if c.row.size = d then c.row else #[]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Challenge.dense

/--
info: def Cryptix.CertiAkita.BookSparse.Challenge.Valid : Cryptix.CertiAkita.BookSparse.Challenge →
  Cryptix.CertiAkita.BookSparse.Geometry → Prop :=
fun c g =>
  c.row.size = g.dimension ∧
    (List.filter Cryptix.CertiAkita.Fp128.Sparse.isUnit c.row.toList).length = g.units ∧
      (List.filter Cryptix.CertiAkita.Fp128.Sparse.isDouble c.row.toList).length = g.doubles ∧
        c.row.toList.all Cryptix.CertiAkita.Fp128.Sparse.allowed = true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Challenge.Valid

/--
info: def Cryptix.CertiAkita.BookSparse.Challenge.check : Cryptix.CertiAkita.BookSparse.Challenge →
  Cryptix.CertiAkita.BookSparse.Geometry → Bool :=
fun c g =>
  c.row.size == g.dimension && (List.filter Cryptix.CertiAkita.Fp128.Sparse.isUnit c.row.toList).length == g.units &&
      (List.filter Cryptix.CertiAkita.Fp128.Sparse.isDouble c.row.toList).length == g.doubles &&
    c.row.toList.all Cryptix.CertiAkita.Fp128.Sparse.allowed
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Challenge.check

/--
info: def Cryptix.CertiAkita.BookSparse.candidate28 : ByteArray → ℕ → Cryptix.CertiAkita.BookSparse.Challenge :=
fun bs i => { row := (Cryptix.CertiAkita.BookSparse.Mixed.row 10 (Cryptix.CertiAkita.BookSparse.slot28 bs i)).toArray }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.candidate28

/--
info: def Cryptix.CertiAkita.BookSparse.candidate30 : ByteArray → ℕ → Cryptix.CertiAkita.BookSparse.Challenge :=
fun bs i => { row := (Cryptix.CertiAkita.BookSparse.row30 bs i).toArray }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.candidate30

/--
info: def Cryptix.CertiAkita.BookSparse.selective : Cryptix.CertiAkita.BookSparse.Geometry :=
{ dimension := 64, count := 1, units := 31, doubles := 11, rankBits := 89 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.selective

/--
info: def Cryptix.CertiAkita.BookSparse.candidate131 : ℕ → Cryptix.CertiAkita.BookSparse.Challenge :=
fun x => { row := (Cryptix.CertiAkita.BookSparse.Mixed.entries 11 x).toArray }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.candidate131

/--
info: def Cryptix.CertiAkita.BookSparse.poolBytes : ℕ → ℕ :=
fun pool => (pool * 131 + 63) / 64 * 8
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.poolBytes

/--
info: def Cryptix.CertiAkita.BookSparse.slot131 : ByteArray → ℕ → ℕ :=
fun bs i =>
  have bit := 131 * i;
  have off := bit % 8;
  have raw := Cryptix.CertiAkita.Fp128.Sparse.word bs (bit / 8) ((off + 138) / 8);
  raw >>> off % 2 ^ 131
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.slot131

/--
info: def Cryptix.CertiAkita.BookSparse.accept131? : ℕ → Option Cryptix.CertiAkita.BookSparse.Challenge :=
fun x =>
  if x / 2 ^ 42 < Cryptix.CertiAkita.BookSparse.Mixed.rankSpace 11 then
    if Cryptix.CertiAkita.BookSparse.strict64 (Cryptix.CertiAkita.BookSparse.candidate131 x) = true then
      some (Cryptix.CertiAkita.BookSparse.candidate131 x)
    else none
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.accept131?

/--
info: def Cryptix.CertiAkita.BookSparse.survivors : (ℕ → Option Cryptix.CertiAkita.BookSparse.Challenge) →
  ℕ → ℕ → List Cryptix.CertiAkita.BookSparse.Challenge :=
fun read x x_1 =>
  Nat.brecOn (motive := fun x => ℕ → List Cryptix.CertiAkita.BookSparse.Challenge) x
    (Cryptix.CertiAkita.BookSparse.survivors._f read) x_1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.survivors

/--
info: def Cryptix.CertiAkita.BookSparse.collect? : (ℕ → Option Cryptix.CertiAkita.BookSparse.Challenge) →
  ℕ → ℕ → ℕ → Option (List Cryptix.CertiAkita.BookSparse.Challenge) :=
fun read x x_1 x_2 =>
  Nat.brecOn (motive := fun x => ℕ → ℕ → Option (List Cryptix.CertiAkita.BookSparse.Challenge)) x
    (Cryptix.CertiAkita.BookSparse.collect?._f read) x_1 x_2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.collect?

/--
info: def Cryptix.CertiAkita.BookSparse.filtered? : ByteArray →
  ℕ → ℕ → Option (Array Cryptix.CertiAkita.BookSparse.Challenge) :=
fun bytes pool count =>
  if bytes.size = Cryptix.CertiAkita.BookSparse.poolBytes pool then
    Option.map List.toArray
      (Cryptix.CertiAkita.BookSparse.collect?
        (fun i => Cryptix.CertiAkita.BookSparse.accept131? (Cryptix.CertiAkita.BookSparse.slot131 bytes i)) pool count
        0)
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.filtered?

/--
info: inductive Cryptix.CertiAkita.BookSparse.Layout : Type
number of parameters: 0
constructors:
Cryptix.CertiAkita.BookSparse.Layout.units128 : Cryptix.CertiAkita.BookSparse.Layout
Cryptix.CertiAkita.BookSparse.Layout.units128x2 : Cryptix.CertiAkita.BookSparse.Layout
Cryptix.CertiAkita.BookSparse.Layout.mixed64 : ℕ → Cryptix.CertiAkita.BookSparse.Layout
Cryptix.CertiAkita.BookSparse.Layout.selective64 : ℕ → ℕ → Cryptix.CertiAkita.BookSparse.Layout
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Layout

/--
info: def Cryptix.CertiAkita.BookSparse.Layout.count : Cryptix.CertiAkita.BookSparse.Layout → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookSparse.Layout.units128 => Cryptix.CertiAkita.BookSparse.nv30.count
  | Cryptix.CertiAkita.BookSparse.Layout.units128x2 => Cryptix.CertiAkita.BookSparse.nv32.count
  | Cryptix.CertiAkita.BookSparse.Layout.mixed64 n => n
  | Cryptix.CertiAkita.BookSparse.Layout.selective64 n pool => n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Layout.count

/--
info: def Cryptix.CertiAkita.BookSparse.Layout.bytes : Cryptix.CertiAkita.BookSparse.Layout → ℕ :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookSparse.Layout.units128 => Cryptix.CertiAkita.BookSparse.nv30.tapeBytes
  | Cryptix.CertiAkita.BookSparse.Layout.units128x2 => Cryptix.CertiAkita.BookSparse.nv32.tapeBytes
  | Cryptix.CertiAkita.BookSparse.Layout.mixed64 n => n * 16
  | Cryptix.CertiAkita.BookSparse.Layout.selective64 count pool => Cryptix.CertiAkita.BookSparse.poolBytes pool
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Layout.bytes

/--
info: def Cryptix.CertiAkita.BookSparse.layout? : ℕ → ℕ → Option Cryptix.CertiAkita.BookSparse.Layout :=
fun x x_1 =>
  match x, x_1 with
  | 32, 0 => some Cryptix.CertiAkita.BookSparse.Layout.units128x2
  | 32, 1 => some (Cryptix.CertiAkita.BookSparse.Layout.mixed64 241)
  | 32, 2 => some (Cryptix.CertiAkita.BookSparse.Layout.mixed64 40)
  | 32, 3 => some (Cryptix.CertiAkita.BookSparse.Layout.mixed64 29)
  | 32, 4 => some (Cryptix.CertiAkita.BookSparse.Layout.mixed64 12)
  | 30, 0 => some Cryptix.CertiAkita.BookSparse.Layout.units128
  | 30, 1 => some (Cryptix.CertiAkita.BookSparse.Layout.mixed64 242)
  | 30, 2 => some (Cryptix.CertiAkita.BookSparse.Layout.mixed64 53)
  | 30, 3 => some (Cryptix.CertiAkita.BookSparse.Layout.mixed64 24)
  | 30, 4 => some (Cryptix.CertiAkita.BookSparse.Layout.mixed64 11)
  | 28, 0 => some (Cryptix.CertiAkita.BookSparse.Layout.mixed64 512)
  | 28, 1 => some (Cryptix.CertiAkita.BookSparse.Layout.mixed64 118)
  | 28, 2 => some (Cryptix.CertiAkita.BookSparse.Layout.mixed64 34)
  | 28, 3 => some (Cryptix.CertiAkita.BookSparse.Layout.selective64 19 551)
  | 32, 5 => some (Cryptix.CertiAkita.BookSparse.Layout.selective64 9 373)
  | 30, 5 => some (Cryptix.CertiAkita.BookSparse.Layout.selective64 9 373)
  | 28, 4 => some (Cryptix.CertiAkita.BookSparse.Layout.selective64 9 373)
  | 32, 6 => some (Cryptix.CertiAkita.BookSparse.Layout.selective64 4 297)
  | 30, 6 => some (Cryptix.CertiAkita.BookSparse.Layout.selective64 4 297)
  | 28, 5 => some (Cryptix.CertiAkita.BookSparse.Layout.selective64 4 297)
  | 32, 7 => some (Cryptix.CertiAkita.BookSparse.Layout.selective64 6 327)
  | 30, 7 => some (Cryptix.CertiAkita.BookSparse.Layout.selective64 6 327)
  | 28, 6 => some (Cryptix.CertiAkita.BookSparse.Layout.selective64 6 327)
  | x, x_2 => none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.layout?

/--
info: def Cryptix.CertiAkita.BookSparse.levelBytes? : ℕ → ℕ → Option ℕ :=
fun n level => Option.map Cryptix.CertiAkita.BookSparse.Layout.bytes (Cryptix.CertiAkita.BookSparse.layout? n level)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.levelBytes?

/--
info: def Cryptix.CertiAkita.BookSparse.Layout.read? : Cryptix.CertiAkita.BookSparse.Layout →
  ByteArray → Option (Array Cryptix.CertiAkita.BookSparse.Challenge) :=
fun l bs =>
  match l with
  | Cryptix.CertiAkita.BookSparse.Layout.units128 => Cryptix.CertiAkita.BookSparse.decode? 30 bs
  | Cryptix.CertiAkita.BookSparse.Layout.units128x2 => Cryptix.CertiAkita.BookSparse.decode? 32 bs
  | Cryptix.CertiAkita.BookSparse.Layout.mixed64 k =>
    if bs.size = k * 16 then some (Array.ofFn fun i => Cryptix.CertiAkita.BookSparse.candidate28 bs ↑i) else none
  | Cryptix.CertiAkita.BookSparse.Layout.selective64 count pool => Cryptix.CertiAkita.BookSparse.filtered? bs pool count
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Layout.read?

/--
info: def Cryptix.CertiAkita.BookSparse.decodeLevel? : ℕ →
  ℕ → ByteArray → Option (Array Cryptix.CertiAkita.BookSparse.Challenge) :=
fun n level bs => do
  let l ← Cryptix.CertiAkita.BookSparse.layout? n level
  l.read? bs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.decodeLevel?

/--
info: def Cryptix.CertiAkita.BookSparse.Layout.Admissible : Cryptix.CertiAkita.BookSparse.Layout →
  Cryptix.CertiAkita.BookSparse.Challenge → Prop :=
fun l c =>
  match l with
  | Cryptix.CertiAkita.BookSparse.Layout.units128 => c.Valid Cryptix.CertiAkita.BookSparse.nv30
  | Cryptix.CertiAkita.BookSparse.Layout.units128x2 => c.Valid Cryptix.CertiAkita.BookSparse.nv32
  | Cryptix.CertiAkita.BookSparse.Layout.mixed64 count => c.Valid Cryptix.CertiAkita.BookSparse.nv28
  | Cryptix.CertiAkita.BookSparse.Layout.selective64 count pool => Cryptix.CertiAkita.BookSparse.strict64 c = true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Layout.Admissible

/--
info: def Cryptix.CertiAkita.BookSparse.Mixed.binomial : ℕ → ℕ → ℕ :=
fun n k => Cryptix.CertiAkita.Fp128.UnitShell.capacity n k / 2 ^ k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Mixed.binomial

/--
info: def Cryptix.CertiAkita.BookSparse.Mixed.entries : ℕ → ℕ → List Cryptix.CertiAkita.Fp128.F :=
fun b x =>
  have rank := x / 2 ^ (31 + b);
  have first := Cryptix.CertiAkita.BookSparse.Mixed.binomial 64 31;
  have ys := (Cryptix.CertiAkita.BookSparse.Mixed.unrank✝ 64 31 (rank % first)).reverse;
  have zs := (Cryptix.CertiAkita.BookSparse.Mixed.unrank✝ 33 b (rank / first)).reverse;
  Cryptix.CertiAkita.Fp128.Sparse.expand ys zs x (x / 2 ^ 31)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Mixed.entries

/--
info: def Cryptix.CertiAkita.BookSparse.Mixed.row : ℕ → ℕ → Vector Cryptix.CertiAkita.Fp128.F 64 :=
fun b x =>
  Vector.mk (Cryptix.CertiAkita.BookSparse.Mixed.entries b x).toArray
    (Cryptix.CertiAkita.BookSparse.Mixed.row._proof_1 b x)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Mixed.row

/--
info: def Cryptix.CertiAkita.BookSparse.Mixed.rankSpace : ℕ → ℕ :=
fun b => Cryptix.CertiAkita.BookSparse.Mixed.binomial 64 31 * Cryptix.CertiAkita.BookSparse.Mixed.binomial 33 b
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Mixed.rankSpace

/--
info: def Cryptix.CertiAkita.BookSparse.Norm.cosine : ℕ → ℤ :=
fun t =>
  let i := t % 128;
  Cryptix.CertiAkita.BookSparse.Norm.table✝[min i (128 - i)]
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Norm.cosine

/--
info: def Cryptix.CertiAkita.BookSparse.Norm.sine : ℕ → ℤ :=
fun t => Cryptix.CertiAkita.BookSparse.Norm.cosine (t + 96)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Norm.sine

/--
info: def Cryptix.CertiAkita.BookSparse.Norm.evaluate : Array ℤ → ℕ → ℤ × ℤ :=
fun coeffs k =>
  (have re := 0;
    have im := 0;
    do
    let __s ←
      forIn [:coeffs.size] (re, im) fun j __s =>
          have re := __s.1;
          have im := __s.2;
          have a := coeffs[j]?.getD 0;
          if (a != 0) = true then
            have t := (2 * k + 1) * j;
            have re := re + a * Cryptix.CertiAkita.BookSparse.Norm.cosine t;
            have im := im + a * Cryptix.CertiAkita.BookSparse.Norm.sine t;
            pure (ForInStep.yield (re, im))
          else pure (ForInStep.yield (re, im))
    have re : ℤ := __s.1
    have im : ℤ := __s.2
    pure (re, im)).run
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Norm.evaluate

/--
info: def Cryptix.CertiAkita.BookSparse.Norm.upper : Array ℤ → ℕ → ℕ :=
fun coeffs k =>
  have z := Cryptix.CertiAkita.BookSparse.Norm.evaluate coeffs k;
  have x := z.1.natAbs;
  have y := z.2.natAbs;
  x * x + y * y + 2 * 53 * (x + y) + 2 * 53 * 53
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Norm.upper

/--
info: def Cryptix.CertiAkita.BookSparse.Norm.limit : ℕ :=
18 * 18 * 2 ^ 96
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Norm.limit

/--
info: def Cryptix.CertiAkita.BookSparse.strict64 : Cryptix.CertiAkita.BookSparse.Challenge → Bool :=
fun c =>
  c.check Cryptix.CertiAkita.BookSparse.selective &&
    have coeffs := Array.map Cryptix.CertiAkita.BookSparse.Challenge.signed c.row;
    (List.range 32).all fun k =>
      decide (Cryptix.CertiAkita.BookSparse.Norm.upper coeffs k ≤ Cryptix.CertiAkita.BookSparse.Norm.limit)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.strict64

/--
info: def Cryptix.CertiAkita.BookSparse.Selective.rank131 : Cryptix.CertiAkita.BookSparse.Challenge → ℕ :=
fun c =>
  have p := Cryptix.CertiAkita.BookSparse.Selective.parts✝ c.row.toList;
  have rank :=
    Cryptix.CertiAkita.Fp128.Sparse.rank (Cryptix.CertiAkita.BookSparse.Selective.Parts.units✝ p).reverse +
      Cryptix.CertiAkita.Fp128.Sparse.choose 64 31 *
        Cryptix.CertiAkita.Fp128.Sparse.rank (Cryptix.CertiAkita.BookSparse.Selective.Parts.doubles✝ p).reverse;
  Cryptix.CertiAkita.BookSparse.Selective.Parts.sign1✝ p +
      2 ^ 31 * Cryptix.CertiAkita.BookSparse.Selective.Parts.sign2✝ p +
    2 ^ 42 * rank
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Selective.rank131

/--
info: structure Cryptix.CertiAkita.BookSparse.Geometry : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookSparse.Geometry.dimension : ℕ
  Cryptix.CertiAkita.BookSparse.Geometry.count : ℕ
  Cryptix.CertiAkita.BookSparse.Geometry.units : ℕ
  Cryptix.CertiAkita.BookSparse.Geometry.doubles : ℕ
  Cryptix.CertiAkita.BookSparse.Geometry.rankBits : ℕ
constructor:
  Cryptix.CertiAkita.BookSparse.Geometry.mk (dimension count units doubles rankBits : ℕ) :
    Cryptix.CertiAkita.BookSparse.Geometry
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Geometry

/--
info: def Cryptix.CertiAkita.BookSparse.Geometry.slotBits : Cryptix.CertiAkita.BookSparse.Geometry → ℕ :=
fun g => g.units + g.doubles + g.rankBits
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Geometry.slotBits

/--
info: def Cryptix.CertiAkita.BookSparse.Geometry.tapeBytes : Cryptix.CertiAkita.BookSparse.Geometry → ℕ :=
fun g => (g.count * g.slotBits + 63) / 64 * 8
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.Geometry.tapeBytes

/--
info: def Cryptix.CertiAkita.BookSparse.nv28 : Cryptix.CertiAkita.BookSparse.Geometry :=
{ dimension := 64, count := 512, units := 31, doubles := 10, rankBits := 87 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.nv28

/--
info: def Cryptix.CertiAkita.BookSparse.nv30 : Cryptix.CertiAkita.BookSparse.Geometry :=
{ dimension := 128, count := 1024, units := 31, doubles := 0, rankBits := 98 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.nv30

/--
info: def Cryptix.CertiAkita.BookSparse.nv32 : Cryptix.CertiAkita.BookSparse.Geometry :=
have __src := Cryptix.CertiAkita.BookSparse.nv30;
{ dimension := __src.dimension, count := 2048, units := __src.units, doubles := __src.doubles,
  rankBits := __src.rankBits }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.nv32

/--
info: def Cryptix.CertiAkita.BookSparse.geometry? : ℕ → Option Cryptix.CertiAkita.BookSparse.Geometry :=
fun n =>
  if n = 30 then some Cryptix.CertiAkita.BookSparse.nv30
  else
    if n = 28 then some Cryptix.CertiAkita.BookSparse.nv28
    else if n = 32 then some Cryptix.CertiAkita.BookSparse.nv32 else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.geometry?

/--
info: def Cryptix.CertiAkita.BookSparse.slot28 : ByteArray → ℕ → ℕ :=
fun bs i => Cryptix.CertiAkita.Fp128.Sparse.word bs (16 * i) 16
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.slot28

/--
info: def Cryptix.CertiAkita.BookSparse.slot30 : ByteArray → ℕ → Fin (2 ^ 129) :=
fun bs i =>
  let start := 129 * i;
  let raw := Cryptix.CertiAkita.Fp128.Sparse.word bs (start / 8) 17;
  ⟨raw >>> (start % 8) % 2 ^ 129, Cryptix.CertiAkita.BookSparse.slot30._proof_1 bs i⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.slot30

/--
info: def Cryptix.CertiAkita.BookSparse.row28 : ByteArray → ℕ → Vector Cryptix.CertiAkita.Fp128.F 64 :=
fun bs i => Cryptix.CertiAkita.Fp128.Sparse.candidate (Cryptix.CertiAkita.BookSparse.slot28 bs i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.row28

/--
info: def Cryptix.CertiAkita.BookSparse.row30 : ByteArray → ℕ → Vector Cryptix.CertiAkita.Fp128.F 128 :=
fun bs i => Cryptix.CertiAkita.Fp128.UnitShell.decode 128 31 129 (Cryptix.CertiAkita.BookSparse.slot30 bs i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSparse.row30

/--
info: def Cryptix.CertiAkita.BookSponge.mask : UInt8 → ByteArray :=
fun tag => { data := Array.replicate 127 0 }.push tag
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.mask

/--
info: def Cryptix.CertiAkita.BookSponge.be64 : ℕ → ByteArray :=
fun i => { data := (Cryptix.CertiAkita.Fp128.le 8 i).data.reverse }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.be64

/--
info: def Cryptix.CertiAkita.BookSponge.sealBytes : Cryptix.CertiBlake2b.Digest64 →
  ByteArray → Cryptix.CertiBlake2b.Digest64 :=
fun cv pending =>
  have d := Cryptix.CertiBlake2b.hash (Cryptix.CertiAkita.BookSponge.mask 0 ++ cv.toBytes ++ pending);
  Cryptix.CertiBlake2b.hash d.toBytes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.sealBytes

/--
info: def Cryptix.CertiAkita.BookSponge.block : Cryptix.CertiBlake2b.Digest64 → ℕ → ByteArray :=
fun cv i =>
  (Cryptix.CertiBlake2b.hash
      (Cryptix.CertiAkita.BookSponge.mask 1 ++ cv.toBytes ++ Cryptix.CertiAkita.BookSponge.be64 i)).toBytes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.block

/--
info: def Cryptix.CertiAkita.BookSponge.finish : Cryptix.CertiBlake2b.Digest64 → ℕ → Cryptix.CertiBlake2b.Digest64 :=
fun cv consumed =>
  Cryptix.CertiBlake2b.hash
    (Cryptix.CertiAkita.BookSponge.mask 2 ++ cv.toBytes ++ Cryptix.CertiAkita.BookSponge.be64 consumed)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.finish

/--
info: structure Cryptix.CertiAkita.BookSponge.Reader : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.BookSponge.Reader.cv : Cryptix.CertiBlake2b.Digest64
  Cryptix.CertiAkita.BookSponge.Reader.consumed : ℕ
  private Cryptix.CertiAkita.BookSponge.Reader.cache✝ : ByteArray
constructor:
  private Cryptix.CertiAkita.BookSponge.Reader.mk✝ (cv : Cryptix.CertiBlake2b.Digest64) (consumed : ℕ)
    (cache : ByteArray) : Cryptix.CertiAkita.BookSponge.Reader
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.Reader

/--
info: inductive Cryptix.CertiAkita.BookSponge.State : Type
number of parameters: 0
constructors:
Cryptix.CertiAkita.BookSponge.State.start : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.BookSponge.State
Cryptix.CertiAkita.BookSponge.State.writing : Cryptix.CertiBlake2b.Digest64 →
  ByteArray → Cryptix.CertiAkita.BookSponge.State
Cryptix.CertiAkita.BookSponge.State.reading : Cryptix.CertiAkita.BookSponge.Reader → Cryptix.CertiAkita.BookSponge.State
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.State

/--
info: def Cryptix.CertiAkita.BookSponge.ratchet : Cryptix.CertiAkita.BookSponge.State → Cryptix.CertiAkita.BookSponge.State :=
fun x =>
  match x with
  | Cryptix.CertiAkita.BookSponge.State.start cv => Cryptix.CertiAkita.BookSponge.State.start cv
  | Cryptix.CertiAkita.BookSponge.State.writing cv pending =>
    Cryptix.CertiAkita.BookSponge.State.start (Cryptix.CertiAkita.BookSponge.sealBytes cv pending)
  | Cryptix.CertiAkita.BookSponge.State.reading r =>
    Cryptix.CertiAkita.BookSponge.State.start (Cryptix.CertiAkita.BookSponge.finish r.cv r.consumed)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.ratchet

/--
info: def Cryptix.CertiAkita.BookSponge.absorb : Cryptix.CertiAkita.BookSponge.State →
  ByteArray → Cryptix.CertiAkita.BookSponge.State :=
fun s bs =>
  match s with
  | Cryptix.CertiAkita.BookSponge.State.start cv => Cryptix.CertiAkita.BookSponge.State.writing cv bs
  | Cryptix.CertiAkita.BookSponge.State.writing cv pending =>
    Cryptix.CertiAkita.BookSponge.State.writing cv (pending ++ bs)
  | Cryptix.CertiAkita.BookSponge.State.reading r =>
    Cryptix.CertiAkita.BookSponge.State.writing (Cryptix.CertiAkita.BookSponge.finish r.cv r.consumed) bs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.absorb

/--
info: def Cryptix.CertiAkita.BookSponge.init : ByteArray → Cryptix.CertiAkita.BookSponge.State :=
fun session =>
  Cryptix.CertiAkita.BookSponge.absorb
    (Cryptix.CertiAkita.BookSponge.absorb (Cryptix.CertiAkita.BookSponge.State.start Cryptix.CertiBlake2b.Digest64.zero)
      Cryptix.CertiAkita.Spongefish.sessionId)
    (Cryptix.CertiAkita.Spongefish.bytesMsg session)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.init

/--
info: def Cryptix.CertiAkita.BookSponge.squeeze : Cryptix.CertiAkita.BookSponge.State →
  ℕ → ByteArray × Cryptix.CertiAkita.BookSponge.State :=
fun s n =>
  have t := Cryptix.CertiAkita.BookSponge.collect✝ (Cryptix.CertiAkita.BookSponge.reader✝ s) ByteArray.empty n;
  (t.1, Cryptix.CertiAkita.BookSponge.State.reading t.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.squeeze

/--
info: def Cryptix.CertiAkita.BookSponge.maxChallengeBytes : ℕ :=
16777216
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.maxChallengeBytes

/--
info: def Cryptix.CertiAkita.BookSponge.challengeBytes? : ℕ → Option ℕ :=
fun n =>
  if n = 0 then some 0 else if n < 65536 then some ((n + 1) * 16) else if n ≤ 1048574 then some ((n + 2) * 16) else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.challengeBytes?

/--
info: def Cryptix.CertiAkita.BookSponge.decodePool? : ByteArray → ℕ → Option (Array Cryptix.CertiAkita.Fp128.F) :=
fun bs n =>
  if Cryptix.CertiAkita.BookSponge.challengeBytes? n = some bs.size then
    have out := Cryptix.CertiAkita.BookSponge.accepted✝ bs n;
    if out.size = n then some out else none
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.decodePool?

/--
info: def Cryptix.CertiAkita.BookSponge.draws? : Cryptix.CertiAkita.BookSponge.State →
  ℕ → Option (Array Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.BookSponge.State) :=
fun s n =>
  if n = 0 then pure (#[], s)
  else do
    let count ← Cryptix.CertiAkita.BookSponge.challengeBytes? n
    have tape : ByteArray × Cryptix.CertiAkita.BookSponge.State := Cryptix.CertiAkita.BookSponge.squeeze s count
    let xs ← Cryptix.CertiAkita.BookSponge.decodePool? tape.1 n
    pure (xs, tape.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.draws?

/--
info: def Cryptix.CertiAkita.BookSponge.draw? : Cryptix.CertiAkita.BookSponge.State →
  Option (Cryptix.CertiAkita.Fp128.F × Cryptix.CertiAkita.BookSponge.State) :=
fun s => do
  let __x ← Cryptix.CertiAkita.BookSponge.draws? s 1
  match __x with
    | (xs, t) => do
      let x ← xs[0]?
      pure (x, t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.draw?

/--
info: def Cryptix.CertiAkita.BookSponge.maxWorkBits : ℕ :=
57
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.maxWorkBits

/--
info: def Cryptix.CertiAkita.BookSponge.checkGrind? : Cryptix.CertiAkita.BookSponge.State →
  ℕ → ℕ → Option Cryptix.CertiAkita.BookSponge.State :=
fun s bits nonce =>
  if bits = 0 then if nonce = 0 then some s else none
  else
    if bits > Cryptix.CertiAkita.BookSponge.maxWorkBits then none
    else
      if nonce < 2 ^ (bits + 7) then
        have check :=
          Cryptix.CertiAkita.BookSponge.squeeze
            (Cryptix.CertiAkita.BookSponge.absorb s (Cryptix.CertiAkita.Fp128.le 8 nonce)) 8;
        if (Cryptix.CertiBlake2b.word64 check.1 0).toNat % 2 ^ bits = 0 then some check.2 else none
      else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.checkGrind?

/--
info: def Cryptix.CertiAkita.BookSponge.checkPublicGrind? : Cryptix.CertiAkita.BookSponge.State →
  ℕ → Option ℕ → Option Cryptix.CertiAkita.BookSponge.State :=
fun s bits nonce =>
  match nonce with
  | none => if bits = 0 then some s else none
  | some n => if bits = 0 then none else Cryptix.CertiAkita.BookSponge.checkGrind? s bits n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.checkPublicGrind?

/--
info: def Cryptix.CertiAkita.BookSponge.verifyGrind? : Cryptix.CertiAkita.BookSponge.State →
  ℕ → ByteArray → Option Cryptix.CertiAkita.BookSponge.State :=
fun s bits encoded =>
  if bits = 0 then if encoded.size = 0 then pure s else none
  else
    if bits > Cryptix.CertiAkita.BookSponge.maxWorkBits then none
    else do
      let __x ← Cryptix.CertiAkita.Fp128.Wire.readNonce encoded 0 (bits + 7)
      match __x with
        | (nonce, stop) =>
          if (stop != encoded.size) = true then none else Cryptix.CertiAkita.BookSponge.checkGrind? s bits nonce
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.verifyGrind?

/--
info: def Cryptix.CertiAkita.BookSponge.grind? : Cryptix.CertiAkita.BookSponge.State →
  ℕ → Option (ℕ × Cryptix.CertiAkita.BookSponge.State) :=
fun s bits =>
  if bits ≤ Cryptix.CertiAkita.BookSponge.maxWorkBits then
    Cryptix.CertiAkita.BookSponge.search✝ s bits (if bits = 0 then 1 else 2 ^ (bits + 7)) 0
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.BookSponge.grind?

/--
info: Cryptix.CertiAkita.BookSparse.accepted : ∀ (n : ℕ) (bytes : ByteArray),
  (Cryptix.CertiAkita.BookSparse.decode? n bytes).isSome = true ↔
    n = 30 ∧ bytes.size = 16512 ∨ n = 28 ∧ bytes.size = 8192 ∨ n = 32 ∧ bytes.size = 33024
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.accepted

/--
info: @Cryptix.CertiAkita.BookSparse.valid_array : ∀ {g : Cryptix.CertiAkita.BookSparse.Geometry}
  (f : ℕ → Cryptix.CertiAkita.BookSparse.Challenge),
  (∀ (i : ℕ), (f i).Valid g) →
    ∀ {cs : Array Cryptix.CertiAkita.BookSparse.Challenge},
      some (Array.ofFn fun i => f ↑i) = some cs → cs.size = g.count ∧ ∀ (i : ℕ) (h : i < cs.size), cs[i].Valid g
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.valid_array

/--
info: @Cryptix.CertiAkita.BookSparse.decode_spec : ∀ {n : ℕ} {bytes : ByteArray}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookSparse.decode? n bytes = some cs →
    ∃ g,
      Cryptix.CertiAkita.BookSparse.geometry? n = some g ∧
        bytes.size = g.tapeBytes ∧ cs.size = g.count ∧ ∀ (i : ℕ) (h : i < cs.size), cs[i].Valid g
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.decode_spec

/--
info: Cryptix.CertiAkita.BookSparse.word_bit : ∀ (bs : ByteArray) (start n j : ℕ),
  j < 8 * n →
    (Cryptix.CertiAkita.Fp128.Sparse.word bs start n).testBit j = Cryptix.CertiAkita.BookSparse.bitAt bs (8 * start + j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.word_bit

/--
info: Cryptix.CertiAkita.BookSparse.slot28_bit : ∀ (bs : ByteArray) (i j : ℕ),
  j < 128 → (Cryptix.CertiAkita.BookSparse.slot28 bs i).testBit j = Cryptix.CertiAkita.BookSparse.bitAt bs (128 * i + j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.slot28_bit

/--
info: Cryptix.CertiAkita.BookSparse.slot30_bit : ∀ (bs : ByteArray) (i j : ℕ),
  j < 129 →
    (↑(Cryptix.CertiAkita.BookSparse.slot30 bs i)).testBit j = Cryptix.CertiAkita.BookSparse.bitAt bs (129 * i + j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.slot30_bit

/--
info: Cryptix.CertiAkita.BookSparse.slot131_bit : ∀ (bs : ByteArray) (i j : ℕ),
  j < 131 →
    (Cryptix.CertiAkita.BookSparse.slot131 bs i).testBit j = Cryptix.CertiAkita.BookSparse.bitAt bs (131 * i + j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.slot131_bit

/--
info: @Cryptix.CertiAkita.BookSparse.tape_ext : ∀ {xs ys : ByteArray},
  xs.size = ys.size →
    (∀ j < 8 * xs.size, Cryptix.CertiAkita.BookSparse.bitAt xs j = Cryptix.CertiAkita.BookSparse.bitAt ys j) → xs = ys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.tape_ext

/--
info: Cryptix.CertiAkita.BookSparse.Challenge.check_iff : ∀ (c : Cryptix.CertiAkita.BookSparse.Challenge)
  (g : Cryptix.CertiAkita.BookSparse.Geometry), c.check g = true ↔ c.Valid g
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Challenge.check_iff

/--
info: Cryptix.CertiAkita.BookSparse.Challenge.size_coeffs : ∀ (c : Cryptix.CertiAkita.BookSparse.Challenge),
  c.coeffs.size = c.positions.size
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Challenge.size_coeffs

/--
info: @Cryptix.CertiAkita.BookSparse.Challenge.dense_eq : ∀ {c : Cryptix.CertiAkita.BookSparse.Challenge}
  {g : Cryptix.CertiAkita.BookSparse.Geometry}, c.Valid g → c.dense g.dimension = c.row
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Challenge.dense_eq

/--
info: Cryptix.CertiAkita.BookSparse.candidate28_row : ∀ (bs : ByteArray) (i : ℕ),
  (Cryptix.CertiAkita.BookSparse.candidate28 bs i).row = (Cryptix.CertiAkita.BookSparse.row28 bs i).toArray
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.candidate28_row

/--
info: Cryptix.CertiAkita.BookSparse.candidate28_valid : ∀ (bs : ByteArray) (i : ℕ),
  (Cryptix.CertiAkita.BookSparse.candidate28 bs i).Valid Cryptix.CertiAkita.BookSparse.nv28
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.candidate28_valid

/--
info: Cryptix.CertiAkita.BookSparse.candidate30_valid : ∀ (bs : ByteArray) (i : ℕ),
  (Cryptix.CertiAkita.BookSparse.candidate30 bs i).Valid Cryptix.CertiAkita.BookSparse.nv30
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.candidate30_valid

/--
info: Cryptix.CertiAkita.BookSparse.candidate32_valid : ∀ (bs : ByteArray) (i : ℕ),
  (Cryptix.CertiAkita.BookSparse.candidate30 bs i).Valid Cryptix.CertiAkita.BookSparse.nv32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.candidate32_valid

/--
info: Cryptix.CertiAkita.BookSparse.candidate131_valid : ∀ (x : ℕ),
  x / 2 ^ 42 < Cryptix.CertiAkita.BookSparse.Mixed.rankSpace 11 →
    (Cryptix.CertiAkita.BookSparse.candidate131 x).Valid Cryptix.CertiAkita.BookSparse.selective
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.candidate131_valid

/--
info: @Cryptix.CertiAkita.BookSparse.fits131 : ∀ {pool i : ℕ},
  i < pool → 131 * i / 8 + (131 * i % 8 + 138) / 8 ≤ Cryptix.CertiAkita.BookSparse.poolBytes pool
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.fits131

/--
info: Cryptix.CertiAkita.BookSparse.accept131_iff : ∀ (x : ℕ) (c : Cryptix.CertiAkita.BookSparse.Challenge),
  Cryptix.CertiAkita.BookSparse.accept131? x = some c ↔
    x / 2 ^ 42 < Cryptix.CertiAkita.BookSparse.Mixed.rankSpace 11 ∧
      Cryptix.CertiAkita.BookSparse.candidate131 x = c ∧ Cryptix.CertiAkita.BookSparse.strict64 c = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.accept131_iff

/--
info: Cryptix.CertiAkita.BookSparse.collect_spec : ∀ (read : ℕ → Option Cryptix.CertiAkita.BookSparse.Challenge)
  (pool w i : ℕ),
  Cryptix.CertiAkita.BookSparse.collect? read pool w i =
    have xs := Cryptix.CertiAkita.BookSparse.survivors read pool i;
    if w ≤ xs.length then some (List.take w xs) else none
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.collect_spec

/--
info: Cryptix.CertiAkita.BookSparse.filtered_spec : ∀ (bytes : ByteArray) (pool count : ℕ),
  Cryptix.CertiAkita.BookSparse.filtered? bytes pool count =
    have xs :=
      Cryptix.CertiAkita.BookSparse.survivors
        (fun i => Cryptix.CertiAkita.BookSparse.accept131? (Cryptix.CertiAkita.BookSparse.slot131 bytes i)) pool 0;
    if bytes.size = Cryptix.CertiAkita.BookSparse.poolBytes pool ∧ count ≤ xs.length then
      some (List.take count xs).toArray
    else none
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.filtered_spec

/--
info: @Cryptix.CertiAkita.BookSparse.candidate28_injective : ∀ {xs ys : ByteArray} {i : ℕ},
  (Cryptix.CertiAkita.BookSparse.candidate28 xs i).row = (Cryptix.CertiAkita.BookSparse.candidate28 ys i).row →
    Cryptix.CertiAkita.BookSparse.slot28 xs i = Cryptix.CertiAkita.BookSparse.slot28 ys i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.candidate28_injective

/--
info: @Cryptix.CertiAkita.BookSparse.candidate30_injective : ∀ {xs ys : ByteArray} {i : ℕ},
  (Cryptix.CertiAkita.BookSparse.candidate30 xs i).row = (Cryptix.CertiAkita.BookSparse.candidate30 ys i).row →
    Cryptix.CertiAkita.BookSparse.slot30 xs i = Cryptix.CertiAkita.BookSparse.slot30 ys i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.candidate30_injective

/--
info: @Cryptix.CertiAkita.BookSparse.decode_injective : ∀ {n : ℕ} {xs ys : ByteArray}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookSparse.decode? n xs = some cs → Cryptix.CertiAkita.BookSparse.decode? n ys = some cs → xs = ys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.decode_injective

/--
info: @Cryptix.CertiAkita.BookSparse.Layout.mixed64_injective : ∀ {k : ℕ} {xs ys : ByteArray}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge},
  (Cryptix.CertiAkita.BookSparse.Layout.mixed64 k).read? xs = some cs →
    (Cryptix.CertiAkita.BookSparse.Layout.mixed64 k).read? ys = some cs → xs = ys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Layout.mixed64_injective

/--
info: Cryptix.CertiAkita.BookSparse.level_sizes : List.map (Cryptix.CertiAkita.BookSparse.levelBytes? 30) (List.range 9) =
    [some 16512, some 3872, some 848, some 384, some 176, some 6112, some 4864, some 5360, none] ∧
  List.map (Cryptix.CertiAkita.BookSparse.levelBytes? 28) (List.range 8) =
    [some 8192, some 1888, some 544, some 9024, some 6112, some 4864, some 5360, none]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.level_sizes

/--
info: Cryptix.CertiAkita.BookSparse.level_sizes32 : List.map (Cryptix.CertiAkita.BookSparse.levelBytes? 32) (List.range 9) =
    [some 33024, some 3856, some 640, some 464, some 192, some 6112, some 4864, some 5360, none] ∧
  List.map (fun i => Option.map Cryptix.CertiAkita.BookSparse.Layout.count (Cryptix.CertiAkita.BookSparse.layout? 32 i))
      (List.range 9) =
    [some 2048, some 241, some 40, some 29, some 12, some 9, some 4, some 6, none]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.level_sizes32

/--
info: @Cryptix.CertiAkita.BookSparse.survived : ∀ {read : ℕ → Option Cryptix.CertiAkita.BookSparse.Challenge} {pool i : ℕ}
  {c : Cryptix.CertiAkita.BookSparse.Challenge},
  c ∈ Cryptix.CertiAkita.BookSparse.survivors read pool i → ∃ j, i ≤ j ∧ j < i + pool ∧ read j = some c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.survived

/--
info: @Cryptix.CertiAkita.BookSparse.filtered_valid : ∀ {bs : ByteArray} {pool count : ℕ}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookSparse.filtered? bs pool count = some cs →
    bs.size = Cryptix.CertiAkita.BookSparse.poolBytes pool ∧
      cs.size = count ∧
        ∀ c ∈ cs,
          Cryptix.CertiAkita.BookSparse.strict64 c = true ∧
            ∃ i < pool,
              Cryptix.CertiAkita.BookSparse.slot131 bs i / 2 ^ 42 < Cryptix.CertiAkita.BookSparse.Mixed.rankSpace 11 ∧
                Cryptix.CertiAkita.BookSparse.candidate131 (Cryptix.CertiAkita.BookSparse.slot131 bs i) = c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.filtered_valid

/--
info: @Cryptix.CertiAkita.BookSparse.Layout.read_spec : ∀ {l : Cryptix.CertiAkita.BookSparse.Layout} {bs : ByteArray}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge},
  l.read? bs = some cs → bs.size = l.bytes ∧ cs.size = l.count ∧ ∀ c ∈ cs, l.Admissible c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Layout.read_spec

/--
info: @Cryptix.CertiAkita.BookSparse.decodeLevel_spec : ∀ {n level : ℕ} {bs : ByteArray}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookSparse.decodeLevel? n level bs = some cs →
    ∃ l,
      Cryptix.CertiAkita.BookSparse.layout? n level = some l ∧
        bs.size = l.bytes ∧ cs.size = l.count ∧ ∀ c ∈ cs, l.Admissible c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.decodeLevel_spec

/--
info: Cryptix.CertiAkita.BookSparse.Mixed.binomial_eq : ∀ (n k : ℕ),
  Cryptix.CertiAkita.BookSparse.Mixed.binomial n k = Cryptix.CertiAkita.Fp128.Sparse.choose n k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Mixed.binomial_eq

/--
info: Cryptix.CertiAkita.BookSparse.Mixed.entries_eq : ∀ (b x : ℕ),
  Cryptix.CertiAkita.BookSparse.Mixed.entries b x =
    Cryptix.CertiAkita.Fp128.Sparse.expand
      (Cryptix.CertiAkita.Fp128.Sparse.unrank 64 31
          (x / 2 ^ (31 + b) % Cryptix.CertiAkita.Fp128.Sparse.choose 64 31)).reverse
      (Cryptix.CertiAkita.Fp128.Sparse.unrank 33 b
          (x / 2 ^ (31 + b) / Cryptix.CertiAkita.Fp128.Sparse.choose 64 31)).reverse
      x (x / 2 ^ 31)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Mixed.entries_eq

/--
info: Cryptix.CertiAkita.BookSparse.Mixed.entries_length : ∀ (b x : ℕ),
  (Cryptix.CertiAkita.BookSparse.Mixed.entries b x).length = 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Mixed.entries_length

/--
info: Cryptix.CertiAkita.BookSparse.Mixed.row10_eq : ∀ (x : ℕ),
  Cryptix.CertiAkita.BookSparse.Mixed.row 10 x = Cryptix.CertiAkita.Fp128.Sparse.candidate x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Mixed.row10_eq

/--
info: Cryptix.CertiAkita.BookSparse.Mixed.selective_bits : 2 ^ 88 < Cryptix.CertiAkita.BookSparse.Mixed.rankSpace 11 ∧
  Cryptix.CertiAkita.BookSparse.Mixed.rankSpace 11 < 2 ^ 89
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Mixed.selective_bits

/--
info: Cryptix.CertiAkita.BookSparse.Mixed.entries_valid : ∀ (b x : ℕ),
  x / 2 ^ (31 + b) < Cryptix.CertiAkita.BookSparse.Mixed.rankSpace b →
    (List.filter Cryptix.CertiAkita.Fp128.Sparse.isUnit (Cryptix.CertiAkita.BookSparse.Mixed.entries b x)).length = 31 ∧
      (List.filter Cryptix.CertiAkita.Fp128.Sparse.isDouble (Cryptix.CertiAkita.BookSparse.Mixed.entries b x)).length =
          b ∧
        (Cryptix.CertiAkita.BookSparse.Mixed.entries b x).all Cryptix.CertiAkita.Fp128.Sparse.allowed = true
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Mixed.entries_valid

/--
info: Cryptix.CertiAkita.BookSparse.strict64_iff : ∀ (c : Cryptix.CertiAkita.BookSparse.Challenge),
  Cryptix.CertiAkita.BookSparse.strict64 c = true ↔
    c.Valid Cryptix.CertiAkita.BookSparse.selective ∧
      ∀ k < 32,
        Cryptix.CertiAkita.BookSparse.Norm.upper (Array.map Cryptix.CertiAkita.BookSparse.Challenge.signed c.row) k ≤
          Cryptix.CertiAkita.BookSparse.Norm.limit
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.strict64_iff

/--
info: Cryptix.CertiAkita.BookSparse.Selective.rank131_inverse : ∀ (x : ℕ),
  x / 2 ^ 42 < Cryptix.CertiAkita.BookSparse.Mixed.rankSpace 11 →
    Cryptix.CertiAkita.BookSparse.Selective.rank131 (Cryptix.CertiAkita.BookSparse.candidate131 x) = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Selective.rank131_inverse

/--
info: @Cryptix.CertiAkita.BookSparse.Selective.accepted_injective : ∀ {x y : ℕ} {c : Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookSparse.accept131? x = some c → Cryptix.CertiAkita.BookSparse.accept131? y = some c → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Selective.accepted_injective

/--
info: @Cryptix.CertiAkita.BookSparse.Selective.filtered_bits : ∀ {bs : ByteArray} {pool count : ℕ}
  {cs : Array Cryptix.CertiAkita.BookSparse.Challenge},
  Cryptix.CertiAkita.BookSparse.filtered? bs pool count = some cs →
    ∀ {c : Cryptix.CertiAkita.BookSparse.Challenge},
      c ∈ cs →
        ∃ i < pool,
          Cryptix.CertiAkita.BookSparse.strict64 c = true ∧
            ∀ b < 131,
              (Cryptix.CertiAkita.BookSparse.Selective.rank131 c).testBit b =
                Cryptix.CertiAkita.BookSparse.bitAt bs (131 * i + b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.Selective.filtered_bits

/--
info: Cryptix.CertiAkita.BookSparse.sizes : Cryptix.CertiAkita.BookSparse.nv28.slotBits = 128 ∧
  Cryptix.CertiAkita.BookSparse.nv28.tapeBytes = 8192 ∧
    Cryptix.CertiAkita.BookSparse.nv30.slotBits = 129 ∧
      Cryptix.CertiAkita.BookSparse.nv30.tapeBytes = 16512 ∧
        Cryptix.CertiAkita.BookSparse.nv28.count * Cryptix.CertiAkita.BookSparse.nv28.slotBits =
            8 * Cryptix.CertiAkita.BookSparse.nv28.tapeBytes ∧
          Cryptix.CertiAkita.BookSparse.nv30.count * Cryptix.CertiAkita.BookSparse.nv30.slotBits =
            8 * Cryptix.CertiAkita.BookSparse.nv30.tapeBytes
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.sizes

/--
info: Cryptix.CertiAkita.BookSparse.sizes32 : Cryptix.CertiAkita.BookSparse.nv32.slotBits = 129 ∧
  Cryptix.CertiAkita.BookSparse.nv32.tapeBytes = 33024 ∧
    Cryptix.CertiAkita.BookSparse.nv32.count * Cryptix.CertiAkita.BookSparse.nv32.slotBits =
      8 * Cryptix.CertiAkita.BookSparse.nv32.tapeBytes
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.sizes32

/--
info: Cryptix.CertiAkita.BookSparse.width28 : 2 ^ 128 ≤
    2 ^ 41 * (Cryptix.CertiAkita.Fp128.Sparse.choose 64 31 * Cryptix.CertiAkita.Fp128.Sparse.choose 33 10) ∧
  2 ^ 41 * (Cryptix.CertiAkita.Fp128.Sparse.choose 64 31 * Cryptix.CertiAkita.Fp128.Sparse.choose 33 10) < 2 ^ 129
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.width28

/--
info: Cryptix.CertiAkita.BookSparse.width30 : 2 ^ 129 ≤ 2 ^ 31 * Cryptix.CertiAkita.Fp128.Sparse.choose 128 31 ∧
  2 ^ 31 * Cryptix.CertiAkita.Fp128.Sparse.choose 128 31 < 2 ^ 130
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.width30

/--
info: Cryptix.CertiAkita.BookSparse.fits28 : ∀ (i : Fin 512), 16 * ↑i + 16 ≤ 8192
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.fits28

/--
info: Cryptix.CertiAkita.BookSparse.fits30 : ∀ (i : Fin 1024), 129 * ↑i / 8 + 17 ≤ 16512
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.fits30

/--
info: Cryptix.CertiAkita.BookSparse.fits32 : ∀ (i : Fin 2048), 129 * ↑i / 8 + 17 ≤ 33024
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.fits32

/--
info: Cryptix.CertiAkita.BookSparse.row28_valid : ∀ (bs : ByteArray) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Sparse.Valid (Cryptix.CertiAkita.BookSparse.row28 bs i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.row28_valid

/--
info: Cryptix.CertiAkita.BookSparse.row30_valid : ∀ (bs : ByteArray) (i : ℕ),
  Cryptix.CertiAkita.Fp128.UnitShell.Valid 31 (Cryptix.CertiAkita.BookSparse.row30 bs i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.row30_valid

/--
info: Cryptix.CertiAkita.BookSparse.row28_rank : ∀ (bs : ByteArray) (i : ℕ),
  Cryptix.CertiAkita.Fp128.Sparse.encodeCandidate (Cryptix.CertiAkita.BookSparse.row28 bs i) =
    Cryptix.CertiAkita.BookSparse.slot28 bs i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.row28_rank

/--
info: Cryptix.CertiAkita.BookSparse.row30_rank : ∀ (bs : ByteArray) (i : ℕ),
  Cryptix.CertiAkita.Fp128.UnitShell.encode 31 (Cryptix.CertiAkita.BookSparse.row30 bs i) =
    ↑(Cryptix.CertiAkita.BookSparse.slot30 bs i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSparse.row30_rank

/--
info: Cryptix.CertiAkita.BookSponge.mask_size : ∀ (tag : UInt8), (Cryptix.CertiAkita.BookSponge.mask tag).size = 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.mask_size

/--
info: Cryptix.CertiAkita.BookSponge.block_size : ∀ (cv : Cryptix.CertiBlake2b.Digest64) (i : ℕ),
  (Cryptix.CertiAkita.BookSponge.block cv i).size = 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.block_size

/--
info: Cryptix.CertiAkita.BookSponge.ratchet_idempotent : ∀ (s : Cryptix.CertiAkita.BookSponge.State),
  Cryptix.CertiAkita.BookSponge.ratchet (Cryptix.CertiAkita.BookSponge.ratchet s) =
    Cryptix.CertiAkita.BookSponge.ratchet s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.ratchet_idempotent

/--
info: Cryptix.CertiAkita.BookSponge.absorb_append : ∀ (s : Cryptix.CertiAkita.BookSponge.State) (a b : ByteArray),
  Cryptix.CertiAkita.BookSponge.absorb s (a ++ b) =
    Cryptix.CertiAkita.BookSponge.absorb (Cryptix.CertiAkita.BookSponge.absorb s a) b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.absorb_append

/--
info: Cryptix.CertiAkita.BookSponge.squeeze_size : ∀ (s : Cryptix.CertiAkita.BookSponge.State) (n : ℕ),
  (Cryptix.CertiAkita.BookSponge.squeeze s n).1.size = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.squeeze_size

/--
info: Cryptix.CertiAkita.BookSponge.squeeze_add : ∀ (s : Cryptix.CertiAkita.BookSponge.State) (m n : ℕ),
  Cryptix.CertiAkita.BookSponge.squeeze s (m + n) =
    have a := Cryptix.CertiAkita.BookSponge.squeeze s m;
    have b := Cryptix.CertiAkita.BookSponge.squeeze a.2 n;
    (a.1 ++ b.1, b.2)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.squeeze_add

/--
info: @Cryptix.CertiAkita.BookSponge.challengeBytes_bounded : ∀ {n count : ℕ},
  Cryptix.CertiAkita.BookSponge.challengeBytes? n = some count →
    count ≤ Cryptix.CertiAkita.BookSponge.maxChallengeBytes ∧ count % 16 = 0 ∧ 16 * n ≤ count
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.challengeBytes_bounded

/--
info: @Cryptix.CertiAkita.BookSponge.decodePool_spec : ∀ {bs : ByteArray} {n : ℕ} {xs : Array Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.BookSponge.decodePool? bs n = some xs →
    Cryptix.CertiAkita.BookSponge.challengeBytes? n = some bs.size ∧ xs.size = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.decodePool_spec

/--
info: Cryptix.CertiAkita.BookSponge.challengeBytes_one : Cryptix.CertiAkita.BookSponge.challengeBytes? 1 = some 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.challengeBytes_one

/--
info: Cryptix.CertiAkita.BookSponge.draws_zero : ∀ (s : Cryptix.CertiAkita.BookSponge.State),
  Cryptix.CertiAkita.BookSponge.draws? s 0 = some (#[], s)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.draws_zero

/--
info: @Cryptix.CertiAkita.BookSponge.grind_sound : ∀ {s t : Cryptix.CertiAkita.BookSponge.State} {bits nonce : ℕ},
  Cryptix.CertiAkita.BookSponge.grind? s bits = some (nonce, t) →
    Cryptix.CertiAkita.BookSponge.checkGrind? s bits nonce = some t ∧
      ∀ n < nonce, Cryptix.CertiAkita.BookSponge.checkGrind? s bits n = none
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.grind_sound

/--
info: Cryptix.CertiAkita.BookSponge.check_zero : ∀ (s : Cryptix.CertiAkita.BookSponge.State),
  Cryptix.CertiAkita.BookSponge.checkGrind? s 0 0 = some s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.check_zero

/--
info: Cryptix.CertiAkita.BookSponge.verify_zero : ∀ (s : Cryptix.CertiAkita.BookSponge.State),
  Cryptix.CertiAkita.BookSponge.verifyGrind? s 0 ByteArray.empty = some s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.verify_zero

/--
info: Cryptix.CertiAkita.BookSponge.grind_zero : ∀ (s : Cryptix.CertiAkita.BookSponge.State),
  Cryptix.CertiAkita.BookSponge.grind? s 0 = some (0, s)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.BookSponge.grind_zero

/--
info: 'Cryptix.CertiAkita.BookSparse.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.accepted

/--
info: 'Cryptix.CertiAkita.BookSparse.valid_array' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.valid_array

/--
info: 'Cryptix.CertiAkita.BookSparse.decode_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.decode_spec

/--
info: 'Cryptix.CertiAkita.BookSparse.word_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.word_bit

/--
info: 'Cryptix.CertiAkita.BookSparse.slot28_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.slot28_bit

/--
info: 'Cryptix.CertiAkita.BookSparse.slot30_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.slot30_bit

/--
info: 'Cryptix.CertiAkita.BookSparse.slot131_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.slot131_bit

/--
info: 'Cryptix.CertiAkita.BookSparse.tape_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.tape_ext

/--
info: 'Cryptix.CertiAkita.BookSparse.Challenge.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Challenge.check_iff

/--
info: 'Cryptix.CertiAkita.BookSparse.Challenge.size_coeffs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Challenge.size_coeffs

/--
info: 'Cryptix.CertiAkita.BookSparse.Challenge.dense_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Challenge.dense_eq

/--
info: 'Cryptix.CertiAkita.BookSparse.candidate28_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.candidate28_row

/--
info: 'Cryptix.CertiAkita.BookSparse.candidate28_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.candidate28_valid

/--
info: 'Cryptix.CertiAkita.BookSparse.candidate30_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.candidate30_valid

/--
info: 'Cryptix.CertiAkita.BookSparse.candidate32_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.candidate32_valid

/--
info: 'Cryptix.CertiAkita.BookSparse.candidate131_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.candidate131_valid

/--
info: 'Cryptix.CertiAkita.BookSparse.fits131' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.fits131

/--
info: 'Cryptix.CertiAkita.BookSparse.accept131_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.accept131_iff

/--
info: 'Cryptix.CertiAkita.BookSparse.collect_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.collect_spec

/--
info: 'Cryptix.CertiAkita.BookSparse.filtered_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.filtered_spec

/--
info: 'Cryptix.CertiAkita.BookSparse.candidate28_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.candidate28_injective

/--
info: 'Cryptix.CertiAkita.BookSparse.candidate30_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.candidate30_injective

/--
info: 'Cryptix.CertiAkita.BookSparse.decode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.decode_injective

/--
info: 'Cryptix.CertiAkita.BookSparse.Layout.mixed64_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Layout.mixed64_injective

/--
info: 'Cryptix.CertiAkita.BookSparse.level_sizes' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.level_sizes

/--
info: 'Cryptix.CertiAkita.BookSparse.level_sizes32' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.level_sizes32

/--
info: 'Cryptix.CertiAkita.BookSparse.survived' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.survived

/--
info: 'Cryptix.CertiAkita.BookSparse.filtered_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.filtered_valid

/--
info: 'Cryptix.CertiAkita.BookSparse.Layout.read_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Layout.read_spec

/--
info: 'Cryptix.CertiAkita.BookSparse.decodeLevel_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.decodeLevel_spec

/--
info: 'Cryptix.CertiAkita.BookSparse.Mixed.binomial_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Mixed.binomial_eq

/--
info: 'Cryptix.CertiAkita.BookSparse.Mixed.entries_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Mixed.entries_eq

/--
info: 'Cryptix.CertiAkita.BookSparse.Mixed.entries_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Mixed.entries_length

/--
info: 'Cryptix.CertiAkita.BookSparse.Mixed.row10_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Mixed.row10_eq

/--
info: 'Cryptix.CertiAkita.BookSparse.Mixed.selective_bits' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Mixed.selective_bits

/--
info: 'Cryptix.CertiAkita.BookSparse.Mixed.entries_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Mixed.entries_valid

/--
info: 'Cryptix.CertiAkita.BookSparse.strict64_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.strict64_iff

/--
info: 'Cryptix.CertiAkita.BookSparse.Selective.rank131_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Selective.rank131_inverse

/--
info: 'Cryptix.CertiAkita.BookSparse.Selective.accepted_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Selective.accepted_injective

/--
info: 'Cryptix.CertiAkita.BookSparse.Selective.filtered_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.Selective.filtered_bits

/--
info: 'Cryptix.CertiAkita.BookSparse.sizes' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.sizes

/--
info: 'Cryptix.CertiAkita.BookSparse.sizes32' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.sizes32

/--
info: 'Cryptix.CertiAkita.BookSparse.width28' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.width28

/--
info: 'Cryptix.CertiAkita.BookSparse.width30' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.width30

/--
info: 'Cryptix.CertiAkita.BookSparse.fits28' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.fits28

/--
info: 'Cryptix.CertiAkita.BookSparse.fits30' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.fits30

/--
info: 'Cryptix.CertiAkita.BookSparse.fits32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.fits32

/--
info: 'Cryptix.CertiAkita.BookSparse.row28_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.row28_valid

/--
info: 'Cryptix.CertiAkita.BookSparse.row30_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.row30_valid

/--
info: 'Cryptix.CertiAkita.BookSparse.row28_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.row28_rank

/--
info: 'Cryptix.CertiAkita.BookSparse.row30_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSparse.row30_rank

/--
info: 'Cryptix.CertiAkita.BookSponge.mask_size' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.mask_size

/--
info: 'Cryptix.CertiAkita.BookSponge.block_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.block_size

/--
info: 'Cryptix.CertiAkita.BookSponge.ratchet_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.ratchet_idempotent

/--
info: 'Cryptix.CertiAkita.BookSponge.absorb_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.absorb_append

/--
info: 'Cryptix.CertiAkita.BookSponge.squeeze_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.squeeze_size

/--
info: 'Cryptix.CertiAkita.BookSponge.squeeze_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.squeeze_add

/--
info: 'Cryptix.CertiAkita.BookSponge.challengeBytes_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.challengeBytes_bounded

/--
info: 'Cryptix.CertiAkita.BookSponge.decodePool_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.decodePool_spec

/--
info: 'Cryptix.CertiAkita.BookSponge.challengeBytes_one' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.challengeBytes_one

/--
info: 'Cryptix.CertiAkita.BookSponge.draws_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.draws_zero

/--
info: 'Cryptix.CertiAkita.BookSponge.grind_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.grind_sound

/--
info: 'Cryptix.CertiAkita.BookSponge.check_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.check_zero

/--
info: 'Cryptix.CertiAkita.BookSponge.verify_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.verify_zero

/--
info: 'Cryptix.CertiAkita.BookSponge.grind_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.BookSponge.grind_zero
