import CryptixProofs.CertiAkita.QuadFoldHonest

/-! The canonical p275 paged setup and rejection limits. -/

set_option pp.proofs true
set_option pp.proofs.threshold 4096

/--
info: @[reducible] def Cryptix.CertiAkita.QuadSetup.Xof : Type :=
ByteArray → ℕ → ByteArray
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.Xof

/--
info: def Cryptix.CertiAkita.QuadSetup.capacity : ℕ :=
16777216
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.capacity

/--
info: def Cryptix.CertiAkita.QuadSetup.pageSize : ℕ :=
4096
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.pageSize

/--
info: def Cryptix.CertiAkita.QuadSetup.spare : ℕ :=
64
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.spare

/--
info: def Cryptix.CertiAkita.QuadSetup.field : String → ByteArray → ByteArray :=
fun label bytes =>
  Cryptix.CertiAkita.Fp128.le 8 label.toUTF8.size ++ label.toUTF8 ++ Cryptix.CertiAkita.Fp128.le 8 bytes.size ++ bytes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.field

/--
info: def Cryptix.CertiAkita.QuadSetup.pageInput : ℕ → ByteArray :=
fun i =>
  Cryptix.CertiAkita.QuadSetup.field "domain" "akita/commitment/public-field-stream".toUTF8 ++
            Cryptix.CertiAkita.QuadSetup.field "derivation" "shake256-paged-v1".toUTF8 ++
          Cryptix.CertiAkita.QuadSetup.field "page_field_elements"
            (Cryptix.CertiAkita.Fp128.le 8 Cryptix.CertiAkita.QuadSetup.pageSize) ++
        Cryptix.CertiAkita.QuadSetup.field "seed" Cryptix.CertiAkita.Fp128.seed ++
      Cryptix.CertiAkita.QuadSetup.field "field"
        { data := (Cryptix.CertiAkita.Fp128.le 32 Cryptix.CertiAkita.QuadField.p).data.reverse } ++
    Cryptix.CertiAkita.QuadSetup.field "page" (Cryptix.CertiAkita.Fp128.le 8 i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.pageInput

/--
info: def Cryptix.CertiAkita.QuadSetup.byteCount : ℕ → ℕ :=
fun count => 16 * (count + Cryptix.CertiAkita.QuadSetup.spare)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.byteCount

/--
info: def Cryptix.CertiAkita.QuadSetup.stream : Cryptix.CertiAkita.QuadSetup.Xof → ℕ → ℕ → ByteArray :=
fun xof i count => xof (Cryptix.CertiAkita.QuadSetup.pageInput i) (Cryptix.CertiAkita.QuadSetup.byteCount count)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.stream

/--
info: def Cryptix.CertiAkita.QuadSetup.candidate : ByteArray → ℕ → Option Cryptix.CertiAkita.QuadField.F :=
fun bytes j => Cryptix.CertiAkita.Fp128.readBounded? Cryptix.CertiAkita.QuadField.p bytes (16 * j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.candidate

/--
info: def Cryptix.CertiAkita.QuadSetup.accepted : ByteArray → ℕ → List Cryptix.CertiAkita.QuadField.F :=
fun bytes count =>
  List.filterMap (Cryptix.CertiAkita.QuadSetup.candidate bytes)
    (List.range (count + Cryptix.CertiAkita.QuadSetup.spare))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.accepted

/--
info: def Cryptix.CertiAkita.QuadSetup.sample? : ByteArray → ℕ → Option (Array Cryptix.CertiAkita.QuadField.F) :=
fun bytes count =>
  if bytes.size = Cryptix.CertiAkita.QuadSetup.byteCount count then
    have valid := Cryptix.CertiAkita.QuadSetup.accepted bytes count;
    if count ≤ valid.length then some (List.take count valid).toArray else none
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.sample?

/--
info: def Cryptix.CertiAkita.QuadSetup.pageWith? : Cryptix.CertiAkita.QuadSetup.Xof →
  ℕ → ℕ → Option (Array Cryptix.CertiAkita.QuadField.F) :=
fun xof i count =>
  if i < 2 ^ 64 ∧ count ≤ Cryptix.CertiAkita.QuadSetup.pageSize then
    Cryptix.CertiAkita.QuadSetup.sample? (Cryptix.CertiAkita.QuadSetup.stream xof i count) count
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.pageWith?

/--
info: def Cryptix.CertiAkita.QuadSetup.page? : ℕ → Option (Array Cryptix.CertiAkita.QuadField.F) :=
fun i => Cryptix.CertiAkita.QuadSetup.pageWith? Cryptix.Sha3.shake256 i Cryptix.CertiAkita.QuadSetup.pageSize
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.page?

/--
info: def Cryptix.CertiAkita.QuadSetup.pages : ℕ → ℕ :=
fun count => (count + Cryptix.CertiAkita.QuadSetup.pageSize - 1) / Cryptix.CertiAkita.QuadSetup.pageSize
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.pages

/--
info: def Cryptix.CertiAkita.QuadSetup.width : ℕ → ℕ → ℕ :=
fun count i => min Cryptix.CertiAkita.QuadSetup.pageSize (count - i * Cryptix.CertiAkita.QuadSetup.pageSize)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.width

/--
info: def Cryptix.CertiAkita.QuadSetup.addPage : Cryptix.CertiAkita.QuadSetup.Xof →
  ℕ → Array Cryptix.CertiAkita.QuadField.F → ℕ → Option (Array Cryptix.CertiAkita.QuadField.F) :=
fun xof count out i => do
  let page ← Cryptix.CertiAkita.QuadSetup.pageWith? xof i (Cryptix.CertiAkita.QuadSetup.width count i)
  pure (out ++ page)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.addPage

/--
info: def Cryptix.CertiAkita.QuadSetup.deriveWith? : Cryptix.CertiAkita.QuadSetup.Xof →
  ℕ → Option (Array Cryptix.CertiAkita.QuadField.F) :=
fun xof count =>
  if count ≤ Cryptix.CertiAkita.QuadSetup.capacity then
    List.foldlM (Cryptix.CertiAkita.QuadSetup.addPage xof count) (Array.mkEmpty count)
      (List.range (Cryptix.CertiAkita.QuadSetup.pages count))
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.deriveWith?

/--
info: def Cryptix.CertiAkita.QuadSetup.derive? : ℕ → Option (Array Cryptix.CertiAkita.QuadField.F) :=
fun count => Cryptix.CertiAkita.QuadSetup.deriveWith? Cryptix.Sha3.shake256 count
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.derive?

/--
info: def Cryptix.CertiAkita.QuadSetup.skipped : ℕ → ℕ → ℕ :=
fun n i =>
  Cryptix.CertiAkita.QuadSetup.rejections
    (Cryptix.CertiAkita.QuadSetup.stream Cryptix.Sha3.shake256 i (Cryptix.CertiAkita.QuadSetup.width n i))
    (Cryptix.CertiAkita.QuadSetup.width n i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.skipped

/--
info: structure Cryptix.CertiAkita.QuadSetup.Receipt (n : ℕ) (out : Array Cryptix.CertiAkita.QuadField.F) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.QuadSetup.Receipt.bounded : n ≤ Cryptix.CertiAkita.QuadSetup.capacity
  Cryptix.CertiAkita.QuadSetup.Receipt.size : out.size = n
  Cryptix.CertiAkita.QuadSetup.Receipt.pages_ok : ∀ i < Cryptix.CertiAkita.QuadSetup.pages n,
      Cryptix.CertiAkita.QuadSetup.skipped n i ≤ 64
  Cryptix.CertiAkita.QuadSetup.Receipt.ordered : out.toList =
      Cryptix.CertiAkita.QuadSetup.fields Cryptix.Sha3.shake256 n (Cryptix.CertiAkita.QuadSetup.pages n)
  Cryptix.CertiAkita.QuadSetup.Receipt.page : ∀ i < Cryptix.CertiAkita.QuadSetup.pages n,
      Cryptix.CertiAkita.QuadSetup.pageWith? Cryptix.Sha3.shake256 i (Cryptix.CertiAkita.QuadSetup.width n i) =
        some
          (out.extract (i * Cryptix.CertiAkita.QuadSetup.pageSize)
            (i * Cryptix.CertiAkita.QuadSetup.pageSize + Cryptix.CertiAkita.QuadSetup.width n i))
  Cryptix.CertiAkita.QuadSetup.Receipt.entry : ∀ (k : ℕ) (live : k < n),
      Cryptix.CertiAkita.QuadSetup.Entry Cryptix.Sha3.shake256 n k out[k]
  Cryptix.CertiAkita.QuadSetup.Receipt.shorter : ∀ m ≤ n,
      Cryptix.CertiAkita.QuadSetup.derive? m = some (out.extract 0 m)
constructor:
  Cryptix.CertiAkita.QuadSetup.Receipt.mk {n : ℕ} {out : Array Cryptix.CertiAkita.QuadField.F}
    (bounded : n ≤ Cryptix.CertiAkita.QuadSetup.capacity) (size : out.size = n)
    (pages_ok : ∀ i < Cryptix.CertiAkita.QuadSetup.pages n, Cryptix.CertiAkita.QuadSetup.skipped n i ≤ 64)
    (ordered :
      out.toList = Cryptix.CertiAkita.QuadSetup.fields Cryptix.Sha3.shake256 n (Cryptix.CertiAkita.QuadSetup.pages n))
    (page :
      ∀ i < Cryptix.CertiAkita.QuadSetup.pages n,
        Cryptix.CertiAkita.QuadSetup.pageWith? Cryptix.Sha3.shake256 i (Cryptix.CertiAkita.QuadSetup.width n i) =
          some
            (out.extract (i * Cryptix.CertiAkita.QuadSetup.pageSize)
              (i * Cryptix.CertiAkita.QuadSetup.pageSize + Cryptix.CertiAkita.QuadSetup.width n i)))
    (entry : ∀ (k : ℕ) (live : k < n), Cryptix.CertiAkita.QuadSetup.Entry Cryptix.Sha3.shake256 n k out[k])
    (shorter : ∀ m ≤ n, Cryptix.CertiAkita.QuadSetup.derive? m = some (out.extract 0 m)) :
    Cryptix.CertiAkita.QuadSetup.Receipt n out
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.Receipt

/--
info: def Cryptix.CertiAkita.QuadSetup.Entry : Cryptix.CertiAkita.QuadSetup.Xof →
  ℕ → ℕ → Cryptix.CertiAkita.QuadField.F → Prop :=
fun xof n k x =>
  have i := k / Cryptix.CertiAkita.QuadSetup.pageSize;
  have len := Cryptix.CertiAkita.QuadSetup.width n i;
  have b := Cryptix.CertiAkita.QuadSetup.stream xof i len;
  ∃ j < len + Cryptix.CertiAkita.QuadSetup.spare,
    b.extract (16 * j) (16 * j + 16) = Cryptix.CertiAkita.Fp128.le 16 ↑x ∧
      (List.filterMap (Cryptix.CertiAkita.QuadSetup.candidate b) (List.range j)).length =
        k % Cryptix.CertiAkita.QuadSetup.pageSize
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.Entry

/--
info: def Cryptix.CertiAkita.QuadSetup.Complete : Cryptix.CertiAkita.QuadSetup.Xof → ℕ → Prop :=
fun xof n =>
  n ≤ Cryptix.CertiAkita.QuadSetup.capacity ∧
    ∀ i < Cryptix.CertiAkita.QuadSetup.pages n,
      Cryptix.CertiAkita.QuadSetup.Ready xof i (Cryptix.CertiAkita.QuadSetup.width n i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.Complete

/--
info: def Cryptix.CertiAkita.QuadSetup.chunk : Cryptix.CertiAkita.QuadSetup.Xof →
  ℕ → ℕ → List Cryptix.CertiAkita.QuadField.F :=
fun xof n i => Cryptix.CertiAkita.QuadSetup.words xof i (Cryptix.CertiAkita.QuadSetup.width n i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.chunk

/--
info: def Cryptix.CertiAkita.QuadSetup.fields : Cryptix.CertiAkita.QuadSetup.Xof →
  ℕ → ℕ → List Cryptix.CertiAkita.QuadField.F :=
fun xof n k => List.flatMap (Cryptix.CertiAkita.QuadSetup.chunk xof n) (List.range k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.fields

/--
info: def Cryptix.CertiAkita.QuadSetup.words : Cryptix.CertiAkita.QuadSetup.Xof →
  ℕ → ℕ → List Cryptix.CertiAkita.QuadField.F :=
fun xof i n => List.take n (Cryptix.CertiAkita.QuadSetup.accepted (Cryptix.CertiAkita.QuadSetup.stream xof i n) n)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.words

/--
info: def Cryptix.CertiAkita.QuadSetup.Ready : Cryptix.CertiAkita.QuadSetup.Xof → ℕ → ℕ → Prop :=
fun xof i n =>
  i < 2 ^ 64 ∧
    n ≤ Cryptix.CertiAkita.QuadSetup.pageSize ∧
      (Cryptix.CertiAkita.QuadSetup.stream xof i n).size = Cryptix.CertiAkita.QuadSetup.byteCount n ∧
        n ≤ (Cryptix.CertiAkita.QuadSetup.accepted (Cryptix.CertiAkita.QuadSetup.stream xof i n) n).length
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.Ready

/--
info: def Cryptix.CertiAkita.QuadSetup.rejections : ByteArray → ℕ → ℕ :=
fun bytes n =>
  List.countP (fun j => decide ¬(Cryptix.CertiAkita.QuadSetup.candidate bytes j).isSome = true)
    (List.range (n + Cryptix.CertiAkita.QuadSetup.spare))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.rejections

/--
info: def Cryptix.CertiAkita.QuadSetup.Coherent : Cryptix.CertiAkita.QuadSetup.Xof → Prop :=
fun xof => ∀ (input : ByteArray) (m n : ℕ), m ≤ n → (xof input n).extract 0 m = xof input m
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSetup.Coherent

/--
info: Cryptix.CertiAkita.QuadSetup.complete_iff : ∀ (n : ℕ),
  Cryptix.CertiAkita.QuadSetup.Complete Cryptix.Sha3.shake256 n ↔
    n ≤ Cryptix.CertiAkita.QuadSetup.capacity ∧
      ∀ i < Cryptix.CertiAkita.QuadSetup.pages n, Cryptix.CertiAkita.QuadSetup.skipped n i ≤ 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.complete_iff

/--
info: Cryptix.CertiAkita.QuadSetup.derive_iff : ∀ (n : ℕ) (out : Array Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadSetup.derive? n = some out ↔
    (n ≤ Cryptix.CertiAkita.QuadSetup.capacity ∧
        ∀ i < Cryptix.CertiAkita.QuadSetup.pages n, Cryptix.CertiAkita.QuadSetup.skipped n i ≤ 64) ∧
      out.toList = Cryptix.CertiAkita.QuadSetup.fields Cryptix.Sha3.shake256 n (Cryptix.CertiAkita.QuadSetup.pages n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.derive_iff

/--
info: Cryptix.CertiAkita.QuadSetup.exhausted : ∀ (n : ℕ),
  Cryptix.CertiAkita.QuadSetup.derive? n = none ↔
    Cryptix.CertiAkita.QuadSetup.capacity < n ∨
      ∃ i < Cryptix.CertiAkita.QuadSetup.pages n, 64 < Cryptix.CertiAkita.QuadSetup.skipped n i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.exhausted

/--
info: @Cryptix.CertiAkita.QuadSetup.derive_receipt : ∀ {n : ℕ} {out : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.derive? n = some out → Cryptix.CertiAkita.QuadSetup.Receipt n out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.derive_receipt

/--
info: Cryptix.CertiAkita.QuadSetup.receipt_iff : ∀ (n : ℕ) (out : Array Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadSetup.derive? n = some out ↔ Cryptix.CertiAkita.QuadSetup.Receipt n out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.receipt_iff

/--
info: @Cryptix.CertiAkita.QuadSetup.Receipt.unique : ∀ {n : ℕ} {out other : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.Receipt n out → Cryptix.CertiAkita.QuadSetup.Receipt n other → out = other
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.Receipt.unique

/--
info: @Cryptix.CertiAkita.QuadSetup.Coherent.stream_prefix : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {m n : ℕ},
  Cryptix.CertiAkita.QuadSetup.Coherent xof →
    ∀ (i : ℕ),
      m ≤ n →
        (Cryptix.CertiAkita.QuadSetup.stream xof i n).extract 0 (Cryptix.CertiAkita.QuadSetup.byteCount m) =
          Cryptix.CertiAkita.QuadSetup.stream xof i m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.Coherent.stream_prefix

/--
info: @Cryptix.CertiAkita.QuadSetup.Coherent.read_same : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {j m n : ℕ},
  Cryptix.CertiAkita.QuadSetup.Coherent xof →
    ∀ (i : ℕ),
      m ≤ n →
        j < m + Cryptix.CertiAkita.QuadSetup.spare →
          Cryptix.CertiAkita.QuadSetup.candidate (Cryptix.CertiAkita.QuadSetup.stream xof i m) j =
            Cryptix.CertiAkita.QuadSetup.candidate (Cryptix.CertiAkita.QuadSetup.stream xof i n) j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.Coherent.read_same

/--
info: @Cryptix.CertiAkita.QuadSetup.Coherent.accepted_prefix : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {m n : ℕ},
  Cryptix.CertiAkita.QuadSetup.Coherent xof →
    ∀ (i : ℕ),
      m ≤ n →
        ∃ tail,
          Cryptix.CertiAkita.QuadSetup.accepted (Cryptix.CertiAkita.QuadSetup.stream xof i n) n =
              Cryptix.CertiAkita.QuadSetup.accepted (Cryptix.CertiAkita.QuadSetup.stream xof i m) m ++ tail ∧
            tail.length ≤ n - m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.Coherent.accepted_prefix

/--
info: @Cryptix.CertiAkita.QuadSetup.Ready.prefix : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {i m n : ℕ},
  Cryptix.CertiAkita.QuadSetup.Ready xof i n →
    Cryptix.CertiAkita.QuadSetup.Coherent xof →
      m ≤ n →
        Cryptix.CertiAkita.QuadSetup.Ready xof i m ∧
          List.take m (Cryptix.CertiAkita.QuadSetup.words xof i n) = Cryptix.CertiAkita.QuadSetup.words xof i m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.Ready.prefix

/--
info: @Cryptix.CertiAkita.QuadSetup.width_mono : ∀ {m n : ℕ} (i : ℕ),
  m ≤ n → Cryptix.CertiAkita.QuadSetup.width m i ≤ Cryptix.CertiAkita.QuadSetup.width n i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.width_mono

/--
info: @Cryptix.CertiAkita.QuadSetup.Complete.prefix : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {m n : ℕ},
  Cryptix.CertiAkita.QuadSetup.Complete xof n →
    Cryptix.CertiAkita.QuadSetup.Coherent xof → m ≤ n → Cryptix.CertiAkita.QuadSetup.Complete xof m
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.Complete.prefix

/--
info: @Cryptix.CertiAkita.QuadSetup.entry_iff : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {n k : ℕ}
  {out : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some out →
    k < n → ∀ (x : Cryptix.CertiAkita.QuadField.F), out[k]? = some x ↔ Cryptix.CertiAkita.QuadSetup.Entry xof n k x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.entry_iff

/--
info: @Cryptix.CertiAkita.QuadSetup.derive_entry : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {n k : ℕ}
  {out : Array Cryptix.CertiAkita.QuadField.F} (hit : Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some out)
  (live : k < n), Cryptix.CertiAkita.QuadSetup.Entry xof n k out[k]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.derive_entry

/--
info: @Cryptix.CertiAkita.QuadSetup.entry_unique : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {n k : ℕ}
  {out : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some out →
    k < n →
      ∀ {x y : Cryptix.CertiAkita.QuadField.F},
        Cryptix.CertiAkita.QuadSetup.Entry xof n k x → Cryptix.CertiAkita.QuadSetup.Entry xof n k y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.entry_unique

/--
info: Cryptix.CertiAkita.QuadSetup.live_iff : ∀ (n i : ℕ),
  i < Cryptix.CertiAkita.QuadSetup.pages n ↔ i * Cryptix.CertiAkita.QuadSetup.pageSize < n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.live_iff

/--
info: Cryptix.CertiAkita.QuadSetup.offset_le : ∀ (n : ℕ),
  n ≤ Cryptix.CertiAkita.QuadSetup.pages n * Cryptix.CertiAkita.QuadSetup.pageSize
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.offset_le

/--
info: Cryptix.CertiAkita.QuadSetup.width_le : ∀ (n i : ℕ),
  Cryptix.CertiAkita.QuadSetup.width n i ≤ Cryptix.CertiAkita.QuadSetup.pageSize
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.width_le

/--
info: @Cryptix.CertiAkita.QuadSetup.width_pos : ∀ {n i : ℕ},
  i < Cryptix.CertiAkita.QuadSetup.pages n → 0 < Cryptix.CertiAkita.QuadSetup.width n i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.width_pos

/--
info: @Cryptix.CertiAkita.QuadSetup.page_index : ∀ {n i : ℕ},
  n ≤ Cryptix.CertiAkita.QuadSetup.capacity → i < Cryptix.CertiAkita.QuadSetup.pages n → i < 2 ^ 64
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.page_index

/--
info: Cryptix.CertiAkita.QuadSetup.boundary : ∀ (n i : ℕ),
  min (i * Cryptix.CertiAkita.QuadSetup.pageSize) n + Cryptix.CertiAkita.QuadSetup.width n i =
    min ((i + 1) * Cryptix.CertiAkita.QuadSetup.pageSize) n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.boundary

/--
info: Cryptix.CertiAkita.QuadSetup.deriveWith_iff : ∀ (xof : Cryptix.CertiAkita.QuadSetup.Xof) (n : ℕ)
  (out : Array Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some out ↔
    Cryptix.CertiAkita.QuadSetup.Complete xof n ∧
      out.toList = Cryptix.CertiAkita.QuadSetup.fields xof n (Cryptix.CertiAkita.QuadSetup.pages n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.deriveWith_iff

/--
info: @Cryptix.CertiAkita.QuadSetup.Complete.length : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {n : ℕ},
  Cryptix.CertiAkita.QuadSetup.Complete xof n →
    ∀ k ≤ Cryptix.CertiAkita.QuadSetup.pages n,
      (Cryptix.CertiAkita.QuadSetup.fields xof n k).length = min (k * Cryptix.CertiAkita.QuadSetup.pageSize) n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.Complete.length

/--
info: @Cryptix.CertiAkita.QuadSetup.deriveWith_size : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {n : ℕ}
  {out : Array Cryptix.CertiAkita.QuadField.F}, Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some out → out.size = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.deriveWith_size

/--
info: @Cryptix.CertiAkita.QuadSetup.Complete.parts : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {n i : ℕ},
  Cryptix.CertiAkita.QuadSetup.Complete xof n →
    i < Cryptix.CertiAkita.QuadSetup.pages n →
      ∃ suffix,
        Cryptix.CertiAkita.QuadSetup.fields xof n (Cryptix.CertiAkita.QuadSetup.pages n) =
            Cryptix.CertiAkita.QuadSetup.fields xof n i ++ (Cryptix.CertiAkita.QuadSetup.chunk xof n i ++ suffix) ∧
          (Cryptix.CertiAkita.QuadSetup.fields xof n i).length = i * Cryptix.CertiAkita.QuadSetup.pageSize
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.Complete.parts

/--
info: @Cryptix.CertiAkita.QuadSetup.deriveWith_page : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {n i : ℕ}
  {out : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some out →
    i < Cryptix.CertiAkita.QuadSetup.pages n →
      Cryptix.CertiAkita.QuadSetup.pageWith? xof i (Cryptix.CertiAkita.QuadSetup.width n i) =
        some
          (out.extract (i * Cryptix.CertiAkita.QuadSetup.pageSize)
            (i * Cryptix.CertiAkita.QuadSetup.pageSize + Cryptix.CertiAkita.QuadSetup.width n i))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.deriveWith_page

/--
info: @Cryptix.CertiAkita.QuadSetup.derive_size : ∀ {n : ℕ} {out : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.derive? n = some out → out.size = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.derive_size

/--
info: Cryptix.CertiAkita.QuadSetup.derive_over : ∀ (xof : Cryptix.CertiAkita.QuadSetup.Xof) {n : ℕ},
  Cryptix.CertiAkita.QuadSetup.capacity < n → Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = none
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.derive_over

/--
info: Cryptix.CertiAkita.QuadSetup.derive_zero : ∀ (xof : Cryptix.CertiAkita.QuadSetup.Xof),
  Cryptix.CertiAkita.QuadSetup.deriveWith? xof 0 = some #[]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.derive_zero

/--
info: Cryptix.CertiAkita.QuadSetup.candidate_iff : ∀ (bytes : ByteArray) (j : ℕ) (x : Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadSetup.candidate bytes j = some x ↔
    bytes.extract (16 * j) (16 * j + 16) = Cryptix.CertiAkita.Fp128.le 16 ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.candidate_iff

/--
info: Cryptix.CertiAkita.QuadSetup.reject_iff : ∀ (bytes : ByteArray) (j : ℕ),
  Cryptix.CertiAkita.QuadSetup.candidate bytes j = none ↔
    ∀ (x : Cryptix.CertiAkita.QuadField.F), bytes.extract (16 * j) (16 * j + 16) ≠ Cryptix.CertiAkita.Fp128.le 16 ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.reject_iff

/--
info: Cryptix.CertiAkita.QuadSetup.budget_iff : ∀ (bytes : ByteArray) (n : ℕ),
  n ≤ (Cryptix.CertiAkita.QuadSetup.accepted bytes n).length ↔
    Cryptix.CertiAkita.QuadSetup.rejections bytes n ≤ Cryptix.CertiAkita.QuadSetup.spare
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.budget_iff

/--
info: Cryptix.CertiAkita.QuadSetup.sample_iff : ∀ (bytes : ByteArray) (n : ℕ) (xs : Array Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadSetup.sample? bytes n = some xs ↔
    bytes.size = Cryptix.CertiAkita.QuadSetup.byteCount n ∧
      n ≤ (Cryptix.CertiAkita.QuadSetup.accepted bytes n).length ∧
        xs.toList = List.take n (Cryptix.CertiAkita.QuadSetup.accepted bytes n)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.sample_iff

/--
info: Cryptix.CertiAkita.QuadSetup.pageWith_iff : ∀ (xof : Cryptix.CertiAkita.QuadSetup.Xof) (i n : ℕ)
  (xs : Array Cryptix.CertiAkita.QuadField.F),
  Cryptix.CertiAkita.QuadSetup.pageWith? xof i n = some xs ↔
    Cryptix.CertiAkita.QuadSetup.Ready xof i n ∧ xs.toList = Cryptix.CertiAkita.QuadSetup.words xof i n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.pageWith_iff

/--
info: @Cryptix.CertiAkita.QuadSetup.Ready.length : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {i n : ℕ},
  Cryptix.CertiAkita.QuadSetup.Ready xof i n → (Cryptix.CertiAkita.QuadSetup.words xof i n).length = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.Ready.length

/--
info: @Cryptix.CertiAkita.QuadSetup.Ready.page : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {i n : ℕ},
  Cryptix.CertiAkita.QuadSetup.Ready xof i n →
    Cryptix.CertiAkita.QuadSetup.pageWith? xof i n = some (Cryptix.CertiAkita.QuadSetup.words xof i n).toArray
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.Ready.page

/--
info: @Cryptix.CertiAkita.QuadSetup.pageWith_size : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {i n : ℕ}
  {xs : Array Cryptix.CertiAkita.QuadField.F}, Cryptix.CertiAkita.QuadSetup.pageWith? xof i n = some xs → xs.size = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.pageWith_size

/--
info: @Cryptix.CertiAkita.QuadSetup.page_size : ∀ {i : ℕ} {xs : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.page? i = some xs → xs.size = 4096
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.page_size

/--
info: Cryptix.CertiAkita.QuadSetup.pageWith_none : ∀ (xof : Cryptix.CertiAkita.QuadSetup.Xof) (i n : ℕ),
  Cryptix.CertiAkita.QuadSetup.pageWith? xof i n = none ↔ ¬Cryptix.CertiAkita.QuadSetup.Ready xof i n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.pageWith_none

/--
info: @Cryptix.CertiAkita.QuadSetup.coordinate : ∀ {n k : ℕ},
  k < n →
    k / Cryptix.CertiAkita.QuadSetup.pageSize < Cryptix.CertiAkita.QuadSetup.pages n ∧
      k % Cryptix.CertiAkita.QuadSetup.pageSize <
        Cryptix.CertiAkita.QuadSetup.width n (k / Cryptix.CertiAkita.QuadSetup.pageSize)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.coordinate

/--
info: @Cryptix.CertiAkita.QuadSetup.deriveWith_get : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {n k : ℕ}
  {out : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some out →
    k < n →
      out[k]? =
        (Cryptix.CertiAkita.QuadSetup.chunk xof n
            (k / Cryptix.CertiAkita.QuadSetup.pageSize))[k % Cryptix.CertiAkita.QuadSetup.pageSize]?
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.deriveWith_get

/--
info: @Cryptix.CertiAkita.QuadSetup.shared : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {m n k : ℕ}
  {out xs : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.Coherent xof →
    m ≤ n →
      Cryptix.CertiAkita.QuadSetup.deriveWith? xof m = some xs →
        Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some out → k < m → xs[k]? = out[k]?
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.shared

/--
info: @Cryptix.CertiAkita.QuadSetup.common_prefix : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {m n : ℕ}
  {out xs : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.Coherent xof →
    m ≤ n →
      Cryptix.CertiAkita.QuadSetup.deriveWith? xof m = some xs →
        Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some out → out.extract 0 m = xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.common_prefix

/--
info: @Cryptix.CertiAkita.QuadSetup.deriveWith_prefix : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {m n : ℕ}
  {out : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.Coherent xof →
    Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some out →
      m ≤ n → Cryptix.CertiAkita.QuadSetup.deriveWith? xof m = some (out.extract 0 m)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.deriveWith_prefix

/--
info: @Cryptix.CertiAkita.QuadSetup.derive_prefix : ∀ {m n : ℕ} {out : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.derive? n = some out →
    m ≤ n → Cryptix.CertiAkita.QuadSetup.derive? m = some (out.extract 0 m)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.derive_prefix

/--
info: @Cryptix.CertiAkita.QuadSetup.prefix_eq : ∀ {m n : ℕ} {out xs : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.derive? m = some xs →
    Cryptix.CertiAkita.QuadSetup.derive? n = some out → m ≤ n → out.extract 0 m = xs
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.prefix_eq

/--
info: @Cryptix.CertiAkita.QuadSetup.derive_unique : ∀ {xof : Cryptix.CertiAkita.QuadSetup.Xof} {n : ℕ}
  {out xs : Array Cryptix.CertiAkita.QuadField.F},
  Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some xs →
    Cryptix.CertiAkita.QuadSetup.deriveWith? xof n = some out → xs = out
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.derive_unique

/--
info: Cryptix.CertiAkita.QuadSetup.shake_coherent : Cryptix.CertiAkita.QuadSetup.Coherent Cryptix.Sha3.shake256
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.shake_coherent

/--
info: Cryptix.CertiAkita.QuadSetup.shake_size : ∀ (input : ByteArray) (n : ℕ), (Cryptix.Sha3.shake256 input n).size = n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSetup.shake_size

/--
info: 'Cryptix.CertiAkita.QuadSetup.complete_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.complete_iff

/--
info: 'Cryptix.CertiAkita.QuadSetup.derive_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.derive_iff

/--
info: 'Cryptix.CertiAkita.QuadSetup.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.exhausted

/--
info: 'Cryptix.CertiAkita.QuadSetup.derive_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.derive_receipt

/--
info: 'Cryptix.CertiAkita.QuadSetup.receipt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.receipt_iff

/--
info: 'Cryptix.CertiAkita.QuadSetup.Receipt.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.Receipt.unique

/--
info: 'Cryptix.CertiAkita.QuadSetup.Coherent.stream_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.Coherent.stream_prefix

/--
info: 'Cryptix.CertiAkita.QuadSetup.Coherent.read_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.Coherent.read_same

/--
info: 'Cryptix.CertiAkita.QuadSetup.Coherent.accepted_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.Coherent.accepted_prefix

/--
info: 'Cryptix.CertiAkita.QuadSetup.Ready.prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.Ready.prefix

/--
info: 'Cryptix.CertiAkita.QuadSetup.width_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.width_mono

/--
info: 'Cryptix.CertiAkita.QuadSetup.Complete.prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.Complete.prefix

/--
info: 'Cryptix.CertiAkita.QuadSetup.entry_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.entry_iff

/--
info: 'Cryptix.CertiAkita.QuadSetup.derive_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.derive_entry

/--
info: 'Cryptix.CertiAkita.QuadSetup.entry_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.entry_unique

/--
info: 'Cryptix.CertiAkita.QuadSetup.live_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.live_iff

/--
info: 'Cryptix.CertiAkita.QuadSetup.offset_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.offset_le

/--
info: 'Cryptix.CertiAkita.QuadSetup.width_le' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.width_le

/--
info: 'Cryptix.CertiAkita.QuadSetup.width_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.width_pos

/--
info: 'Cryptix.CertiAkita.QuadSetup.page_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.page_index

/--
info: 'Cryptix.CertiAkita.QuadSetup.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.boundary

/--
info: 'Cryptix.CertiAkita.QuadSetup.deriveWith_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.deriveWith_iff

/--
info: 'Cryptix.CertiAkita.QuadSetup.Complete.length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.Complete.length

/--
info: 'Cryptix.CertiAkita.QuadSetup.deriveWith_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.deriveWith_size

/--
info: 'Cryptix.CertiAkita.QuadSetup.Complete.parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.Complete.parts

/--
info: 'Cryptix.CertiAkita.QuadSetup.deriveWith_page' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.deriveWith_page

/--
info: 'Cryptix.CertiAkita.QuadSetup.derive_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.derive_size

/--
info: 'Cryptix.CertiAkita.QuadSetup.derive_over' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.derive_over

/--
info: 'Cryptix.CertiAkita.QuadSetup.derive_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.derive_zero

/--
info: 'Cryptix.CertiAkita.QuadSetup.candidate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.candidate_iff

/--
info: 'Cryptix.CertiAkita.QuadSetup.reject_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.reject_iff

/--
info: 'Cryptix.CertiAkita.QuadSetup.budget_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.budget_iff

/--
info: 'Cryptix.CertiAkita.QuadSetup.sample_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.sample_iff

/--
info: 'Cryptix.CertiAkita.QuadSetup.pageWith_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.pageWith_iff

/--
info: 'Cryptix.CertiAkita.QuadSetup.Ready.length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.Ready.length

/--
info: 'Cryptix.CertiAkita.QuadSetup.Ready.page' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.Ready.page

/--
info: 'Cryptix.CertiAkita.QuadSetup.pageWith_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.pageWith_size

/--
info: 'Cryptix.CertiAkita.QuadSetup.page_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.page_size

/--
info: 'Cryptix.CertiAkita.QuadSetup.pageWith_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.pageWith_none

/--
info: 'Cryptix.CertiAkita.QuadSetup.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.coordinate

/--
info: 'Cryptix.CertiAkita.QuadSetup.deriveWith_get' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.deriveWith_get

/--
info: 'Cryptix.CertiAkita.QuadSetup.shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.shared

/--
info: 'Cryptix.CertiAkita.QuadSetup.common_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.common_prefix

/--
info: 'Cryptix.CertiAkita.QuadSetup.deriveWith_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.deriveWith_prefix

/--
info: 'Cryptix.CertiAkita.QuadSetup.derive_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.derive_prefix

/--
info: 'Cryptix.CertiAkita.QuadSetup.prefix_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.prefix_eq

/--
info: 'Cryptix.CertiAkita.QuadSetup.derive_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.derive_unique

/--
info: 'Cryptix.CertiAkita.QuadSetup.shake_coherent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.shake_coherent

/--
info: 'Cryptix.CertiAkita.QuadSetup.shake_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSetup.shake_size
