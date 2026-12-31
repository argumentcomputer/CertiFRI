import CryptixProofs.CertiAkita.V7IndexTest

/-! Finite address layout, injection, dynamic widths and conditional tagged-port prices. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.Index.number : (bound : ℕ) → ℕ → Cryptix.CertiAkita.Meter.Word (Nat.clog 2 bound) :=
fun bound x i => (BitVec.ofNat (Nat.clog 2 bound) x).getLsbD ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.number

/--
info: def Cryptix.CertiAkita.V7.Index.bytes : (cap : ℕ) → ByteArray → Cryptix.CertiAkita.Meter.Word (cap * 8) :=
fun cap b i =>
  have t := finProdFinEquiv.symm i;
  (Cryptix.CertiBlake2b.byteOrZero b ↑t.1).toBitVec.getLsbD ↑t.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.bytes

/--
info: def Cryptix.CertiAkita.V7.Index.string : (cap : ℕ) →
  ByteArray → Cryptix.CertiAkita.Meter.Word (Nat.clog 2 (cap + 1) + cap * 8) :=
fun cap b => Fin.append (Cryptix.CertiAkita.V7.Index.number (cap + 1) b.size) (Cryptix.CertiAkita.V7.Index.bytes cap b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.string

/--
info: def Cryptix.CertiAkita.V7.Index.pad : {n : ℕ} →
  (cap : ℕ) → Cryptix.CertiAkita.Meter.Word n → Cryptix.CertiAkita.Meter.Word cap :=
fun {n} cap x i => if h : ↑i < n then x ⟨↑i, h⟩ else false
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.pad

/--
info: def Cryptix.CertiAkita.V7.Index.tag : {n : ℕ} →
  Bool → Bool → Cryptix.CertiAkita.Meter.Word n → Cryptix.CertiAkita.Meter.Word (n + 2) :=
fun {n} a b x i =>
  if h₀ : ↑i = 0 then a else if h₁ : ↑i = 1 then b else x ⟨↑i - 2, Cryptix.CertiAkita.V7.Index.tag._proof_2 i h₀ h₁⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.tag

/--
info: def Cryptix.CertiAkita.V7.Index.digest : Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.Meter.Word 512 :=
fun d => Cryptix.CertiAkita.V7.Index.bytes 64 d.toBytes
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.digest

/--
info: def Cryptix.CertiAkita.V7.Index.observation : Cryptix.CertiAkita.V7.Index.Obs → Cryptix.CertiAkita.Meter.Word 514 :=
fun x =>
  match x with
  | Cryptix.CertiFRI.Observation.base x =>
    Cryptix.CertiAkita.V7.Index.tag false false
      (Cryptix.CertiAkita.V7.Index.bytes 64 (Cryptix.Merkle.Blake2b8Way.baseRowBytes #[x]))
  | Cryptix.CertiFRI.Observation.ext y =>
    Cryptix.CertiAkita.V7.Index.tag false true
      (Cryptix.CertiAkita.V7.Index.bytes 64 (Cryptix.Merkle.Blake2b8Way.ext5RowBytes #[y]))
  | Cryptix.CertiFRI.Observation.digest d =>
    Cryptix.CertiAkita.V7.Index.tag true false (Cryptix.CertiAkita.V7.Index.digest d)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.observation

/--
info: def Cryptix.CertiAkita.V7.Index.slots : (cap : ℕ) →
  List Cryptix.CertiAkita.V7.Index.Obs → Cryptix.CertiAkita.Meter.Word (cap * 514) :=
fun cap l i =>
  have pair := finProdFinEquiv.symm i;
  match l[↑pair.1]? with
  | none => false
  | some x => Cryptix.CertiAkita.V7.Index.observation x pair.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.slots

/--
info: def Cryptix.CertiAkita.V7.Index.chunkWidth : ℕ → ℕ :=
fun cap => Nat.clog 2 (cap + 1) + cap * 514
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.chunkWidth

/--
info: def Cryptix.CertiAkita.V7.Index.chunk : (cap : ℕ) →
  List Cryptix.CertiAkita.V7.Index.Obs → Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Index.chunkWidth cap) :=
fun cap l =>
  Fin.append (Cryptix.CertiAkita.V7.Index.number (cap + 1) l.length) (Cryptix.CertiAkita.V7.Index.slots cap l)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.chunk

/--
info: def Cryptix.CertiAkita.V7.Index.rowCap : ℕ → ℕ :=
fun rows => 40 * rows + 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.rowCap

/--
info: def Cryptix.CertiAkita.V7.Index.rowWidth : ℕ → ℕ :=
fun rows => Nat.clog 2 (Cryptix.CertiAkita.V7.Index.rowCap rows + 1) + Cryptix.CertiAkita.V7.Index.rowCap rows * 8
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.rowWidth

/--
info: def Cryptix.CertiAkita.V7.Index.row : (rows : ℕ) →
  Array Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Index.rowWidth rows) :=
fun rows xs =>
  Cryptix.CertiAkita.V7.Index.string (Cryptix.CertiAkita.V7.Index.rowCap rows)
    (Cryptix.CertiAkita.V7.Merkle.rowBytes xs)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.row

/--
info: def Cryptix.CertiAkita.V7.Index.node : Cryptix.CertiFRI.P3.Digest64 →
  Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiAkita.Meter.Word 1024 :=
fun l r =>
  Cryptix.CertiAkita.V7.Index.bytes 128
    (Cryptix.CertiAkita.V7.Merkle.payload (Cryptix.CertiFRI.Oracle.HashQuery.node l r))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.node

/--
info: def Cryptix.CertiAkita.V7.Index.squeeze : Cryptix.CertiAkita.V7.Index.Msg → Bool :=
fun x =>
  match x with
  | Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg.absorb chunk => false
  | Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg.squeeze chunk => true
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.squeeze

/--
info: def Cryptix.CertiAkita.V7.Index.challengeWidth : ℕ → ℕ → ℕ :=
fun steps chunks => Nat.clog 2 steps + (512 + Cryptix.CertiAkita.V7.Index.chunkWidth chunks)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.challengeWidth

/--
info: def Cryptix.CertiAkita.V7.Index.challenge : (steps chunks : ℕ) →
  ℕ →
    Cryptix.CertiFRI.P3.Digest64 →
      List Cryptix.CertiAkita.V7.Index.Obs →
        Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Index.challengeWidth steps chunks) :=
fun steps chunks i d xs =>
  Fin.append (Cryptix.CertiAkita.V7.Index.number steps i)
    (Fin.append (Cryptix.CertiAkita.V7.Index.digest d) (Cryptix.CertiAkita.V7.Index.chunk chunks xs))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.challenge

/--
info: def Cryptix.CertiAkita.V7.Index.payloadWidth : ℕ → ℕ → ℕ → ℕ :=
fun s c r => max (Cryptix.CertiAkita.V7.Index.challengeWidth s c) (max (Cryptix.CertiAkita.V7.Index.rowWidth r) 1024)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.payloadWidth

/--
info: def Cryptix.CertiAkita.V7.Index.record : (s c r : ℕ) →
  Cryptix.CertiAkita.V7.Index.Query →
    Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Index.payloadWidth s c r + 2) :=
fun s c r x =>
  match x with
  | Cryptix.CertiFRI.Oracle.SpongeQuery.chal i d m =>
    Cryptix.CertiAkita.V7.Index.tag false (Cryptix.CertiAkita.V7.Index.squeeze m)
      (Cryptix.CertiAkita.V7.Index.pad (Cryptix.CertiAkita.V7.Index.payloadWidth s c r)
        (Cryptix.CertiAkita.V7.Index.challenge s c i d (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg.chunk m)))
  | Cryptix.CertiFRI.Oracle.SpongeQuery.other (Cryptix.CertiFRI.Oracle.HashQuery.rows xs) =>
    Cryptix.CertiAkita.V7.Index.tag true false
      (Cryptix.CertiAkita.V7.Index.pad (Cryptix.CertiAkita.V7.Index.payloadWidth s c r)
        (Cryptix.CertiAkita.V7.Index.row r xs))
  | Cryptix.CertiFRI.Oracle.SpongeQuery.other (Cryptix.CertiFRI.Oracle.HashQuery.node l h) =>
    Cryptix.CertiAkita.V7.Index.tag true true
      (Cryptix.CertiAkita.V7.Index.pad (Cryptix.CertiAkita.V7.Index.payloadWidth s c r)
        (Cryptix.CertiAkita.V7.Index.node l h))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.record

/--
info: def Cryptix.CertiAkita.V7.Index.register : ℕ → ℕ → ℕ → ℕ → ℕ :=
fun lanes steps chunks rows => Nat.clog 2 lanes + (Cryptix.CertiAkita.V7.Index.payloadWidth steps chunks rows + 2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.register

/--
info: def Cryptix.CertiAkita.V7.Index.address : {l s c r : ℕ} →
  Cryptix.CertiAkita.V7.Index.Key s c r × Fin l →
    Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Index.register l s c r) :=
fun {l s c r} x =>
  Fin.append (Cryptix.CertiAkita.V7.Index.number l ↑x.2) (Cryptix.CertiAkita.V7.Index.record s c r ↑x.1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.address

/--
info: def Cryptix.CertiAkita.V7.Index.width : Cryptix.CertiAkita.V7.System5 → Cryptix.CertiFRI.Stark.BatchBounds → ℕ :=
fun sys b =>
  Cryptix.CertiAkita.V7.Index.register (Cryptix.CertiAkita.V7.Pool.length sys.fri)
    (Cryptix.CertiAkita.V7.Sponge.steps b) (Cryptix.CertiAkita.V7.Sponge.chunks sys b)
    (Cryptix.CertiAkita.V7.Sponge.rows sys)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.width

/--
info: def Cryptix.CertiAkita.V7.Index.encode : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiAkita.V7.Checked.Index sys b →
      Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Index.width sys b) :=
fun sys b => Cryptix.CertiAkita.V7.Index.address
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.encode

/--
info: def Cryptix.CertiAkita.V7.Index.embedding : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiAkita.V7.Checked.Index sys b ↪
      Cryptix.CertiAkita.Meter.Word (Cryptix.CertiAkita.V7.Index.width sys b) :=
fun sys b => { toFun := Cryptix.CertiAkita.V7.Index.encode sys b, inj' := Cryptix.CertiAkita.V7.Index.injective sys b }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.embedding

/--
info: @[reducible] def Cryptix.CertiAkita.V7.Index.format : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    Cryptix.CertiAkita.Meter.Format
      (Cryptix.CertiAkita.OuterAir.Paired.Family.Domain Cryptix.CertiAkita.OuterAir.Paired.Public.Statement ⊕
        Cryptix.CertiAkita.V7.Checked.Index sys b)
      Cryptix.CertiBlake2b.Digest64
      (Cryptix.CertiAkita.V7.Port.OutputWord (Cryptix.CertiAkita.V7.Index.width sys b + 1))
      (Option Cryptix.CertiAkita.OuterAir.Paired.Pinned.MatrixWitness.Witness) :=
fun sys b => Cryptix.CertiAkita.V7.Port.format (Cryptix.CertiAkita.V7.Index.embedding sys b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.format

/--
info: def Cryptix.CertiAkita.V7.Index.chunkCount : Cryptix.CertiFRI.Stark.BatchBounds → ℕ → ℕ → ℕ → ℕ :=
fun b circuits maxWidth finalLog =>
  1 + 7 * circuits + 1 + (1 + b.shards * (2 * circuits + 3 + b.claims * (1 + b.len))) + (1 + b.messages * (2 + b.len)) +
          b.shards * (circuits * (2 * maxWidth)) +
        (3 + circuits) +
      9 * circuits * maxWidth +
    (34 + 2 ^ finalLog)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.chunkCount

/--
info: def Cryptix.CertiAkita.V7.Index.dynamicBounds : Cryptix.CertiFRI.Stark.BatchBounds :=
{ shards := 1, claims := 1, messages := 0, len := 18, rows := 2 ^ 30, lookupRows := 2 ^ 29 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.dynamicBounds

/--
info: def Cryptix.CertiAkita.V7.Index.allDigests : (sys : Cryptix.CertiAkita.V7.System5) →
  (b : Cryptix.CertiFRI.Stark.BatchBounds) →
    (Fin (Cryptix.CertiAkita.V7.Sponge.chunks sys b + 1) → Cryptix.CertiFRI.P3.Digest64) →
      Cryptix.CertiAkita.V7.Checked.Index sys b :=
fun sys b ds =>
  (⟨Cryptix.CertiFRI.Oracle.SpongeQuery.chal 0 (ds 0)
        (Cryptix.CertiFRI.Exec.Stark.SpongeStarkMsg.squeeze
          (List.ofFn fun i => Cryptix.CertiFRI.Observation.digest (ds i.succ))),
      Cryptix.CertiAkita.V7.Index.allDigests._proof_3 sys b ds⟩,
    0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.Index.allDigests

/--
info: @Cryptix.CertiAkita.V7.Index.number_inj : ∀ {n a b : ℕ},
  a < n → b < n → Cryptix.CertiAkita.V7.Index.number n a = Cryptix.CertiAkita.V7.Index.number n b → a = b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.number_inj

/--
info: @Cryptix.CertiAkita.V7.Index.bytes_inj : ∀ {n : ℕ} {x y : ByteArray},
  x.size = y.size → x.size ≤ n → Cryptix.CertiAkita.V7.Index.bytes n x = Cryptix.CertiAkita.V7.Index.bytes n y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.bytes_inj

/--
info: @Cryptix.CertiAkita.V7.Index.string_inj : ∀ {n : ℕ} {x y : ByteArray},
  x.size ≤ n → y.size ≤ n → Cryptix.CertiAkita.V7.Index.string n x = Cryptix.CertiAkita.V7.Index.string n y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.string_inj

/--
info: @Cryptix.CertiAkita.V7.Index.tag_inj : ∀ {n : ℕ} {a b a' b' : Bool} {x y : Cryptix.CertiAkita.Meter.Word n},
  Cryptix.CertiAkita.V7.Index.tag a b x = Cryptix.CertiAkita.V7.Index.tag a' b' y → a = a' ∧ b = b' ∧ x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.tag_inj

/--
info: Cryptix.CertiAkita.V7.Index.digest_inj : Function.Injective Cryptix.CertiAkita.V7.Index.digest
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.digest_inj

/--
info: Cryptix.CertiAkita.V7.Index.observation_inj : Function.Injective Cryptix.CertiAkita.V7.Index.observation
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.observation_inj

/--
info: Cryptix.CertiAkita.V7.Index.slot_at : ∀ (cap : ℕ) (l : List Cryptix.CertiAkita.V7.Index.Obs) (i : Fin cap)
  (h : ↑i < l.length) (j : Fin 514),
  Cryptix.CertiAkita.V7.Index.slots cap l (finProdFinEquiv (i, j)) = Cryptix.CertiAkita.V7.Index.observation l[↑i] j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.slot_at

/--
info: @Cryptix.CertiAkita.V7.Index.chunk_inj : ∀ {cap : ℕ} {a b : List Cryptix.CertiAkita.V7.Index.Obs},
  a.length ≤ cap →
    b.length ≤ cap → Cryptix.CertiAkita.V7.Index.chunk cap a = Cryptix.CertiAkita.V7.Index.chunk cap b → a = b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.chunk_inj

/--
info: @Cryptix.CertiAkita.V7.Index.row_size : ∀ {rows : ℕ} (xs : Array Cryptix.CertiFRI.P3.Fp5Model),
  xs.size ≤ rows → (Cryptix.CertiAkita.V7.Merkle.rowBytes xs).size ≤ Cryptix.CertiAkita.V7.Index.rowCap rows
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.row_size

/--
info: @Cryptix.CertiAkita.V7.Index.row_inj : ∀ {rows : ℕ} {xs ys : Array Cryptix.CertiFRI.P3.Fp5Model},
  xs.size ≤ rows →
    ys.size ≤ rows → Cryptix.CertiAkita.V7.Index.row rows xs = Cryptix.CertiAkita.V7.Index.row rows ys → xs = ys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.row_inj

/--
info: @Cryptix.CertiAkita.V7.Index.node_inj : ∀ {l r l' r' : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.V7.Index.node l r = Cryptix.CertiAkita.V7.Index.node l' r' → l = l' ∧ r = r'
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.node_inj

/--
info: Cryptix.CertiAkita.V7.Index.record_inj : ∀ (s c r : ℕ),
  Function.Injective fun x => Cryptix.CertiAkita.V7.Index.record s c r ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.record_inj

/--
info: @Cryptix.CertiAkita.V7.Index.address_inj : ∀ {l s c r : ℕ}, Function.Injective Cryptix.CertiAkita.V7.Index.address
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.address_inj

/--
info: Cryptix.CertiAkita.V7.Index.injective : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds), Function.Injective (Cryptix.CertiAkita.V7.Index.encode sys b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.injective

/--
info: Cryptix.CertiAkita.V7.Index.width_eq : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds),
  Cryptix.CertiAkita.V7.Index.width sys b =
    Cryptix.CertiAkita.V7.Index.register (1281 + (sys.fri.numQueries + 8) / 8) (b.shards + 75)
      (Cryptix.CertiAkita.V7.Index.chunkCount b sys.circuits.size (Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5)
        sys.fri.logFinalPolyLen)
      (max (sys.circuits.size * Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5) (2 ^ max 1 sys.fri.maxLogArity * 5))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.width_eq

/--
info: Cryptix.CertiAkita.V7.Index.lower_bound : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) {n : ℕ}
  (port : Cryptix.CertiAkita.V7.Checked.Index sys b ↪ Cryptix.CertiAkita.Meter.Word n),
  512 * (Cryptix.CertiAkita.V7.Sponge.chunks sys b + 1) ≤ n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.lower_bound

/--
info: Cryptix.CertiAkita.V7.Index.dynamic_chunks : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.logFinalPolyLen = 8 →
        Cryptix.CertiAkita.V7.Sponge.chunks sys Cryptix.CertiAkita.V7.Index.dynamicBounds = 862987
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.dynamic_chunks

/--
info: Cryptix.CertiAkita.V7.Index.dynamic_rows : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.maxLogArity ≤ 4 → Cryptix.CertiAkita.V7.Sponge.rows sys = 78368
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.dynamic_rows

/--
info: Cryptix.CertiAkita.V7.Index.dynamic_width : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.numQueries = 187 →
        sys.fri.maxLogArity ≤ 4 →
          sys.fri.logFinalPolyLen = 8 →
            Cryptix.CertiAkita.V7.Index.width sys Cryptix.CertiAkita.V7.Index.dynamicBounds = 443575870
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.dynamic_width

/--
info: Cryptix.CertiAkita.V7.Index.dynamic_min : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.logFinalPolyLen = 8 →
        ∀ {n : ℕ}
          (port :
            Cryptix.CertiAkita.V7.Checked.Index sys Cryptix.CertiAkita.V7.Index.dynamicBounds ↪
              Cryptix.CertiAkita.Meter.Word n),
          441849856 ≤ n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.dynamic_min

/--
info: Cryptix.CertiAkita.V7.Index.dynamic_overhead : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.numQueries = 187 →
        sys.fri.maxLogArity ≤ 4 →
          sys.fri.logFinalPolyLen = 8 →
            ∀ {n : ℕ}
              (port :
                Cryptix.CertiAkita.V7.Checked.Index sys Cryptix.CertiAkita.V7.Index.dynamicBounds ↪
                  Cryptix.CertiAkita.Meter.Word n),
              1000 * Cryptix.CertiAkita.V7.Index.width sys Cryptix.CertiAkita.V7.Index.dynamicBounds ≤ 1004 * n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.dynamic_overhead

/--
info: Cryptix.CertiAkita.V7.Index.lengths : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds),
  (Cryptix.CertiAkita.V7.Index.format sys b).keyWidth = 162333 + (Cryptix.CertiAkita.V7.Index.width sys b + 1) ∧
    Cryptix.CertiAkita.Meter.logWidth (Cryptix.CertiAkita.V7.Index.format sys b).keyWidth
          Cryptix.CertiBlake2b.Digest64 =
        162846 + (Cryptix.CertiAkita.V7.Index.width sys b + 1) ∧
      Cryptix.CertiAkita.Meter.ioTicks (Cryptix.CertiAkita.V7.Index.format sys b).keyWidth
            Cryptix.CertiBlake2b.Digest64 =
          325691 + 2 * (Cryptix.CertiAkita.V7.Index.width sys b + 1) ∧
        (Cryptix.CertiAkita.V7.Index.format sys b).result.width = 532483
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.lengths

/--
info: Cryptix.CertiAkita.V7.Index.charged_cost : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
  (body :
    Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table))
  (A : Cryptix.CertiAkita.V7.Index.Strategy sys b),
  (Cryptix.CertiAkita.V7.Port.realized (Cryptix.CertiAkita.V7.Index.embedding sys b) B body).cost A =
    Cryptix.CertiAkita.V7.Port.cost B A
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.charged_cost

/--
info: Cryptix.CertiAkita.V7.Index.conditional : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup}
  {ctx : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.OuterGkr.Context}
  {table : Cryptix.CertiAkita.OuterAir.Paired.Public.Resolver} (B : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor),
  Cryptix.CertiAkita.Meter.Compile.Body.Realizes B (Cryptix.CertiAkita.OuterAir.Paired.Public.extract s ctx table) →
    ∀ (A : Cryptix.CertiAkita.V7.Index.Strategy sys b) (init : Cryptix.CertiFRI.P3.Digest64)
      (permit : Cryptix.CertiAkita.OuterAir.Paired.Public.Statement → Bool)
      (attempt :
        Cryptix.CertiAkita.V7.Port.OutputWord (Cryptix.CertiAkita.V7.Index.width sys b + 1) →
          Option Cryptix.CertiAkita.V7.Sponge.Attempt),
      Cryptix.CertiAkita.OuterAir.Paired.Public.Assigned permit s table →
        Cryptix.CertiAkita.V7.Profile.prepared sys b = true →
          Cryptix.CertiAkita.V7.FixedKey.check (Cryptix.CertiAkita.V7.Profile.capped sys) b = true →
            ∀ {ceiling : Cryptix.CertiAkita.Meter.Cost},
              (Cryptix.CertiAkita.V7.Port.cost B A).Fits ceiling →
                Cryptix.CertiAkita.V7.Combined.total sys b A.calls ≤ 2 ^ 64 →
                  Cryptix.CertiAkita.Meter.Matrix.Limit (Cryptix.CertiAkita.V7.Index.format sys b) s ceiling
                      (41 / 256 * Cryptix.CertiAkita.V7.Combined.share sys b A.calls) →
                    Cryptix.CertiAkita.Meter.Circuit.probability A Cryptix.CertiAkita.Qrom.xor
                          (Cryptix.CertiAkita.V7.Combined.bad sys b init permit s ctx Cryptix.CertiAkita.V7.Port.frame
                            attempt) ≤
                        Cryptix.CertiAkita.V7.Combined.share sys b A.calls ∧
                      Cryptix.CertiAkita.V7.Combined.share sys b A.calls ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.conditional

/--
info: Cryptix.CertiAkita.V7.Index.dynamic_port : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.numQueries = 187 →
        sys.fri.maxLogArity ≤ 4 →
          sys.fri.logFinalPolyLen = 8 →
            Cryptix.CertiAkita.V7.Index.width sys Cryptix.CertiAkita.V7.Index.dynamicBounds + 1 = 443575871 ∧
              (Cryptix.CertiAkita.V7.Index.format sys Cryptix.CertiAkita.V7.Index.dynamicBounds).keyWidth = 443738204 ∧
                Cryptix.CertiAkita.Meter.logWidth
                      (Cryptix.CertiAkita.V7.Index.format sys Cryptix.CertiAkita.V7.Index.dynamicBounds).keyWidth
                      Cryptix.CertiBlake2b.Digest64 =
                    443738717 ∧
                  Cryptix.CertiAkita.Meter.ioTicks
                        (Cryptix.CertiAkita.V7.Index.format sys Cryptix.CertiAkita.V7.Index.dynamicBounds).keyWidth
                        Cryptix.CertiBlake2b.Digest64 =
                      887477433 ∧
                    (Cryptix.CertiAkita.V7.Index.format sys Cryptix.CertiAkita.V7.Index.dynamicBounds).result.width =
                        532483 ∧
                      Cryptix.CertiAkita.Meter.bits
                          (Cryptix.CertiAkita.V7.Port.OutputWord
                            (Cryptix.CertiAkita.V7.Index.width sys Cryptix.CertiAkita.V7.Index.dynamicBounds + 1)) =
                        444475862
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.dynamic_port

/--
info: Cryptix.CertiAkita.V7.Index.dynamic_cost : ∀ (sys : Cryptix.CertiAkita.V7.System5),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.numQueries = 187 →
        sys.fri.maxLogArity ≤ 4 →
          sys.fri.logFinalPolyLen = 8 →
            ∀ (P : Cryptix.CertiAkita.Meter.Compile.APQ2.Processor)
              (adv : Cryptix.CertiAkita.V7.Index.Strategy sys Cryptix.CertiAkita.V7.Index.dynamicBounds),
              Cryptix.CertiAkita.V7.Port.cost P adv =
                {
                  time :=
                    (Cryptix.CertiAkita.Meter.Circuit.tape adv).length + P.code.length + 2 * P.width + 135789165500,
                  width := 2 * P.width + 45705294641, calls := adv.calls + 100 }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.dynamic_cost

/--
info: Cryptix.CertiAkita.V7.Index.right_word : ∀ (sys : Cryptix.CertiAkita.V7.System5)
  (b : Cryptix.CertiFRI.Stark.BatchBounds) (x : Cryptix.CertiAkita.V7.Checked.Index sys b)
  (i : Fin (Cryptix.CertiAkita.V7.Index.width sys b + 1)),
  (Cryptix.CertiAkita.V7.Index.format sys b).key (Sum.inr x)
      (Fin.natAdd Cryptix.CertiAkita.Meter.Compile.APQ2.Ports.keyWidth i) =
    Fin.cons true (Cryptix.CertiAkita.V7.Index.encode sys b x) i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.right_word

/--
info: Cryptix.CertiAkita.V7.Index.port_min : ∀ (sys : Cryptix.CertiAkita.V7.System5) (b : Cryptix.CertiFRI.Stark.BatchBounds)
  {W α : Type} [inst : Fintype W]
  (F : Cryptix.CertiAkita.Meter.Format (Cryptix.CertiAkita.V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 W α),
  512 * (Cryptix.CertiAkita.V7.Sponge.chunks sys b + 1) ≤ F.keyWidth
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.port_min

/--
info: @Cryptix.CertiAkita.V7.Index.reservation : ∀ {sys : Cryptix.CertiAkita.V7.System5}
  {b : Cryptix.CertiFRI.Stark.BatchBounds} {W α : Type} [inst : Fintype W]
  {F : Cryptix.CertiAkita.Meter.Format (Cryptix.CertiAkita.V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 W α}
  {packet : W → ByteArray}
  {process :
    Cryptix.CertiAkita.Meter.Script (Cryptix.CertiAkita.V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 α}
  (M : Cryptix.CertiAkita.Meter.Realization F packet process 100)
  (A : Cryptix.CertiAkita.Meter.Circuit (Cryptix.CertiAkita.V7.Combined.Domain sys b) Cryptix.CertiBlake2b.Digest64 W),
  301 * F.keyWidth ≤ (M.cost A).time ∧ 101 * F.keyWidth ≤ (M.cost A).width
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.reservation

/--
info: @Cryptix.CertiAkita.V7.Index.dynamic_reservation : ∀ {sys : Cryptix.CertiAkita.V7.System5} {W α : Type}
  [inst : Fintype W] {packet : W → ByteArray}
  {D :
    Cryptix.CertiAkita.Meter.Format
      (Cryptix.CertiAkita.V7.Combined.Domain sys Cryptix.CertiAkita.V7.Index.dynamicBounds)
      Cryptix.CertiBlake2b.Digest64 W α}
  {task :
    Cryptix.CertiAkita.Meter.Script
      (Cryptix.CertiAkita.V7.Combined.Domain sys Cryptix.CertiAkita.V7.Index.dynamicBounds)
      Cryptix.CertiBlake2b.Digest64 α}
  (R : Cryptix.CertiAkita.Meter.Realization D packet task 100)
  (adv :
    Cryptix.CertiAkita.Meter.Circuit
      (Cryptix.CertiAkita.V7.Combined.Domain sys Cryptix.CertiAkita.V7.Index.dynamicBounds)
      Cryptix.CertiBlake2b.Digest64 W),
  sys.circuits.size = 62 →
    Cryptix.CertiFRI.Exec.Stark.maxWidthBound sys 5 = 1264 →
      sys.fri.logFinalPolyLen = 8 → 132996806656 ≤ (R.cost adv).time ∧ 44626835456 ≤ (R.cost adv).width
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.dynamic_reservation

/--
info: Cryptix.CertiAkita.V7.Index.Regression.dimensions : Cryptix.CertiAkita.V7.Index.register 1305 76 2 1 = 1562 ∧
  Cryptix.CertiAkita.V7.Index.register 1305 76 862987 78368 = 443575870
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.Index.Regression.dimensions

/--
info: 'Cryptix.CertiAkita.V7.Index.number_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.number_inj

/--
info: 'Cryptix.CertiAkita.V7.Index.bytes_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.bytes_inj

/--
info: 'Cryptix.CertiAkita.V7.Index.string_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.string_inj

/--
info: 'Cryptix.CertiAkita.V7.Index.tag_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.tag_inj

/--
info: 'Cryptix.CertiAkita.V7.Index.digest_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.digest_inj

/--
info: 'Cryptix.CertiAkita.V7.Index.observation_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.observation_inj

/--
info: 'Cryptix.CertiAkita.V7.Index.slot_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.slot_at

/--
info: 'Cryptix.CertiAkita.V7.Index.chunk_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.chunk_inj

/--
info: 'Cryptix.CertiAkita.V7.Index.row_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.row_size

/--
info: 'Cryptix.CertiAkita.V7.Index.row_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.row_inj

/--
info: 'Cryptix.CertiAkita.V7.Index.node_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.node_inj

/--
info: 'Cryptix.CertiAkita.V7.Index.record_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.record_inj

/--
info: 'Cryptix.CertiAkita.V7.Index.address_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.address_inj

/--
info: 'Cryptix.CertiAkita.V7.Index.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.injective

/--
info: 'Cryptix.CertiAkita.V7.Index.width_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.width_eq

/--
info: 'Cryptix.CertiAkita.V7.Index.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.lower_bound

/--
info: 'Cryptix.CertiAkita.V7.Index.dynamic_chunks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.dynamic_chunks

/--
info: 'Cryptix.CertiAkita.V7.Index.dynamic_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.dynamic_rows

/--
info: 'Cryptix.CertiAkita.V7.Index.dynamic_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.dynamic_width

/--
info: 'Cryptix.CertiAkita.V7.Index.dynamic_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.dynamic_min

/--
info: 'Cryptix.CertiAkita.V7.Index.dynamic_overhead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.dynamic_overhead

/--
info: 'Cryptix.CertiAkita.V7.Index.lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.lengths

/--
info: 'Cryptix.CertiAkita.V7.Index.charged_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.charged_cost

/--
info: 'Cryptix.CertiAkita.V7.Index.conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.conditional

/--
info: 'Cryptix.CertiAkita.V7.Index.dynamic_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.dynamic_port

/--
info: 'Cryptix.CertiAkita.V7.Index.dynamic_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.dynamic_cost

/--
info: 'Cryptix.CertiAkita.V7.Index.right_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.right_word

/--
info: 'Cryptix.CertiAkita.V7.Index.port_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.port_min

/--
info: 'Cryptix.CertiAkita.V7.Index.reservation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.reservation

/--
info: 'Cryptix.CertiAkita.V7.Index.dynamic_reservation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.dynamic_reservation

/--
info: 'Cryptix.CertiAkita.V7.Index.Regression.dimensions' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.Index.Regression.dimensions
