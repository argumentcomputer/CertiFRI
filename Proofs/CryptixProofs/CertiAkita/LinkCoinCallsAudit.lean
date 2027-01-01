import CryptixProofs.CertiAkita.LinkResult
import CryptixProofs.CertiAkita.LinkCoin

/-! Address coverage and stability under changes off the recorded inputs. -/

set_option pp.proofs true
attribute [local irreducible] Cryptix.CertiAkita.LinkPath.cost Cryptix.CertiAkita.LinkCoin.cost

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.blocks : Cryptix.CertiAkita.LinkDigest.Space → ℕ :=
fun x => (x.message.size - 1) / 128 + 1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.blocks

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.work : {H : Cryptix.CertiAkita.LinkPath.Hash} →
  {nv : ℕ} →
    {ctx air wire : ByteArray} →
      {root : Cryptix.CertiFRI.P3.Digest64} →
        {t : Cryptix.CertiAkita.LinkWire.Transcript} →
          Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t → ℕ :=
fun {H} {nv} {ctx air wire} {root} {t} h =>
  ∑ a ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, Cryptix.CertiAkita.LinkCoin.Calls.blocks a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.work

/--
info: structure Cryptix.CertiAkita.LinkCoin.Calls.Covers {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t)
  (xs : Finset Cryptix.CertiAkita.LinkDigest.Space) : Prop
number of parameters: 9
fields:
  Cryptix.CertiAkita.LinkCoin.Calls.Covers.seed : Cryptix.CertiAkita.LinkCoin.parent
        (Cryptix.CertiAkita.LinkDigest.Key.start (Cryptix.CertiAkita.LinkCoin.Calls.startKey h)) ∈
      xs
  Cryptix.CertiAkita.LinkCoin.Calls.Covers.bind : Cryptix.CertiAkita.LinkCoin.parent
        (Cryptix.CertiAkita.LinkDigest.Key.bind (Cryptix.CertiAkita.LinkCoin.Calls.bindKey h)) ∈
      xs
  Cryptix.CertiAkita.LinkCoin.Calls.Covers.gold : ∀ (j : Fin 5) (i : Fin 16),
      Cryptix.CertiAkita.LinkCoin.goldPlace (Cryptix.CertiAkita.LinkDigest.toDigest t.seed)
          (Cryptix.CertiAkita.LinkCoin.goldIndex j i) ∈
        xs
  Cryptix.CertiAkita.LinkCoin.Calls.Covers.sign : ∀ (side : Bool) (i : Fin 65536),
      ↑i < 2 ^ (nv / 2) →
        ∀ (b : Fin 2),
          Cryptix.CertiAkita.LinkCoin.signPlace (Cryptix.CertiAkita.LinkDigest.toDigest t.seed)
              (Cryptix.CertiAkita.LinkCoin.signIndex side i b) ∈
            xs
  Cryptix.CertiAkita.LinkCoin.Calls.Covers.post : ∀ (j : Fin 3) (i : Fin 16),
      Cryptix.CertiAkita.LinkCoin.postPlace (Cryptix.CertiAkita.LinkDigest.toDigest t.state0)
          (Cryptix.CertiAkita.LinkCoin.postIndex j i) ∈
        xs
  Cryptix.CertiAkita.LinkCoin.Calls.Covers.step : ∀ i < nv,
      Cryptix.CertiAkita.LinkCoin.parent
          (Cryptix.CertiAkita.LinkDigest.Key.step
            (Cryptix.CertiAkita.LinkCoin.Calls.message H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) i)) ∈
        xs
  Cryptix.CertiAkita.LinkCoin.Calls.Covers.draw : ∀ i < nv,
      ∀ (j : Fin 16),
        Cryptix.CertiAkita.LinkCoin.Calls.drawPlace
            (Cryptix.CertiAkita.LinkCoin.Calls.state H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) (i + 1))
            j ∈
          xs
  Cryptix.CertiAkita.LinkCoin.Calls.Covers.session : Cryptix.CertiAkita.LinkCoin.sessionPlace root t.finalState ∈ xs
constructor:
  Cryptix.CertiAkita.LinkCoin.Calls.Covers.mk {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
    {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
    {h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t}
    {xs : Finset Cryptix.CertiAkita.LinkDigest.Space}
    (seed :
      Cryptix.CertiAkita.LinkCoin.parent
          (Cryptix.CertiAkita.LinkDigest.Key.start (Cryptix.CertiAkita.LinkCoin.Calls.startKey h)) ∈
        xs)
    (bind :
      Cryptix.CertiAkita.LinkCoin.parent
          (Cryptix.CertiAkita.LinkDigest.Key.bind (Cryptix.CertiAkita.LinkCoin.Calls.bindKey h)) ∈
        xs)
    (gold :
      ∀ (j : Fin 5) (i : Fin 16),
        Cryptix.CertiAkita.LinkCoin.goldPlace (Cryptix.CertiAkita.LinkDigest.toDigest t.seed)
            (Cryptix.CertiAkita.LinkCoin.goldIndex j i) ∈
          xs)
    (sign :
      ∀ (side : Bool) (i : Fin 65536),
        ↑i < 2 ^ (nv / 2) →
          ∀ (b : Fin 2),
            Cryptix.CertiAkita.LinkCoin.signPlace (Cryptix.CertiAkita.LinkDigest.toDigest t.seed)
                (Cryptix.CertiAkita.LinkCoin.signIndex side i b) ∈
              xs)
    (post :
      ∀ (j : Fin 3) (i : Fin 16),
        Cryptix.CertiAkita.LinkCoin.postPlace (Cryptix.CertiAkita.LinkDigest.toDigest t.state0)
            (Cryptix.CertiAkita.LinkCoin.postIndex j i) ∈
          xs)
    (step :
      ∀ i < nv,
        Cryptix.CertiAkita.LinkCoin.parent
            (Cryptix.CertiAkita.LinkDigest.Key.step
              (Cryptix.CertiAkita.LinkCoin.Calls.message H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) i)) ∈
          xs)
    (draw :
      ∀ i < nv,
        ∀ (j : Fin 16),
          Cryptix.CertiAkita.LinkCoin.Calls.drawPlace
              (Cryptix.CertiAkita.LinkCoin.Calls.state H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) (i + 1))
              j ∈
            xs)
    (session : Cryptix.CertiAkita.LinkCoin.sessionPlace root t.finalState ∈ xs) :
    Cryptix.CertiAkita.LinkCoin.Calls.Covers h xs
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.Covers

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCoin.Calls.Receipt : Cryptix.CertiAkita.LinkPath.Hash →
  ℕ →
    ByteArray → Cryptix.CertiFRI.P3.Digest64 → ByteArray → ByteArray → Cryptix.CertiAkita.LinkWire.Transcript → Prop :=
fun H nv ctx root air wire t =>
  Cryptix.CertiAkita.LinkGame.Receipt (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place) nv ctx root air wire t
    (Cryptix.CertiAkita.LinkCoin.fields H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.Receipt

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.state : Cryptix.CertiAkita.LinkPath.Hash →
  ByteArray → Cryptix.CertiBlake2b.Digest64 → ℕ → Cryptix.CertiBlake2b.Digest64 :=
fun H wire initial => Cryptix.CertiAkita.LinkGame.stateAt (H ∘ ⇑Cryptix.CertiAkita.LinkDigest.place) wire initial
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.state

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.message : Cryptix.CertiAkita.LinkPath.Hash →
  ByteArray → Cryptix.CertiBlake2b.Digest64 → ℕ → Cryptix.CertiAkita.LinkDigest.Message :=
fun H wire initial i =>
  { prev := Cryptix.CertiAkita.LinkCoin.Calls.state H wire initial i, index := Fin.ofNat 32 i,
    c0 := (Cryptix.CertiAkita.LinkGame.coeffs wire i).1, c2 := (Cryptix.CertiAkita.LinkGame.coeffs wire i).2 }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.message

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.drawPlace : Cryptix.CertiBlake2b.Digest64 →
  Fin 16 → Cryptix.CertiAkita.LinkDigest.Space :=
fun d trial => Cryptix.CertiAkita.LinkDigest.place (Sum.inr (((), d), trial))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.drawPlace

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.round : Cryptix.CertiAkita.LinkPath.Hash →
  ByteArray → Cryptix.CertiBlake2b.Digest64 → ℕ → List Cryptix.CertiAkita.LinkDigest.Space :=
fun H wire initial i =>
  Cryptix.CertiAkita.LinkCoin.parent
      (Cryptix.CertiAkita.LinkDigest.Key.step (Cryptix.CertiAkita.LinkCoin.Calls.message H wire initial i)) ::
    List.ofFn
      (Cryptix.CertiAkita.LinkCoin.Calls.drawPlace (Cryptix.CertiAkita.LinkCoin.Calls.state H wire initial (i + 1)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.round

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.signPair : Cryptix.CertiBlake2b.Digest64 →
  ℕ → List Cryptix.CertiAkita.LinkDigest.Space :=
fun d i =>
  have axis := Fin.ofNat 65536 i;
  (List.ofFn fun b => Cryptix.CertiAkita.LinkCoin.signPlace d (Cryptix.CertiAkita.LinkCoin.signIndex false axis b)) ++
    List.ofFn fun b => Cryptix.CertiAkita.LinkCoin.signPlace d (Cryptix.CertiAkita.LinkCoin.signIndex true axis b)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.signPair

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.short : Cryptix.CertiAkita.LinkPath.Hash →
  ByteArray →
    ℕ → Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiBlake2b.Digest64 → List Cryptix.CertiAkita.LinkDigest.Space :=
fun H wire nv seed initial =>
  List.ofFn (Cryptix.CertiAkita.LinkCoin.goldPlace seed) ++
    (List.ofFn (Cryptix.CertiAkita.LinkCoin.postPlace initial) ++
      (List.flatMap (Cryptix.CertiAkita.LinkCoin.Calls.signPair seed) (List.range (2 ^ (nv / 2))) ++
        List.flatMap (Cryptix.CertiAkita.LinkCoin.Calls.round H wire initial) (List.range nv)))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.short

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.startKey : {H : Cryptix.CertiAkita.LinkPath.Hash} →
  {nv : ℕ} →
    {ctx air wire : ByteArray} →
      {root : Cryptix.CertiFRI.P3.Digest64} →
        {t : Cryptix.CertiAkita.LinkWire.Transcript} →
          Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t → Cryptix.CertiAkita.LinkDigest.Seed :=
fun {H} {nv} {ctx air wire} {root} {t} h =>
  { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air,
    nonce := ⟨t.nonce, Cryptix.CertiAkita.LinkCoin.Calls.startKey._proof_1 h⟩,
    ctxSize := Cryptix.CertiAkita.LinkCoin.Calls.startKey._proof_2 h,
    airBound := Cryptix.CertiAkita.LinkCoin.Calls.startKey._proof_3 h }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.startKey

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.bindKey : {H : Cryptix.CertiAkita.LinkPath.Hash} →
  {nv : ℕ} →
    {ctx air wire : ByteArray} →
      {root : Cryptix.CertiFRI.P3.Digest64} →
        {t : Cryptix.CertiAkita.LinkWire.Transcript} →
          Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t → Cryptix.CertiAkita.LinkDigest.Bind :=
fun {H} {nv} {ctx air wire} {root} {t} h =>
  { seed := Cryptix.CertiAkita.LinkDigest.toDigest t.seed,
    reports := wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart,
    size := Cryptix.CertiAkita.LinkCoin.Calls.bindKey._proof_1 h }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.bindKey

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.all : {H : Cryptix.CertiAkita.LinkPath.Hash} →
  {nv : ℕ} →
    {ctx air wire : ByteArray} →
      {root : Cryptix.CertiFRI.P3.Digest64} →
        {t : Cryptix.CertiAkita.LinkWire.Transcript} →
          Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t →
            List Cryptix.CertiAkita.LinkDigest.Space :=
fun {H} {nv} {ctx air wire} {root} {t} h =>
  Cryptix.CertiAkita.LinkCoin.parent
      (Cryptix.CertiAkita.LinkDigest.Key.start (Cryptix.CertiAkita.LinkCoin.Calls.startKey h)) ::
    Cryptix.CertiAkita.LinkCoin.parent
        (Cryptix.CertiAkita.LinkDigest.Key.bind (Cryptix.CertiAkita.LinkCoin.Calls.bindKey h)) ::
      Cryptix.CertiAkita.LinkCoin.sessionPlace root t.finalState ::
        Cryptix.CertiAkita.LinkCoin.Calls.short H wire nv (Cryptix.CertiAkita.LinkDigest.toDigest t.seed)
          (Cryptix.CertiAkita.LinkDigest.toDigest t.state0)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.all

/--
info: def Cryptix.CertiAkita.LinkCoin.Calls.support : {H : Cryptix.CertiAkita.LinkPath.Hash} →
  {nv : ℕ} →
    {ctx air wire : ByteArray} →
      {root : Cryptix.CertiFRI.P3.Digest64} →
        {t : Cryptix.CertiAkita.LinkWire.Transcript} →
          Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t →
            Finset Cryptix.CertiAkita.LinkDigest.Space :=
fun {H} {nv} {ctx air wire} {root} {t} h => (Cryptix.CertiAkita.LinkCoin.Calls.all h).toFinset
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Calls.support

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.budget : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (Cryptix.CertiAkita.LinkCoin.Calls.support h).card ≤ 262819 ∧
    Cryptix.CertiAkita.LinkCoin.Calls.work h ≤ 271154 ∧
      (nv = 30 →
        (Cryptix.CertiAkita.LinkCoin.Calls.support h).card ≤ 131713 ∧ Cryptix.CertiAkita.LinkCoin.Calls.work h ≤ 140048)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.budget

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.reachable : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  ∃ xs,
    Cryptix.CertiAkita.LinkCoin.Calls.Covers h xs ∧
      xs.card ≤ 262819 ∧
        ∑ a ∈ xs, Cryptix.CertiAkita.LinkCoin.Calls.blocks a ≤ 271154 ∧
          (nv = 30 → xs.card ≤ 131713 ∧ ∑ a ∈ xs, Cryptix.CertiAkita.LinkCoin.Calls.blocks a ≤ 140048)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.reachable

/--
info: Cryptix.CertiAkita.LinkCoin.Calls.sign_blocks : ∀ (d : Cryptix.CertiBlake2b.Digest64) (s : Bool) (i : Fin 65536)
  (b : Fin 2),
  Cryptix.CertiAkita.LinkCoin.Calls.blocks
      (Cryptix.CertiAkita.LinkCoin.signPlace d (Cryptix.CertiAkita.LinkCoin.signIndex s i b)) =
    1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.sign_blocks

/--
info: Cryptix.CertiAkita.LinkCoin.Calls.session_blocks : ∀ (r d : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.LinkCoin.Calls.blocks (Cryptix.CertiAkita.LinkCoin.sessionPlace r d) = 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.session_blocks

/--
info: Cryptix.CertiAkita.LinkCoin.Calls.short_blocks : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (wire : ByteArray) (nv : ℕ)
  (seed initial : Cryptix.CertiBlake2b.Digest64),
  ∀ a ∈ Cryptix.CertiAkita.LinkCoin.Calls.short H wire nv seed initial, Cryptix.CertiAkita.LinkCoin.Calls.blocks a = 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.short_blocks

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.seed_blocks : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.LinkCoin.Calls.blocks
      (Cryptix.CertiAkita.LinkCoin.parent
        (Cryptix.CertiAkita.LinkDigest.Key.start (Cryptix.CertiAkita.LinkCoin.Calls.startKey h))) =
    (379 + air.size) / 128 + 1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.seed_blocks

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.bind_blocks : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.LinkCoin.Calls.blocks
      (Cryptix.CertiAkita.LinkCoin.parent
        (Cryptix.CertiAkita.LinkDigest.Key.bind (Cryptix.CertiAkita.LinkCoin.Calls.bindKey h))) =
    141
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.bind_blocks

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.block_count : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (List.map Cryptix.CertiAkita.LinkCoin.Calls.blocks (Cryptix.CertiAkita.LinkCoin.Calls.all h)).sum =
    (379 + air.size) / 128 + 272 + 4 * 2 ^ (nv / 2) + 17 * nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.block_count

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.work_le : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.LinkCoin.Calls.work h ≤ (379 + air.size) / 128 + 272 + 4 * 2 ^ (nv / 2) + 17 * nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.work_le

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.covered : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  Cryptix.CertiAkita.LinkCoin.Calls.Covers h (Cryptix.CertiAkita.LinkCoin.Calls.support h)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.covered

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.boundaries : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  H
        (Cryptix.CertiAkita.LinkCoin.parent
          (Cryptix.CertiAkita.LinkDigest.Key.start (Cryptix.CertiAkita.LinkCoin.Calls.startKey h))) =
      Cryptix.CertiAkita.LinkDigest.toDigest t.seed ∧
    H
          (Cryptix.CertiAkita.LinkCoin.parent
            (Cryptix.CertiAkita.LinkDigest.Key.bind (Cryptix.CertiAkita.LinkCoin.Calls.bindKey h))) =
        Cryptix.CertiAkita.LinkDigest.toDigest t.state0 ∧
      Cryptix.CertiAkita.LinkCoin.Calls.state H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) nv =
          Cryptix.CertiAkita.LinkDigest.toDigest t.finalState ∧
        Cryptix.CertiBlake2b.P3Bridge.toP3Digest (H (Cryptix.CertiAkita.LinkCoin.sessionPlace root t.finalState)) =
          t.session
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.boundaries

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.round_exact : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t →
    ∀ i < nv,
      have m := Cryptix.CertiAkita.LinkCoin.Calls.message H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) i;
      have next :=
        Cryptix.CertiAkita.LinkCoin.Calls.state H wire (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) (i + 1);
      ↑m.index = i ∧
        t.bodies[i]? = some #[m.c0, m.c2] ∧
          Cryptix.CertiAkita.LinkWire.body wire i = Cryptix.CertiAkita.LinkDigest.body m ∧
            H (Cryptix.CertiAkita.LinkCoin.parent (Cryptix.CertiAkita.LinkDigest.Key.step m)) = next ∧
              (Cryptix.CertiAkita.LinkDigest.read fun j => H (Cryptix.CertiAkita.LinkCoin.Calls.drawPlace next j)) =
                t.point[i]?
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.round_exact

/--
info: Cryptix.CertiAkita.LinkCoin.Calls.short_length : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (wire : ByteArray) (nv : ℕ)
  (seed initial : Cryptix.CertiBlake2b.Digest64),
  (Cryptix.CertiAkita.LinkCoin.Calls.short H wire nv seed initial).length = 128 + 4 * 2 ^ (nv / 2) + 17 * nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.short_length

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.length : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (Cryptix.CertiAkita.LinkCoin.Calls.all h).length = 131 + 4 * 2 ^ (nv / 2) + 17 * nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.length

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.card_le : ∀ {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (Cryptix.CertiAkita.LinkCoin.Calls.support h).card ≤ 131 + 4 * 2 ^ (nv / 2) + 17 * nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.card_le

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.rounds_stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, H' q = H q) →
    List.foldlM (Cryptix.CertiAkita.LinkGame.round? (H' ∘ ⇑Cryptix.CertiAkita.LinkDigest.place) wire)
        { state := t.state0, bodies := #[], point := #[] } (List.range nv) =
      some { state := t.finalState, bodies := t.bodies, point := t.point }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.rounds_stable

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.replay_stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, H' q = H q) →
    Cryptix.CertiAkita.LinkGame.replay? (H' ∘ ⇑Cryptix.CertiAkita.LinkDigest.place) nv ctx root air wire
        (Cryptix.CertiAkita.LinkCoin.fields H') =
      some t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.replay_stable

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.receipt_stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, H' q = H q) →
    Cryptix.CertiAkita.LinkCoin.Calls.Receipt H' nv ctx root air wire t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.receipt_stable

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.seed_stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, H' q = H q) →
    Cryptix.CertiAkita.LinkGame.seed? (H' ∘ ⇑Cryptix.CertiAkita.LinkDigest.place) ctx root air t.nonce = some t.seed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.seed_stable

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.bind_stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, H' q = H q) →
    Cryptix.CertiAkita.LinkGame.bind? (H' ∘ ⇑Cryptix.CertiAkita.LinkDigest.place) t.seed wire = some t.state0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.bind_stable

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.session_stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, H' q = H q) →
    (Cryptix.CertiAkita.LinkCoin.fields H').session root t.finalState = t.session
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.session_stable

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.gold_stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, H' q = H q) →
    Cryptix.CertiAkita.LinkCoin.goldStream.view H' (Cryptix.CertiAkita.LinkDigest.toDigest t.seed) =
      Cryptix.CertiAkita.LinkCoin.goldStream.view H (Cryptix.CertiAkita.LinkDigest.toDigest t.seed)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.gold_stable

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.post_stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, H' q = H q) →
    Cryptix.CertiAkita.LinkCoin.postStream.view H' (Cryptix.CertiAkita.LinkDigest.toDigest t.state0) =
      Cryptix.CertiAkita.LinkCoin.postStream.view H (Cryptix.CertiAkita.LinkDigest.toDigest t.state0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.post_stable

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.gold_field_stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, H' q = H q) →
    (Cryptix.CertiAkita.LinkCoin.fields H').gold t.seed = (Cryptix.CertiAkita.LinkCoin.fields H).gold t.seed
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.gold_field_stable

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.draw_field_stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, H' q = H q) →
    (Cryptix.CertiAkita.LinkCoin.fields H').draw t.state0 = (Cryptix.CertiAkita.LinkCoin.fields H).draw t.state0
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.draw_field_stable

/--
info: @Cryptix.CertiAkita.LinkCoin.Calls.probes_stable : ∀ {H H' : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  (h : Cryptix.CertiAkita.LinkCoin.Calls.Receipt H nv ctx root air wire t),
  (∀ q ∈ Cryptix.CertiAkita.LinkCoin.Calls.support h, H' q = H q) →
    Cryptix.CertiAkita.LinkCoin.probes (Cryptix.CertiAkita.LinkCoin.signStream.view H') t =
      Cryptix.CertiAkita.LinkCoin.probes (Cryptix.CertiAkita.LinkCoin.signStream.view H) t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.Calls.probes_stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.budget

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.reachable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.sign_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.sign_blocks

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.session_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.session_blocks

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.short_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.short_blocks

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.seed_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.seed_blocks

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.bind_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.bind_blocks

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.block_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.block_count

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.work_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.work_le

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.covered

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.boundaries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.boundaries

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.round_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.round_exact

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.short_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.short_length

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.length

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.card_le

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.rounds_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.rounds_stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.replay_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.replay_stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.receipt_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.receipt_stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.seed_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.seed_stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.bind_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.bind_stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.session_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.session_stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.gold_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.gold_stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.post_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.post_stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.gold_field_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.gold_field_stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.draw_field_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.draw_field_stable

/--
info: 'Cryptix.CertiAkita.LinkCoin.Calls.probes_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.Calls.probes_stable
