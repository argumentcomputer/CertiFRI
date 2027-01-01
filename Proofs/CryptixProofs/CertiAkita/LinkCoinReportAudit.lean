import CryptixProofs.CertiAkita.LinkResult
import CryptixProofs.CertiAkita.LinkCoin

/-! Report reconstruction and challenge probabilities after the report digest. -/

set_option pp.proofs true
attribute [local irreducible] Cryptix.CertiAkita.LinkPath.cost Cryptix.CertiAkita.LinkCoin.cost

/--
info: def Cryptix.CertiAkita.LinkCoin.before? : (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.GoldRow) →
  ℕ →
    Cryptix.CertiAkita.LinkDigest.Seed →
      Cryptix.CertiAkita.LinkDigest.Bind → Option Cryptix.CertiAkita.LinkWire.Transcript :=
fun G nv s b =>
  have wire := Cryptix.CertiAkita.LinkHeader.header s b;
  have seed := Cryptix.CertiBlake2b.P3Bridge.toP3Digest b.seed;
  do
  let gold ← Cryptix.CertiAkita.LinkCoin.golds (G b.seed)
  let reports ←
    List.mapM (Cryptix.CertiAkita.LinkWire.report? wire) (List.range Cryptix.CertiAkita.LinkWire.reportCount)
  let moments ←
    List.mapM (Cryptix.CertiAkita.LinkWire.moment? wire)
        (List.range (Cryptix.CertiAkita.LinkWire.componentCount * Cryptix.CertiAkita.LinkWire.momentCount))
  pure
      { nv := nv, nonce := ↑s.nonce, reports := reports.toArray, moments := moments.toArray, seed := seed, gold := gold,
        state0 := seed, r := 0, s := 0, w := 0, bodies := #[], point := #[], finalState := seed, session := seed }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.before?

/--
info: def Cryptix.CertiAkita.LinkCoin.erase : Cryptix.CertiAkita.LinkWire.Transcript →
  Cryptix.CertiAkita.LinkWire.Transcript :=
fun t =>
  have __src := Cryptix.CertiAkita.LinkHeader.truncate t;
  { nv := __src.nv, nonce := __src.nonce, reports := __src.reports, moments := __src.moments, seed := __src.seed,
    gold := __src.gold, state0 := t.seed, r := 0, s := 0, w := 0, bodies := __src.bodies, point := __src.point,
    finalState := t.seed, session := t.seed }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.erase

/--
info: def Cryptix.CertiAkita.LinkCoin.PostError : {I J : Type} →
  [Fintype I] →
    [Fintype J] →
      (I → J → Cryptix.CertiAkita.LinkSign.K) →
        Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K →
          Cryptix.CertiAkita.LinkSign.Signs I J → Cryptix.CertiAkita.LinkCoin.PostRow → Prop :=
fun {I J} [Fintype I] [Fintype J] X c signs v =>
  ∃ r s w,
    Cryptix.CertiAkita.LinkCoin.post v 0 = some r ∧
      Cryptix.CertiAkita.LinkCoin.post v 1 = some s ∧
        Cryptix.CertiAkita.LinkCoin.post v 2 = some w ∧
          Cryptix.CertiAkita.LinkCombined.Test X c
              ((signs, Cryptix.CertiAkita.Fp128.Ext.scalar r, Cryptix.CertiAkita.Fp128.Ext.scalar s),
                Cryptix.CertiAkita.Fp128.Ext.scalar w) ∧
            Cryptix.CertiAkita.LinkCombined.Invalid X c
              (signs, Cryptix.CertiAkita.Fp128.Ext.scalar r, Cryptix.CertiAkita.Fp128.Ext.scalar s)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.PostError

/--
info: def Cryptix.CertiAkita.LinkCoin.MomentFault : {I J : Type} →
  [Fintype I] →
    [Fintype J] →
      (I → J → Cryptix.CertiAkita.LinkSign.K) →
        Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K →
          Cryptix.CertiAkita.LinkSign.Signs I J →
            Cryptix.CertiAkita.LinkSign.K → Cryptix.CertiAkita.LinkSign.K → Prop :=
fun {I J} [Fintype I] [Fintype J] X c signs r s => Cryptix.CertiAkita.LinkCombined.MomentMiss X c (signs, r, s)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.MomentFault

/--
info: def Cryptix.CertiAkita.LinkCoin.BatchFault : {I J : Type} →
  [Fintype I] →
    [Fintype J] →
      (I → J → Cryptix.CertiAkita.LinkSign.K) →
        Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K →
          Cryptix.CertiAkita.LinkSign.Signs I J →
            Cryptix.CertiAkita.LinkSign.K → Cryptix.CertiAkita.LinkSign.K → Cryptix.CertiAkita.LinkSign.K → Prop :=
fun {I J} [Fintype I] [Fintype J] X c signs r s w =>
  Cryptix.CertiAkita.LinkSign.Wrong X signs (c.reports (signs, r, s)) ∧
    Cryptix.CertiAkita.LinkCombined.Equality (RingHom.id Cryptix.CertiAkita.LinkSign.K) X c (signs, r, s) w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.BatchFault

/--
info: def Cryptix.CertiAkita.LinkCoin.Seen : (Cryptix.CertiAkita.LinkSign.K → Prop) →
  Cryptix.CertiAkita.LinkDigest.Row → Prop :=
fun P v => ∃ r, Cryptix.CertiAkita.LinkDigest.read v = some r ∧ P (Cryptix.CertiAkita.Fp128.Ext.scalar r)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.Seen

/--
info: def Cryptix.CertiAkita.LinkCoin.SeenTwo : (Cryptix.CertiAkita.LinkSign.K → Cryptix.CertiAkita.LinkSign.K → Prop) →
  Cryptix.CertiAkita.LinkDigest.Row × Cryptix.CertiAkita.LinkDigest.Row → Prop :=
fun P v =>
  ∃ r s,
    Cryptix.CertiAkita.LinkDigest.read v.1 = some r ∧
      Cryptix.CertiAkita.LinkDigest.read v.2 = some s ∧
        P (Cryptix.CertiAkita.Fp128.Ext.scalar r) (Cryptix.CertiAkita.Fp128.Ext.scalar s)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.SeenTwo

/--
info: def Cryptix.CertiAkita.LinkCoin.SeenThree : (Cryptix.CertiAkita.LinkSign.K →
    Cryptix.CertiAkita.LinkSign.K → Cryptix.CertiAkita.LinkSign.K → Prop) →
  (Cryptix.CertiAkita.LinkDigest.Row × Cryptix.CertiAkita.LinkDigest.Row) × Cryptix.CertiAkita.LinkDigest.Row → Prop :=
fun P v =>
  ∃ r s w,
    Cryptix.CertiAkita.LinkDigest.read v.1.1 = some r ∧
      Cryptix.CertiAkita.LinkDigest.read v.1.2 = some s ∧
        Cryptix.CertiAkita.LinkDigest.read v.2 = some w ∧
          P (Cryptix.CertiAkita.Fp128.Ext.scalar r) (Cryptix.CertiAkita.Fp128.Ext.scalar s)
            (Cryptix.CertiAkita.Fp128.Ext.scalar w)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.SeenThree

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCoin.PostRow : Type :=
Cryptix.CertiAkita.Qrom.Chain.Row 47
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.PostRow

/--
info: def Cryptix.CertiAkita.LinkCoin.postIndex : Fin 3 → Fin 16 → Fin 48 :=
fun j i => ⟨↑j * 16 + ↑i, Cryptix.CertiAkita.LinkCoin.postIndex._proof_2 j i⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.postIndex

/--
info: def Cryptix.CertiAkita.LinkCoin.window : Cryptix.CertiAkita.LinkCoin.PostRow →
  Fin 3 → Cryptix.CertiAkita.LinkDigest.Row :=
fun v j i => v (Cryptix.CertiAkita.LinkCoin.postIndex j i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.window

/--
info: def Cryptix.CertiAkita.LinkCoin.post : Cryptix.CertiAkita.LinkCoin.PostRow →
  Fin 3 → Option Cryptix.CertiAkita.Fp128.F :=
fun v j => Cryptix.CertiAkita.LinkDigest.read (Cryptix.CertiAkita.LinkCoin.window v j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.post

/--
info: def Cryptix.CertiAkita.LinkCoin.splitPost : Cryptix.CertiAkita.LinkCoin.PostRow →
  (Cryptix.CertiAkita.LinkDigest.Row × Cryptix.CertiAkita.LinkDigest.Row) × Cryptix.CertiAkita.LinkDigest.Row :=
fun v =>
  ((Cryptix.CertiAkita.LinkCoin.window v 0, Cryptix.CertiAkita.LinkCoin.window v 1),
    Cryptix.CertiAkita.LinkCoin.window v 2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.splitPost

/--
info: def Cryptix.CertiAkita.LinkCoin.mergePost : (Cryptix.CertiAkita.LinkDigest.Row × Cryptix.CertiAkita.LinkDigest.Row) ×
    Cryptix.CertiAkita.LinkDigest.Row →
  Cryptix.CertiAkita.LinkCoin.PostRow :=
fun u i =>
  if a : ↑i < 16 then u.1.1 ⟨↑i, a⟩
  else
    if b : ↑i < 32 then u.1.2 ⟨↑i - 16, Cryptix.CertiAkita.LinkCoin.mergePost._proof_3 i a b⟩
    else u.2 ⟨↑i - 32, Cryptix.CertiAkita.LinkCoin.mergePost._proof_4 i a b⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.mergePost

/--
info: def Cryptix.CertiAkita.LinkCoin.splitEquiv : Cryptix.CertiAkita.LinkCoin.PostRow ≃
  (Cryptix.CertiAkita.LinkDigest.Row × Cryptix.CertiAkita.LinkDigest.Row) × Cryptix.CertiAkita.LinkDigest.Row :=
{ toFun := Cryptix.CertiAkita.LinkCoin.splitPost, invFun := Cryptix.CertiAkita.LinkCoin.mergePost,
  left_inv := Cryptix.CertiAkita.LinkCoin.merge_split, right_inv := Cryptix.CertiAkita.LinkCoin.split_merge }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.splitEquiv

/--
info: def Cryptix.CertiAkita.LinkCoin.After : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.GoldRow) →
        (Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.SignRow) →
          Cryptix.CertiAkita.LinkDigest.Seed →
            Cryptix.CertiAkita.LinkDigest.Bind → Cryptix.CertiAkita.LinkCoin.PostRow → Prop :=
fun X A x G S s b v =>
  ∃ o nv t a,
    Cryptix.CertiAkita.LinkCoin.air? A x s = some o ∧
      Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some nv ∧
        Cryptix.CertiAkita.LinkCoin.before? G nv s b = some t ∧
          Cryptix.CertiAkita.LinkAxis.axes? t o = some a ∧
            ¬Cryptix.CertiAkita.LinkCombined.SignMiss
                  (Cryptix.CertiAkita.LinkPath.matrix X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) t)
                  (Cryptix.CertiAkita.LinkCoin.probes S t) ∧
              Cryptix.CertiAkita.LinkCoin.PostError
                (Cryptix.CertiAkita.LinkPath.matrix X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) t)
                (Cryptix.CertiAkita.LinkPath.observed t a (Cryptix.CertiAkita.LinkAxis.mixer t))
                (Cryptix.CertiAkita.LinkCoin.probes S t) v
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.After

/--
info: Cryptix.CertiAkita.LinkCoin.erase_axes : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult),
  Cryptix.CertiAkita.LinkAxis.axes? (Cryptix.CertiAkita.LinkCoin.erase t) o = Cryptix.CertiAkita.LinkAxis.axes? t o
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.erase_axes

/--
info: @Cryptix.CertiAkita.LinkCoin.before_parsed : ∀ {H : Cryptix.CertiAkita.LinkDigest.Full} {nv : ℕ}
  {ctx air wire : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {coins : Cryptix.CertiAkita.LinkGame.Fields} {G : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.GoldRow}
  (h : Cryptix.CertiAkita.LinkGame.Receipt H nv ctx root air wire t coins),
  Cryptix.CertiAkita.LinkCoin.golds (G (Cryptix.CertiAkita.LinkDigest.toDigest t.seed)) = some t.gold →
    Cryptix.CertiAkita.LinkCoin.before? G nv
        { ctx := ctx, root := Cryptix.CertiAkita.LinkDigest.toDigest root, air := air, nonce := ⟨t.nonce, h.work⟩,
          ctxSize := h.ctxSize, airBound := h.airBound }
        { seed := Cryptix.CertiAkita.LinkDigest.toDigest t.seed,
          reports := wire.extract 4 Cryptix.CertiAkita.LinkWire.roundsStart, size := h.bindSize } =
      some (Cryptix.CertiAkita.LinkCoin.erase t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.before_parsed

/--
info: @Cryptix.CertiAkita.LinkCoin.post_split : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K)
  (signs : Cryptix.CertiAkita.LinkSign.Signs I J),
  ¬Cryptix.CertiAkita.LinkCombined.SignMiss X signs →
    ∀ (v : Cryptix.CertiAkita.LinkCoin.PostRow),
      Cryptix.CertiAkita.LinkCoin.PostError X c signs v →
        Cryptix.CertiAkita.LinkCoin.SeenTwo (Cryptix.CertiAkita.LinkCoin.MomentFault X c signs)
            (Cryptix.CertiAkita.LinkCoin.splitPost v).1 ∨
          Cryptix.CertiAkita.LinkCoin.SeenThree (Cryptix.CertiAkita.LinkCoin.BatchFault X c signs)
            (Cryptix.CertiAkita.LinkCoin.splitPost v)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.post_split

/--
info: @Cryptix.CertiAkita.LinkCoin.post_rate : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K)
  (signs : Cryptix.CertiAkita.LinkSign.Signs I J),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    ¬Cryptix.CertiAkita.LinkCombined.SignMiss X signs →
      Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCoin.PostError X c signs) (16 * 834 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.post_rate

/--
info: @Cryptix.CertiAkita.LinkCoin.post_error_concrete : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  {X : I → J → Cryptix.CertiAkita.LinkSign.K}
  {c : Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K}
  {signs : Cryptix.CertiAkita.LinkSign.Signs I J} (v : Cryptix.CertiAkita.LinkCoin.PostRow)
  (d : Cryptix.CertiFRI.P3.Digest64) (r s w : Cryptix.CertiAkita.Fp128.F),
  (∀ (j : Fin 3) (i : Fin 16),
      v (Cryptix.CertiAkita.LinkCoin.postIndex j i) =
        Cryptix.CertiAkita.LinkDigest.toDigest
          (Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LDraw01"
            [d.toBytes, Cryptix.CertiAkita.Fp128.le 4 ↑j, Cryptix.CertiAkita.Fp128.le 4 ↑i])) →
    Cryptix.CertiAkita.LinkWire.draw? d 0 = some r →
      Cryptix.CertiAkita.LinkWire.draw? d 1 = some s →
        Cryptix.CertiAkita.LinkWire.draw? d 2 = some w →
          Cryptix.CertiAkita.LinkCombined.Test X c
              ((signs, Cryptix.CertiAkita.Fp128.Ext.scalar r, Cryptix.CertiAkita.Fp128.Ext.scalar s),
                Cryptix.CertiAkita.Fp128.Ext.scalar w) →
            Cryptix.CertiAkita.LinkCombined.Invalid X c
                (signs, Cryptix.CertiAkita.Fp128.Ext.scalar r, Cryptix.CertiAkita.Fp128.Ext.scalar s) →
              Cryptix.CertiAkita.LinkCoin.PostError X c signs v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.post_error_concrete

/--
info: @Cryptix.CertiAkita.LinkCoin.moment_stream_rate : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K)
  (signs : Cryptix.CertiAkita.LinkSign.Signs I J),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    Cryptix.CertiFRI.Oracle.FractionLE
      (Cryptix.CertiAkita.LinkCoin.SeenTwo (Cryptix.CertiAkita.LinkCoin.MomentFault X c signs)) (16 * 130 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.moment_stream_rate

/--
info: @Cryptix.CertiAkita.LinkCoin.batch_stream_rate : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K)
  (signs : Cryptix.CertiAkita.LinkSign.Signs I J),
  Cryptix.CertiFRI.Oracle.FractionLE
    (Cryptix.CertiAkita.LinkCoin.SeenThree (Cryptix.CertiAkita.LinkCoin.BatchFault X c signs)) (16 * 704 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.batch_stream_rate

/--
info: Cryptix.CertiAkita.LinkCoin.seen_rate : ∀ (P : Cryptix.CertiAkita.LinkSign.K → Prop) (n : ℕ),
  Cryptix.CertiFRI.Oracle.FractionLE P (↑n / ↑(Fintype.card Cryptix.CertiAkita.LinkSign.K)) →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCoin.Seen P) (16 * ↑n / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.seen_rate

/--
info: Cryptix.CertiAkita.LinkCoin.seen_pair : ∀ (P : Cryptix.CertiAkita.LinkSign.K → Cryptix.CertiAkita.LinkSign.K → Prop)
  (E : Cryptix.CertiAkita.LinkSign.K → Prop) (n m : ℕ),
  Cryptix.CertiFRI.Oracle.FractionLE E (↑n / ↑(Fintype.card Cryptix.CertiAkita.LinkSign.K)) →
    (∀ (r : Cryptix.CertiAkita.LinkSign.K),
        ¬E r → Cryptix.CertiFRI.Oracle.FractionLE (P r) (↑m / ↑(Fintype.card Cryptix.CertiAkita.LinkSign.K))) →
      Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCoin.SeenTwo P) (16 * ↑n / 2 ^ 128 + 16 * ↑m / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.seen_pair

/--
info: Cryptix.CertiAkita.LinkCoin.seen_last : ∀
  (P : Cryptix.CertiAkita.LinkSign.K → Cryptix.CertiAkita.LinkSign.K → Cryptix.CertiAkita.LinkSign.K → Prop) (n : ℕ),
  (∀ (r s : Cryptix.CertiAkita.LinkSign.K),
      Cryptix.CertiFRI.Oracle.FractionLE (P r s) (↑n / ↑(Fintype.card Cryptix.CertiAkita.LinkSign.K))) →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCoin.SeenThree P) (16 * ↑n / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.seen_last

/--
info: Cryptix.CertiAkita.LinkCoin.merge_split : ∀ (v : Cryptix.CertiAkita.LinkCoin.PostRow),
  Cryptix.CertiAkita.LinkCoin.mergePost (Cryptix.CertiAkita.LinkCoin.splitPost v) = v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.merge_split

/--
info: Cryptix.CertiAkita.LinkCoin.split_merge : ∀
  (u : (Cryptix.CertiAkita.LinkDigest.Row × Cryptix.CertiAkita.LinkDigest.Row) × Cryptix.CertiAkita.LinkDigest.Row),
  Cryptix.CertiAkita.LinkCoin.splitPost (Cryptix.CertiAkita.LinkCoin.mergePost u) = u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.split_merge

/--
info: Cryptix.CertiAkita.LinkCoin.post_concrete : ∀ (v : Cryptix.CertiAkita.LinkCoin.PostRow)
  (d : Cryptix.CertiFRI.P3.Digest64) (j : Fin 3),
  (∀ (i : Fin 16),
      v (Cryptix.CertiAkita.LinkCoin.postIndex j i) =
        Cryptix.CertiAkita.LinkDigest.toDigest
          (Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LDraw01"
            [d.toBytes, Cryptix.CertiAkita.Fp128.le 4 ↑j, Cryptix.CertiAkita.Fp128.le 4 ↑i])) →
    Cryptix.CertiAkita.LinkCoin.post v j = Cryptix.CertiAkita.LinkWire.draw? d ↑j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.post_concrete

/--
info: Cryptix.CertiAkita.LinkCoin.after_rate : ∀ (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (G : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.GoldRow)
  (S : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.SignRow) (s : Cryptix.CertiAkita.LinkDigest.Seed)
  (b : Cryptix.CertiAkita.LinkDigest.Bind),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCoin.After X A x G S s b) (16 * 834 / 2 ^ 128)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.after_rate

/--
info: @Cryptix.CertiAkita.LinkCoin.after_hit : ∀ {X : Cryptix.CertiAkita.LinkPath.Source}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {G : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.GoldRow}
  {S : Cryptix.CertiBlake2b.Digest64 → Cryptix.CertiAkita.LinkCoin.SignRow} {s : Cryptix.CertiAkita.LinkDigest.Seed}
  {b : Cryptix.CertiAkita.LinkDigest.Bind} {v : Cryptix.CertiAkita.LinkCoin.PostRow}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {nv : ℕ} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkCoin.air? A x s = some o →
    Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some nv →
      Cryptix.CertiAkita.LinkCoin.before? G nv s b = some (Cryptix.CertiAkita.LinkCoin.erase t) →
        Cryptix.CertiAkita.LinkAxis.axes? t o = some a →
          ¬Cryptix.CertiAkita.LinkCombined.SignMiss
                (Cryptix.CertiAkita.LinkPath.matrix X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) t)
                (Cryptix.CertiAkita.LinkCoin.probes S t) →
            Cryptix.CertiAkita.LinkCoin.PostError
                (Cryptix.CertiAkita.LinkPath.matrix X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) t)
                (Cryptix.CertiAkita.LinkPath.observed t a (Cryptix.CertiAkita.LinkAxis.mixer t))
                (Cryptix.CertiAkita.LinkCoin.probes S t) v →
              Cryptix.CertiAkita.LinkCoin.After X A x G S s b v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.after_hit

/--
info: 'Cryptix.CertiAkita.LinkCoin.erase_axes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.erase_axes

/--
info: 'Cryptix.CertiAkita.LinkCoin.before_parsed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.before_parsed

/--
info: 'Cryptix.CertiAkita.LinkCoin.post_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.post_split

/--
info: 'Cryptix.CertiAkita.LinkCoin.post_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.post_rate

/--
info: 'Cryptix.CertiAkita.LinkCoin.post_error_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.post_error_concrete

/--
info: 'Cryptix.CertiAkita.LinkCoin.moment_stream_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.moment_stream_rate

/--
info: 'Cryptix.CertiAkita.LinkCoin.batch_stream_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.batch_stream_rate

/--
info: 'Cryptix.CertiAkita.LinkCoin.seen_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.seen_rate

/--
info: 'Cryptix.CertiAkita.LinkCoin.seen_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.seen_pair

/--
info: 'Cryptix.CertiAkita.LinkCoin.seen_last' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.seen_last

/--
info: 'Cryptix.CertiAkita.LinkCoin.merge_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.merge_split

/--
info: 'Cryptix.CertiAkita.LinkCoin.split_merge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.split_merge

/--
info: 'Cryptix.CertiAkita.LinkCoin.post_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.post_concrete

/--
info: 'Cryptix.CertiAkita.LinkCoin.after_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.after_rate

/--
info: 'Cryptix.CertiAkita.LinkCoin.after_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.after_hit
