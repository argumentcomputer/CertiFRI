import CryptixProofs.CertiAkita.QuadSecurity
import CryptixProofs.CertiAkita.QuadWidths

/-! Probes, centered coefficients and the twenty Goldilocks openings. -/

set_option pp.proofs true

/--
info: @[reducible] def Cryptix.CertiAkita.QuadColumn.Source : Type :=
Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Cryptix.CertiAkita.QuadField.K
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadColumn.Source

/--
info: def Cryptix.CertiAkita.QuadColumn.matrix : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiFRI.P3.Digest64 → (n : ℕ) → Cryptix.CertiAkita.QuadDot.Base n :=
fun X root n i j => X root ↑i ↑j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadColumn.matrix

/--
info: def Cryptix.CertiAkita.QuadColumn.decodeCell : Cryptix.CertiAkita.QuadField.K → Cryptix.CertiFRI.P3.GoldilocksField :=
fun x => ↑(ZMod.valMinAbs (4 * x)) / 4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadColumn.decodeCell

/--
info: def Cryptix.CertiAkita.QuadColumn.gold : Cryptix.CertiAkita.QuadField.K → Cryptix.CertiFRI.P3.Fp5Model :=
fun x => ↑(ZMod.valMinAbs (4 * x)) / 4
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadColumn.gold

/--
info: def Cryptix.CertiAkita.QuadColumn.sourceCell : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiFRI.P3.Digest64 →
    ℕ →
      (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) →
        Fin 20 → Cryptix.CertiAkita.LinkAxis.Row o → Cryptix.CertiAkita.QuadField.K :=
fun X root nv o c n =>
  X root (Cryptix.CertiAkita.LinkCoin.cellIndex o c n % 2 ^ (nv / 2))
    (Cryptix.CertiAkita.LinkCoin.cellIndex o c n / 2 ^ (nv / 2))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadColumn.sourceCell

/--
info: def Cryptix.CertiAkita.QuadColumn.values : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiFRI.P3.Digest64 →
    ℕ → Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Fin 20 → Cryptix.CertiFRI.P3.Fp5Model :=
fun X root nv o c =>
  ∑ n,
    Cryptix.CertiAkita.QuadColumn.gold (Cryptix.CertiAkita.QuadColumn.sourceCell X root nv o c n) *
      Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight o.zWhir ↑n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadColumn.values

/--
info: def Cryptix.CertiAkita.QuadColumn.MixerBad : Cryptix.CertiAkita.QuadColumn.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkDigest.Seed → Cryptix.CertiAkita.LinkCoin.GoldRow → Prop :=
fun X A x s v =>
  ∃ o nv,
    Cryptix.CertiAkita.LinkCoin.air? A x s = some o ∧
      Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some nv ∧
        ∃ g,
          Cryptix.CertiAkita.LinkCoin.golds v = some g ∧
            (∃ i,
                Cryptix.CertiAkita.LinkAxis.targets o i ≠
                  Cryptix.CertiAkita.QuadColumn.values X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) nv o i) ∧
              Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.LinkAxis.targets o)
                  (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis g).toModel =
                Cryptix.CertiAkita.LinkAxis.combine
                  (Cryptix.CertiAkita.QuadColumn.values X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) nv o)
                  (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis g).toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadColumn.MixerBad

/--
info: def Cryptix.CertiAkita.QuadSign.signMatrix : (Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Cryptix.CertiAkita.QuadField.K) →
  Cryptix.CertiAkita.LinkDigest.Seed →
    (nv : ℕ) →
      Cryptix.CertiAkita.QuadCube.Index nv → Cryptix.CertiAkita.QuadCube.Index nv → Cryptix.CertiAkita.QuadField.K :=
fun X s nv i j => X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) ↑i ↑j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSign.signMatrix

/--
info: def Cryptix.CertiAkita.QuadSign.SignBad : (Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Cryptix.CertiAkita.QuadField.K) →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.LinkDigest.Seed → Cryptix.CertiAkita.LinkCoin.SignRow → Prop :=
fun X A x s v =>
  ∃ o nv,
    Cryptix.CertiAkita.LinkCoin.air? A x s = some o ∧
      Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some nv ∧
        Cryptix.CertiAkita.QuadSign.SignMiss (Cryptix.CertiAkita.QuadSign.signMatrix X s nv)
          (Cryptix.CertiAkita.LinkCoin.takeSigns (2 ^ (nv / 2)) v)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSign.SignBad

/--
info: def Cryptix.CertiAkita.QuadSign.sign : Bool → Cryptix.CertiAkita.QuadField.K :=
fun b => if b = true then 1 else -1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSign.sign

/--
info: def Cryptix.CertiAkita.QuadSign.Small : Cryptix.CertiAkita.QuadField.K → Prop :=
fun x => ∃ z, z.natAbs ≤ 2 ^ 85 ∧ ↑z = x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSign.Small

/--
info: def Cryptix.CertiAkita.QuadSign.Bad : {I J : Type} → (I → J → Cryptix.CertiAkita.QuadField.K) → Prop :=
fun {I J} X => ∃ i j, ¬Cryptix.CertiAkita.QuadSign.Small (4 * X i j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSign.Bad

/--
info: def Cryptix.CertiAkita.QuadSign.probe : {I J : Type} →
  [Fintype I] →
    [Fintype J] → (I → J → Cryptix.CertiAkita.QuadField.K) → (I → Bool) → (J → Bool) → Cryptix.CertiAkita.QuadField.K :=
fun {I J} [Fintype I] [Fintype J] X a b =>
  ∑ i, ∑ j, X i j * Cryptix.CertiAkita.QuadSign.sign (a i) * Cryptix.CertiAkita.QuadSign.sign (b j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSign.probe

/--
info: def Cryptix.CertiAkita.QuadSign.actual : {I J : Type} →
  [Fintype I] →
    [Fintype J] →
      (I → J → Cryptix.CertiAkita.QuadField.K) →
        Cryptix.CertiAkita.LinkSign.Signs I J → Fin 704 → Cryptix.CertiAkita.QuadField.K :=
fun {I J} [Fintype I] [Fintype J] X d k => Cryptix.CertiAkita.QuadSign.probe X (d k).1 (d k).2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSign.actual

/--
info: def Cryptix.CertiAkita.QuadSign.Good : {I J : Type} →
  [Fintype I] → [Fintype J] → (I → J → Cryptix.CertiAkita.QuadField.K) → Cryptix.CertiAkita.LinkSign.Draw I J → Prop :=
fun {I J} [Fintype I] [Fintype J] X u => (ZMod.valMinAbs (Cryptix.CertiAkita.QuadSign.probe X u.1 u.2)).natAbs ≤ 2 ^ 83
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSign.Good

/--
info: def Cryptix.CertiAkita.QuadSign.SignMiss : {I J : Type} →
  [Fintype I] → [Fintype J] → (I → J → Cryptix.CertiAkita.QuadField.K) → Cryptix.CertiAkita.LinkSign.Signs I J → Prop :=
fun {I J} [Fintype I] [Fintype J] X d =>
  Cryptix.CertiAkita.QuadSign.Bad X ∧
    ∀ (k : Fin 704), (ZMod.valMinAbs (Cryptix.CertiAkita.QuadSign.actual X d k)).natAbs ≤ 2 ^ 83
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSign.SignMiss

/--
info: def Cryptix.CertiAkita.QuadSign.flags : Cryptix.CertiAkita.QuadWire.Channel →
  Cryptix.CertiFRI.P3.Digest64 →
    (nv : ℕ) →
      Cryptix.CertiAkita.LinkSign.Signs (Cryptix.CertiAkita.QuadCube.Index nv) (Cryptix.CertiAkita.QuadCube.Index nv) :=
fun H seed nv k =>
  (fun i => Cryptix.CertiAkita.QuadWeight.flag H seed 0 (↑i) k, fun j =>
    Cryptix.CertiAkita.QuadWeight.flag H seed 1 (↑j) k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadSign.flags

/--
info: @Cryptix.CertiAkita.QuadColumn.mixer_bad : ∀ {X : Cryptix.CertiAkita.QuadColumn.Source}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {s : Cryptix.CertiAkita.LinkDigest.Seed} {v : Cryptix.CertiAkita.LinkCoin.GoldRow}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.QuadWire.Header}
  {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some t.nv →
    Cryptix.CertiAkita.QuadKernel.axes? t o = some a →
      Cryptix.CertiAkita.LinkLift.unflatten t.moments =
          Cryptix.CertiAkita.QuadDot.moments
            (Cryptix.CertiAkita.QuadColumn.matrix X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) t.nv) a →
        Cryptix.CertiAkita.LinkCoin.air? A x s = some o →
          Cryptix.CertiAkita.LinkCoin.golds v = some t.gold →
            (∃ i,
                Cryptix.CertiAkita.LinkAxis.targets o i ≠
                  Cryptix.CertiAkita.QuadColumn.values X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) t.nv o i) →
              Cryptix.CertiAkita.QuadColumn.MixerBad X A x s v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadColumn.mixer_bad

/--
info: @Cryptix.CertiAkita.QuadColumn.combine_eq : ∀ {t : Cryptix.CertiAkita.QuadWire.Header}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {a : Cryptix.CertiAkita.LinkAxis.Axes}
  (X : Cryptix.CertiAkita.QuadColumn.Source) (root : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some t.nv →
    Cryptix.CertiAkita.QuadKernel.axes? t o = some a →
      Cryptix.CertiAkita.LinkLift.unflatten t.moments =
          Cryptix.CertiAkita.QuadDot.moments (Cryptix.CertiAkita.QuadColumn.matrix X root t.nv) a →
        Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.LinkAxis.targets o)
            (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis t.gold).toModel =
          Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.QuadColumn.values X root t.nv o)
            (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis t.gold).toModel
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadColumn.combine_eq

/--
info: Cryptix.CertiAkita.QuadColumn.decode_model : ∀ (x : Cryptix.CertiAkita.QuadField.K),
  Cryptix.CertiFRI.P3.Fp5Model.embedHom (Cryptix.CertiAkita.QuadColumn.decodeCell x) =
    Cryptix.CertiAkita.QuadColumn.gold x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadColumn.decode_model

/--
info: Cryptix.CertiAkita.QuadColumn.values_opening : ∀ (X : Cryptix.CertiAkita.QuadColumn.Source)
  (root : Cryptix.CertiFRI.P3.Digest64) (nv : ℕ) (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) (c : Fin 20),
  Cryptix.CertiAkita.QuadColumn.values X root nv o c =
    Cryptix.CertiAkita.LinkAxis.opening o
      (Cryptix.CertiAkita.QuadColumn.decodeCell ∘ Cryptix.CertiAkita.QuadColumn.sourceCell X root nv o c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadColumn.values_opening

/--
info: Cryptix.CertiAkita.QuadColumn.reduce_columns : ∀ (X : Cryptix.CertiAkita.QuadColumn.Source)
  (root : Cryptix.CertiFRI.P3.Digest64) {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {a : Cryptix.CertiAkita.LinkAxis.Axes},
  Cryptix.CertiAkita.LinkAxis.Domain t o →
    Cryptix.CertiAkita.LinkAxis.view t a.a = Cryptix.CertiAkita.LinkAxis.low t o →
      Cryptix.CertiAkita.LinkAxis.view t a.b = Cryptix.CertiAkita.LinkAxis.high t o →
        Cryptix.CertiAkita.LinkLift.reduce
            (Cryptix.CertiAkita.QuadDot.moments (Cryptix.CertiAkita.QuadColumn.matrix X root t.nv) a) =
          Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.QuadColumn.values X root t.nv o)
            (Cryptix.CertiAkita.LinkAxis.mixer t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadColumn.reduce_columns

/--
info: Cryptix.CertiAkita.QuadColumn.mixer_bad_rate : ∀ (X : Cryptix.CertiAkita.QuadColumn.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (s : Cryptix.CertiAkita.LinkDigest.Seed),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadColumn.MixerBad X A x s) (19 / 2 ^ 300)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadColumn.mixer_bad_rate

/--
info: @Cryptix.CertiAkita.QuadSign.sign_rate : ∀ {n : ℕ},
  n ≤ 65536 →
    ∀ (X : Fin n → Fin n → Cryptix.CertiAkita.QuadField.K),
      Cryptix.CertiFRI.Oracle.FractionLE
        (fun v => Cryptix.CertiAkita.QuadSign.SignMiss X (Cryptix.CertiAkita.LinkCoin.takeSigns n v)) (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.sign_rate

/--
info: Cryptix.CertiAkita.QuadSign.flag_eq : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (seed : Cryptix.CertiFRI.P3.Digest64)
  (side : Bool) (i : Fin 65536) (k : Fin 704),
  Cryptix.CertiAkita.QuadWeight.flag (Cryptix.CertiAkita.QuadPath.channel H) seed side.toNat (↑i) k =
    Cryptix.CertiAkita.LinkCoin.signAt
      (Cryptix.CertiAkita.LinkCoin.signStream.view H (Cryptix.CertiAkita.LinkDigest.toDigest seed)) side i k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.flag_eq

/--
info: Cryptix.CertiAkita.QuadSign.flags_eq : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash) (seed : Cryptix.CertiFRI.P3.Digest64)
  {nv : ℕ},
  nv = 30 ∨ nv = 32 →
    Cryptix.CertiAkita.QuadSign.flags (Cryptix.CertiAkita.QuadPath.channel H) seed nv =
      Cryptix.CertiAkita.LinkCoin.takeSigns (2 ^ (nv / 2))
        (Cryptix.CertiAkita.LinkCoin.signStream.view H (Cryptix.CertiAkita.LinkDigest.toDigest seed))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.flags_eq

/--
info: Cryptix.CertiAkita.QuadSign.flags_blake : ∀ (seed : Cryptix.CertiFRI.P3.Digest64) {nv : ℕ},
  nv = 30 ∨ nv = 32 →
    Cryptix.CertiAkita.QuadSign.flags Cryptix.CertiAkita.QuadWire.concrete seed nv =
      Cryptix.CertiAkita.LinkCoin.takeSigns (2 ^ (nv / 2))
        (Cryptix.CertiAkita.LinkCoin.signStream.view Cryptix.CertiAkita.LinkDigest.blake
          (Cryptix.CertiAkita.LinkDigest.toDigest seed))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.flags_blake

/--
info: Cryptix.CertiAkita.QuadSign.sign_bad_rate : ∀
  (X : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Cryptix.CertiAkita.QuadField.K) (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (s : Cryptix.CertiAkita.LinkDigest.Seed),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadSign.SignBad X A x s) (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.sign_bad_rate

/--
info: @Cryptix.CertiAkita.QuadSign.probes_bound : ∀ {W : Type} [inst : Fintype W]
  (X : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Cryptix.CertiAkita.QuadField.K) (A : Cryptix.CertiWHIR.WhirHashOracle)
  (x : Cryptix.CertiAkita.WideAir.Public) (pick : W → Cryptix.CertiAkita.QuadPath.Input)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.QuadSign.SignBad X A x (pick w).seed
        (Cryptix.CertiAkita.LinkCoin.signStream.view H (Cryptix.CertiAkita.QuadPath.d0 H (pick w)))) ≤
    Cryptix.CertiAkita.Qrom.Chain.price Q 2 (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.probes_bound

/--
info: @Cryptix.CertiAkita.QuadSign.sign_bad : ∀ {X : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Cryptix.CertiAkita.QuadField.K}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {s : Cryptix.CertiAkita.LinkDigest.Seed} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {seed : Cryptix.CertiFRI.P3.Digest64} {nv : ℕ} {H : Cryptix.CertiAkita.LinkPath.Hash},
  Cryptix.CertiAkita.QuadSign.SignMiss (Cryptix.CertiAkita.QuadSign.signMatrix X s nv)
      (Cryptix.CertiAkita.QuadSign.flags (Cryptix.CertiAkita.QuadPath.channel H) seed nv) →
    Cryptix.CertiAkita.LinkCoin.air? A x s = some o →
      Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some nv →
        Cryptix.CertiAkita.QuadSign.SignBad X A x s
          (Cryptix.CertiAkita.LinkCoin.signStream.view H (Cryptix.CertiAkita.LinkDigest.toDigest seed))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.sign_bad

/--
info: @Cryptix.CertiAkita.QuadSign.sign_bad_path : ∀
  {X : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Cryptix.CertiAkita.QuadField.K} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult}
  {seed : Cryptix.CertiFRI.P3.Digest64} {nv : ℕ} {H : Cryptix.CertiAkita.LinkPath.Hash}
  {p : Cryptix.CertiAkita.QuadPath.Input},
  Cryptix.CertiAkita.QuadSign.SignMiss (Cryptix.CertiAkita.QuadSign.signMatrix X p.seed nv)
      (Cryptix.CertiAkita.QuadSign.flags (Cryptix.CertiAkita.QuadPath.channel H) seed nv) →
    Cryptix.CertiAkita.LinkCoin.air? A x p.seed = some o →
      Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some nv →
        Cryptix.CertiAkita.LinkDigest.toDigest seed = Cryptix.CertiAkita.QuadPath.d0 H p →
          Cryptix.CertiAkita.QuadSign.SignBad X A x p.seed
            (Cryptix.CertiAkita.LinkCoin.signStream.view H (Cryptix.CertiAkita.QuadPath.d0 H p))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.sign_bad_path

/--
info: Cryptix.CertiAkita.QuadSign.sign_not : ∀ (b : Bool),
  (Cryptix.CertiAkita.QuadSign.sign !b) = -Cryptix.CertiAkita.QuadSign.sign b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.sign_not

/--
info: @Cryptix.CertiAkita.QuadSign.centered : ∀ {x : Cryptix.CertiAkita.QuadField.K} {z : ℤ},
  z.natAbs ≤ 2 ^ 85 → ↑z = x → ZMod.valMinAbs x = z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.centered

/--
info: Cryptix.CertiAkita.QuadSign.small_iff : ∀ (x : Cryptix.CertiAkita.QuadField.K),
  Cryptix.CertiAkita.QuadSign.Small x ↔ (ZMod.valMinAbs x).natAbs ≤ 2 ^ 85
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.small_iff

/--
info: @Cryptix.CertiAkita.QuadSign.all_centered : ∀ {I J : Type} {X : I → J → Cryptix.CertiAkita.QuadField.K},
  ¬Cryptix.CertiAkita.QuadSign.Bad X → ∀ (i : I) (j : J), (ZMod.valMinAbs (4 * X i j)).natAbs ≤ 2 ^ 85
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.all_centered

/--
info: @Cryptix.CertiAkita.QuadSign.good_iff : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.QuadField.K) (u : Cryptix.CertiAkita.LinkSign.Draw I J),
  Cryptix.CertiAkita.QuadSign.Good X u ↔ ∃ s, s.natAbs ≤ 2 ^ 83 ∧ ↑s = Cryptix.CertiAkita.QuadSign.probe X u.1 u.2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.good_iff

/--
info: @Cryptix.CertiAkita.QuadSign.alternating : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : DecidableEq I] [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.QuadField.K) (i : I) (j : J)
  (a : I → Bool) (b : J → Bool),
  Cryptix.CertiAkita.QuadSign.probe X a b -
          Cryptix.CertiAkita.QuadSign.probe X (Cryptix.CertiAkita.LinkSign.toggle i a) b -
        Cryptix.CertiAkita.QuadSign.probe X a (Cryptix.CertiAkita.LinkSign.toggle j b) +
      Cryptix.CertiAkita.QuadSign.probe X (Cryptix.CertiAkita.LinkSign.toggle i a)
        (Cryptix.CertiAkita.LinkSign.toggle j b) =
    4 * X i j * Cryptix.CertiAkita.QuadSign.sign (a i) * Cryptix.CertiAkita.QuadSign.sign (b j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.alternating

/--
info: @Cryptix.CertiAkita.QuadSign.four : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq I]
  [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.QuadField.K) (i : I) (j : J) (a : I → Bool) (b : J → Bool),
  Cryptix.CertiAkita.QuadSign.Good X (a, b) →
    Cryptix.CertiAkita.QuadSign.Good X (Cryptix.CertiAkita.LinkSign.toggle i a, b) →
      Cryptix.CertiAkita.QuadSign.Good X (a, Cryptix.CertiAkita.LinkSign.toggle j b) →
        Cryptix.CertiAkita.QuadSign.Good X
            (Cryptix.CertiAkita.LinkSign.toggle i a, Cryptix.CertiAkita.LinkSign.toggle j b) →
          Cryptix.CertiAkita.QuadSign.Small (4 * X i j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.four

/--
info: Cryptix.CertiAkita.QuadSign.map_sign : ∀ (b : Bool),
  (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (Cryptix.CertiAkita.QuadSign.sign b) =
    Cryptix.CertiAkita.QuadWeight.sign b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.map_sign

/--
info: @Cryptix.CertiAkita.QuadSign.miss_iff : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.QuadField.K) (d : Cryptix.CertiAkita.LinkSign.Signs I J),
  Cryptix.CertiAkita.QuadSign.SignMiss X d ↔
    (∃ i j, 2 ^ 85 < (ZMod.valMinAbs (4 * X i j)).natAbs) ∧
      ∀ (k : Fin 704), ∃ s, s.natAbs ≤ 2 ^ 83 ∧ ↑s = Cryptix.CertiAkita.QuadSign.actual X d k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.miss_iff

/--
info: @Cryptix.CertiAkita.QuadSign.miss_of_reports : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  {X : I → J → Cryptix.CertiAkita.QuadField.K} {d : Cryptix.CertiAkita.LinkSign.Signs I J} {v : Fin 704 → ℤ},
  Cryptix.CertiAkita.QuadSign.Bad X →
    (∀ (k : Fin 704), (v k).natAbs ≤ 2 ^ 83) →
      (∀ (k : Fin 704), ↑(v k) = Cryptix.CertiAkita.QuadSign.actual X d k) → Cryptix.CertiAkita.QuadSign.SignMiss X d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.miss_of_reports

/--
info: @Cryptix.CertiAkita.QuadSign.one_rate : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq I]
  [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.QuadField.K),
  Cryptix.CertiAkita.QuadSign.Bad X → Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadSign.Good X) (3 / 4)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.one_rate

/--
info: @Cryptix.CertiAkita.QuadSign.miss_rate : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq I]
  [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.QuadField.K),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadSign.SignMiss X) (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.miss_rate

/--
info: @Cryptix.CertiAkita.QuadSign.reported_rate : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : DecidableEq I] [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.QuadField.K)
  (report : Cryptix.CertiAkita.LinkSign.Signs I J → Fin 704 → ℤ),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun d =>
      Cryptix.CertiAkita.QuadSign.Bad X ∧
        (∀ (k : Fin 704), (report d k).natAbs ≤ 2 ^ 83) ∧
          ∀ (k : Fin 704), ↑(report d k) = Cryptix.CertiAkita.QuadSign.actual X d k)
    (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.reported_rate

/--
info: @Cryptix.CertiAkita.QuadSign.sign_receipt : ∀
  {X : Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Cryptix.CertiAkita.QuadField.K} {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.QuadWire.Header}
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx o.root0 air wire t),
  Cryptix.CertiAkita.LinkCoin.air? A x h.startKey = some o →
    Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some nv →
      Cryptix.CertiAkita.QuadSign.SignMiss (fun i j => X o.root0 ↑i ↑j)
          (Cryptix.CertiAkita.QuadSign.flags (Cryptix.CertiAkita.QuadPath.channel H) t.seed t.nv) →
        Cryptix.CertiAkita.QuadSign.SignBad X A x h.startKey
          (Cryptix.CertiAkita.LinkCoin.signStream.view H (Cryptix.CertiAkita.LinkDigest.toDigest t.seed))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.sign_receipt

/--
info: @Cryptix.CertiAkita.QuadSign.moments_bound : ∀ {nv : ℕ},
  nv = 30 ∨ nv = 32 →
    ∀ (M : Cryptix.CertiAkita.QuadDot.Base nv) (a : Cryptix.CertiAkita.LinkAxis.Axes),
      ¬Cryptix.CertiAkita.QuadSign.Bad M → Cryptix.CertiAkita.LinkLift.Bounded (Cryptix.CertiAkita.QuadDot.moments M a)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadSign.moments_bound

/--
info: 'Cryptix.CertiAkita.QuadColumn.mixer_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadColumn.mixer_bad

/--
info: 'Cryptix.CertiAkita.QuadColumn.combine_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadColumn.combine_eq

/--
info: 'Cryptix.CertiAkita.QuadColumn.decode_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadColumn.decode_model

/--
info: 'Cryptix.CertiAkita.QuadColumn.values_opening' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadColumn.values_opening

/--
info: 'Cryptix.CertiAkita.QuadColumn.reduce_columns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadColumn.reduce_columns

/--
info: 'Cryptix.CertiAkita.QuadColumn.mixer_bad_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadColumn.mixer_bad_rate

/--
info: 'Cryptix.CertiAkita.QuadSign.sign_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.sign_rate

/--
info: 'Cryptix.CertiAkita.QuadSign.flag_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.flag_eq

/--
info: 'Cryptix.CertiAkita.QuadSign.flags_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.flags_eq

/--
info: 'Cryptix.CertiAkita.QuadSign.flags_blake' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.flags_blake

/--
info: 'Cryptix.CertiAkita.QuadSign.sign_bad_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.sign_bad_rate

/--
info: 'Cryptix.CertiAkita.QuadSign.probes_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.probes_bound

/--
info: 'Cryptix.CertiAkita.QuadSign.sign_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.sign_bad

/--
info: 'Cryptix.CertiAkita.QuadSign.sign_bad_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.sign_bad_path

/--
info: 'Cryptix.CertiAkita.QuadSign.sign_not' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.sign_not

/--
info: 'Cryptix.CertiAkita.QuadSign.centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.centered

/--
info: 'Cryptix.CertiAkita.QuadSign.small_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.small_iff

/--
info: 'Cryptix.CertiAkita.QuadSign.all_centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.all_centered

/--
info: 'Cryptix.CertiAkita.QuadSign.good_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.good_iff

/--
info: 'Cryptix.CertiAkita.QuadSign.alternating' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.alternating

/--
info: 'Cryptix.CertiAkita.QuadSign.four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.four

/--
info: 'Cryptix.CertiAkita.QuadSign.map_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.map_sign

/--
info: 'Cryptix.CertiAkita.QuadSign.miss_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.miss_iff

/--
info: 'Cryptix.CertiAkita.QuadSign.miss_of_reports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.miss_of_reports

/--
info: 'Cryptix.CertiAkita.QuadSign.one_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.one_rate

/--
info: 'Cryptix.CertiAkita.QuadSign.miss_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.miss_rate

/--
info: 'Cryptix.CertiAkita.QuadSign.reported_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.reported_rate

/--
info: 'Cryptix.CertiAkita.QuadSign.sign_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.sign_receipt

/--
info: 'Cryptix.CertiAkita.QuadSign.moments_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadSign.moments_bound
