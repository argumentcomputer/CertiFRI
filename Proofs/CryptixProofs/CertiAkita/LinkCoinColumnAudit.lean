import CryptixProofs.CertiAkita.LinkResult
import CryptixProofs.CertiAkita.LinkCoin

/-! Quintic column draws and exact field interpretation. -/

set_option pp.proofs true
attribute [local irreducible] Cryptix.CertiAkita.LinkPath.cost Cryptix.CertiAkita.LinkCoin.cost

/--
info: def Cryptix.CertiAkita.LinkCoin.cellIndex : (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) →
  Fin 20 → Cryptix.CertiAkita.LinkAxis.Row o → ℕ :=
fun o c n => ↑n + 2 ^ o.zWhir.size * ↑c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.cellIndex

/--
info: def Cryptix.CertiAkita.LinkCoin.sourceCell : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiFRI.P3.Digest64 →
    ℕ →
      (o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult) →
        Fin 20 → Cryptix.CertiAkita.LinkAxis.Row o → Cryptix.CertiAkita.BookSum.K :=
fun X root nv o c n =>
  X root (Cryptix.CertiAkita.LinkCoin.cellIndex o c n % 2 ^ (nv / 2))
    (Cryptix.CertiAkita.LinkCoin.cellIndex o c n / 2 ^ (nv / 2))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.sourceCell

/--
info: def Cryptix.CertiAkita.LinkCoin.values : Cryptix.CertiAkita.LinkPath.Source →
  Cryptix.CertiFRI.P3.Digest64 →
    ℕ → Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult → Fin 20 → Cryptix.CertiFRI.P3.Fp5Model :=
fun X root nv o c =>
  ∑ n,
    Cryptix.CertiAkita.LinkLift.gold (Cryptix.CertiAkita.LinkCoin.sourceCell X root nv o c n) *
      Cryptix.CertiWHIR.Exec.Hop4AirSound.eqPointBitWeight o.zWhir ↑n
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.values

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCoin.GoldRow : Type :=
Cryptix.CertiAkita.Qrom.Chain.Row 79
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.GoldRow

/--
info: def Cryptix.CertiAkita.LinkCoin.goldIndex : Fin 5 → Fin 16 → Fin 80 :=
fun i k => ⟨16 * ↑i + ↑k, Cryptix.CertiAkita.LinkCoin.goldIndex._proof_2 i k⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.goldIndex

/--
info: def Cryptix.CertiAkita.LinkCoin.goldTrial : Cryptix.CertiAkita.LinkCoin.GoldRow →
  Fin 5 → ℕ → Option Cryptix.CertiFRI.P3.Goldilocks :=
fun v i k =>
  if h : k < 16 then Cryptix.CertiFRI.P3.Goldilocks.ofCanonical? (v (Cryptix.CertiAkita.LinkCoin.goldIndex i ⟨k, h⟩)).w0
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.goldTrial

/--
info: def Cryptix.CertiAkita.LinkCoin.gold : Cryptix.CertiAkita.LinkCoin.GoldRow →
  Fin 5 → Option Cryptix.CertiFRI.P3.Goldilocks :=
fun v i => List.findSome? (Cryptix.CertiAkita.LinkCoin.goldTrial v i) (List.range 16)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.gold

/--
info: def Cryptix.CertiAkita.LinkCoin.golds : Cryptix.CertiAkita.LinkCoin.GoldRow →
  Option (Array Cryptix.CertiFRI.P3.Goldilocks) :=
fun v => Option.map List.toArray (List.mapM (Cryptix.CertiAkita.LinkCoin.gold v) (List.finRange 5))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.golds

/--
info: def Cryptix.CertiAkita.LinkCoin.MatchesGold : Cryptix.CertiAkita.LinkCoin.GoldRow →
  Cryptix.CertiFRI.P3.Digest64 → Prop :=
fun v seed =>
  ∀ (i : Fin 5) (k : Fin 16),
    v (Cryptix.CertiAkita.LinkCoin.goldIndex i k) =
      Cryptix.CertiAkita.LinkDigest.toDigest
        (Cryptix.CertiAkita.WideAir.hashParts "IX.Akita.LGold01"
          [seed.toBytes, Cryptix.CertiAkita.Fp128.le 4 ↑i, Cryptix.CertiAkita.Fp128.le 4 ↑k])
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.MatchesGold

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCoin.GoldChoice : Type :=
Fin 5 → Fin 16
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.GoldChoice

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCoin.GoldWords : Type :=
Fin 5 → Fin (2 ^ 64)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.GoldWords

/--
info: def Cryptix.CertiAkita.LinkCoin.goldWords : Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiAkita.LinkCoin.GoldWords :=
fun z i => ⟨ZMod.val (Cryptix.CertiAkita.LinkLift.component z i), Cryptix.CertiAkita.LinkCoin.goldWords._proof_1 z i⟩
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.goldWords

/--
info: def Cryptix.CertiAkita.LinkCoin.pickedWords : Cryptix.CertiAkita.LinkCoin.GoldChoice →
  Cryptix.CertiAkita.LinkCoin.GoldRow → Cryptix.CertiAkita.LinkCoin.GoldWords :=
fun p v i => (v (Cryptix.CertiAkita.LinkCoin.goldIndex i (p i))).w0.toFin
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.pickedWords

/--
info: def Cryptix.CertiAkita.LinkCoin.air? : Cryptix.CertiWHIR.WhirHashOracle →
  Cryptix.CertiAkita.WideAir.Public →
    Cryptix.CertiAkita.LinkDigest.Seed → Option Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult :=
fun A x s =>
  Cryptix.CertiAkita.WideAir.requestWith A x (s.ctx.extract 16 280) (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root)
    s.air
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.air?

/--
info: def Cryptix.CertiAkita.LinkCoin.MixerBad : Cryptix.CertiAkita.LinkPath.Source →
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
                  Cryptix.CertiAkita.LinkCoin.values X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) nv o i) ∧
              Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.LinkAxis.targets o)
                  (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis g).toModel =
                Cryptix.CertiAkita.LinkAxis.combine
                  (Cryptix.CertiAkita.LinkCoin.values X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) nv o)
                  (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis g).toModel
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCoin.MixerBad

/--
info: @Cryptix.CertiAkita.LinkCoin.cell_indices : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o) (c : Fin 20)
  (n : Cryptix.CertiAkita.LinkAxis.Row o),
  Cryptix.CertiAkita.LinkCoin.cellIndex o c n % 2 ^ (t.nv / 2) = ↑(Cryptix.CertiAkita.LinkAxis.address h c n).1 ∧
    Cryptix.CertiAkita.LinkCoin.cellIndex o c n / 2 ^ (t.nv / 2) = ↑(Cryptix.CertiAkita.LinkAxis.address h c n).2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.cell_indices

/--
info: @Cryptix.CertiAkita.LinkCoin.cell_bound : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
  Cryptix.CertiAkita.LinkAxis.Domain t o →
    ∀ (c : Fin 20) (n : Cryptix.CertiAkita.LinkAxis.Row o), Cryptix.CertiAkita.LinkCoin.cellIndex o c n < 2 ^ t.nv
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.cell_bound

/--
info: @Cryptix.CertiAkita.LinkCoin.sourceCell_eq : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (X : Cryptix.CertiAkita.LinkPath.Source)
  (root : Cryptix.CertiFRI.P3.Digest64) (h : Cryptix.CertiAkita.LinkAxis.Domain t o) (c : Fin 20)
  (n : Cryptix.CertiAkita.LinkAxis.Row o),
  Cryptix.CertiAkita.LinkCoin.sourceCell X root t.nv o c n =
    Cryptix.CertiAkita.LinkAxis.column h (Cryptix.CertiAkita.LinkPath.matrix X root t) c n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.sourceCell_eq

/--
info: @Cryptix.CertiAkita.LinkCoin.values_eq : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (X : Cryptix.CertiAkita.LinkPath.Source)
  (root : Cryptix.CertiFRI.P3.Digest64) (h : Cryptix.CertiAkita.LinkAxis.Domain t o),
  Cryptix.CertiAkita.LinkCoin.values X root t.nv o =
    Cryptix.CertiAkita.LinkAxis.columnValue h (Cryptix.CertiAkita.LinkPath.matrix X root t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.values_eq

/--
info: @Cryptix.CertiAkita.LinkCoin.values_fixed : ∀ {t t' : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (X : Cryptix.CertiAkita.LinkPath.Source)
  (root : Cryptix.CertiFRI.P3.Digest64) (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (h' : Cryptix.CertiAkita.LinkAxis.Domain t' o),
  t.nv = t'.nv →
    Cryptix.CertiAkita.LinkAxis.columnValue h (Cryptix.CertiAkita.LinkPath.matrix X root t) =
      Cryptix.CertiAkita.LinkAxis.columnValue h' (Cryptix.CertiAkita.LinkPath.matrix X root t')
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.values_fixed

/--
info: Cryptix.CertiAkita.LinkCoin.picked_rate : ∀ (p : Cryptix.CertiAkita.LinkCoin.GoldChoice)
  (z : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun v => Cryptix.CertiAkita.LinkCoin.pickedWords p v = Cryptix.CertiAkita.LinkCoin.goldWords z) (1 / 2 ^ 320)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.picked_rate

/--
info: Cryptix.CertiAkita.LinkCoin.gold_rate : ∀ (z : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun v =>
      ∃ g, Cryptix.CertiAkita.LinkCoin.golds v = some g ∧ (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis g).toModel = z)
    (1 / 2 ^ 300)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.gold_rate

/--
info: @Cryptix.CertiAkita.LinkCoin.gold_transfer : ∀ {P : Cryptix.CertiFRI.P3.Fp5Model → Prop} {n : ℝ},
  Cryptix.CertiFRI.Oracle.FractionLE P (n / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model)) →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun v =>
        ∃ g, Cryptix.CertiAkita.LinkCoin.golds v = some g ∧ P (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis g).toModel)
      (n / 2 ^ 300)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.gold_transfer

/--
info: Cryptix.CertiAkita.LinkCoin.gold_mismatch : ∀ (xs ys : Fin 20 → Cryptix.CertiFRI.P3.Fp5Model),
  (∃ i, xs i ≠ ys i) →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun v =>
        ∃ g,
          Cryptix.CertiAkita.LinkCoin.golds v = some g ∧
            Cryptix.CertiAkita.LinkAxis.combine xs (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis g).toModel =
              Cryptix.CertiAkita.LinkAxis.combine ys (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis g).toModel)
      (19 / 2 ^ 300)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.gold_mismatch

/--
info: Cryptix.CertiAkita.LinkCoin.gold_concrete : ∀ (v : Cryptix.CertiAkita.LinkCoin.GoldRow)
  (seed : Cryptix.CertiFRI.P3.Digest64) (j : Fin 5),
  Cryptix.CertiAkita.LinkCoin.MatchesGold v seed →
    Cryptix.CertiAkita.LinkCoin.gold v j = Cryptix.CertiAkita.LinkWire.gold? seed ↑j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.gold_concrete

/--
info: @Cryptix.CertiAkita.LinkCoin.golds_actual : ∀ {v : Cryptix.CertiAkita.LinkCoin.GoldRow}
  {seed : Cryptix.CertiFRI.P3.Digest64},
  Cryptix.CertiAkita.LinkCoin.MatchesGold v seed →
    Cryptix.CertiAkita.LinkCoin.golds v =
      Option.map List.toArray (List.mapM (Cryptix.CertiAkita.LinkWire.gold? seed) (List.range 5))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.golds_actual

/--
info: Cryptix.CertiAkita.LinkCoin.golds_eq_map : ∀ (v : Cryptix.CertiAkita.LinkCoin.GoldRow),
  Cryptix.CertiAkita.LinkCoin.golds v =
    Option.map List.toArray
      (List.mapM (fun i => if h : i < 5 then Cryptix.CertiAkita.LinkCoin.gold v ⟨i, h⟩ else none) (List.range 5))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.golds_eq_map

/--
info: @Cryptix.CertiAkita.LinkCoin.golds_size : ∀ {v : Cryptix.CertiAkita.LinkCoin.GoldRow}
  {g : Array Cryptix.CertiFRI.P3.Goldilocks}, Cryptix.CertiAkita.LinkCoin.golds v = some g → g.size = 5
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.golds_size

/--
info: @Cryptix.CertiAkita.LinkCoin.golds_at : ∀ {v : Cryptix.CertiAkita.LinkCoin.GoldRow}
  {g : Array Cryptix.CertiFRI.P3.Goldilocks} (h : Cryptix.CertiAkita.LinkCoin.golds v = some g) (i : Fin 5),
  Cryptix.CertiAkita.LinkCoin.gold v i = some g[↑i]
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.golds_at

/--
info: Cryptix.CertiAkita.LinkCoin.goldIndex_injective : ∀ (p : Cryptix.CertiAkita.LinkCoin.GoldChoice),
  Function.Injective fun i => Cryptix.CertiAkita.LinkCoin.goldIndex i (p i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.goldIndex_injective

/--
info: Cryptix.CertiAkita.LinkCoin.lowWord_balanced : Cryptix.CertiFRI.Oracle.Balanced fun d => d.w0.toFin
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.lowWord_balanced

/--
info: Cryptix.CertiAkita.LinkCoin.picked_balanced : ∀ (p : Cryptix.CertiAkita.LinkCoin.GoldChoice),
  Cryptix.CertiFRI.Oracle.Balanced (Cryptix.CertiAkita.LinkCoin.pickedWords p)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.picked_balanced

/--
info: @Cryptix.CertiAkita.LinkCoin.gold_hit : ∀ {v : Cryptix.CertiAkita.LinkCoin.GoldRow} {i : Fin 5}
  {x : Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.LinkCoin.gold v i = some x → ∃ k, (v (Cryptix.CertiAkita.LinkCoin.goldIndex i k)).w0 = x.val
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.gold_hit

/--
info: Cryptix.CertiAkita.LinkCoin.goldWords_component : ∀ (g : Array Cryptix.CertiFRI.P3.Goldilocks) (i : Fin 5),
  ↑(Cryptix.CertiAkita.LinkCoin.goldWords (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis g).toModel i) =
    (g[↑i]?.getD Cryptix.CertiFRI.P3.Goldilocks.zero).toNat
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.goldWords_component

/--
info: @Cryptix.CertiAkita.LinkCoin.golds_picked : ∀ {v : Cryptix.CertiAkita.LinkCoin.GoldRow}
  {g : Array Cryptix.CertiFRI.P3.Goldilocks},
  Cryptix.CertiAkita.LinkCoin.golds v = some g →
    ∃ p,
      Cryptix.CertiAkita.LinkCoin.pickedWords p v =
        Cryptix.CertiAkita.LinkCoin.goldWords (Cryptix.CertiFRI.P3.GoldilocksExt5.ofBasis g).toModel
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.golds_picked

/--
info: Cryptix.CertiAkita.LinkCoin.mixer_bad_rate : ∀ (X : Cryptix.CertiAkita.LinkPath.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (s : Cryptix.CertiAkita.LinkDigest.Seed),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCoin.MixerBad X A x s) (19 / 2 ^ 300)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.mixer_bad_rate

/--
info: @Cryptix.CertiAkita.LinkCoin.mixer_bad : ∀ {X : Cryptix.CertiAkita.LinkPath.Source}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {s : Cryptix.CertiAkita.LinkDigest.Seed} {v : Cryptix.CertiAkita.LinkCoin.GoldRow}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {h : Cryptix.CertiAkita.LinkAxis.Domain t o},
  Cryptix.CertiAkita.LinkCombined.Collision h
      (Cryptix.CertiAkita.LinkPath.matrix X (Cryptix.CertiBlake2b.P3Bridge.toP3Digest s.root) t)
      (Cryptix.CertiAkita.LinkAxis.mixer t) →
    Cryptix.CertiAkita.LinkCoin.air? A x s = some o →
      Cryptix.CertiAkita.LinkCoin.golds v = some t.gold → Cryptix.CertiAkita.LinkCoin.MixerBad X A x s v
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCoin.mixer_bad

/--
info: 'Cryptix.CertiAkita.LinkCoin.cell_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.cell_indices

/--
info: 'Cryptix.CertiAkita.LinkCoin.cell_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.cell_bound

/--
info: 'Cryptix.CertiAkita.LinkCoin.sourceCell_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.sourceCell_eq

/--
info: 'Cryptix.CertiAkita.LinkCoin.values_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.values_eq

/--
info: 'Cryptix.CertiAkita.LinkCoin.values_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.values_fixed

/--
info: 'Cryptix.CertiAkita.LinkCoin.picked_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.picked_rate

/--
info: 'Cryptix.CertiAkita.LinkCoin.gold_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.gold_rate

/--
info: 'Cryptix.CertiAkita.LinkCoin.gold_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.gold_transfer

/--
info: 'Cryptix.CertiAkita.LinkCoin.gold_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.gold_mismatch

/--
info: 'Cryptix.CertiAkita.LinkCoin.gold_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.gold_concrete

/--
info: 'Cryptix.CertiAkita.LinkCoin.golds_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.golds_actual

/--
info: 'Cryptix.CertiAkita.LinkCoin.golds_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.golds_eq_map

/--
info: 'Cryptix.CertiAkita.LinkCoin.golds_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.golds_size

/--
info: 'Cryptix.CertiAkita.LinkCoin.golds_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.golds_at

/--
info: 'Cryptix.CertiAkita.LinkCoin.goldIndex_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.goldIndex_injective

/--
info: 'Cryptix.CertiAkita.LinkCoin.lowWord_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.lowWord_balanced

/--
info: 'Cryptix.CertiAkita.LinkCoin.picked_balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.picked_balanced

/--
info: 'Cryptix.CertiAkita.LinkCoin.gold_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.gold_hit

/--
info: 'Cryptix.CertiAkita.LinkCoin.goldWords_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.goldWords_component

/--
info: 'Cryptix.CertiAkita.LinkCoin.golds_picked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.golds_picked

/--
info: 'Cryptix.CertiAkita.LinkCoin.mixer_bad_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.mixer_bad_rate

/--
info: 'Cryptix.CertiAkita.LinkCoin.mixer_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCoin.mixer_bad
