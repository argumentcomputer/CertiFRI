import CryptixProofs.CertiAkita.LinkResult

/-! Exact mixed equality, fixed sample and interactive event bound. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.LinkCombined.Test : {I J : Type} →
  [Fintype I] →
    [Fintype J] →
      (I → J → Cryptix.CertiAkita.LinkSign.K) →
        Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K →
          Cryptix.CertiAkita.LinkCombined.Sample I J Cryptix.CertiAkita.LinkSign.K → Prop :=
fun {I J} [Fintype I] [Fintype J] X c x =>
  have s := x.1.1;
  have r := x.1.2.1;
  have t := x.1.2.2;
  Cryptix.CertiAkita.LinkLift.Bounded (c.moments s) ∧
    (∀ (i : Fin 704), (c.reports x.1 i).natAbs ≤ 2 ^ 83) ∧
      Cryptix.CertiAkita.LinkSign.mix (Cryptix.CertiAkita.LinkLift.eval (c.moments s) r t)
          (Cryptix.CertiAkita.LinkSign.claimed (c.reports x.1)) x.2 =
        Cryptix.CertiAkita.LinkSign.mix (4 * Cryptix.CertiAkita.LinkLift.separated X (c.a s) (c.b s) r t)
          (Cryptix.CertiAkita.LinkSign.observed X s) x.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Test

/--
info: def Cryptix.CertiAkita.LinkCombined.Invalid : {I J : Type} →
  [Fintype I] →
    [Fintype J] →
      (I → J → Cryptix.CertiAkita.LinkSign.K) →
        Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K →
          Cryptix.CertiAkita.LinkCombined.Prefix I J Cryptix.CertiAkita.LinkSign.K → Prop :=
fun {I J} [Fintype I] [Fintype J] X c u =>
  Cryptix.CertiAkita.LinkSign.Bad X ∨
    c.moments u.1 ≠ Cryptix.CertiAkita.LinkCombined.actual X c u.1 ∨
      ∃ i, c.reports u i ≠ ZMod.valMinAbs (Cryptix.CertiAkita.LinkSign.observed X u.1 i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Invalid

/--
info: def Cryptix.CertiAkita.LinkCombined.SumcheckMiss : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkCombined.Matrix t → Cryptix.CertiAkita.LinkCombined.Matrix t → Prop :=
fun t X Y =>
  Cryptix.CertiAkita.LinkKernel.claim t ≠ Cryptix.CertiAkita.LinkCombined.dot X Y ∧
    ∃ last,
      Cryptix.CertiAkita.LinkKernel.Replay t.nv t last ∧
        Cryptix.CertiAkita.Fp128.Ext.scalar last =
          Cryptix.CertiAkita.LinkCombined.mle t X * Cryptix.CertiAkita.LinkCombined.mle t Y
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.SumcheckMiss

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCombined.Prefix : Type → Type → Type → Type :=
fun I J L => Cryptix.CertiAkita.LinkSign.Signs I J × L × L
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Prefix

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCombined.Sample : Type → Type → Type → Type :=
fun I J L => Cryptix.CertiAkita.LinkCombined.Prefix I J L × L
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Sample

/--
info: structure Cryptix.CertiAkita.LinkCombined.Claims (I J L : Type) : Type
number of parameters: 3
fields:
  Cryptix.CertiAkita.LinkCombined.Claims.a : Cryptix.CertiAkita.LinkSign.Signs I J → I → Cryptix.CertiFRI.P3.Fp5Model
  Cryptix.CertiAkita.LinkCombined.Claims.b : Cryptix.CertiAkita.LinkSign.Signs I J → J → Cryptix.CertiFRI.P3.Fp5Model
  Cryptix.CertiAkita.LinkCombined.Claims.moments : Cryptix.CertiAkita.LinkSign.Signs I J →
      Cryptix.CertiAkita.LinkLift.Diagonals
  Cryptix.CertiAkita.LinkCombined.Claims.reports : Cryptix.CertiAkita.LinkCombined.Prefix I J L → Fin 704 → ℤ
constructor:
  Cryptix.CertiAkita.LinkCombined.Claims.mk {I J L : Type}
    (a : Cryptix.CertiAkita.LinkSign.Signs I J → I → Cryptix.CertiFRI.P3.Fp5Model)
    (b : Cryptix.CertiAkita.LinkSign.Signs I J → J → Cryptix.CertiFRI.P3.Fp5Model)
    (moments : Cryptix.CertiAkita.LinkSign.Signs I J → Cryptix.CertiAkita.LinkLift.Diagonals)
    (reports : Cryptix.CertiAkita.LinkCombined.Prefix I J L → Fin 704 → ℤ) :
    Cryptix.CertiAkita.LinkCombined.Claims I J L
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Claims

/--
info: def Cryptix.CertiAkita.LinkCombined.actual : {I J L : Type} →
  [Fintype I] →
    [Fintype J] →
      (I → J → Cryptix.CertiAkita.LinkSign.K) →
        Cryptix.CertiAkita.LinkCombined.Claims I J L →
          Cryptix.CertiAkita.LinkSign.Signs I J → Cryptix.CertiAkita.LinkLift.Diagonals :=
fun {I J L} [Fintype I] [Fintype J] X c s => Cryptix.CertiAkita.LinkLift.table X (c.a s) (c.b s)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.actual

/--
info: def Cryptix.CertiAkita.LinkCombined.Correct : {I J L : Type} →
  [Fintype I] →
    [Fintype J] →
      (I → J → Cryptix.CertiAkita.LinkSign.K) →
        Cryptix.CertiAkita.LinkCombined.Claims I J L → Cryptix.CertiAkita.LinkCombined.Prefix I J L → Prop :=
fun {I J L} [Fintype I] [Fintype J] X c u =>
  (∀ (i : I) (j : J), Cryptix.CertiAkita.LinkSign.Small (4 * X i j)) ∧
    c.moments u.1 = Cryptix.CertiAkita.LinkCombined.actual X c u.1 ∧
      ∀ (i : Fin 704), c.reports u i = ZMod.valMinAbs (Cryptix.CertiAkita.LinkSign.observed X u.1 i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Correct

/--
info: def Cryptix.CertiAkita.LinkCombined.SignMiss : {I J : Type} →
  [Fintype I] → [Fintype J] → (I → J → Cryptix.CertiAkita.LinkSign.K) → Cryptix.CertiAkita.LinkSign.Signs I J → Prop :=
fun {I J} [Fintype I] [Fintype J] X s =>
  Cryptix.CertiAkita.LinkSign.Bad X ∧ ∀ (j : Fin 704), Cryptix.CertiAkita.LinkSign.Good X (s j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.SignMiss

/--
info: def Cryptix.CertiAkita.LinkCombined.MomentMiss : {I J L : Type} →
  [Fintype I] →
    [Fintype J] →
      [Field L] →
        (I → J → Cryptix.CertiAkita.LinkSign.K) →
          Cryptix.CertiAkita.LinkCombined.Claims I J L → Cryptix.CertiAkita.LinkCombined.Prefix I J L → Prop :=
fun {I J L} [Fintype I] [Fintype J] [Field L] X c u =>
  ¬Cryptix.CertiAkita.LinkSign.Bad X ∧
    Cryptix.CertiAkita.LinkLift.Bounded (c.moments u.1) ∧
      c.moments u.1 ≠ Cryptix.CertiAkita.LinkCombined.actual X c u.1 ∧
        Cryptix.CertiAkita.LinkLift.evalAt (c.moments u.1) u.2.1 u.2.2 =
          Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkCombined.actual X c u.1) u.2.1 u.2.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.MomentMiss

/--
info: def Cryptix.CertiAkita.LinkCombined.Equality : {I J L : Type} →
  [Fintype I] →
    [Fintype J] →
      [inst : Field L] →
        (Cryptix.CertiAkita.LinkSign.K →+* L) →
          (I → J → Cryptix.CertiAkita.LinkSign.K) →
            Cryptix.CertiAkita.LinkCombined.Claims I J L → Cryptix.CertiAkita.LinkCombined.Prefix I J L → L → Prop :=
fun {I J L} [Fintype I] [Fintype J] [Field L] φ X c u w =>
  Cryptix.CertiAkita.LinkSign.mix (Cryptix.CertiAkita.LinkLift.evalAt (c.moments u.1) u.2.1 u.2.2)
      (⇑φ ∘ Cryptix.CertiAkita.LinkSign.claimed (c.reports u)) w =
    Cryptix.CertiAkita.LinkSign.mix
      (Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkCombined.actual X c u.1) u.2.1 u.2.2)
      (⇑φ ∘ Cryptix.CertiAkita.LinkSign.observed X u.1) w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Equality

/--
info: def Cryptix.CertiAkita.LinkCombined.Accept : {I J L : Type} →
  [Fintype I] →
    [Fintype J] →
      [inst : Field L] →
        (Cryptix.CertiAkita.LinkSign.K →+* L) →
          (I → J → Cryptix.CertiAkita.LinkSign.K) →
            Cryptix.CertiAkita.LinkCombined.Claims I J L → Cryptix.CertiAkita.LinkCombined.Sample I J L → Prop :=
fun {I J L} [Fintype I] [Fintype J] [Field L] φ X c x =>
  Cryptix.CertiAkita.LinkLift.Bounded (c.moments x.1.1) ∧
    (∀ (i : Fin 704), (c.reports x.1 i).natAbs ≤ 2 ^ 83) ∧ Cryptix.CertiAkita.LinkCombined.Equality φ X c x.1 x.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Accept

/--
info: def Cryptix.CertiAkita.LinkCombined.Miss : {I J L : Type} →
  [Fintype I] →
    [Fintype J] →
      [inst : Field L] →
        (Cryptix.CertiAkita.LinkSign.K →+* L) →
          (I → J → Cryptix.CertiAkita.LinkSign.K) →
            Cryptix.CertiAkita.LinkCombined.Claims I J L → Cryptix.CertiAkita.LinkCombined.Sample I J L → Prop :=
fun {I J L} [Fintype I] [Fintype J] [Field L] φ X c x =>
  Cryptix.CertiAkita.LinkCombined.Accept φ X c x ∧ ¬Cryptix.CertiAkita.LinkCombined.Correct X c x.1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Miss

/--
info: def Cryptix.CertiAkita.LinkCombined.sampleSigns : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkCombined.Draws t :=
fun t k =>
  (fun i => (Cryptix.CertiAkita.LinkWire.sign? t.seed 0 ↑i ↑k).getD false, fun j =>
    (Cryptix.CertiAkita.LinkWire.sign? t.seed 1 ↑j ↑k).getD false)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.sampleSigns

/--
info: def Cryptix.CertiAkita.LinkCombined.sample : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
    Cryptix.CertiAkita.LinkSign.K :=
fun t =>
  ((Cryptix.CertiAkita.LinkCombined.sampleSigns t, Cryptix.CertiAkita.Fp128.Ext.scalar t.r,
      Cryptix.CertiAkita.Fp128.Ext.scalar t.s),
    Cryptix.CertiAkita.Fp128.Ext.scalar t.w)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.sample

/--
info: def Cryptix.CertiAkita.LinkCombined.Matches : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkAxis.Axes →
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
        Cryptix.CertiAkita.LinkSign.K →
      Prop :=
fun t axes c =>
  c.a (Cryptix.CertiAkita.LinkCombined.sampleSigns t) = Cryptix.CertiAkita.LinkAxis.view t axes.a ∧
    c.b (Cryptix.CertiAkita.LinkCombined.sampleSigns t) = Cryptix.CertiAkita.LinkAxis.view t axes.b ∧
      c.moments (Cryptix.CertiAkita.LinkCombined.sampleSigns t) = Cryptix.CertiAkita.LinkLift.unflatten t.moments ∧
        c.reports (Cryptix.CertiAkita.LinkCombined.sample t).1 = Cryptix.CertiAkita.LinkKernel.reports t
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Matches

/--
info: def Cryptix.CertiAkita.LinkCombined.linear : {I : Type} →
  [Fintype I] →
    (I → Cryptix.CertiAkita.LinkSign.K) →
      (I → Cryptix.CertiFRI.P3.Fp5Model) → Cryptix.CertiAkita.LinkSign.K → Fin 5 → Cryptix.CertiAkita.LinkSign.K :=
fun {I} [Fintype I] z A r a => ∑ i, z i * Cryptix.CertiAkita.LinkLift.left (A i) r a
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.linear

/--
info: def Cryptix.CertiAkita.LinkCombined.signAxis : {I : Type} →
  [Fintype I] → (I → Cryptix.CertiAkita.LinkSign.K) → (Fin 704 → I → Bool) → Fin 704 → Cryptix.CertiAkita.LinkSign.K :=
fun {I} [Fintype I] z d k => ∑ i, z i * Cryptix.CertiAkita.LinkSign.sign (d k i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.signAxis

/--
info: def Cryptix.CertiAkita.LinkCombined.contract : {I J : Type} →
  [Fintype I] →
    [Fintype J] →
      (I → Cryptix.CertiAkita.LinkSign.K) →
        (J → Cryptix.CertiAkita.LinkSign.K) →
          (I → Cryptix.CertiFRI.P3.Fp5Model) →
            (J → Cryptix.CertiFRI.P3.Fp5Model) →
              Cryptix.CertiAkita.LinkSign.Signs I J →
                Cryptix.CertiAkita.LinkSign.K →
                  Cryptix.CertiAkita.LinkSign.K → Cryptix.CertiAkita.LinkSign.K → Cryptix.CertiAkita.LinkSign.K :=
fun {I J} [Fintype I] [Fintype J] u v A B draws r s w =>
  4 *
      ∑ a,
        ∑ b,
          ↑(Cryptix.CertiAkita.LinkLift.factor a b) * Cryptix.CertiAkita.LinkCombined.linear u A r a *
              Cryptix.CertiAkita.LinkCombined.linear v B r b *
            s ^ ↑(Cryptix.CertiAkita.LinkLift.slot a b) +
    ∑ k,
      w ^ (↑k + 1) *
        (Cryptix.CertiAkita.LinkCombined.signAxis u (fun k => (draws k).1) k *
          Cryptix.CertiAkita.LinkCombined.signAxis v (fun k => (draws k).2) k)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.contract

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCombined.Matrix : Cryptix.CertiAkita.LinkWire.Transcript → Type :=
fun t => Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkSign.K
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Matrix

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCombined.Draws : Cryptix.CertiAkita.LinkWire.Transcript → Type :=
fun t => Cryptix.CertiAkita.LinkSign.Signs (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Draws

/--
info: def Cryptix.CertiAkita.LinkCombined.lowPoint : Cryptix.CertiAkita.LinkWire.Transcript →
  Array Cryptix.CertiAkita.Fp128.F :=
fun t => t.point.extract 0 (t.nv / 2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.lowPoint

/--
info: def Cryptix.CertiAkita.LinkCombined.highPoint : Cryptix.CertiAkita.LinkWire.Transcript →
  Array Cryptix.CertiAkita.Fp128.F :=
fun t => t.point.extract (t.nv / 2) t.nv
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.highPoint

/--
info: def Cryptix.CertiAkita.LinkCombined.lowBasis : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkSign.K :=
fun t i => Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.LinkCombined.lowPoint t) ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.lowBasis

/--
info: def Cryptix.CertiAkita.LinkCombined.highBasis : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkAxis.Index t → Cryptix.CertiAkita.LinkSign.K :=
fun t i => Cryptix.CertiAkita.BookRhs.basis (Cryptix.CertiAkita.LinkCombined.highPoint t) ↑i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.highBasis

/--
info: def Cryptix.CertiAkita.LinkCombined.mle : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkCombined.Matrix t → Cryptix.CertiAkita.LinkSign.K :=
fun t X =>
  ∑ i, ∑ j, Cryptix.CertiAkita.LinkCombined.lowBasis t i * Cryptix.CertiAkita.LinkCombined.highBasis t j * X i j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.mle

/--
info: def Cryptix.CertiAkita.LinkCombined.dot : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  Cryptix.CertiAkita.LinkCombined.Matrix t → Cryptix.CertiAkita.LinkCombined.Matrix t → Cryptix.CertiAkita.LinkSign.K :=
fun {t} X Y => ∑ i, ∑ j, X i j * Y i j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.dot

/--
info: def Cryptix.CertiAkita.LinkCombined.atWeight : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkAxis.Axes →
    Cryptix.CertiAkita.LinkCombined.Draws t → Cryptix.CertiAkita.LinkCombined.Matrix t :=
fun t axes draws =>
  Cryptix.CertiAkita.LinkCombined.publicWeight (Cryptix.CertiAkita.LinkAxis.view t axes.a)
    (Cryptix.CertiAkita.LinkAxis.view t axes.b) draws (Cryptix.CertiAkita.Fp128.Ext.scalar t.r)
    (Cryptix.CertiAkita.Fp128.Ext.scalar t.s) (Cryptix.CertiAkita.Fp128.Ext.scalar t.w)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.atWeight

/--
info: def Cryptix.CertiAkita.LinkCombined.WeightExact : (t : Cryptix.CertiAkita.LinkWire.Transcript) →
  Cryptix.CertiAkita.LinkAxis.Axes → Cryptix.CertiAkita.LinkCombined.Draws t → Prop :=
fun t axes draws =>
  ∀ (weight : Cryptix.CertiAkita.Fp128.F),
    Cryptix.CertiAkita.LinkKernel.weight? t axes = some weight →
      Cryptix.CertiAkita.Fp128.Ext.scalar weight =
        Cryptix.CertiAkita.LinkCombined.contract (Cryptix.CertiAkita.LinkCombined.lowBasis t)
          (Cryptix.CertiAkita.LinkCombined.highBasis t) (Cryptix.CertiAkita.LinkAxis.view t axes.a)
          (Cryptix.CertiAkita.LinkAxis.view t axes.b) draws (Cryptix.CertiAkita.Fp128.Ext.scalar t.r)
          (Cryptix.CertiAkita.Fp128.Ext.scalar t.s) (Cryptix.CertiAkita.Fp128.Ext.scalar t.w)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.WeightExact

/--
info: structure Cryptix.CertiAkita.LinkCombined.SignBits (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (draws : Cryptix.CertiAkita.LinkCombined.Draws t) : Prop
number of parameters: 2
fields:
  Cryptix.CertiAkita.LinkCombined.SignBits.low : ∀ (k : Fin 704) (i : Cryptix.CertiAkita.LinkAxis.Index t),
      Cryptix.CertiAkita.LinkWire.sign? t.seed 0 ↑i ↑k = some ((draws k).1 i)
  Cryptix.CertiAkita.LinkCombined.SignBits.high : ∀ (k : Fin 704) (j : Cryptix.CertiAkita.LinkAxis.Index t),
      Cryptix.CertiAkita.LinkWire.sign? t.seed 1 ↑j ↑k = some ((draws k).2 j)
constructor:
  Cryptix.CertiAkita.LinkCombined.SignBits.mk {t : Cryptix.CertiAkita.LinkWire.Transcript}
    {draws : Cryptix.CertiAkita.LinkCombined.Draws t}
    (low :
      ∀ (k : Fin 704) (i : Cryptix.CertiAkita.LinkAxis.Index t),
        Cryptix.CertiAkita.LinkWire.sign? t.seed 0 ↑i ↑k = some ((draws k).1 i))
    (high :
      ∀ (k : Fin 704) (j : Cryptix.CertiAkita.LinkAxis.Index t),
        Cryptix.CertiAkita.LinkWire.sign? t.seed 1 ↑j ↑k = some ((draws k).2 j)) :
    Cryptix.CertiAkita.LinkCombined.SignBits t draws
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.SignBits

/--
info: structure Cryptix.CertiAkita.LinkCombined.Fixed (t : Cryptix.CertiAkita.LinkWire.Transcript)
  (axes : Cryptix.CertiAkita.LinkAxis.Axes)
  (c :
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K)
  (x :
    Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K) :
  Prop
number of parameters: 4
fields:
  Cryptix.CertiAkita.LinkCombined.Fixed.signs : Cryptix.CertiAkita.LinkCombined.SignBits t x.1.1
  Cryptix.CertiAkita.LinkCombined.Fixed.a : c.a x.1.1 = Cryptix.CertiAkita.LinkAxis.view t axes.a
  Cryptix.CertiAkita.LinkCombined.Fixed.b : c.b x.1.1 = Cryptix.CertiAkita.LinkAxis.view t axes.b
  Cryptix.CertiAkita.LinkCombined.Fixed.moments : c.moments x.1.1 = Cryptix.CertiAkita.LinkLift.unflatten t.moments
  Cryptix.CertiAkita.LinkCombined.Fixed.reports : c.reports x.1 = Cryptix.CertiAkita.LinkKernel.reports t
  Cryptix.CertiAkita.LinkCombined.Fixed.r : x.1.2.1 = Cryptix.CertiAkita.Fp128.Ext.scalar t.r
  Cryptix.CertiAkita.LinkCombined.Fixed.s : x.1.2.2 = Cryptix.CertiAkita.Fp128.Ext.scalar t.s
  Cryptix.CertiAkita.LinkCombined.Fixed.w : x.2 = Cryptix.CertiAkita.Fp128.Ext.scalar t.w
constructor:
  Cryptix.CertiAkita.LinkCombined.Fixed.mk {t : Cryptix.CertiAkita.LinkWire.Transcript}
    {axes : Cryptix.CertiAkita.LinkAxis.Axes}
    {c :
      Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
        Cryptix.CertiAkita.LinkSign.K}
    {x :
      Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
        Cryptix.CertiAkita.LinkSign.K}
    (signs : Cryptix.CertiAkita.LinkCombined.SignBits t x.1.1)
    (a : c.a x.1.1 = Cryptix.CertiAkita.LinkAxis.view t axes.a)
    (b : c.b x.1.1 = Cryptix.CertiAkita.LinkAxis.view t axes.b)
    (moments : c.moments x.1.1 = Cryptix.CertiAkita.LinkLift.unflatten t.moments)
    (reports : c.reports x.1 = Cryptix.CertiAkita.LinkKernel.reports t)
    (r : x.1.2.1 = Cryptix.CertiAkita.Fp128.Ext.scalar t.r) (s : x.1.2.2 = Cryptix.CertiAkita.Fp128.Ext.scalar t.s)
    (w : x.2 = Cryptix.CertiAkita.Fp128.Ext.scalar t.w) : Cryptix.CertiAkita.LinkCombined.Fixed t axes c x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Fixed

/--
info: def Cryptix.CertiAkita.LinkCombined.signWeight : {I J : Type} →
  Cryptix.CertiAkita.LinkSign.Signs I J → Cryptix.CertiAkita.LinkSign.K → I → J → Cryptix.CertiAkita.LinkSign.K :=
fun {I J} draws w i j =>
  ∑ k,
    w ^ (↑k + 1) * (Cryptix.CertiAkita.LinkSign.sign ((draws k).1 i) * Cryptix.CertiAkita.LinkSign.sign ((draws k).2 j))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.signWeight

/--
info: def Cryptix.CertiAkita.LinkCombined.publicWeight : {I J : Type} →
  (I → Cryptix.CertiFRI.P3.Fp5Model) →
    (J → Cryptix.CertiFRI.P3.Fp5Model) →
      Cryptix.CertiAkita.LinkSign.Signs I J →
        Cryptix.CertiAkita.LinkSign.K →
          Cryptix.CertiAkita.LinkSign.K → Cryptix.CertiAkita.LinkSign.K → I → J → Cryptix.CertiAkita.LinkSign.K :=
fun {I J} A B draws r s w i j =>
  4 * Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.kernel (A i) (B j)) r s +
    Cryptix.CertiAkita.LinkCombined.signWeight draws w i j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.publicWeight

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCombined.Strategy : Cryptix.CertiAkita.LinkWire.Transcript → Type :=
fun t =>
  Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Strategy

/--
info: @[reducible] def Cryptix.CertiAkita.LinkCombined.Trial : Cryptix.CertiAkita.LinkWire.Transcript → Type :=
fun t =>
  Cryptix.CertiFRI.P3.Fp5Model ×
    Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Trial

/--
info: def Cryptix.CertiAkita.LinkCombined.Wrong : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} →
    Cryptix.CertiAkita.LinkAxis.Domain t o → Cryptix.CertiAkita.LinkCombined.Matrix t → Prop :=
fun {t} {o} h X => ∃ c, Cryptix.CertiAkita.LinkAxis.targets o c ≠ Cryptix.CertiAkita.LinkAxis.columnValue h X c
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Wrong

/--
info: def Cryptix.CertiAkita.LinkCombined.Collision : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} →
    Cryptix.CertiAkita.LinkAxis.Domain t o →
      Cryptix.CertiAkita.LinkCombined.Matrix t → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun {t} {o} h X z =>
  Cryptix.CertiAkita.LinkCombined.Wrong h X ∧
    Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.LinkAxis.targets o) z =
      Cryptix.CertiAkita.LinkAxis.combine (Cryptix.CertiAkita.LinkAxis.columnValue h X) z
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Collision

/--
info: def Cryptix.CertiAkita.LinkCombined.Fault : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} →
    Cryptix.CertiAkita.LinkAxis.Domain t o →
      Cryptix.CertiAkita.LinkCombined.Matrix t →
        Cryptix.CertiAkita.LinkCombined.Strategy t → Cryptix.CertiAkita.LinkCombined.Trial t → Prop :=
fun {t} {o} h X c x =>
  Cryptix.CertiAkita.LinkCombined.Collision h X x.1 ∨
    Cryptix.CertiAkita.LinkCombined.Test X (c x.1) x.2 ∧ Cryptix.CertiAkita.LinkCombined.Invalid X (c x.1) x.2.1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Fault

/--
info: def Cryptix.CertiAkita.LinkCombined.price : ℝ :=
19 / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model) + (1 / 2 ^ 290 + 834 / ↑Cryptix.CertiAkita.Fp128.q)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.price

/--
info: def Cryptix.CertiAkita.LinkCombined.Outcome : {t : Cryptix.CertiAkita.LinkWire.Transcript} →
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} →
    {axes : Cryptix.CertiAkita.LinkAxis.Axes} →
      Cryptix.CertiAkita.LinkAxis.Receipt t o axes →
        Cryptix.CertiAkita.Fp128.F →
          Cryptix.CertiAkita.LinkCombined.Matrix t → Cryptix.CertiAkita.LinkCombined.Strategy t → Prop :=
fun {t} {o} {axes} a value X c =>
  Cryptix.CertiAkita.Fp128.Ext.scalar value ≠ Cryptix.CertiAkita.LinkCombined.mle t X ∨
    Cryptix.CertiAkita.LinkCombined.SumcheckMiss t X
        (Cryptix.CertiAkita.LinkCombined.atWeight t axes (Cryptix.CertiAkita.LinkCombined.sampleSigns t)) ∨
      Cryptix.CertiAkita.LinkCombined.Fault a.domain X c
          (Cryptix.CertiAkita.LinkAxis.mixer t, Cryptix.CertiAkita.LinkCombined.sample t) ∨
        (∀ (i j : Cryptix.CertiAkita.LinkAxis.Index t), Cryptix.CertiAkita.LinkSign.Small (4 * X i j)) ∧
          ∀ (k : Fin 20), Cryptix.CertiAkita.LinkAxis.targets o k = Cryptix.CertiAkita.LinkAxis.columnValue a.domain X k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkCombined.Outcome

/--
info: def Cryptix.CertiAkita.LinkSign.observed.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} →
    [Fintype I] →
      [Fintype J] →
        {n : ℕ} →
          (I → J → Cryptix.CertiAkita.LinkSign.K) →
            (Fin n → Cryptix.CertiAkita.LinkSign.Draw I J) → Fin n → Cryptix.CertiAkita.LinkSign.K :=
fun {I} {J} [Fintype I] [Fintype J] {n} X draws j => Cryptix.CertiAkita.LinkSign.probe X (draws j).1 (draws j).2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.observed

/--
info: def Cryptix.CertiAkita.LinkSign.claimed : {n : ℕ} → (Fin n → ℤ) → Fin n → Cryptix.CertiAkita.LinkSign.K :=
fun {n} reports j => ↑(reports j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.claimed

/--
info: def Cryptix.CertiAkita.LinkSign.Wrong.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} →
    [Fintype I] →
      [Fintype J] →
        {n : ℕ} →
          (I → J → Cryptix.CertiAkita.LinkSign.K) →
            (Fin n → Cryptix.CertiAkita.LinkSign.Draw I J) → (Fin n → ℤ) → Prop :=
fun {I} {J} [Fintype I] [Fintype J] {n} X draws reports =>
  ∃ j, Cryptix.CertiAkita.LinkSign.claimed reports j ≠ Cryptix.CertiAkita.LinkSign.observed X draws j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.Wrong

/--
info: @[reducible] def Cryptix.CertiAkita.LinkSign.K : Type :=
ZMod Cryptix.CertiAkita.Fp128.q
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.K

/--
info: @[reducible] def Cryptix.CertiAkita.LinkSign.Draw.{u_1, u_2} : Type u_1 → Type u_2 → Type (max u_1 u_2) :=
fun I J => (I → Bool) × (J → Bool)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.Draw

/--
info: def Cryptix.CertiAkita.LinkSign.sign : Bool → Cryptix.CertiAkita.LinkSign.K :=
fun b => if b = true then 1 else -1
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.sign

/--
info: def Cryptix.CertiAkita.LinkSign.Small : Cryptix.CertiAkita.LinkSign.K → Prop :=
fun x => ∃ z, z.natAbs ≤ 2 ^ 85 ∧ ↑z = x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.Small

/--
info: def Cryptix.CertiAkita.LinkSign.Bad.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → (I → J → Cryptix.CertiAkita.LinkSign.K) → Prop :=
fun {I} {J} X => ∃ i j, ¬Cryptix.CertiAkita.LinkSign.Small (4 * X i j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.Bad

/--
info: def Cryptix.CertiAkita.LinkSign.toggle.{u_1} : {I : Type u_1} → [DecidableEq I] → I → (I → Bool) → I → Bool :=
fun {I} [DecidableEq I] i a k => if k = i then !a k else a k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.toggle

/--
info: def Cryptix.CertiAkita.LinkSign.probe.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} →
    [Fintype I] →
      [Fintype J] → (I → J → Cryptix.CertiAkita.LinkSign.K) → (I → Bool) → (J → Bool) → Cryptix.CertiAkita.LinkSign.K :=
fun {I} {J} [Fintype I] [Fintype J] X a b =>
  ∑ i, ∑ j, X i j * Cryptix.CertiAkita.LinkSign.sign (a i) * Cryptix.CertiAkita.LinkSign.sign (b j)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.probe

/--
info: def Cryptix.CertiAkita.LinkSign.Good.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} →
    [Fintype I] → [Fintype J] → (I → J → Cryptix.CertiAkita.LinkSign.K) → Cryptix.CertiAkita.LinkSign.Draw I J → Prop :=
fun {I} {J} [Fintype I] [Fintype J] X u =>
  (ZMod.valMinAbs (Cryptix.CertiAkita.LinkSign.probe X u.1 u.2)).natAbs ≤ 2 ^ 83
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.Good

/--
info: @[reducible] def Cryptix.CertiAkita.LinkSign.Signs : Type → Type → Type :=
fun I J => Fin 704 → Cryptix.CertiAkita.LinkSign.Draw I J
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.Signs

/--
info: def Cryptix.CertiAkita.LinkSign.Miss : {I J L : Type} →
  [Fintype I] →
    [Fintype J] →
      [inst : Field L] →
        (Cryptix.CertiAkita.LinkSign.K →+* L) →
          (I → J → Cryptix.CertiAkita.LinkSign.K) →
            (Cryptix.CertiAkita.LinkSign.Signs I J → Fin 704 → ℤ) →
              (Cryptix.CertiAkita.LinkSign.Signs I J → L) →
                (Cryptix.CertiAkita.LinkSign.Signs I J → L) → Cryptix.CertiAkita.LinkSign.Signs I J × L → Prop :=
fun {I J L} [Fintype I] [Fintype J] [Field L] φ X report c d u =>
  Cryptix.CertiAkita.LinkSign.Bad X ∧
    (∀ (i : Fin 704), (report u.1 i).natAbs ≤ 2 ^ 83) ∧
      Cryptix.CertiAkita.LinkSign.mix (c u.1) (⇑φ ∘ Cryptix.CertiAkita.LinkSign.claimed (report u.1)) u.2 =
        Cryptix.CertiAkita.LinkSign.mix (d u.1) (⇑φ ∘ Cryptix.CertiAkita.LinkSign.observed X u.1) u.2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.Miss

/--
info: @[reducible] def Cryptix.CertiAkita.LinkSign.K2 : Type :=
Cryptix.CertiAkita.Fp128.Ext.K
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.K2

/--
info: def Cryptix.CertiAkita.LinkSign.lift : Cryptix.CertiAkita.LinkSign.K →+* Cryptix.CertiAkita.LinkSign.K2 :=
algebraMap Cryptix.CertiAkita.LinkSign.K Cryptix.CertiAkita.LinkSign.K2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.lift

/--
info: def Cryptix.CertiAkita.LinkSign.mix.{u_1} : {L : Type u_1} → [Field L] → {n : ℕ} → L → (Fin n → L) → L → L :=
fun {L} [Field L] {n} c xs w => c + ∑ i, w ^ (↑i + 1) * xs i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.mix

/--
info: def Cryptix.CertiAkita.LinkSign.powerPoly.{u_1} : {L : Type u_1} →
  [inst : Field L] → {n : ℕ} → L → (Fin n → L) → Polynomial L :=
fun {L} [Field L] {n} c xs => Polynomial.C c + ∑ i, Polynomial.C (xs i) * Polynomial.X ^ (↑i + 1)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.LinkSign.powerPoly

/--
info: @Cryptix.CertiAkita.LinkCombined.test_iff : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K)
  (x : Cryptix.CertiAkita.LinkCombined.Sample I J Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiAkita.LinkCombined.Test X c x ↔
    Cryptix.CertiAkita.LinkCombined.Accept (RingHom.id Cryptix.CertiAkita.LinkSign.K) X c x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.test_iff

/--
info: @Cryptix.CertiAkita.LinkCombined.invalid_iff : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K)
  (u : Cryptix.CertiAkita.LinkCombined.Prefix I J Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiAkita.LinkCombined.Invalid X c u ↔ ¬Cryptix.CertiAkita.LinkCombined.Correct X c u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.invalid_iff

/--
info: @Cryptix.CertiAkita.LinkCombined.joint_rate : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : DecidableEq I] [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun x => Cryptix.CertiAkita.LinkCombined.Test X c x ∧ Cryptix.CertiAkita.LinkCombined.Invalid X c x.1)
      (1 / 2 ^ 290 + 834 / ↑Cryptix.CertiAkita.Fp128.q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.joint_rate

/--
info: @Cryptix.CertiAkita.LinkCombined.false_opening_rate : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : DecidableEq I] [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun x =>
        Cryptix.CertiAkita.LinkCombined.Test X c x ∧
          Cryptix.CertiAkita.LinkLift.reduce (c.moments x.1.1) ≠
            Cryptix.CertiAkita.LinkLift.weighted X (c.a x.1.1) (c.b x.1.1))
      (1 / 2 ^ 290 + 834 / ↑Cryptix.CertiAkita.Fp128.q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.false_opening_rate

/--
info: @Cryptix.CertiAkita.LinkCombined.joint_rate_sq : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : DecidableEq I] [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J Cryptix.CertiAkita.LinkSign.K2),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCombined.Miss Cryptix.CertiAkita.LinkSign.lift X c)
      (1 / 2 ^ 290 + 834 / ↑Cryptix.CertiAkita.Fp128.q ^ 2)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.joint_rate_sq

/--
info: @Cryptix.CertiAkita.LinkCombined.test_iff_sum : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {c :
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {x :
    Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    Cryptix.CertiAkita.LinkCombined.Fixed t axes c x →
      ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t),
        Cryptix.CertiAkita.LinkCombined.Test X c x ↔
          Cryptix.CertiAkita.LinkKernel.claim t =
            Cryptix.CertiAkita.LinkCombined.dot X (Cryptix.CertiAkita.LinkCombined.atWeight t axes x.1.1)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.test_iff_sum

/--
info: @Cryptix.CertiAkita.LinkCombined.test_iff_initial : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {c :
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {x :
    Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    Cryptix.CertiAkita.LinkCombined.Fixed t axes c x →
      ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t),
        Cryptix.CertiAkita.LinkCombined.Test X c x ↔
          Cryptix.CertiAkita.Fp128.Ext.scalar (Cryptix.CertiAkita.LinkKernel.initial t) =
            Cryptix.CertiAkita.LinkCombined.dot X (Cryptix.CertiAkita.LinkCombined.atWeight t axes x.1.1)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.test_iff_initial

/--
info: @Cryptix.CertiAkita.LinkCombined.check_or_miss : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {c :
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {x :
    Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {value : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    Cryptix.CertiAkita.LinkCombined.Fixed t axes c x →
      ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t),
        Cryptix.CertiAkita.LinkKernel.check t axes value = true →
          Cryptix.CertiAkita.Fp128.Ext.scalar value = Cryptix.CertiAkita.LinkCombined.mle t X →
            Cryptix.CertiAkita.LinkCombined.WeightExact t axes x.1.1 →
              Cryptix.CertiAkita.LinkCombined.Test X c x ∨
                Cryptix.CertiAkita.LinkCombined.SumcheckMiss t X (Cryptix.CertiAkita.LinkCombined.atWeight t axes x.1.1)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.check_or_miss

/--
info: @Cryptix.CertiAkita.LinkCombined.check_to_test : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {c :
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {x :
    Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {value : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    Cryptix.CertiAkita.LinkCombined.Fixed t axes c x →
      ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t),
        Cryptix.CertiAkita.LinkKernel.check t axes value = true →
          Cryptix.CertiAkita.Fp128.Ext.scalar value = Cryptix.CertiAkita.LinkCombined.mle t X →
            (Cryptix.CertiAkita.LinkCombined.SignBits t x.1.1 →
                Cryptix.CertiAkita.LinkCombined.WeightExact t axes x.1.1) →
              ¬Cryptix.CertiAkita.LinkCombined.SumcheckMiss t X
                    (Cryptix.CertiAkita.LinkCombined.atWeight t axes x.1.1) →
                Cryptix.CertiAkita.LinkCombined.Test X c x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.check_to_test

/--
info: @Cryptix.CertiAkita.LinkCombined.correct_target : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {c :
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {x :
    Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
  Cryptix.CertiAkita.LinkCombined.Fixed t axes c x →
    Cryptix.CertiAkita.LinkAxis.Receipt t o axes →
      ∀ {X : Cryptix.CertiAkita.LinkCombined.Matrix t},
        Cryptix.CertiAkita.LinkCombined.Correct X c x.1 →
          Cryptix.CertiAkita.LinkAxis.mixedTarget t o =
            Cryptix.CertiAkita.LinkLift.weighted X (Cryptix.CertiAkita.LinkAxis.low t o)
              (Cryptix.CertiAkita.LinkAxis.high t o)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.correct_target

/--
info: @Cryptix.CertiAkita.LinkCombined.checked_target_or_failure : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {c :
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {x :
    Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {value : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    Cryptix.CertiAkita.LinkAxis.Receipt t o axes →
      Cryptix.CertiAkita.LinkCombined.Fixed t axes c x →
        ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t),
          Cryptix.CertiAkita.LinkKernel.check t axes value = true →
            Cryptix.CertiAkita.Fp128.Ext.scalar value = Cryptix.CertiAkita.LinkCombined.mle t X →
              (Cryptix.CertiAkita.LinkCombined.SignBits t x.1.1 →
                  Cryptix.CertiAkita.LinkCombined.WeightExact t axes x.1.1) →
                Cryptix.CertiAkita.LinkCombined.SumcheckMiss t X
                    (Cryptix.CertiAkita.LinkCombined.atWeight t axes x.1.1) ∨
                  Cryptix.CertiAkita.LinkCombined.Test X c x ∧ Cryptix.CertiAkita.LinkCombined.Invalid X c x.1 ∨
                    (∀ (i j : Cryptix.CertiAkita.LinkAxis.Index t), Cryptix.CertiAkita.LinkSign.Small (4 * X i j)) ∧
                      Cryptix.CertiAkita.LinkAxis.mixedTarget t o =
                        Cryptix.CertiAkita.LinkLift.weighted X (Cryptix.CertiAkita.LinkAxis.low t o)
                          (Cryptix.CertiAkita.LinkAxis.high t o)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.checked_target_or_failure

/--
info: @Cryptix.CertiAkita.LinkCombined.Correct.reduce : ∀ {I J L : Type} [inst : Fintype I] [inst_1 : Fintype J]
  {X : I → J → Cryptix.CertiAkita.LinkSign.K} {c : Cryptix.CertiAkita.LinkCombined.Claims I J L}
  {u : Cryptix.CertiAkita.LinkCombined.Prefix I J L},
  Cryptix.CertiAkita.LinkCombined.Correct X c u →
    Cryptix.CertiAkita.LinkLift.reduce (c.moments u.1) = Cryptix.CertiAkita.LinkLift.weighted X (c.a u.1) (c.b u.1)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.Correct.reduce

/--
info: @Cryptix.CertiAkita.LinkCombined.small_cells : ∀ {I J : Type} {X : I → J → Cryptix.CertiAkita.LinkSign.K},
  ¬Cryptix.CertiAkita.LinkSign.Bad X → ∀ (i : I) (j : J), Cryptix.CertiAkita.LinkSign.Small (4 * X i j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.small_cells

/--
info: @Cryptix.CertiAkita.LinkCombined.correct_of_checks : ∀ {I J L : Type} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : Field L] {φ : Cryptix.CertiAkita.LinkSign.K →+* L} {X : I → J → Cryptix.CertiAkita.LinkSign.K}
  {c : Cryptix.CertiAkita.LinkCombined.Claims I J L} {x : Cryptix.CertiAkita.LinkCombined.Sample I J L},
  Cryptix.CertiAkita.LinkCombined.Accept φ X c x →
    ¬Cryptix.CertiAkita.LinkCombined.SignMiss X x.1.1 →
      ¬Cryptix.CertiAkita.LinkCombined.MomentMiss X c x.1 →
        ¬Cryptix.CertiAkita.LinkSign.Wrong X x.1.1 (c.reports x.1) → Cryptix.CertiAkita.LinkCombined.Correct X c x.1
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.correct_of_checks

/--
info: @Cryptix.CertiAkita.LinkCombined.coordinate_bound : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t → ∀ (i : Cryptix.CertiAkita.LinkAxis.Index t), ↑i < 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.coordinate_bound

/--
info: @Cryptix.CertiAkita.LinkCombined.sample_signs : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    Cryptix.CertiAkita.LinkCombined.SignBits t (Cryptix.CertiAkita.LinkCombined.sampleSigns t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.sample_signs

/--
info: @Cryptix.CertiAkita.LinkCombined.SignBits.eq_sample : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {draws : Cryptix.CertiAkita.LinkCombined.Draws t},
  Cryptix.CertiAkita.LinkCombined.SignBits t draws → draws = Cryptix.CertiAkita.LinkCombined.sampleSigns t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.SignBits.eq_sample

/--
info: @Cryptix.CertiAkita.LinkCombined.Fixed.sample_eq : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {c :
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {x :
    Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K},
  Cryptix.CertiAkita.LinkCombined.Fixed t axes c x → x = Cryptix.CertiAkita.LinkCombined.sample t
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.Fixed.sample_eq

/--
info: @Cryptix.CertiAkita.LinkCombined.Fixed.unique : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {c :
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {x y :
    Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K},
  Cryptix.CertiAkita.LinkCombined.Fixed t axes c x → Cryptix.CertiAkita.LinkCombined.Fixed t axes c y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.Fixed.unique

/--
info: @Cryptix.CertiAkita.LinkCombined.Matches.fixed : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {c :
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    Cryptix.CertiAkita.LinkCombined.Matches t axes c →
      Cryptix.CertiAkita.LinkCombined.Fixed t axes c (Cryptix.CertiAkita.LinkCombined.sample t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.Matches.fixed

/--
info: @Cryptix.CertiAkita.LinkCombined.fixed_iff : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {c :
    Cryptix.CertiAkita.LinkCombined.Claims (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K}
  {x :
    Cryptix.CertiAkita.LinkCombined.Sample (Cryptix.CertiAkita.LinkAxis.Index t) (Cryptix.CertiAkita.LinkAxis.Index t)
      Cryptix.CertiAkita.LinkSign.K},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    (Cryptix.CertiAkita.LinkCombined.Fixed t axes c x ↔
      x = Cryptix.CertiAkita.LinkCombined.sample t ∧ Cryptix.CertiAkita.LinkCombined.Matches t axes c)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.fixed_iff

/--
info: @Cryptix.CertiAkita.LinkCombined.rank_one : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (u f : I → Cryptix.CertiAkita.LinkSign.K) (v g : J → Cryptix.CertiAkita.LinkSign.K),
  ∑ i, ∑ j, u i * v j * f i * g j = (∑ i, u i * f i) * ∑ j, v j * g j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.rank_one

/--
info: @Cryptix.CertiAkita.LinkCombined.rank_one_probe : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (u : I → Cryptix.CertiAkita.LinkSign.K) (v : J → Cryptix.CertiAkita.LinkSign.K)
  (draws : Cryptix.CertiAkita.LinkSign.Signs I J) (k : Fin 704),
  Cryptix.CertiAkita.LinkSign.observed (fun i j => u i * v j) draws k =
    Cryptix.CertiAkita.LinkCombined.signAxis u (fun k => (draws k).1) k *
      Cryptix.CertiAkita.LinkCombined.signAxis v (fun k => (draws k).2) k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.rank_one_probe

/--
info: @Cryptix.CertiAkita.LinkCombined.right_linear : ∀ {J : Type} [inst : Fintype J] (v : J → Cryptix.CertiAkita.LinkSign.K)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model) (r s : Cryptix.CertiAkita.LinkSign.K) (a : Fin 5),
  ∑ j, v j * Cryptix.CertiAkita.LinkLift.right (B j) r s a =
    ∑ b,
      ↑(Cryptix.CertiAkita.LinkLift.factor a b) * Cryptix.CertiAkita.LinkCombined.linear v B r b *
        s ^ ↑(Cryptix.CertiAkita.LinkLift.slot a b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.right_linear

/--
info: @Cryptix.CertiAkita.LinkCombined.rank_one_moment : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (u : I → Cryptix.CertiAkita.LinkSign.K) (v : J → Cryptix.CertiAkita.LinkSign.K) (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model) (r s : Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiAkita.LinkLift.separated (fun i j => u i * v j) A B r s =
    ∑ a,
      ∑ b,
        ↑(Cryptix.CertiAkita.LinkLift.factor a b) * Cryptix.CertiAkita.LinkCombined.linear u A r a *
            Cryptix.CertiAkita.LinkCombined.linear v B r b *
          s ^ ↑(Cryptix.CertiAkita.LinkLift.slot a b)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.rank_one_moment

/--
info: @Cryptix.CertiAkita.LinkCombined.contract_eq : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (u : I → Cryptix.CertiAkita.LinkSign.K) (v : J → Cryptix.CertiAkita.LinkSign.K) (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model) (draws : Cryptix.CertiAkita.LinkSign.Signs I J)
  (r s w : Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiAkita.LinkCombined.contract u v A B draws r s w =
    ∑ i, ∑ j, u i * v j * Cryptix.CertiAkita.LinkCombined.publicWeight A B draws r s w i j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.contract_eq

/--
info: @Cryptix.CertiAkita.LinkCombined.moment_rate : ∀ {I J L : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  [inst_2 : Fintype I] [inst_3 : Fintype J] [inst_4 : Field L] [inst_5 : Fintype L]
  (φ : Cryptix.CertiAkita.LinkSign.K →+* L) (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J L),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCombined.MomentMiss X c) (130 / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.moment_rate

/--
info: @Cryptix.CertiAkita.LinkCombined.batch_rate : ∀ {I J L : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  [inst_2 : Fintype I] [inst_3 : Fintype J] [inst_4 : Field L] [inst_5 : Fintype L]
  (φ : Cryptix.CertiAkita.LinkSign.K →+* L) (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J L),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun x =>
      Cryptix.CertiAkita.LinkSign.Wrong X x.1.1 (c.reports x.1) ∧
        Cryptix.CertiAkita.LinkCombined.Equality φ X c x.1 x.2)
    (704 / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.batch_rate

/--
info: @Cryptix.CertiAkita.LinkCombined.joint_extension_rate : ∀ {I J L : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  [inst_2 : Fintype I] [inst_3 : Fintype J] [inst_4 : Field L] [inst_5 : Fintype L]
  (φ : Cryptix.CertiAkita.LinkSign.K →+* L) (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J L),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCombined.Miss φ X c)
      (1 / 2 ^ 290 + 130 / ↑(Fintype.card L) + 704 / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.joint_extension_rate

/--
info: @Cryptix.CertiAkita.LinkCombined.compact_rate : ∀ {I J L : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  [inst_2 : Fintype I] [inst_3 : Fintype J] [inst_4 : Field L] [inst_5 : Fintype L]
  (φ : Cryptix.CertiAkita.LinkSign.K →+* L) (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (c : Cryptix.CertiAkita.LinkCombined.Claims I J L),
  Fintype.card I * Fintype.card J ≤ 2 ^ 32 →
    Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCombined.Miss φ X c)
      (1 / 2 ^ 290 + 834 / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.compact_rate

/--
info: @Cryptix.CertiAkita.LinkCombined.point_sizes : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    (Cryptix.CertiAkita.LinkCombined.lowPoint t).size = t.nv / 2 ∧
      (Cryptix.CertiAkita.LinkCombined.highPoint t).size = t.nv / 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.point_sizes

/--
info: @Cryptix.CertiAkita.LinkCombined.lowBasis_table : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (i : Cryptix.CertiAkita.LinkAxis.Index t),
      Cryptix.CertiAkita.Fp128.Ext.scalar
          ((Cryptix.CertiAkita.BookScan.eqs (Cryptix.CertiAkita.LinkCombined.lowPoint t)).getD (↑i) 0) =
        Cryptix.CertiAkita.LinkCombined.lowBasis t i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.lowBasis_table

/--
info: @Cryptix.CertiAkita.LinkCombined.highBasis_table : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (i : Cryptix.CertiAkita.LinkAxis.Index t),
      Cryptix.CertiAkita.Fp128.Ext.scalar
          ((Cryptix.CertiAkita.BookScan.eqs (Cryptix.CertiAkita.LinkCombined.highPoint t)).getD (↑i) 0) =
        Cryptix.CertiAkita.LinkCombined.highBasis t i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.highBasis_table

/--
info: @Cryptix.CertiAkita.LinkCombined.WeightExact.mle_eq : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {axes : Cryptix.CertiAkita.LinkAxis.Axes} {draws : Cryptix.CertiAkita.LinkCombined.Draws t}
  {weight : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkCombined.WeightExact t axes draws →
    Cryptix.CertiAkita.LinkKernel.weight? t axes = some weight →
      Cryptix.CertiAkita.Fp128.Ext.scalar weight =
        Cryptix.CertiAkita.LinkCombined.mle t (Cryptix.CertiAkita.LinkCombined.atWeight t axes draws)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.WeightExact.mle_eq

/--
info: @Cryptix.CertiAkita.LinkCombined.moment_sum : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K) (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model) (r s : Cryptix.CertiAkita.LinkSign.K),
  ∑ i, ∑ j, X i j * (4 * Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.kernel (A i) (B j)) r s) =
    4 * Cryptix.CertiAkita.LinkLift.separated X A B r s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.moment_sum

/--
info: @Cryptix.CertiAkita.LinkCombined.sign_sum : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K) (draws : Cryptix.CertiAkita.LinkSign.Signs I J)
  (w : Cryptix.CertiAkita.LinkSign.K),
  ∑ i, ∑ j, X i j * Cryptix.CertiAkita.LinkCombined.signWeight draws w i j =
    ∑ k, w ^ (↑k + 1) * Cryptix.CertiAkita.LinkSign.observed X draws k
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.sign_sum

/--
info: @Cryptix.CertiAkita.LinkCombined.public_sum : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K) (A : I → Cryptix.CertiFRI.P3.Fp5Model)
  (B : J → Cryptix.CertiFRI.P3.Fp5Model) (draws : Cryptix.CertiAkita.LinkSign.Signs I J)
  (r s w : Cryptix.CertiAkita.LinkSign.K),
  ∑ i, ∑ j, X i j * Cryptix.CertiAkita.LinkCombined.publicWeight A B draws r s w i j =
    Cryptix.CertiAkita.LinkSign.mix (4 * Cryptix.CertiAkita.LinkLift.separated X A B r s)
      (Cryptix.CertiAkita.LinkSign.observed X draws) w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.public_sum

/--
info: @Cryptix.CertiAkita.LinkCombined.fault_rate : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (h : Cryptix.CertiAkita.LinkAxis.Domain t o)
  (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (c : Cryptix.CertiAkita.LinkCombined.Strategy t),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkCombined.Fault h X c) Cryptix.CertiAkita.LinkCombined.price
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.fault_rate

/--
info: @Cryptix.CertiAkita.LinkCombined.outcome : ∀ {t : Cryptix.CertiAkita.LinkWire.Transcript}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {nv : ℕ} {ctx root air wire : ByteArray}
  {axes : Cryptix.CertiAkita.LinkAxis.Axes} {value : Cryptix.CertiAkita.Fp128.F},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    ∀ (a : Cryptix.CertiAkita.LinkAxis.Receipt t o axes),
      Cryptix.CertiAkita.LinkKernel.check t axes value = true →
        ∀ (X : Cryptix.CertiAkita.LinkCombined.Matrix t) (c : Cryptix.CertiAkita.LinkCombined.Strategy t),
          Cryptix.CertiAkita.LinkCombined.Matches t axes (c (Cryptix.CertiAkita.LinkAxis.mixer t)) →
            Cryptix.CertiAkita.LinkCombined.Outcome a value X c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.outcome

/--
info: Cryptix.CertiAkita.LinkSign.eps_704 : (3 / 4) ^ 704 ≤ 1 / 2 ^ 290
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.eps_704

/--
info: @Cryptix.CertiAkita.LinkSign.rate_704 : ∀ {I : Type u_1} {J : Type u_2} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  [inst_2 : Fintype I] [inst_3 : Fintype J] (X : I → J → Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiAkita.LinkSign.Bad X →
    Cryptix.CertiFRI.Oracle.FractionLE (fun draws => ∀ (j : Fin 704), Cryptix.CertiAkita.LinkSign.Good X (draws j))
      (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.rate_704

/--
info: @Cryptix.CertiAkita.LinkSign.false_accept_704 : ∀ {I : Type u_1} {J : Type u_2} [inst : DecidableEq I]
  [inst_1 : DecidableEq J] [inst_2 : Fintype I] [inst_3 : Fintype J] (X : I → J → Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun draws => Cryptix.CertiAkita.LinkSign.Bad X ∧ ∀ (j : Fin 704), Cryptix.CertiAkita.LinkSign.Good X (draws j))
    (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.false_accept_704

/--
info: @Cryptix.CertiAkita.LinkSign.reported_rate : ∀ {I : Type u_1} {J : Type u_2} [inst : DecidableEq I]
  [inst_1 : DecidableEq J] [inst_2 : Fintype I] [inst_3 : Fintype J] (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (report : (Fin 704 → Cryptix.CertiAkita.LinkSign.Draw I J) → Fin 704 → ℤ),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun draws =>
      Cryptix.CertiAkita.LinkSign.Bad X ∧
        ∀ (j : Fin 704),
          (report draws j).natAbs ≤ 2 ^ 83 ∧
            ↑(report draws j) = Cryptix.CertiAkita.LinkSign.probe X (draws j).1 (draws j).2)
    (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.reported_rate

/--
info: @Cryptix.CertiAkita.LinkSign.correct_good : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  {n : ℕ} {X : I → J → Cryptix.CertiAkita.LinkSign.K} {draws : Fin n → Cryptix.CertiAkita.LinkSign.Draw I J}
  {reports : Fin n → ℤ},
  (∀ (j : Fin n), (reports j).natAbs ≤ 2 ^ 83) →
    ¬Cryptix.CertiAkita.LinkSign.Wrong X draws reports → ∀ (j : Fin n), Cryptix.CertiAkita.LinkSign.Good X (draws j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.correct_good

/--
info: @Cryptix.CertiAkita.LinkSign.probe_rate : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K) (draws : Fin 704 → Cryptix.CertiAkita.LinkSign.Draw I J)
  (reports : Fin 704 → ℤ) (c d : Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiAkita.LinkSign.Wrong X draws reports →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun w =>
        Cryptix.CertiAkita.LinkSign.mix c (Cryptix.CertiAkita.LinkSign.claimed reports) w =
          Cryptix.CertiAkita.LinkSign.mix d (Cryptix.CertiAkita.LinkSign.observed X draws) w)
      (704 / ↑Cryptix.CertiAkita.Fp128.q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.probe_rate

/--
info: @Cryptix.CertiAkita.LinkSign.probe_gap_rate : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K) (draws : Fin 704 → Cryptix.CertiAkita.LinkSign.Draw I J)
  (reports : Fin 704 → ℤ) (c : Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiAkita.LinkSign.Wrong X draws reports →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun w =>
        c +
            ∑ j,
              w ^ (↑j + 1) *
                (Cryptix.CertiAkita.LinkSign.claimed reports j - Cryptix.CertiAkita.LinkSign.observed X draws j) =
          0)
      (704 / ↑Cryptix.CertiAkita.Fp128.q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.probe_gap_rate

/--
info: @Cryptix.CertiAkita.LinkSign.probe_extension_rate : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I]
  [inst_1 : Fintype J] {L : Type u_3} [inst_2 : Field L] [inst_3 : Fintype L] (φ : Cryptix.CertiAkita.LinkSign.K →+* L)
  (X : I → J → Cryptix.CertiAkita.LinkSign.K) (draws : Fin 704 → Cryptix.CertiAkita.LinkSign.Draw I J)
  (reports : Fin 704 → ℤ) (c d : L),
  Cryptix.CertiAkita.LinkSign.Wrong X draws reports →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun w =>
        Cryptix.CertiAkita.LinkSign.mix c (⇑φ ∘ Cryptix.CertiAkita.LinkSign.claimed reports) w =
          Cryptix.CertiAkita.LinkSign.mix d (⇑φ ∘ Cryptix.CertiAkita.LinkSign.observed X draws) w)
      (704 / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.probe_extension_rate

/--
info: Cryptix.CertiAkita.LinkSign.sign_not : ∀ (b : Bool),
  (Cryptix.CertiAkita.LinkSign.sign !b) = -Cryptix.CertiAkita.LinkSign.sign b
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.sign_not

/--
info: @Cryptix.CertiAkita.LinkSign.centered : ∀ {x : Cryptix.CertiAkita.LinkSign.K} {z : ℤ},
  z.natAbs ≤ 2 ^ 85 → ↑z = x → ZMod.valMinAbs x = z
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.centered

/--
info: Cryptix.CertiAkita.LinkSign.small_iff : ∀ (x : Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiAkita.LinkSign.Small x ↔ (ZMod.valMinAbs x).natAbs ≤ 2 ^ 85
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.small_iff

/--
info: Cryptix.CertiAkita.LinkSign.small_sign : ∀ (x : Cryptix.CertiAkita.LinkSign.K) (b : Bool),
  Cryptix.CertiAkita.LinkSign.Small (x * Cryptix.CertiAkita.LinkSign.sign b) ↔ Cryptix.CertiAkita.LinkSign.Small x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.small_sign

/--
info: @Cryptix.CertiAkita.LinkSign.four_small : ∀ {w x y z : Cryptix.CertiAkita.LinkSign.K},
  (ZMod.valMinAbs w).natAbs ≤ 2 ^ 83 →
    (ZMod.valMinAbs x).natAbs ≤ 2 ^ 83 →
      (ZMod.valMinAbs y).natAbs ≤ 2 ^ 83 →
        (ZMod.valMinAbs z).natAbs ≤ 2 ^ 83 → Cryptix.CertiAkita.LinkSign.Small (w - x - y + z)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.four_small

/--
info: @Cryptix.CertiAkita.LinkSign.toggle_twice : ∀ {I : Type u_1} [inst : DecidableEq I] (i : I) (a : I → Bool),
  Cryptix.CertiAkita.LinkSign.toggle i (Cryptix.CertiAkita.LinkSign.toggle i a) = a
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.toggle_twice

/--
info: @Cryptix.CertiAkita.LinkSign.good_of_cast : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  {X : I → J → Cryptix.CertiAkita.LinkSign.K} {u : Cryptix.CertiAkita.LinkSign.Draw I J} {s : ℤ},
  s.natAbs ≤ 2 ^ 83 → ↑s = Cryptix.CertiAkita.LinkSign.probe X u.1 u.2 → Cryptix.CertiAkita.LinkSign.Good X u
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.good_of_cast

/--
info: @Cryptix.CertiAkita.LinkSign.good_iff : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K) (u : Cryptix.CertiAkita.LinkSign.Draw I J),
  Cryptix.CertiAkita.LinkSign.Good X u ↔ ∃ s, s.natAbs ≤ 2 ^ 83 ∧ ↑s = Cryptix.CertiAkita.LinkSign.probe X u.1 u.2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.good_iff

/--
info: @Cryptix.CertiAkita.LinkSign.all_centered : ∀ {I : Type u_1} {J : Type u_2} {X : I → J → Cryptix.CertiAkita.LinkSign.K},
  ¬Cryptix.CertiAkita.LinkSign.Bad X → ∀ (i : I) (j : J), (ZMod.valMinAbs (4 * X i j)).natAbs ≤ 2 ^ 85
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.all_centered

/--
info: @Cryptix.CertiAkita.LinkSign.alternating : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : DecidableEq I] [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.LinkSign.K) (i : I) (j : J)
  (a : I → Bool) (b : J → Bool),
  Cryptix.CertiAkita.LinkSign.probe X a b -
          Cryptix.CertiAkita.LinkSign.probe X (Cryptix.CertiAkita.LinkSign.toggle i a) b -
        Cryptix.CertiAkita.LinkSign.probe X a (Cryptix.CertiAkita.LinkSign.toggle j b) +
      Cryptix.CertiAkita.LinkSign.probe X (Cryptix.CertiAkita.LinkSign.toggle i a)
        (Cryptix.CertiAkita.LinkSign.toggle j b) =
    4 * X i j * Cryptix.CertiAkita.LinkSign.sign (a i) * Cryptix.CertiAkita.LinkSign.sign (b j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.alternating

/--
info: @Cryptix.CertiAkita.LinkSign.four : ∀ {I : Type u_1} {J : Type u_2} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : DecidableEq I] [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.LinkSign.K) (i : I) (j : J)
  (a : I → Bool) (b : J → Bool),
  Cryptix.CertiAkita.LinkSign.Good X (a, b) →
    Cryptix.CertiAkita.LinkSign.Good X (Cryptix.CertiAkita.LinkSign.toggle i a, b) →
      Cryptix.CertiAkita.LinkSign.Good X (a, Cryptix.CertiAkita.LinkSign.toggle j b) →
        Cryptix.CertiAkita.LinkSign.Good X
            (Cryptix.CertiAkita.LinkSign.toggle i a, Cryptix.CertiAkita.LinkSign.toggle j b) →
          Cryptix.CertiAkita.LinkSign.Small (4 * X i j)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.four

/--
info: @Cryptix.CertiAkita.LinkSign.conditional_rate : ∀ {A : Type u_1} {B : Type u_2} [inst : Fintype A] [inst_1 : Fintype B]
  (P : A → B → Prop) {ε : ℝ},
  (∀ (a : A), Cryptix.CertiFRI.Oracle.FractionLE (P a) ε) → Cryptix.CertiFRI.Oracle.FractionLE (fun u => P u.1 u.2) ε
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.conditional_rate

/--
info: @Cryptix.CertiAkita.LinkSign.joint_rate : ∀ {I J L : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  [inst_2 : Fintype I] [inst_3 : Fintype J] [inst_4 : Field L] [inst_5 : Fintype L]
  (φ : Cryptix.CertiAkita.LinkSign.K →+* L) (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (report : Cryptix.CertiAkita.LinkSign.Signs I J → Fin 704 → ℤ) (c d : Cryptix.CertiAkita.LinkSign.Signs I J → L),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkSign.Miss φ X report c d)
    (1 / 2 ^ 290 + 704 / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.joint_rate

/--
info: @Cryptix.CertiAkita.LinkSign.probe_rate_sq : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  (X : I → J → Cryptix.CertiAkita.LinkSign.K) (draws : Cryptix.CertiAkita.LinkSign.Signs I J) (reports : Fin 704 → ℤ)
  (c d : Cryptix.CertiAkita.LinkSign.K2),
  Cryptix.CertiAkita.LinkSign.Wrong X draws reports →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun w =>
        Cryptix.CertiAkita.LinkSign.mix c
            (⇑Cryptix.CertiAkita.LinkSign.lift ∘ Cryptix.CertiAkita.LinkSign.claimed reports) w =
          Cryptix.CertiAkita.LinkSign.mix d
            (⇑Cryptix.CertiAkita.LinkSign.lift ∘ Cryptix.CertiAkita.LinkSign.observed X draws) w)
      (704 / ↑Cryptix.CertiAkita.Fp128.q ^ 2)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.probe_rate_sq

/--
info: @Cryptix.CertiAkita.LinkSign.joint_rate_fp128 : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : DecidableEq I] [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (report : Cryptix.CertiAkita.LinkSign.Signs I J → Fin 704 → ℤ)
  (c d : Cryptix.CertiAkita.LinkSign.Signs I J → Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiFRI.Oracle.FractionLE
    (fun u =>
      Cryptix.CertiAkita.LinkSign.Bad X ∧
        (∀ (i : Fin 704), (report u.1 i).natAbs ≤ 2 ^ 83) ∧
          Cryptix.CertiAkita.LinkSign.mix (c u.1) (Cryptix.CertiAkita.LinkSign.claimed (report u.1)) u.2 =
            Cryptix.CertiAkita.LinkSign.mix (d u.1) (Cryptix.CertiAkita.LinkSign.observed X u.1) u.2)
    (1 / 2 ^ 290 + 704 / ↑Cryptix.CertiAkita.Fp128.q)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.joint_rate_fp128

/--
info: @Cryptix.CertiAkita.LinkSign.joint_rate_fp128_sq : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : DecidableEq I] [inst_3 : DecidableEq J] (X : I → J → Cryptix.CertiAkita.LinkSign.K)
  (report : Cryptix.CertiAkita.LinkSign.Signs I J → Fin 704 → ℤ)
  (c d : Cryptix.CertiAkita.LinkSign.Signs I J → Cryptix.CertiAkita.LinkSign.K2),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkSign.Miss Cryptix.CertiAkita.LinkSign.lift X report c d)
    (1 / 2 ^ 290 + 704 / ↑Cryptix.CertiAkita.Fp128.q ^ 2)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.joint_rate_fp128_sq

/--
info: @Cryptix.CertiAkita.LinkSign.power_eval : ∀ {L : Type u_1} [inst : Field L] {n : ℕ} (c : L) (xs : Fin n → L) (w : L),
  Polynomial.eval w (Cryptix.CertiAkita.LinkSign.powerPoly c xs) = Cryptix.CertiAkita.LinkSign.mix c xs w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.power_eval

/--
info: @Cryptix.CertiAkita.LinkSign.power_degree : ∀ {L : Type u_1} [inst : Field L] {n : ℕ} (c : L) (xs : Fin n → L),
  (Cryptix.CertiAkita.LinkSign.powerPoly c xs).natDegree ≤ n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.power_degree

/--
info: @Cryptix.CertiAkita.LinkSign.power_constant : ∀ {L : Type u_1} [inst : Field L] {n : ℕ} (c : L) (xs : Fin n → L),
  (Cryptix.CertiAkita.LinkSign.powerPoly c xs).coeff 0 = c
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.power_constant

/--
info: @Cryptix.CertiAkita.LinkSign.power_coeff : ∀ {L : Type u_1} [inst : Field L] {n : ℕ} (c : L) (xs : Fin n → L)
  (j : Fin n), (Cryptix.CertiAkita.LinkSign.powerPoly c xs).coeff (↑j + 1) = xs j
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.power_coeff

/--
info: @Cryptix.CertiAkita.LinkSign.power_ne : ∀ {L : Type u_1} [inst : Field L] {n : ℕ} (c d : L) (xs ys : Fin n → L),
  (∃ i, xs i ≠ ys i) → Cryptix.CertiAkita.LinkSign.powerPoly c xs ≠ Cryptix.CertiAkita.LinkSign.powerPoly d ys
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.power_ne

/--
info: @Cryptix.CertiAkita.LinkSign.power_roots : ∀ {L : Type u_1} [inst : Field L] {n : ℕ} (c d : L) (xs ys : Fin n → L),
  (∃ i, xs i ≠ ys i) →
    ∃ s, s.card ≤ n ∧ ∀ (w : L), Cryptix.CertiAkita.LinkSign.mix c xs w = Cryptix.CertiAkita.LinkSign.mix d ys w → w ∈ s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.power_roots

/--
info: @Cryptix.CertiAkita.LinkSign.power_rate : ∀ {L : Type u_1} [inst : Field L] {n : ℕ} [inst_1 : Fintype L] (c d : L)
  (xs ys : Fin n → L),
  (∃ i, xs i ≠ ys i) →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun w => Cryptix.CertiAkita.LinkSign.mix c xs w = Cryptix.CertiAkita.LinkSign.mix d ys w)
      (↑n / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.power_rate

/--
info: @Cryptix.CertiAkita.LinkSign.discrepancy_rate : ∀ {L : Type u_1} [inst : Field L] {n : ℕ} [inst_1 : Fintype L] (c : L)
  (xs : Fin n → L),
  (∃ i, xs i ≠ 0) →
    Cryptix.CertiFRI.Oracle.FractionLE (fun w => c + ∑ i, w ^ (↑i + 1) * xs i = 0) (↑n / ↑(Fintype.card L))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.discrepancy_rate

/--
info: @Cryptix.CertiAkita.LinkSign.four_rate : ∀ {A : Type u_1} [inst : Fintype A] (P : A → Prop) (f g h : A → A),
  Function.Involutive f →
    Function.Involutive g →
      Function.Involutive h →
        (∀ (x : A), P x → P (f x) → P (g x) → P (h x) → False) → Cryptix.CertiFRI.Oracle.FractionLE P (3 / 4)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.four_rate

/--
info: @Cryptix.CertiAkita.LinkSign.one_rate : ∀ {I : Type u_1} {J : Type u_2} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  [inst_2 : Fintype I] [inst_3 : Fintype J] (X : I → J → Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiAkita.LinkSign.Bad X → Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.LinkSign.Good X) (3 / 4)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.one_rate

/--
info: @Cryptix.CertiAkita.LinkSign.independent : ∀ {A : Type u_1} [inst : Fintype A] (P : A → Prop) {ε : ℝ},
  Cryptix.CertiFRI.Oracle.FractionLE P ε →
    ∀ (k : ℕ), Cryptix.CertiFRI.Oracle.FractionLE (fun draws => ∀ (j : Fin k), P (draws j)) (ε ^ k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.independent

/--
info: @Cryptix.CertiAkita.LinkSign.many_rate : ∀ {I : Type u_1} {J : Type u_2} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  [inst_2 : Fintype I] [inst_3 : Fintype J] (X : I → J → Cryptix.CertiAkita.LinkSign.K),
  Cryptix.CertiAkita.LinkSign.Bad X →
    ∀ (k : ℕ),
      Cryptix.CertiFRI.Oracle.FractionLE (fun draws => ∀ (j : Fin k), Cryptix.CertiAkita.LinkSign.Good X (draws j))
        ((3 / 4) ^ k)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkSign.many_rate

/--
info: @Cryptix.CertiAkita.LinkCombined.weight_exact : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {draws : Cryptix.CertiAkita.LinkCombined.Draws t},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    Cryptix.CertiAkita.LinkAxis.Receipt t o axes →
      Cryptix.CertiAkita.LinkCombined.SignBits t draws → Cryptix.CertiAkita.LinkCombined.WeightExact t axes draws
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.weight_exact

/--
info: @Cryptix.CertiAkita.LinkCombined.weight_from_wire : ∀ {nv : ℕ} {ctx root air wire : ByteArray}
  {t : Cryptix.CertiAkita.LinkWire.Transcript} {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult},
  Cryptix.CertiAkita.LinkWire.Receipt nv ctx root air wire t →
    Cryptix.CertiAkita.LinkAxis.Receipt t o axes →
      Cryptix.CertiAkita.LinkCombined.WeightExact t axes (Cryptix.CertiAkita.LinkCombined.sampleSigns t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.weight_from_wire

/--
info: Cryptix.CertiAkita.LinkCombined.axis_limit : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 → 2 ^ (t.nv / 2) ≤ 2 ^ 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.axis_limit

/--
info: Cryptix.CertiAkita.LinkCombined.sample_signs_shape : ∀ (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 → Cryptix.CertiAkita.LinkCombined.SignBits t (Cryptix.CertiAkita.LinkCombined.sampleSigns t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.sample_signs_shape

/--
info: @Cryptix.CertiAkita.LinkCombined.weight_exact_shape : ∀ {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    t.point.size = t.nv →
      ∀ {draws : Cryptix.CertiAkita.LinkCombined.Draws t},
        Cryptix.CertiAkita.LinkAxis.Receipt t o axes →
          Cryptix.CertiAkita.LinkCombined.SignBits t draws → Cryptix.CertiAkita.LinkCombined.WeightExact t axes draws
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.weight_exact_shape

/--
info: @Cryptix.CertiAkita.LinkCombined.weight_shape : ∀ {axes : Cryptix.CertiAkita.LinkAxis.Axes}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} (t : Cryptix.CertiAkita.LinkWire.Transcript),
  t.nv = 30 ∨ t.nv = 32 →
    t.point.size = t.nv →
      Cryptix.CertiAkita.LinkAxis.Receipt t o axes →
        Cryptix.CertiAkita.LinkCombined.WeightExact t axes (Cryptix.CertiAkita.LinkCombined.sampleSigns t)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.LinkCombined.weight_shape

/--
info: 'Cryptix.CertiAkita.LinkCombined.test_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.test_iff

/--
info: 'Cryptix.CertiAkita.LinkCombined.invalid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.invalid_iff

/--
info: 'Cryptix.CertiAkita.LinkCombined.joint_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.joint_rate

/--
info: 'Cryptix.CertiAkita.LinkCombined.false_opening_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.false_opening_rate

/--
info: 'Cryptix.CertiAkita.LinkCombined.joint_rate_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.joint_rate_sq

/--
info: 'Cryptix.CertiAkita.LinkCombined.test_iff_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.test_iff_sum

/--
info: 'Cryptix.CertiAkita.LinkCombined.test_iff_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.test_iff_initial

/--
info: 'Cryptix.CertiAkita.LinkCombined.check_or_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.check_or_miss

/--
info: 'Cryptix.CertiAkita.LinkCombined.check_to_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.check_to_test

/--
info: 'Cryptix.CertiAkita.LinkCombined.correct_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.correct_target

/--
info: 'Cryptix.CertiAkita.LinkCombined.checked_target_or_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.checked_target_or_failure

/--
info: 'Cryptix.CertiAkita.LinkCombined.Correct.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.Correct.reduce

/--
info: 'Cryptix.CertiAkita.LinkCombined.small_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.small_cells

/--
info: 'Cryptix.CertiAkita.LinkCombined.correct_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.correct_of_checks

/--
info: 'Cryptix.CertiAkita.LinkCombined.coordinate_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.coordinate_bound

/--
info: 'Cryptix.CertiAkita.LinkCombined.sample_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.sample_signs

/--
info: 'Cryptix.CertiAkita.LinkCombined.SignBits.eq_sample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.SignBits.eq_sample

/--
info: 'Cryptix.CertiAkita.LinkCombined.Fixed.sample_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.Fixed.sample_eq

/--
info: 'Cryptix.CertiAkita.LinkCombined.Fixed.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.Fixed.unique

/--
info: 'Cryptix.CertiAkita.LinkCombined.Matches.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.Matches.fixed

/--
info: 'Cryptix.CertiAkita.LinkCombined.fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.fixed_iff

/--
info: 'Cryptix.CertiAkita.LinkCombined.rank_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.rank_one

/--
info: 'Cryptix.CertiAkita.LinkCombined.rank_one_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.rank_one_probe

/--
info: 'Cryptix.CertiAkita.LinkCombined.right_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.right_linear

/--
info: 'Cryptix.CertiAkita.LinkCombined.rank_one_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.rank_one_moment

/--
info: 'Cryptix.CertiAkita.LinkCombined.contract_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.contract_eq

/--
info: 'Cryptix.CertiAkita.LinkCombined.moment_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.moment_rate

/--
info: 'Cryptix.CertiAkita.LinkCombined.batch_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.batch_rate

/--
info: 'Cryptix.CertiAkita.LinkCombined.joint_extension_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.joint_extension_rate

/--
info: 'Cryptix.CertiAkita.LinkCombined.compact_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.compact_rate

/--
info: 'Cryptix.CertiAkita.LinkCombined.point_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.point_sizes

/--
info: 'Cryptix.CertiAkita.LinkCombined.lowBasis_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.lowBasis_table

/--
info: 'Cryptix.CertiAkita.LinkCombined.highBasis_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.highBasis_table

/--
info: 'Cryptix.CertiAkita.LinkCombined.WeightExact.mle_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.WeightExact.mle_eq

/--
info: 'Cryptix.CertiAkita.LinkCombined.moment_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.moment_sum

/--
info: 'Cryptix.CertiAkita.LinkCombined.sign_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.sign_sum

/--
info: 'Cryptix.CertiAkita.LinkCombined.public_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.public_sum

/--
info: 'Cryptix.CertiAkita.LinkCombined.fault_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.fault_rate

/--
info: 'Cryptix.CertiAkita.LinkCombined.outcome' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.outcome

/--
info: 'Cryptix.CertiAkita.LinkSign.eps_704' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.eps_704

/--
info: 'Cryptix.CertiAkita.LinkSign.rate_704' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.rate_704

/--
info: 'Cryptix.CertiAkita.LinkSign.false_accept_704' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.false_accept_704

/--
info: 'Cryptix.CertiAkita.LinkSign.reported_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.reported_rate

/--
info: 'Cryptix.CertiAkita.LinkSign.correct_good' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.correct_good

/--
info: 'Cryptix.CertiAkita.LinkSign.probe_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.probe_rate

/--
info: 'Cryptix.CertiAkita.LinkSign.probe_gap_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.probe_gap_rate

/--
info: 'Cryptix.CertiAkita.LinkSign.probe_extension_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.probe_extension_rate

/--
info: 'Cryptix.CertiAkita.LinkSign.sign_not' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.sign_not

/--
info: 'Cryptix.CertiAkita.LinkSign.centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.centered

/--
info: 'Cryptix.CertiAkita.LinkSign.small_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.small_iff

/--
info: 'Cryptix.CertiAkita.LinkSign.small_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.small_sign

/--
info: 'Cryptix.CertiAkita.LinkSign.four_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.four_small

/--
info: 'Cryptix.CertiAkita.LinkSign.toggle_twice' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.toggle_twice

/--
info: 'Cryptix.CertiAkita.LinkSign.good_of_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.good_of_cast

/--
info: 'Cryptix.CertiAkita.LinkSign.good_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.good_iff

/--
info: 'Cryptix.CertiAkita.LinkSign.all_centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.all_centered

/--
info: 'Cryptix.CertiAkita.LinkSign.alternating' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.alternating

/--
info: 'Cryptix.CertiAkita.LinkSign.four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.four

/--
info: 'Cryptix.CertiAkita.LinkSign.conditional_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.conditional_rate

/--
info: 'Cryptix.CertiAkita.LinkSign.joint_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.joint_rate

/--
info: 'Cryptix.CertiAkita.LinkSign.probe_rate_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.probe_rate_sq

/--
info: 'Cryptix.CertiAkita.LinkSign.joint_rate_fp128' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.joint_rate_fp128

/--
info: 'Cryptix.CertiAkita.LinkSign.joint_rate_fp128_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.joint_rate_fp128_sq

/--
info: 'Cryptix.CertiAkita.LinkSign.power_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.power_eval

/--
info: 'Cryptix.CertiAkita.LinkSign.power_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.power_degree

/--
info: 'Cryptix.CertiAkita.LinkSign.power_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.power_constant

/--
info: 'Cryptix.CertiAkita.LinkSign.power_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.power_coeff

/--
info: 'Cryptix.CertiAkita.LinkSign.power_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.power_ne

/--
info: 'Cryptix.CertiAkita.LinkSign.power_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.power_roots

/--
info: 'Cryptix.CertiAkita.LinkSign.power_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.power_rate

/--
info: 'Cryptix.CertiAkita.LinkSign.discrepancy_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.discrepancy_rate

/--
info: 'Cryptix.CertiAkita.LinkSign.four_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.four_rate

/--
info: 'Cryptix.CertiAkita.LinkSign.one_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.one_rate

/--
info: 'Cryptix.CertiAkita.LinkSign.independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.independent

/--
info: 'Cryptix.CertiAkita.LinkSign.many_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkSign.many_rate

/--
info: 'Cryptix.CertiAkita.LinkCombined.weight_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.weight_exact

/--
info: 'Cryptix.CertiAkita.LinkCombined.weight_from_wire' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.weight_from_wire

/--
info: 'Cryptix.CertiAkita.LinkCombined.axis_limit' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.axis_limit

/--
info: 'Cryptix.CertiAkita.LinkCombined.sample_signs_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.sample_signs_shape

/--
info: 'Cryptix.CertiAkita.LinkCombined.weight_exact_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.weight_exact_shape

/--
info: 'Cryptix.CertiAkita.LinkCombined.weight_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.LinkCombined.weight_shape
