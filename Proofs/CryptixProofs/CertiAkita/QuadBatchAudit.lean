import CryptixProofs.CertiAkita.QuadSecurity
import CryptixProofs.CertiAkita.QuadWidths

/-! A joint draw, work check and bounded integer comparison. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.QuadDraw.draw? : Cryptix.CertiBlake2b.Digest64 → Option Cryptix.CertiAkita.QuadField.E :=
fun d =>
  have w := Cryptix.CertiAkita.Qrom.unpack d;
  if ↑w.2.2.1 < 2 ^ 104 then
    if re : ↑w.1 < Cryptix.CertiAkita.QuadField.p then
      if im : ↑w.2.1 < Cryptix.CertiAkita.QuadField.p then some { re := ⟨↑w.1, re⟩, im := ⟨↑w.2.1, im⟩ } else none
    else none
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDraw.draw?

/--
info: def Cryptix.CertiAkita.QuadDraw.plain? : Cryptix.CertiBlake2b.Digest64 → Option Cryptix.CertiAkita.QuadField.E :=
fun d =>
  have slots := Cryptix.CertiAkita.Qrom.unpack d;
  if re : ↑slots.1 < Cryptix.CertiAkita.QuadField.p then
    if im : ↑slots.2.1 < Cryptix.CertiAkita.QuadField.p then some { re := ⟨↑slots.1, re⟩, im := ⟨↑slots.2.1, im⟩ }
    else none
  else none
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDraw.plain?

/--
info: def Cryptix.CertiAkita.QuadDraw.post? : (Fin 3 → Cryptix.CertiBlake2b.Digest64) →
  Option (Cryptix.CertiAkita.QuadField.E × Cryptix.CertiAkita.QuadField.E × Cryptix.CertiAkita.QuadField.E) :=
fun v => do
  let r ← Cryptix.CertiAkita.QuadDraw.draw? (v 0)
  let s ← Cryptix.CertiAkita.QuadDraw.plain? (v 1)
  let w ← Cryptix.CertiAkita.QuadDraw.plain? (v 2)
  pure (r, s, w)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDraw.post?

/--
info: @[reducible] def Cryptix.CertiAkita.QuadBatch.Reports : Type :=
Fin 704 → ℤ
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadBatch.Reports

/--
info: def Cryptix.CertiAkita.QuadBatch.Bounded : Cryptix.CertiAkita.QuadBatch.Reports → Prop :=
fun v => ∀ (i : Fin 704), (v i).natAbs ≤ Cryptix.CertiAkita.QuadField.p / 2
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadBatch.Bounded

/--
info: def Cryptix.CertiAkita.QuadBatch.centered : (Fin 704 → Cryptix.CertiAkita.QuadField.K) →
  Cryptix.CertiAkita.QuadBatch.Reports :=
fun z i => ZMod.valMinAbs (z i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadBatch.centered

/--
info: def Cryptix.CertiAkita.QuadBatch.eval : Cryptix.CertiAkita.LinkLift.Diagonals →
  Cryptix.CertiAkita.QuadBatch.Reports →
    Cryptix.CertiAkita.QuadField.L →
      Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L :=
fun d v r s w => Cryptix.CertiAkita.LinkLift.evalAt d r s + ∑ i, w ^ (↑i + 1) * ↑(v i)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadBatch.eval

/--
info: def Cryptix.CertiAkita.QuadBatch.component : Cryptix.CertiAkita.QuadWire.Header →
  Fin 5 → Cryptix.CertiAkita.QuadField.E :=
fun t k =>
  Cryptix.CertiAkita.QuadWire.horner t.r
    (t.moments.extract (↑k * Cryptix.CertiAkita.LinkWire.momentCount)
      ((↑k + 1) * Cryptix.CertiAkita.LinkWire.momentCount))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadBatch.component

/--
info: def Cryptix.CertiAkita.QuadBatch.constant : Cryptix.CertiAkita.QuadWire.Header → Cryptix.CertiAkita.QuadField.E :=
fun t => Array.foldr (fun v acc => v + t.s * acc) 0 (Array.ofFn (Cryptix.CertiAkita.QuadBatch.component t))
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadBatch.constant

/--
info: def Cryptix.CertiAkita.QuadBatch.RowsAgree : Cryptix.CertiAkita.LinkLift.Diagonals →
  Cryptix.CertiAkita.LinkLift.Diagonals → Cryptix.CertiAkita.QuadField.L → Prop :=
fun d d' r => d ≠ d' ∧ ∀ (k : Fin 5), Cryptix.CertiAkita.LinkLift.row d r k = Cryptix.CertiAkita.LinkLift.row d' r k
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadBatch.RowsAgree

/--
info: def Cryptix.CertiAkita.QuadBatch.MomentsAgree : Cryptix.CertiAkita.LinkLift.Diagonals →
  Cryptix.CertiAkita.LinkLift.Diagonals → Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L → Prop :=
fun d d' r s => d ≠ d' ∧ Cryptix.CertiAkita.LinkLift.evalAt d r s = Cryptix.CertiAkita.LinkLift.evalAt d' r s
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadBatch.MomentsAgree

/--
info: def Cryptix.CertiAkita.QuadBatch.Collision : Cryptix.CertiAkita.LinkLift.Diagonals →
  Cryptix.CertiAkita.LinkLift.Diagonals →
    Cryptix.CertiAkita.QuadBatch.Reports →
      Cryptix.CertiAkita.QuadBatch.Reports →
        Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L → Prop :=
fun d d' v v' r s w => Cryptix.CertiAkita.QuadBatch.eval d v r s w = Cryptix.CertiAkita.QuadBatch.eval d' v' r s w
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadBatch.Collision

/--
info: def Cryptix.CertiAkita.QuadDraw.cost : ℕ → ℝ :=
fun Q =>
  Cryptix.CertiAkita.Qrom.Chain.price Q 3 (834 / 2 ^ 280) +
        32 * 128 * Cryptix.CertiAkita.Qrom.Chain.price Q 35 (2 / 2 ^ 280) +
      Cryptix.CertiAkita.Qrom.Chain.price Q 2 (19 / 2 ^ 300) +
    Cryptix.CertiAkita.Qrom.Chain.price Q 2 (1 / 2 ^ 290)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDraw.cost

/--
info: @[reducible] def Cryptix.CertiAkita.QuadDraw.Spare : Type :=
Fin (2 ^ 104) × Cryptix.CertiAkita.Qrom.Word
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDraw.Spare

/--
info: def Cryptix.CertiAkita.QuadDraw.join : Cryptix.CertiAkita.QuadField.E × Cryptix.CertiAkita.QuadDraw.Spare →
  Cryptix.CertiBlake2b.Digest64 :=
fun v =>
  Cryptix.CertiAkita.Qrom.words.symm
    (Cryptix.CertiAkita.QuadDraw.widen✝ v.1.re, Cryptix.CertiAkita.QuadDraw.widen✝ v.1.im,
      ⟨↑v.2.1, Cryptix.CertiAkita.QuadDraw.join._proof_1 v⟩, v.2.2)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDraw.join

/--
info: def Cryptix.CertiAkita.QuadDraw.Limited : {U : Type} → (U → Prop) → ℕ → Prop :=
fun {U} P n => ∃ s, s.card ≤ n ∧ ∀ (x : U), P x → x ∈ s
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDraw.Limited

/--
info: @[reducible] def Cryptix.CertiAkita.QuadFault.Source : Type :=
Cryptix.CertiFRI.P3.Digest64 → ℕ → ℕ → Cryptix.CertiAkita.QuadField.K
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFault.Source

/--
info: def Cryptix.CertiAkita.QuadFault.matrix : Cryptix.CertiAkita.QuadFault.Source →
  Cryptix.CertiFRI.P3.Digest64 → (t : Cryptix.CertiAkita.QuadWire.Header) → Cryptix.CertiAkita.QuadDot.Base t.nv :=
fun X root t i j => X root ↑i ↑j
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFault.matrix

/--
info: structure Cryptix.CertiAkita.QuadFault.Case : Type
number of parameters: 0
fields:
  Cryptix.CertiAkita.QuadFault.Case.pre : Cryptix.CertiAkita.QuadWire.Header
  Cryptix.CertiAkita.QuadFault.Case.moments : Cryptix.CertiAkita.LinkLift.Diagonals
  Cryptix.CertiAkita.QuadFault.Case.trueReports : Fin 704 → Cryptix.CertiAkita.QuadField.K
constructor:
  Cryptix.CertiAkita.QuadFault.Case.mk (pre : Cryptix.CertiAkita.QuadWire.Header)
    (moments : Cryptix.CertiAkita.LinkLift.Diagonals) (trueReports : Fin 704 → Cryptix.CertiAkita.QuadField.K) :
    Cryptix.CertiAkita.QuadFault.Case
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFault.Case

/--
info: def Cryptix.CertiAkita.QuadFault.chooseCase : Cryptix.CertiAkita.QuadFault.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.QuadPath.PostSide →
        Cryptix.CertiAkita.LinkDigest.Seed →
          Cryptix.CertiAkita.QuadPath.Bind → Option Cryptix.CertiAkita.QuadFault.Case :=
fun X A x G a b => do
  let o ← Cryptix.CertiAkita.LinkCoin.air? A x a
  let nv ← Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size
  have C : Cryptix.CertiAkita.QuadWire.Channel :=
    Cryptix.CertiAkita.QuadPath.channel (Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.QuadPath.postPlace G)
  let t ← Cryptix.CertiAkita.QuadHeader.before? nv a b C.gold
  let axes ← Cryptix.CertiAkita.QuadKernel.axes? t o
  have M : Cryptix.CertiAkita.QuadDot.Base t.nv := Cryptix.CertiAkita.QuadFault.matrix X o.root0 t
  pure
      { pre := t, moments := Cryptix.CertiAkita.QuadDot.moments M axes,
        trueReports := Cryptix.CertiAkita.QuadDot.reports C t M }
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFault.chooseCase

/--
info: def Cryptix.CertiAkita.QuadFault.Case.invalid : Cryptix.CertiAkita.QuadFault.Case → Prop :=
fun c =>
  Cryptix.CertiAkita.LinkLift.Bounded c.moments ∧ Cryptix.CertiAkita.LinkLift.unflatten c.pre.moments ≠ c.moments ∨
    ∃ i, ↑(Cryptix.CertiAkita.QuadHeader.reports c.pre i) ≠ c.trueReports i
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFault.Case.invalid

/--
info: def Cryptix.CertiAkita.QuadFault.Case.collision : Cryptix.CertiAkita.QuadFault.Case →
  Cryptix.CertiAkita.Qrom.Chain.Row 2 → Prop :=
fun c v =>
  ∃ r s w,
    Cryptix.CertiAkita.QuadDraw.post? v = some (r, s, w) ∧
      Cryptix.CertiAkita.QuadBatch.eval (Cryptix.CertiAkita.LinkLift.unflatten c.pre.moments)
          (Cryptix.CertiAkita.QuadHeader.reports c.pre) (Cryptix.CertiAkita.QuadField.model r)
          (Cryptix.CertiAkita.QuadField.model s) (Cryptix.CertiAkita.QuadField.model w) =
        Cryptix.CertiAkita.LinkSign.mix
          (Cryptix.CertiAkita.LinkLift.evalAt c.moments (Cryptix.CertiAkita.QuadField.model r)
            (Cryptix.CertiAkita.QuadField.model s))
          (fun i => (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (c.trueReports i))
          (Cryptix.CertiAkita.QuadField.model w)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFault.Case.collision

/--
info: def Cryptix.CertiAkita.QuadFault.PostBad : Cryptix.CertiAkita.QuadFault.Source →
  Cryptix.CertiWHIR.WhirHashOracle →
    Cryptix.CertiAkita.WideAir.Public →
      Cryptix.CertiAkita.QuadPath.PostSide →
        Cryptix.CertiAkita.LinkDigest.Seed →
          Cryptix.CertiAkita.QuadPath.Bind → Cryptix.CertiAkita.Qrom.Chain.Row 2 → Prop :=
fun X A x G a b v => ∃ c, Cryptix.CertiAkita.QuadFault.chooseCase X A x G a b = some c ∧ c.invalid ∧ c.collision v
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadFault.PostBad

/--
info: def Cryptix.CertiAkita.QuadDraw.Through : {D U : Type} → (D → Option U) → (U → Prop) → D → Prop :=
fun {D U} select P d => ∃ x, select d = some x ∧ P x
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDraw.Through

/--
info: def Cryptix.CertiAkita.QuadDraw.Triple : {D U : Type} →
  (D → Option U) → (D → Option U) → (U → Prop) → (U → U → Prop) → (U → U → U → Prop) → D × D × D → Prop :=
fun {D U} first plain P R W v =>
  ∃ r s w, first v.1 = some r ∧ plain v.2.1 = some s ∧ plain v.2.2 = some w ∧ (P r ∨ R r s ∨ W r s w)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.QuadDraw.Triple

/--
info: Cryptix.CertiAkita.QuadDraw.draw_iff : ∀ (d : Cryptix.CertiBlake2b.Digest64) (x : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadDraw.draw? d = some x ↔
    ↑(Cryptix.CertiAkita.Qrom.unpack d).1 = ↑x.re ∧
      ↑(Cryptix.CertiAkita.Qrom.unpack d).2.1 = ↑x.im ∧ ↑(Cryptix.CertiAkita.Qrom.unpack d).2.2.1 < 2 ^ 104
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.draw_iff

/--
info: Cryptix.CertiAkita.QuadDraw.plain_iff : ∀ (d : Cryptix.CertiBlake2b.Digest64) (x : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadDraw.plain? d = some x ↔
    ↑(Cryptix.CertiAkita.Qrom.unpack d).1 = ↑x.re ∧ ↑(Cryptix.CertiAkita.Qrom.unpack d).2.1 = ↑x.im
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.plain_iff

/--
info: Cryptix.CertiAkita.QuadDraw.post_iff : ∀ (v : Fin 3 → Cryptix.CertiBlake2b.Digest64)
  (r s w : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadDraw.post? v = some (r, s, w) ↔
    Cryptix.CertiAkita.QuadDraw.draw? (v 0) = some r ∧
      Cryptix.CertiAkita.QuadDraw.plain? (v 1) = some s ∧ Cryptix.CertiAkita.QuadDraw.plain? (v 2) = some w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.post_iff

/--
info: @Cryptix.CertiAkita.QuadBatch.eval_eq : ∀ {d d' : Cryptix.CertiAkita.LinkLift.Diagonals}
  {v v' : Cryptix.CertiAkita.QuadBatch.Reports},
  Cryptix.CertiAkita.LinkLift.Bounded d →
    Cryptix.CertiAkita.LinkLift.Bounded d' →
      Cryptix.CertiAkita.QuadBatch.Bounded v →
        Cryptix.CertiAkita.QuadBatch.Bounded v' →
          ((∀ (r s w : Cryptix.CertiAkita.QuadField.L),
              Cryptix.CertiAkita.QuadBatch.eval d v r s w = Cryptix.CertiAkita.QuadBatch.eval d' v' r s w) ↔
            d = d' ∧ v = v')
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.eval_eq

/--
info: @Cryptix.CertiAkita.QuadBatch.post_rate : ∀ {d d' : Cryptix.CertiAkita.LinkLift.Diagonals}
  {v v' : Cryptix.CertiAkita.QuadBatch.Reports},
  Cryptix.CertiAkita.LinkLift.Bounded d →
    Cryptix.CertiAkita.LinkLift.Bounded d' →
      Cryptix.CertiAkita.QuadBatch.Bounded v →
        Cryptix.CertiAkita.QuadBatch.Bounded v' →
          d ≠ d' ∨ v ≠ v' →
            Cryptix.CertiFRI.Oracle.FractionLE
              (fun z =>
                ∃ r s w,
                  Cryptix.CertiAkita.QuadDraw.post? z = some (r, s, w) ∧
                    Cryptix.CertiAkita.QuadBatch.eval d v (Cryptix.CertiAkita.QuadField.model r)
                        (Cryptix.CertiAkita.QuadField.model s) (Cryptix.CertiAkita.QuadField.model w) =
                      Cryptix.CertiAkita.QuadBatch.eval d' v' (Cryptix.CertiAkita.QuadField.model r)
                        (Cryptix.CertiAkita.QuadField.model s) (Cryptix.CertiAkita.QuadField.model w))
              (834 / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.post_rate

/--
info: @Cryptix.CertiAkita.QuadBatch.centered_post_rate : ∀ {d d' : Cryptix.CertiAkita.LinkLift.Diagonals}
  {v : Cryptix.CertiAkita.QuadBatch.Reports},
  Cryptix.CertiAkita.LinkLift.Bounded d →
    Cryptix.CertiAkita.LinkLift.Bounded d' →
      Cryptix.CertiAkita.QuadBatch.Bounded v →
        ∀ (z : Fin 704 → Cryptix.CertiAkita.QuadField.K),
          d ≠ d' ∨ v ≠ Cryptix.CertiAkita.QuadBatch.centered z →
            Cryptix.CertiFRI.Oracle.FractionLE
              (fun u =>
                ∃ r s w,
                  Cryptix.CertiAkita.QuadDraw.post? u = some (r, s, w) ∧
                    Cryptix.CertiAkita.QuadBatch.eval d v (Cryptix.CertiAkita.QuadField.model r)
                        (Cryptix.CertiAkita.QuadField.model s) (Cryptix.CertiAkita.QuadField.model w) =
                      Cryptix.CertiAkita.LinkSign.mix
                        (Cryptix.CertiAkita.LinkLift.evalAt d' (Cryptix.CertiAkita.QuadField.model r)
                          (Cryptix.CertiAkita.QuadField.model s))
                        (fun i => (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (z i))
                        (Cryptix.CertiAkita.QuadField.model w))
              (834 / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.centered_post_rate

/--
info: @Cryptix.CertiAkita.QuadBatch.field_post_rate : ∀ {d d' : Cryptix.CertiAkita.LinkLift.Diagonals}
  {v : Cryptix.CertiAkita.QuadBatch.Reports},
  Cryptix.CertiAkita.LinkLift.Bounded d →
    Cryptix.CertiAkita.LinkLift.Bounded d' →
      Cryptix.CertiAkita.QuadBatch.Bounded v →
        ∀ (z : Fin 704 → Cryptix.CertiAkita.QuadField.K),
          (d ≠ d' ∨ ∃ i, ↑(v i) ≠ z i) →
            Cryptix.CertiFRI.Oracle.FractionLE
              (fun u =>
                ∃ r s w,
                  Cryptix.CertiAkita.QuadDraw.post? u = some (r, s, w) ∧
                    Cryptix.CertiAkita.QuadBatch.eval d v (Cryptix.CertiAkita.QuadField.model r)
                        (Cryptix.CertiAkita.QuadField.model s) (Cryptix.CertiAkita.QuadField.model w) =
                      Cryptix.CertiAkita.LinkSign.mix
                        (Cryptix.CertiAkita.LinkLift.evalAt d' (Cryptix.CertiAkita.QuadField.model r)
                          (Cryptix.CertiAkita.QuadField.model s))
                        (fun i => (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (z i))
                        (Cryptix.CertiAkita.QuadField.model w))
              (834 / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.field_post_rate

/--
info: Cryptix.CertiAkita.QuadBatch.cap_le : Cryptix.CertiAkita.LinkLift.cap ≤ Cryptix.CertiAkita.QuadField.p / 2
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.cap_le

/--
info: Cryptix.CertiAkita.QuadBatch.centered_bounded : ∀ (z : Fin 704 → Cryptix.CertiAkita.QuadField.K),
  Cryptix.CertiAkita.QuadBatch.Bounded (Cryptix.CertiAkita.QuadBatch.centered z)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.centered_bounded

/--
info: Cryptix.CertiAkita.QuadBatch.centered_cast : ∀ (z : Fin 704 → Cryptix.CertiAkita.QuadField.K) (i : Fin 704),
  ↑(Cryptix.CertiAkita.QuadBatch.centered z i) =
    (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (z i)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.centered_cast

/--
info: Cryptix.CertiAkita.QuadBatch.eval_centered : ∀ (d : Cryptix.CertiAkita.LinkLift.Diagonals)
  (z : Fin 704 → Cryptix.CertiAkita.QuadField.K) (r s w : Cryptix.CertiAkita.QuadField.L),
  Cryptix.CertiAkita.QuadBatch.eval d (Cryptix.CertiAkita.QuadBatch.centered z) r s w =
    Cryptix.CertiAkita.LinkSign.mix (Cryptix.CertiAkita.LinkLift.evalAt d r s)
      (fun i => (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (z i)) w
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.eval_centered

/--
info: @Cryptix.CertiAkita.QuadBatch.center_self : ∀ {x : ℤ},
  x.natAbs ≤ Cryptix.CertiAkita.QuadField.p / 2 → ZMod.valMinAbs ↑x = x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.center_self

/--
info: @Cryptix.CertiAkita.QuadBatch.cast_injective : ∀ {x y : ℤ},
  x.natAbs ≤ Cryptix.CertiAkita.QuadField.p / 2 → y.natAbs ≤ Cryptix.CertiAkita.QuadField.p / 2 → ↑x = ↑y → x = y
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.cast_injective

/--
info: @Cryptix.CertiAkita.QuadBatch.reports_eq : ∀ {v v' : Cryptix.CertiAkita.QuadBatch.Reports},
  Cryptix.CertiAkita.QuadBatch.Bounded v →
    Cryptix.CertiAkita.QuadBatch.Bounded v' → ((∀ (i : Fin 704), ↑(v i) = ↑(v' i)) ↔ v = v')
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.reports_eq

/--
info: @Cryptix.CertiAkita.QuadBatch.diagonals_eq : ∀ {d d' : Cryptix.CertiAkita.LinkLift.Diagonals},
  Cryptix.CertiAkita.LinkLift.Bounded d →
    Cryptix.CertiAkita.LinkLift.Bounded d' → ((∀ (k : Fin 5) (t : Fin 127), ↑(d k t) = ↑(d' k t)) ↔ d = d')
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.diagonals_eq

/--
info: Cryptix.CertiAkita.QuadBatch.model_signed : ∀ (x : ℤ),
  Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadWire.signed x) = ↑x
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.model_signed

/--
info: @Cryptix.CertiAkita.QuadBatch.foldr_model : ∀ {A : Type} (f : A → Cryptix.CertiAkita.QuadField.E)
  (r : Cryptix.CertiAkita.QuadField.E) {n : ℕ} (xs : Fin n → A),
  Cryptix.CertiAkita.QuadField.model (List.foldr (fun v acc => f v + r * acc) 0 (List.ofFn xs)) =
    ∑ i, Cryptix.CertiAkita.QuadField.model (f (xs i)) * Cryptix.CertiAkita.QuadField.model r ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.foldr_model

/--
info: Cryptix.CertiAkita.QuadBatch.horner_slice : ∀ (r : Cryptix.CertiAkita.QuadField.E) {xs : Array ℤ} {start n : ℕ},
  start + n ≤ xs.size →
    Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadWire.horner r (xs.extract start (start + n))) =
      ∑ i, ↑(xs.getD (start + ↑i) 0) * Cryptix.CertiAkita.QuadField.model r ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.horner_slice

/--
info: Cryptix.CertiAkita.QuadBatch.horner_array : ∀ (r : Cryptix.CertiAkita.QuadField.E) {xs : Array ℤ} {n : ℕ},
  xs.size = n →
    Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadWire.horner r xs) =
      ∑ i, ↑(xs.getD (↑i) 0) * Cryptix.CertiAkita.QuadField.model r ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.horner_array

/--
info: Cryptix.CertiAkita.QuadBatch.model_component : ∀ (t : Cryptix.CertiAkita.QuadWire.Header),
  t.moments.size = 5 * 127 →
    ∀ (k : Fin 5),
      Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadBatch.component t k) =
        ∑ i, ↑(Cryptix.CertiAkita.LinkLift.unflatten t.moments k i) * Cryptix.CertiAkita.QuadField.model t.r ^ ↑i
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.model_component

/--
info: Cryptix.CertiAkita.QuadBatch.model_constant : ∀ (t : Cryptix.CertiAkita.QuadWire.Header),
  t.moments.size = 5 * 127 →
    Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadBatch.constant t) =
      Cryptix.CertiAkita.LinkLift.evalAt (Cryptix.CertiAkita.LinkLift.unflatten t.moments)
        (Cryptix.CertiAkita.QuadField.model t.r) (Cryptix.CertiAkita.QuadField.model t.s)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.model_constant

/--
info: Cryptix.CertiAkita.QuadBatch.model_reports : ∀ (t : Cryptix.CertiAkita.QuadWire.Header),
  t.reports.size = 704 →
    Cryptix.CertiAkita.QuadField.model (t.w * Cryptix.CertiAkita.QuadWire.horner t.w t.reports) =
      ∑ i, Cryptix.CertiAkita.QuadField.model t.w ^ (↑i + 1) * ↑(t.reports.getD (↑i) 0)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.model_reports

/--
info: Cryptix.CertiAkita.QuadBatch.initial_eq : ∀ (h : Cryptix.CertiAkita.QuadWire.Header),
  h.reports.size = 704 →
    h.moments.size = 5 * 127 →
      Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadWire.initial h) =
        Cryptix.CertiAkita.QuadBatch.eval (Cryptix.CertiAkita.LinkLift.unflatten h.moments)
          (fun i => h.reports.getD (↑i) 0) (Cryptix.CertiAkita.QuadField.model h.r)
          (Cryptix.CertiAkita.QuadField.model h.s) (Cryptix.CertiAkita.QuadField.model h.w)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.initial_eq

/--
info: @Cryptix.CertiAkita.QuadBatch.row_limit : ∀ {d d' : Cryptix.CertiAkita.LinkLift.Diagonals},
  Cryptix.CertiAkita.LinkLift.Bounded d →
    Cryptix.CertiAkita.LinkLift.Bounded d' →
      Cryptix.CertiAkita.QuadDraw.Limited (Cryptix.CertiAkita.QuadBatch.RowsAgree d d') 126
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.row_limit

/--
info: Cryptix.CertiAkita.QuadBatch.moment_limit : ∀ (d d' : Cryptix.CertiAkita.LinkLift.Diagonals)
  (r : Cryptix.CertiAkita.QuadField.L),
  ¬Cryptix.CertiAkita.QuadBatch.RowsAgree d d' r →
    Cryptix.CertiAkita.QuadDraw.Limited (Cryptix.CertiAkita.QuadBatch.MomentsAgree d d' r) 4
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.moment_limit

/--
info: @Cryptix.CertiAkita.QuadBatch.report_limit : ∀ {d d' : Cryptix.CertiAkita.LinkLift.Diagonals}
  {v v' : Cryptix.CertiAkita.QuadBatch.Reports},
  Cryptix.CertiAkita.QuadBatch.Bounded v →
    Cryptix.CertiAkita.QuadBatch.Bounded v' →
      d ≠ d' ∨ v ≠ v' →
        ∀ (r s : Cryptix.CertiAkita.QuadField.L),
          ¬Cryptix.CertiAkita.QuadBatch.MomentsAgree d d' r s →
            Cryptix.CertiAkita.QuadDraw.Limited (Cryptix.CertiAkita.QuadBatch.Collision d d' v v' r s) 704
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.report_limit

/--
info: Cryptix.CertiAkita.QuadBatch.wrong_probe_rate : ∀ (v : Cryptix.CertiAkita.QuadBatch.Reports)
  (z : Fin 704 → Cryptix.CertiAkita.QuadField.K)
  (a b : Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L),
  (∃ i, ↑(v i) ≠ z i) →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun u =>
        ∃ r s w,
          Cryptix.CertiAkita.QuadDraw.post? u = some (r, s, w) ∧
            Cryptix.CertiAkita.LinkSign.mix
                (a (Cryptix.CertiAkita.QuadField.model r) (Cryptix.CertiAkita.QuadField.model s)) (fun i => ↑(v i))
                (Cryptix.CertiAkita.QuadField.model w) =
              Cryptix.CertiAkita.LinkSign.mix
                (b (Cryptix.CertiAkita.QuadField.model r) (Cryptix.CertiAkita.QuadField.model s))
                (fun i => (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (z i))
                (Cryptix.CertiAkita.QuadField.model w))
      (834 / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.wrong_probe_rate

/--
info: @Cryptix.CertiAkita.QuadBatch.field_post_rate' : ∀ {d d' : Cryptix.CertiAkita.LinkLift.Diagonals}
  {v : Cryptix.CertiAkita.QuadBatch.Reports},
  Cryptix.CertiAkita.LinkLift.Bounded d →
    Cryptix.CertiAkita.QuadBatch.Bounded v →
      ∀ (z : Fin 704 → Cryptix.CertiAkita.QuadField.K),
        (Cryptix.CertiAkita.LinkLift.Bounded d' ∧ d ≠ d' ∨ ∃ i, ↑(v i) ≠ z i) →
          Cryptix.CertiFRI.Oracle.FractionLE
            (fun u =>
              ∃ r s w,
                Cryptix.CertiAkita.QuadDraw.post? u = some (r, s, w) ∧
                  Cryptix.CertiAkita.QuadBatch.eval d v (Cryptix.CertiAkita.QuadField.model r)
                      (Cryptix.CertiAkita.QuadField.model s) (Cryptix.CertiAkita.QuadField.model w) =
                    Cryptix.CertiAkita.LinkSign.mix
                      (Cryptix.CertiAkita.LinkLift.evalAt d' (Cryptix.CertiAkita.QuadField.model r)
                        (Cryptix.CertiAkita.QuadField.model s))
                      (fun i => (algebraMap Cryptix.CertiAkita.QuadField.K Cryptix.CertiAkita.QuadField.L) (z i))
                      (Cryptix.CertiAkita.QuadField.model w))
            (834 / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadBatch.field_post_rate'

/--
info: Cryptix.CertiAkita.QuadDraw.root_rate : ∀ (f : Polynomial Cryptix.CertiAkita.QuadField.L) (n : ℕ),
  f.natDegree ≤ n →
    f ≠ 0 →
      Cryptix.CertiFRI.Oracle.FractionLE
        (fun d =>
          ∃ x,
            Cryptix.CertiAkita.QuadDraw.draw? d = some x ∧ Polynomial.eval (Cryptix.CertiAkita.QuadField.model x) f = 0)
        (↑n / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.root_rate

/--
info: Cryptix.CertiAkita.QuadDraw.collision_rate : ∀ (f g : Polynomial Cryptix.CertiAkita.QuadField.L) (n : ℕ),
  f.natDegree ≤ n →
    g.natDegree ≤ n →
      f ≠ g →
        Cryptix.CertiFRI.Oracle.FractionLE
          (fun d =>
            ∃ x,
              Cryptix.CertiAkita.QuadDraw.draw? d = some x ∧
                Polynomial.eval (Cryptix.CertiAkita.QuadField.model x) f =
                  Polynomial.eval (Cryptix.CertiAkita.QuadField.model x) g)
          (↑n / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.collision_rate

/--
info: Cryptix.CertiAkita.QuadDraw.cost_le : ∀ (Q : ℕ),
  Q + 36 ≤ 2 ^ 64 → Cryptix.CertiAkita.QuadDraw.cost Q ≤ (↑(Q + 36) / 2 ^ 128) ^ 2 / 32
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.cost_le

/--
info: @Cryptix.CertiAkita.QuadDraw.count : ∀ {U V : Type} [inst : Fintype V],
  Fintype.card V = 2 ^ 232 →
    ∀ (decode : U × V → Cryptix.CertiBlake2b.Digest64) (s : Finset U) (n : ℕ),
      s.card ≤ n →
        ∀ (P : Cryptix.CertiBlake2b.Digest64 → Prop),
          (∀ (d : Cryptix.CertiBlake2b.Digest64), P d → ∃ x ∈ s, ∃ t, decode (x, t) = d) →
            Cryptix.CertiFRI.Oracle.FractionLE P (↑n / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.count

/--
info: Cryptix.CertiAkita.QuadDraw.spare_card : Fintype.card Cryptix.CertiAkita.QuadDraw.Spare = 2 ^ 232
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.spare_card

/--
info: Cryptix.CertiAkita.QuadDraw.draw_rate : ∀ (s : Finset Cryptix.CertiAkita.QuadField.L) (n : ℕ),
  s.card ≤ n →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun d => ∃ x, Cryptix.CertiAkita.QuadDraw.draw? d = some x ∧ Cryptix.CertiAkita.QuadField.model x ∈ s)
      (↑n / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.draw_rate

/--
info: Cryptix.CertiAkita.QuadDraw.cover : ∀ (d : Cryptix.CertiBlake2b.Digest64) (x : Cryptix.CertiAkita.QuadField.E),
  Cryptix.CertiAkita.QuadDraw.draw? d = some x → ∃ t, Cryptix.CertiAkita.QuadDraw.join (x, t) = d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.cover

/--
info: @Cryptix.CertiAkita.QuadDraw.Limited.roots : ∀ {U : Type} [inst : Field U] (f : Polynomial U) (n : ℕ),
  f.natDegree ≤ n → f ≠ 0 → Cryptix.CertiAkita.QuadDraw.Limited (fun x => Polynomial.eval x f = 0) n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.Limited.roots

/--
info: @Cryptix.CertiAkita.QuadDraw.Limited.mono : ∀ {U : Type} {P R : U → Prop} {n : ℕ},
  Cryptix.CertiAkita.QuadDraw.Limited P n → (∀ (x : U), R x → P x) → Cryptix.CertiAkita.QuadDraw.Limited R n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.Limited.mono

/--
info: @Cryptix.CertiAkita.QuadDraw.Limited.collision : ∀ {U : Type} [inst : Field U] (f g : Polynomial U) (n : ℕ),
  f.natDegree ≤ n →
    g.natDegree ≤ n → f ≠ g → Cryptix.CertiAkita.QuadDraw.Limited (fun x => Polynomial.eval x f = Polynomial.eval x g) n
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.Limited.collision

/--
info: @Cryptix.CertiAkita.QuadDraw.Limited.draw : ∀ {P : Cryptix.CertiAkita.QuadField.L → Prop} {n : ℕ},
  Cryptix.CertiAkita.QuadDraw.Limited P n →
    Cryptix.CertiFRI.Oracle.FractionLE
      (Cryptix.CertiAkita.QuadDraw.Through Cryptix.CertiAkita.QuadDraw.draw? (P ∘ Cryptix.CertiAkita.QuadField.model))
      (↑n / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.Limited.draw

/--
info: @Cryptix.CertiAkita.QuadDraw.Limited.plain : ∀ {P : Cryptix.CertiAkita.QuadField.L → Prop} {n : ℕ},
  Cryptix.CertiAkita.QuadDraw.Limited P n →
    Cryptix.CertiFRI.Oracle.FractionLE
      (Cryptix.CertiAkita.QuadDraw.Through Cryptix.CertiAkita.QuadDraw.plain? (P ∘ Cryptix.CertiAkita.QuadField.model))
      (↑n / 2 ^ 256)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.Limited.plain

/--
info: Cryptix.CertiAkita.QuadDraw.post_rate : ∀ (P : Cryptix.CertiAkita.QuadField.L → Prop)
  (R : Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L → Prop)
  (W : Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L → Cryptix.CertiAkita.QuadField.L → Prop),
  Cryptix.CertiAkita.QuadDraw.Limited P 126 →
    (∀ (r : Cryptix.CertiAkita.QuadField.L), ¬P r → Cryptix.CertiAkita.QuadDraw.Limited (R r) 4) →
      (∀ (r s : Cryptix.CertiAkita.QuadField.L), ¬P r → ¬R r s → Cryptix.CertiAkita.QuadDraw.Limited (W r s) 704) →
        Cryptix.CertiFRI.Oracle.FractionLE
          (fun v =>
            ∃ r s w,
              Cryptix.CertiAkita.QuadDraw.post? v = some (r, s, w) ∧
                (P (Cryptix.CertiAkita.QuadField.model r) ∨
                  R (Cryptix.CertiAkita.QuadField.model r) (Cryptix.CertiAkita.QuadField.model s) ∨
                    W (Cryptix.CertiAkita.QuadField.model r) (Cryptix.CertiAkita.QuadField.model s)
                      (Cryptix.CertiAkita.QuadField.model w)))
          (834 / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.post_rate

/--
info: Cryptix.CertiAkita.QuadDraw.plain_rate : ∀ (s : Finset Cryptix.CertiAkita.QuadField.L) (n : ℕ),
  s.card ≤ n →
    Cryptix.CertiFRI.Oracle.FractionLE
      (fun d => ∃ x, Cryptix.CertiAkita.QuadDraw.plain? d = some x ∧ Cryptix.CertiAkita.QuadField.model x ∈ s)
      (↑n / 2 ^ 256)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.plain_rate

/--
info: Cryptix.CertiAkita.QuadDraw.work_rate : Cryptix.CertiFRI.Oracle.FractionLE
  (fun d => ∃ x, Cryptix.CertiAkita.QuadDraw.draw? d = some x) (1 / 2 ^ 24)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.work_rate

/--
info: Cryptix.CertiAkita.QuadFault.reports_fixed : ∀ (H : Cryptix.CertiAkita.LinkPath.Hash)
  (t : Cryptix.CertiAkita.QuadWire.Header) (M : Cryptix.CertiAkita.QuadDot.Base t.nv),
  Cryptix.CertiAkita.QuadDot.reports
      (Cryptix.CertiAkita.QuadPath.channel
        (Cryptix.CertiAkita.LinkCoin.fill Cryptix.CertiAkita.QuadPath.postPlace
          (Cryptix.CertiAkita.QuadPath.postPrior H)))
      (Cryptix.CertiAkita.QuadHeader.erase t) M =
    Cryptix.CertiAkita.QuadDot.reports (Cryptix.CertiAkita.QuadPath.channel H) t M
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFault.reports_fixed

/--
info: @Cryptix.CertiAkita.QuadFault.chosen_case : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.QuadWire.Header}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} (X : Cryptix.CertiAkita.QuadFault.Source)
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx o.root0 air wire t),
  Cryptix.CertiAkita.LinkCoin.air? A x h.startKey = some o →
    Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some nv →
      Cryptix.CertiAkita.QuadKernel.axes? t o = some a →
        Cryptix.CertiAkita.QuadFault.chooseCase X A x (Cryptix.CertiAkita.QuadPath.postPrior H) h.startKey h.bindKey =
          some
            { pre := Cryptix.CertiAkita.QuadHeader.erase t,
              moments := Cryptix.CertiAkita.QuadDot.moments (Cryptix.CertiAkita.QuadFault.matrix X o.root0 t) a,
              trueReports :=
                Cryptix.CertiAkita.QuadDot.reports (Cryptix.CertiAkita.QuadPath.channel H) t
                  (Cryptix.CertiAkita.QuadFault.matrix X o.root0 t) }
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFault.chosen_case

/--
info: @Cryptix.CertiAkita.QuadFault.post_bad : ∀ {A : Cryptix.CertiWHIR.WhirHashOracle}
  {x : Cryptix.CertiAkita.WideAir.Public} {H : Cryptix.CertiAkita.LinkPath.Hash} {nv : ℕ} {ctx air wire : ByteArray}
  {o : Cryptix.CertiWHIR.Hop4Air.OuterAirTransparentResult} {t : Cryptix.CertiAkita.QuadWire.Header}
  {a : Cryptix.CertiAkita.LinkAxis.Axes} (X : Cryptix.CertiAkita.QuadFault.Source)
  (h : Cryptix.CertiAkita.QuadHeader.Receipt H nv ctx o.root0 air wire t),
  Cryptix.CertiAkita.LinkCoin.air? A x h.startKey = some o →
    Cryptix.CertiAkita.LinkAxis.nv? o.zWhir.size = some nv →
      Cryptix.CertiAkita.QuadKernel.axes? t o = some a →
        Cryptix.CertiAkita.QuadField.model (Cryptix.CertiAkita.QuadWire.initial t) =
            Cryptix.CertiAkita.QuadCube.dot t.nv
              (Cryptix.CertiAkita.QuadDot.embedded (Cryptix.CertiAkita.QuadFault.matrix X o.root0 t))
              (Cryptix.CertiAkita.QuadWeight.kernel (Cryptix.CertiAkita.QuadPath.channel H) t a) →
          (Cryptix.CertiAkita.LinkLift.Bounded
                  (Cryptix.CertiAkita.QuadDot.moments (Cryptix.CertiAkita.QuadFault.matrix X o.root0 t) a) ∧
                Cryptix.CertiAkita.LinkLift.unflatten t.moments ≠
                  Cryptix.CertiAkita.QuadDot.moments (Cryptix.CertiAkita.QuadFault.matrix X o.root0 t) a ∨
              ∃ i,
                ↑(Cryptix.CertiAkita.QuadHeader.reports t i) ≠
                  Cryptix.CertiAkita.QuadDot.reports (Cryptix.CertiAkita.QuadPath.channel H) t
                    (Cryptix.CertiAkita.QuadFault.matrix X o.root0 t) i) →
            Cryptix.CertiAkita.QuadFault.PostBad X A x (Cryptix.CertiAkita.QuadPath.postPrior H) h.startKey h.bindKey
              (Cryptix.CertiAkita.QuadPath.postView H (Cryptix.CertiAkita.LinkDigest.toDigest t.state))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFault.post_bad

/--
info: @Cryptix.CertiAkita.QuadFault.chosen_checked : ∀ {X : Cryptix.CertiAkita.QuadFault.Source}
  {A : Cryptix.CertiWHIR.WhirHashOracle} {x : Cryptix.CertiAkita.WideAir.Public}
  {G : Cryptix.CertiAkita.QuadPath.PostSide} {a : Cryptix.CertiAkita.LinkDigest.Seed}
  {b : Cryptix.CertiAkita.QuadPath.Bind} {c : Cryptix.CertiAkita.QuadFault.Case},
  Cryptix.CertiAkita.QuadFault.chooseCase X A x G a b = some c → Cryptix.CertiAkita.QuadHeader.Checked c.pre
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFault.chosen_checked

/--
info: Cryptix.CertiAkita.QuadFault.post_rate : ∀ (X : Cryptix.CertiAkita.QuadFault.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (G : Cryptix.CertiAkita.QuadPath.PostSide) (a : Cryptix.CertiAkita.LinkDigest.Seed)
  (b : Cryptix.CertiAkita.QuadPath.Bind),
  Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadFault.PostBad X A x G a b) (834 / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFault.post_rate

/--
info: @Cryptix.CertiAkita.QuadFault.post_bound : ∀ {W : Type} [inst : Fintype W] (X : Cryptix.CertiAkita.QuadFault.Source)
  (A : Cryptix.CertiWHIR.WhirHashOracle) (x : Cryptix.CertiAkita.WideAir.Public)
  (pick : W → Cryptix.CertiAkita.QuadPath.Input)
  (C : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.LinkDigest.Space Cryptix.CertiBlake2b.Digest64 W) (Q : ℕ),
  (Cryptix.CertiAkita.Qrom.probability C Cryptix.CertiAkita.Qrom.xor Q fun w H =>
      Cryptix.CertiAkita.QuadFault.PostBad X A x (Cryptix.CertiAkita.QuadPath.postPrior H) (pick w).seed
        (Cryptix.CertiAkita.QuadPath.boundKey H (pick w))
        (Cryptix.CertiAkita.QuadPath.postView H (Cryptix.CertiAkita.QuadPath.d1 H (pick w)))) ≤
    Cryptix.CertiAkita.Qrom.Chain.price Q 3 (834 / 2 ^ 280)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadFault.post_bound

/--
info: @Cryptix.CertiAkita.QuadDraw.triple_rate : ∀ {D U : Type} [inst : Fintype D] [Nonempty D] {α β γ ε : ℝ}
  (first plain : D → Option U) (P : U → Prop) (R : U → U → Prop) (W : U → U → U → Prop),
  0 ≤ β →
    0 ≤ γ →
      Cryptix.CertiFRI.Oracle.FractionLE (fun d => ∃ x, first d = some x) ε →
        Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadDraw.Through first P) α →
          (∀ (r : U), ¬P r → Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadDraw.Through plain (R r)) β) →
            (∀ (r s : U),
                ¬P r →
                  ¬R r s → Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadDraw.Through plain (W r s)) γ) →
              Cryptix.CertiFRI.Oracle.FractionLE (Cryptix.CertiAkita.QuadDraw.Triple first plain P R W)
                (α + ε * (β + γ))
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.QuadDraw.triple_rate

/--
info: 'Cryptix.CertiAkita.QuadDraw.draw_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.draw_iff

/--
info: 'Cryptix.CertiAkita.QuadDraw.plain_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.plain_iff

/--
info: 'Cryptix.CertiAkita.QuadDraw.post_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.post_iff

/--
info: 'Cryptix.CertiAkita.QuadBatch.eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.eval_eq

/--
info: 'Cryptix.CertiAkita.QuadBatch.post_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.post_rate

/--
info: 'Cryptix.CertiAkita.QuadBatch.centered_post_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.centered_post_rate

/--
info: 'Cryptix.CertiAkita.QuadBatch.field_post_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.field_post_rate

/--
info: 'Cryptix.CertiAkita.QuadBatch.cap_le' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.cap_le

/--
info: 'Cryptix.CertiAkita.QuadBatch.centered_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.centered_bounded

/--
info: 'Cryptix.CertiAkita.QuadBatch.centered_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.centered_cast

/--
info: 'Cryptix.CertiAkita.QuadBatch.eval_centered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.eval_centered

/--
info: 'Cryptix.CertiAkita.QuadBatch.center_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.center_self

/--
info: 'Cryptix.CertiAkita.QuadBatch.cast_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.cast_injective

/--
info: 'Cryptix.CertiAkita.QuadBatch.reports_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.reports_eq

/--
info: 'Cryptix.CertiAkita.QuadBatch.diagonals_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.diagonals_eq

/--
info: 'Cryptix.CertiAkita.QuadBatch.model_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.model_signed

/--
info: 'Cryptix.CertiAkita.QuadBatch.foldr_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.foldr_model

/--
info: 'Cryptix.CertiAkita.QuadBatch.horner_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.horner_slice

/--
info: 'Cryptix.CertiAkita.QuadBatch.horner_array' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.horner_array

/--
info: 'Cryptix.CertiAkita.QuadBatch.model_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.model_component

/--
info: 'Cryptix.CertiAkita.QuadBatch.model_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.model_constant

/--
info: 'Cryptix.CertiAkita.QuadBatch.model_reports' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.model_reports

/--
info: 'Cryptix.CertiAkita.QuadBatch.initial_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.initial_eq

/--
info: 'Cryptix.CertiAkita.QuadBatch.row_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.row_limit

/--
info: 'Cryptix.CertiAkita.QuadBatch.moment_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.moment_limit

/--
info: 'Cryptix.CertiAkita.QuadBatch.report_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.report_limit

/--
info: 'Cryptix.CertiAkita.QuadBatch.wrong_probe_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.wrong_probe_rate

/--
info: 'Cryptix.CertiAkita.QuadBatch.field_post_rate'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadBatch.field_post_rate'

/--
info: 'Cryptix.CertiAkita.QuadDraw.root_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.root_rate

/--
info: 'Cryptix.CertiAkita.QuadDraw.collision_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.collision_rate

/--
info: 'Cryptix.CertiAkita.QuadDraw.cost_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.cost_le

/--
info: 'Cryptix.CertiAkita.QuadDraw.count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.count

/--
info: 'Cryptix.CertiAkita.QuadDraw.spare_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.spare_card

/--
info: 'Cryptix.CertiAkita.QuadDraw.draw_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.draw_rate

/--
info: 'Cryptix.CertiAkita.QuadDraw.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.cover

/--
info: 'Cryptix.CertiAkita.QuadDraw.Limited.roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.Limited.roots

/--
info: 'Cryptix.CertiAkita.QuadDraw.Limited.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.Limited.mono

/--
info: 'Cryptix.CertiAkita.QuadDraw.Limited.collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.Limited.collision

/--
info: 'Cryptix.CertiAkita.QuadDraw.Limited.draw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.Limited.draw

/--
info: 'Cryptix.CertiAkita.QuadDraw.Limited.plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.Limited.plain

/--
info: 'Cryptix.CertiAkita.QuadDraw.post_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.post_rate

/--
info: 'Cryptix.CertiAkita.QuadDraw.plain_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.plain_rate

/--
info: 'Cryptix.CertiAkita.QuadDraw.work_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.work_rate

/--
info: 'Cryptix.CertiAkita.QuadFault.reports_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFault.reports_fixed

/--
info: 'Cryptix.CertiAkita.QuadFault.chosen_case' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFault.chosen_case

/--
info: 'Cryptix.CertiAkita.QuadFault.post_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFault.post_bad

/--
info: 'Cryptix.CertiAkita.QuadFault.chosen_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFault.chosen_checked

/--
info: 'Cryptix.CertiAkita.QuadFault.post_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFault.post_rate

/--
info: 'Cryptix.CertiAkita.QuadFault.post_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadFault.post_bound

/--
info: 'Cryptix.CertiAkita.QuadDraw.triple_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.QuadDraw.triple_rate
