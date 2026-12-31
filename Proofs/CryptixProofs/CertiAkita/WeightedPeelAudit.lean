import CryptixProofs.CertiAkita.WeightedPeelRecover

/-!
# M22 weighted first-fold reconstruction locks

The local line, shift and OOD bounds are conditioned on preceding
inputs. The next shifted candidate and sampled leaves still have to
be related to the actual weighted transcript.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted.Peel

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.bad₀ : Cryptix.CertiAkita.BlindedHop.Weighted.Instance →
  Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun s ρ γ =>
  Cryptix.CertiWHIR.Qrom.lineFoldMcaBad (Cryptix.CertiWHIR.Qrom.cosetDom1 27 24)
    (Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.d / 2)
    ((Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.thrLo + 1) / 2)
    (Cryptix.CertiWHIR.Qrom.evenWord (s.word ρ γ) (Cryptix.CertiWHIR.Qrom.cosetRep1 27 24))
    (Cryptix.CertiWHIR.Qrom.oddWord (s.word ρ γ) (Cryptix.CertiWHIR.Qrom.cosetRep1 27 24))
-/
#guard_msgs (whitespace := lax) in
#print bad₀

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.bad₁ : Cryptix.CertiAkita.BlindedHop.Weighted.Instance →
  Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun s ρ γ a =>
  have f := first s ρ γ a;
  Cryptix.CertiWHIR.Qrom.lineFoldMcaBad (Cryptix.CertiWHIR.Qrom.cosetDom2 27 24)
    (Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.d / 4)
    ((Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.thrLo + 3) / 4)
    (Cryptix.CertiWHIR.Qrom.evenWord f (Cryptix.CertiWHIR.Qrom.cosetRep2 27 24))
    (Cryptix.CertiWHIR.Qrom.oddWord f (Cryptix.CertiWHIR.Qrom.cosetRep2 27 24))
-/
#guard_msgs (whitespace := lax) in
#print bad₁

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.bad₂ : Cryptix.CertiAkita.BlindedHop.Weighted.Instance →
  Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiFRI.P3.Fp5Model →
      Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun s ρ γ a b =>
  have f := second s ρ γ a b;
  Cryptix.CertiWHIR.Qrom.lineFoldMcaBad (Cryptix.CertiWHIR.Qrom.cosetDom3 27 24)
    (Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.d / 8)
    ((Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.thrLo + 7) / 8)
    (Cryptix.CertiWHIR.Qrom.evenWord f (Cryptix.CertiWHIR.Qrom.cosetRep3 27 24))
    (Cryptix.CertiWHIR.Qrom.oddWord f (Cryptix.CertiWHIR.Qrom.cosetRep3 27 24))
-/
#guard_msgs (whitespace := lax) in
#print bad₂

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.lineBad : Cryptix.CertiAkita.BlindedHop.Weighted.Instance →
  Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiFRI.P3.Fp5Model →
      Cryptix.CertiAkita.BlindedHop.Weighted.Updates → Fin 3 → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun s ρ γ u x =>
  match (motive := Fin 3 → Cryptix.CertiFRI.P3.Fp5Model → Prop) x with
  | ⟨0, isLt⟩ => bad₀ s ρ γ
  | ⟨1, isLt⟩ => bad₁ s ρ γ (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.alpha 0))
  | ⟨2, isLt⟩ =>
    bad₂ s ρ γ (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.alpha 0))
      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.alpha 1))
-/
#guard_msgs (whitespace := lax) in
#print lineBad

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.lineAnswer : (Cryptix.CertiFRI.P3.Fp5Model → Prop) →
  Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun bad y =>
  match Cryptix.CertiWHIR.Qrom.xofScanExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf y) 0 with
  | none => True
  | some (fst, α) => bad α.toModel
-/
#guard_msgs (whitespace := lax) in
#print lineAnswer

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.Clean : Cryptix.CertiAkita.BlindedHop.Weighted.Instance →
  Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiAkita.BlindedHop.Weighted.Updates → Prop :=
fun s ρ γ u => ∀ (j : Fin 3), ¬lineBad s ρ γ u j (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.alpha j))
-/
#guard_msgs (whitespace := lax) in
#print Clean

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.folded : Cryptix.CertiAkita.BlindedHop.Weighted.Instance →
  Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiFRI.P3.Fp5Model →
      Cryptix.CertiAkita.BlindedHop.Weighted.Updates → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model :=
fun s ρ γ u =>
  Cryptix.CertiWHIR.Qrom.foldWordStep (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.alpha 2))
    (second s ρ γ (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.alpha 0))
      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.alpha 1)))
    (Cryptix.CertiWHIR.Qrom.cosetRep3 27 24)
-/
#guard_msgs (whitespace := lax) in
#print folded

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.Folded : Cryptix.CertiAkita.BlindedHop.Weighted.Instance →
  Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiFRI.P3.Fp5Model →
      Cryptix.CertiAkita.BlindedHop.Weighted.Updates → ((Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) → Prop :=
fun s ρ γ u w =>
  ∃ P B,
    Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.thrLo ≤ 8 * B.card ∧
      P.degree < ↑(Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.d / 8) ∧
        (∀ i ∈ B,
            folded s ρ γ u (Cryptix.CertiWHIR.Qrom.cosetDom3Pt 27 24 i) =
              Polynomial.eval (Cryptix.CertiWHIR.Qrom.cosetDom3Pt 27 24 i) P) ∧
          Cryptix.CertiWHIR.Qrom.whirClaimSum (u.afterThree w).weight (Cryptix.CertiWHIR.Exec.Refines.polyTable 20 P) =
            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.value 3)
-/
#guard_msgs (whitespace := lax) in
#print Folded

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.nextList : Cryptix.CertiAkita.BlindedHop.Weighted.Table →
  Cryptix.CertiFRI.P3.Digest64 → Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model) :=
fun D root =>
  Cryptix.CertiWHIR.Qrom.dbRound1JohnsonList D (Cryptix.CertiAkita.BlindedHop.context #[] #[]).pAct rcNext root
-/
#guard_msgs (whitespace := lax) in
#print nextList

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodBad : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model) →
  Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun L x => ∃ P ∈ L, ∃ Q ∈ L, P ≠ Q ∧ Polynomial.eval x P = Polynomial.eval x Q
-/
#guard_msgs (whitespace := lax) in
#print oodBad

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.oodAnswer : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model) →
  Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun L y =>
  Cryptix.CertiWHIR.Qrom.xofHit2 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf y) (oodBad L) fun x x_1 => False
-/
#guard_msgs (whitespace := lax) in
#print oodAnswer

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.agreement : (Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiFRI.P3.Fp5Model) →
  Polynomial Cryptix.CertiFRI.P3.Fp5Model → Finset Leaf :=
fun f P =>
  {j | f (Cryptix.CertiWHIR.Qrom.cosetDom3Pt 27 24 j) = Polynomial.eval (Cryptix.CertiWHIR.Qrom.cosetDom3Pt 27 24 j) P}
-/
#guard_msgs (whitespace := lax) in
#print agreement

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.badLeaves : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model) →
  (Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model) →
    Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Finset Leaf :=
fun L f x y =>
  if h : ∃ P ∈ L, Polynomial.eval x P = y then
    have G := agreement f h.choose;
    if 8 * G.card < Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.thrLo then G else ∅
  else ∅
-/
#guard_msgs (whitespace := lax) in
#print badLeaves

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.pts : Queries → Fin 123 → Cryptix.CertiFRI.P3.Fp5Model :=
fun q j => Cryptix.CertiWHIR.Qrom.cosetDom3Pt 27 24 (q j)
-/
#guard_msgs (whitespace := lax) in
#print pts

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.ShiftBad : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model) →
  (Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model) →
    ((Fin 20 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) →
      Cryptix.CertiFRI.P3.Fp5Model →
        Cryptix.CertiFRI.P3.Fp5Model →
          Cryptix.CertiFRI.P3.Fp5Model →
            Cryptix.CertiFRI.P3.Fp5Model →
              Cryptix.CertiFRI.P3.Fp5Model → Queries → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun L f w v x y z t q => Cryptix.CertiWHIR.Qrom.shiftBatchBad L w v x y z t (pts q) (f ∘ pts q)
-/
#guard_msgs (whitespace := lax) in
#print ShiftBad

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.shiftedClaim : (Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiFRI.P3.Fp5Model) →
  Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiFRI.P3.Fp5Model →
      Cryptix.CertiFRI.P3.Fp5Model → Queries → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model :=
fun f v y t q r => v + r * y + r ^ 2 * t + ∑ j, r ^ (3 + ↑j) * f (pts q j)
-/
#guard_msgs (whitespace := lax) in
#print shiftedClaim

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.shiftedWeight : ((Fin 20 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) →
  Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiFRI.P3.Fp5Model →
      Queries → Cryptix.CertiFRI.P3.Fp5Model → (Fin 20 → Bool) → Cryptix.CertiFRI.P3.Fp5Model :=
fun w x z q r => Cryptix.CertiWHIR.Qrom.whirWeightShift w r x z (pts q)
-/
#guard_msgs (whitespace := lax) in
#print shiftedWeight

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Peel.Next : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model) →
  (Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model) →
    Weight →
      Cryptix.CertiFRI.P3.Fp5Model →
        Cryptix.CertiFRI.P3.Fp5Model →
          Cryptix.CertiFRI.P3.Fp5Model →
            Cryptix.CertiFRI.P3.Fp5Model →
              Cryptix.CertiFRI.P3.Fp5Model → Queries → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun L f w v x y z t q r =>
  ∃ P ∈ L,
    Cryptix.CertiWHIR.Qrom.whirClaimSum (shiftedWeight w x z q r) (Cryptix.CertiWHIR.Exec.Refines.polyTable 20 P) =
      shiftedClaim f v y t q r
-/
#guard_msgs (whitespace := lax) in
#print Next

/--
info: subfold : Cryptix.CertiAkita.BlindedHop.Weighted.rc.subFoldOK259 1 ∧
  Cryptix.CertiAkita.BlindedHop.Weighted.rc.subFoldOK259 2 ∧ Cryptix.CertiAkita.BlindedHop.Weighted.rc.subFoldOK259 3
-/
#guard_msgs (whitespace := lax) in
#check @subfold

/--
info: @continued : ∀ {s : Cryptix.CertiAkita.BlindedHop.Weighted.Instance} {ρ γ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates} {w : (Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model},
  Clean s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u →
    Folded s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u w →
      Cryptix.CertiAkita.BlindedHop.Weighted.Continued s ρ γ u w
-/
#guard_msgs (whitespace := lax) in
#check @continued

/--
info: line_counts : Cryptix.CertiAkita.BlindedHop.Weighted.rc.subLineMcaNum 1 = 40591160548782497 ∧
  Cryptix.CertiAkita.BlindedHop.Weighted.rc.subLineMcaNum 2 = 20295580321882251 ∧
    Cryptix.CertiAkita.BlindedHop.Weighted.rc.subLineMcaNum 3 = 10147790208432147
-/
#guard_msgs (whitespace := lax) in
#check @line_counts

/--
info: joint_rate₀ : ∀ (s : Cryptix.CertiAkita.BlindedHop.Weighted.Instance) (ρ γ : Cryptix.CertiFRI.P3.Fp5Model)
  (t : Cryptix.CertiAkita.BlindedHop.Weighted.StepTarget),
  Cryptix.CertiFRI.Oracle.FractionLE (fun y => lineAnswer (bad₀ s ρ γ) y ∨ t.bad (s.candidates ρ γ) y)
    (1 / 32 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @joint_rate₀

/--
info: joint_rate₁ : ∀ (s : Cryptix.CertiAkita.BlindedHop.Weighted.Instance) (ρ γ a : Cryptix.CertiFRI.P3.Fp5Model)
  (t : Cryptix.CertiAkita.BlindedHop.Weighted.StepTarget),
  Cryptix.CertiFRI.Oracle.FractionLE (fun y => lineAnswer (bad₁ s ρ γ a) y ∨ t.bad (s.candidates ρ γ) y)
    (1 / 32 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @joint_rate₁

/--
info: joint_rate₂ : ∀ (s : Cryptix.CertiAkita.BlindedHop.Weighted.Instance) (ρ γ a b : Cryptix.CertiFRI.P3.Fp5Model)
  (t : Cryptix.CertiAkita.BlindedHop.Weighted.StepTarget),
  Cryptix.CertiFRI.Oracle.FractionLE (fun y => lineAnswer (bad₂ s ρ γ a b) y ∨ t.bad (s.candidates ρ γ) y)
    (1 / 32 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @joint_rate₂

/--
info: next_parameters : rcNext.cert.n = 67108864 ∧
  rcNext.cert.d = 1048576 ∧
    rcNext.cert.thrLo = 8857228 ∧ Cryptix.CertiFRI.johnsonListBound rcNext.cert.n rcNext.cert.d rcNext.cert.thrLo = 64
-/
#guard_msgs (whitespace := lax) in
#check @next_parameters

/--
info: next_size : ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (root : Cryptix.CertiFRI.P3.Digest64),
  (nextList D root).card ≤ Cryptix.CertiFRI.johnsonListBound rcNext.cert.n rcNext.cert.d rcNext.cert.thrLo
-/
#guard_msgs (whitespace := lax) in
#check @next_size

/--
info: @next_degree : ∀ {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {root : Cryptix.CertiFRI.P3.Digest64}
  {P : Polynomial Cryptix.CertiFRI.P3.Fp5Model},
  P ∈ nextList D root → P.degree < ↑(Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.d / 8)
-/
#guard_msgs (whitespace := lax) in
#check @next_degree

/--
info: ood_rate : ∀ (D : Cryptix.CertiAkita.BlindedHop.Weighted.Table) (root : Cryptix.CertiFRI.P3.Digest64),
  Cryptix.CertiFRI.Oracle.FractionLE (oodAnswer (nextList D root)) (1 / 2 ^ 289)
-/
#guard_msgs (whitespace := lax) in
#check @ood_rate

/--
info: ood_clean : ∀ (L : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model)) {x z : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {n : ℕ} {y : Cryptix.CertiWHIR.Qrom.WhirQromY},
  Cryptix.CertiWHIR.Qrom.xofScanTwoExt5 (Cryptix.CertiAkita.BlindedHop.Weighted.wordsOf y) 0 = some (n, x, z) →
    ¬oodAnswer L y → ¬oodBad L (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel x)
-/
#guard_msgs (whitespace := lax) in
#check @ood_clean

/--
info: leaves_lt : ∀ (L : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model))
  (f : Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model) (x y : Cryptix.CertiFRI.P3.Fp5Model),
  8 * (badLeaves L f x y).card < Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.thrLo
-/
#guard_msgs (whitespace := lax) in
#check @leaves_lt

/--
info: shift_rate : ∀ (L : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model)),
  L.card ≤ Cryptix.CertiFRI.johnsonListBound rcNext.cert.n rcNext.cert.d rcNext.cert.thrLo →
    ∀ (f : Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model)
      (w : (Fin 20 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) (v x y z t : Cryptix.CertiFRI.P3.Fp5Model) (q : Queries),
      Cryptix.CertiFRI.Oracle.FractionLE (ShiftBad L f w v x y z t q) (1 / 32 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @shift_rate

/--
info: @individual : ∀ {L : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model)}
  {f : Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model} {v x y z t r : Cryptix.CertiFRI.P3.Fp5Model}
  {q : Queries} {P : Polynomial Cryptix.CertiFRI.P3.Fp5Model} {w : Weight},
  P ∈ L →
    P.degree < ↑(Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.d / 8) →
      ¬ShiftBad L f w v x y z t q r →
        Cryptix.CertiWHIR.Qrom.whirClaimSum (shiftedWeight w x z q r) (Cryptix.CertiWHIR.Exec.Refines.polyTable 20 P) =
            shiftedClaim f v y t q r →
          Cryptix.CertiWHIR.Qrom.whirClaimSum w (Cryptix.CertiWHIR.Exec.Refines.polyTable 20 P) = v ∧
            Polynomial.eval x P = y ∧
              Polynomial.eval z P = t ∧ ∀ (j : Fin 123), f (pts q j) = Polynomial.eval (pts q j) P
-/
#guard_msgs (whitespace := lax) in
#check @individual

/--
info: @leaves_large : ∀ {L : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model)}
  {f : Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model} {x y : Cryptix.CertiFRI.P3.Fp5Model} {q : Queries}
  {P : Polynomial Cryptix.CertiFRI.P3.Fp5Model},
  P ∈ L →
    Polynomial.eval x P = y →
      ¬oodBad L x →
        (¬∀ (j : Fin 123), q j ∈ badLeaves L f x y) →
          (∀ (j : Fin 123), f (pts q j) = Polynomial.eval (pts q j) P) →
            Cryptix.CertiAkita.BlindedHop.Weighted.rc.cert.thrLo ≤ 8 * (agreement f P).card
-/
#guard_msgs (whitespace := lax) in
#check @leaves_large

/--
info: @folded_of_shift : ∀ {x y z t r : Cryptix.CertiFRI.P3.Fp5Model} {q : Queries}
  {s : Cryptix.CertiAkita.BlindedHop.Weighted.Instance} {ρ γ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates} {w : (Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {root : Cryptix.CertiFRI.P3.Digest64},
  ¬oodBad (nextList D root) x →
    (¬∀ (j : Fin 123),
          q j ∈
            badLeaves (nextList D root)
              (folded s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u)
              x y) →
      ¬ShiftBad (nextList D root)
            (folded s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u)
            (u.afterThree w).weight (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.value 3)) x y z t q r →
        Next (nextList D root)
            (folded s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u)
            (u.afterThree w).weight (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.value 3)) x y z t q r →
          Folded s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u w
-/
#guard_msgs (whitespace := lax) in
#check @folded_of_shift

/--
info: @continued_of_shift : ∀ {x y z t r : Cryptix.CertiFRI.P3.Fp5Model} {q : Queries}
  {s : Cryptix.CertiAkita.BlindedHop.Weighted.Instance} {ρ γ : Cryptix.CertiAkita.BlindedHop.Weighted.EF}
  {u : Cryptix.CertiAkita.BlindedHop.Weighted.Updates} {w : (Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model}
  {D : Cryptix.CertiAkita.BlindedHop.Weighted.Table} {root : Cryptix.CertiFRI.P3.Digest64},
  Clean s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u →
    ¬oodBad (nextList D root) x →
      (¬∀ (j : Fin 123),
            q j ∈
              badLeaves (nextList D root)
                (folded s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ)
                  u)
                x y) →
        ¬ShiftBad (nextList D root)
              (folded s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u)
              (u.afterThree w).weight (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.value 3)) x y z t q r →
          Next (nextList D root)
              (folded s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) u)
              (u.afterThree w).weight (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel (u.value 3)) x y z t q r →
            Cryptix.CertiAkita.BlindedHop.Weighted.Continued s ρ γ u w
-/
#guard_msgs (whitespace := lax) in
#check @continued_of_shift

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.subfold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subfold

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.continued' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continued

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.line_counts' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms line_counts

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.joint_rate₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint_rate₀

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.joint_rate₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint_rate₁

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.joint_rate₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joint_rate₂

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.next_parameters' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms next_parameters

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.next_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms next_size

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.next_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms next_degree

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.ood_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ood_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.ood_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ood_clean

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.leaves_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leaves_lt

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.shift_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shift_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.individual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms individual

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.leaves_large' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leaves_large

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.folded_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms folded_of_shift

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Peel.continued_of_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continued_of_shift
