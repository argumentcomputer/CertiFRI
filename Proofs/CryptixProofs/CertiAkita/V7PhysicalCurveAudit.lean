import CryptixProofs.CertiAkita.V7PhysicalCurve

/-! Locks for physical curve thresholds, field capacity, tensor and fold rates. -/

set_option pp.proofs true

/--
info: def Cryptix.CertiAkita.V7.PhysicalCurve.lj : Cryptix.CertiAkita.V7.Schedule → ℝ :=
fun s => (s.physicalTheta - (1 / 2) ^ s.lb) / (s.physicalTheta ^ 2 - (1 / 2) ^ s.lb)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PhysicalCurve.lj

/--
info: def Cryptix.CertiAkita.V7.PhysicalCurve.ceiling : Cryptix.CertiAkita.V7.Schedule → ℕ → ℝ :=
fun s H => ↑s.physicalPrice * 2 ^ H
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PhysicalCurve.ceiling

/--
info: def Cryptix.CertiAkita.V7.PhysicalCurve.loss : Cryptix.CertiAkita.V7.Schedule → ℕ → ℝ :=
fun s H => Cryptix.CertiAkita.V7.PhysicalCurve.lj s * ((1 - s.physicalTheta) * 2 ^ H)
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PhysicalCurve.loss

/--
info: def Cryptix.CertiAkita.V7.PhysicalCurve.reserve : Cryptix.CertiAkita.V7.Schedule → ℝ :=
fun s => (↑s.physicalPrice + 20) * 2 ^ s.height
-/
#guard_msgs (whitespace := lax) in
#print Cryptix.CertiAkita.V7.PhysicalCurve.reserve

/--
info: Cryptix.CertiAkita.V7.PhysicalCurve.lj_nonneg : ∀ (s : Cryptix.CertiAkita.V7.Schedule),
  0 ≤ Cryptix.CertiAkita.V7.PhysicalCurve.lj s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.lj_nonneg

/--
info: Cryptix.CertiAkita.V7.PhysicalCurve.ceiling_nonneg : ∀ (s : Cryptix.CertiAkita.V7.Schedule) (H : ℕ),
  0 ≤ Cryptix.CertiAkita.V7.PhysicalCurve.ceiling s H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.ceiling_nonneg

/--
info: Cryptix.CertiAkita.V7.PhysicalCurve.loss_nonneg : ∀ (s : Cryptix.CertiAkita.V7.Schedule) (H : ℕ),
  0 ≤ Cryptix.CertiAkita.V7.PhysicalCurve.loss s H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.loss_nonneg

/--
info: Cryptix.CertiAkita.V7.PhysicalCurve.loss_le : ∀ (s : Cryptix.CertiAkita.V7.Schedule) (H : ℕ),
  Cryptix.CertiAkita.V7.PhysicalCurve.loss s H ≤ 10 * 2 ^ H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.loss_le

/--
info: Cryptix.CertiAkita.V7.PhysicalCurve.ceiling_le : ∀ (s : Cryptix.CertiAkita.V7.Schedule),
  ∀ H ≤ s.height,
    Cryptix.CertiAkita.V7.PhysicalCurve.ceiling s H + 20 * 2 ^ H ≤ Cryptix.CertiAkita.V7.PhysicalCurve.reserve s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.ceiling_le

/--
info: Cryptix.CertiAkita.V7.PhysicalCurve.cardinality : ∀ (s : Cryptix.CertiAkita.V7.Schedule),
  Cryptix.CertiAkita.V7.PhysicalCurve.reserve s * 2 ^ 32 ≤ ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.cardinality

/--
info: Cryptix.CertiAkita.V7.PhysicalCurve.capacity : ∀ (s : Cryptix.CertiAkita.V7.Schedule) (H k : ℕ),
  H ≤ s.height →
    k ≤ 32 →
      (Cryptix.CertiAkita.V7.PhysicalCurve.ceiling s H + Cryptix.CertiAkita.V7.PhysicalCurve.loss s H + 1) * 2 ^ k ≤
        ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model)
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.capacity

/--
info: Cryptix.CertiAkita.V7.PhysicalCurve.alpha : ∀ (s : Cryptix.CertiAkita.V7.Schedule) (H k : ℕ),
  H ≤ s.height →
    k ≤ 32 →
      ↑k * (Cryptix.CertiAkita.V7.PhysicalCurve.ceiling s H + 2 * Cryptix.CertiAkita.V7.PhysicalCurve.loss s H) /
          ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model) ≤
        Cryptix.CertiAkita.V7.RecoverPrice.tensorRate s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.alpha

/--
info: Cryptix.CertiAkita.V7.PhysicalCurve.beta : ∀ (s : Cryptix.CertiAkita.V7.Schedule),
  ∀ H ≤ s.height,
    (Cryptix.CertiAkita.V7.PhysicalCurve.ceiling s H + Cryptix.CertiAkita.V7.PhysicalCurve.loss s H) /
        ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model) ≤
      Cryptix.CertiAkita.V7.RecoverPrice.foldRate s
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.beta

/--
info: @Cryptix.CertiAkita.V7.PhysicalCurve.level : ∀ {s : Cryptix.CertiAkita.V7.Schedule} {H : ℕ} {arities : List ℕ},
  H = arities.sum + (8 + s.lb) →
    ∀ {c : ℕ},
      c ≤ arities.sum →
        have d := 2 ^ (arities.sum - c) * 2 ^ 8;
        256 ≤ d ∧ 2 ^ (H - c) = 2 ^ s.lb * d
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.level

/--
info: @Cryptix.CertiAkita.V7.PhysicalCurve.atStep : ∀ {s : Cryptix.CertiAkita.V7.Schedule} {H : ℕ} {arities : List ℕ},
  H = arities.sum + (8 + s.lb) →
    ∀ {c a : ℕ},
      c ≤ arities.sum →
        a ≤ c →
          ↑(Cryptix.CertiFRI.CurveListCAProof.curveListThreshold (2 ^ (H - c)) (2 ^ (arities.sum - c) * 2 ^ 8)
                ⌈s.physicalTheta * 2 ^ (H - c)⌉₊ (2 ^ a + 1)) ≤
            Cryptix.CertiAkita.V7.PhysicalCurve.ceiling s H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.atStep

/--
info: @Cryptix.CertiAkita.V7.PhysicalCurve.batch : ∀ {s : Cryptix.CertiAkita.V7.Schedule} {H : ℕ} {arities : List ℕ},
  H = arities.sum + (8 + s.lb) →
    ∀ j ≤ arities.length,
      ↑(Cryptix.CertiFRI.CurveListCAProof.curveListThreshold (2 ^ (H - Cryptix.CertiFRI.Fri.cumLogArity arities j))
            (2 ^ (arities.sum - Cryptix.CertiFRI.Fri.cumLogArity arities j) * 2 ^ 8)
            ⌈s.physicalTheta * 2 ^ (H - Cryptix.CertiFRI.Fri.cumLogArity arities j)⌉₊ 2) ≤
        Cryptix.CertiAkita.V7.PhysicalCurve.ceiling s H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.batch

/--
info: @Cryptix.CertiAkita.V7.PhysicalCurve.fold : ∀ {s : Cryptix.CertiAkita.V7.Schedule} {H : ℕ} {arities : List ℕ},
  H = arities.sum + (8 + s.lb) →
    ∀ i < arities.length,
      ↑(Cryptix.CertiFRI.CurveListCAProof.curveListThreshold
            (2 ^ (H - Cryptix.CertiFRI.Fri.cumLogArity arities (i + 1)))
            (2 ^ (arities.sum - Cryptix.CertiFRI.Fri.cumLogArity arities (i + 1)) * 2 ^ 8)
            ⌈s.physicalTheta * 2 ^ (H - Cryptix.CertiFRI.Fri.cumLogArity arities (i + 1))⌉₊
            (2 ^ arities.getD i 1 + 1)) ≤
        Cryptix.CertiAkita.V7.PhysicalCurve.ceiling s H
-/
#guard_msgs (whitespace := lax) in
#check @Cryptix.CertiAkita.V7.PhysicalCurve.fold

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.lj_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.lj_nonneg

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.ceiling_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.ceiling_nonneg

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.loss_nonneg

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.loss_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.loss_le

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.ceiling_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.ceiling_le

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.cardinality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.cardinality

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.capacity

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.alpha' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.alpha

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.beta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.beta

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.level

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.atStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.atStep

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.batch

/--
info: 'Cryptix.CertiAkita.V7.PhysicalCurve.fold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiAkita.V7.PhysicalCurve.fold
