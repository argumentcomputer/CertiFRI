import CryptixProofs.CertiAkita.WeightedAlgebraRoundsReady

/-!
# Statement and axiom locks for the weighted M22 initial claim

The verifier still requires a weighted proof of the lower rounds.
The one-draw counts apply to fixed prefixes. The recorded branch
reduction additionally exposes its actual agreement and truth premises.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.high : ℕ →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Polynomial Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model :=
fun m w P => ∑ j, w[j].toModel * P.coeff (2 ^ m + ↑j)
-/
#guard_msgs (whitespace := lax) in
#print high

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.sparse : (m : ℕ) →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 → (Fin (m + 1) → Bool) → Cryptix.CertiFRI.P3.Fp5Model :=
fun m w b => ∑ j, if bits (m + 1) (2 ^ m + ↑j) = b then w[j].toModel else 0
-/
#guard_msgs (whitespace := lax) in
#print sparse

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.initialWeight : {m : ℕ} →
  (Fin (m + 1) → Cryptix.CertiFRI.P3.Fp5Model) →
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Cryptix.CertiFRI.P3.Fp5Model →
        Cryptix.CertiFRI.P3.Fp5Model →
          Cryptix.CertiFRI.P3.Fp5Model →
            Cryptix.CertiFRI.P3.Fp5Model → (Fin (m + 1) → Bool) → Cryptix.CertiFRI.P3.Fp5Model :=
fun {m} x w β ξ z₀ z₁ b => Cryptix.CertiWHIR.Qrom.whirWeight0 x ξ z₀ z₁ b + β * sparse m w b
-/
#guard_msgs (whitespace := lax) in
#print initialWeight

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.pairBad : {m n : ℕ} →
  Finset (Fin n → Polynomial Cryptix.CertiFRI.P3.Fp5Model) →
    (Fin (m + 1) → Cryptix.CertiFRI.P3.Fp5Model) →
      Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
        (Fin n → Cryptix.CertiFRI.P3.Fp5Model) →
          (Fin n → Cryptix.CertiFRI.P3.Fp5Model) → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun {m n} L x w t s r =>
  ∃ v ∈ L,
    ((∃ i, base x (v i) ≠ t i) ∨ ∃ i, high m w (v i) ≠ s i) ∧
      base x (mixPoly v r) = mix t r ∧ high m w (mixPoly v r) = mix s r
-/
#guard_msgs (whitespace := lax) in
#print pairBad

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.fromDb : (Cryptix.CertiWHIR.Qrom.WhirQromX →
    Option Cryptix.CertiWHIR.Qrom.WhirQromY) →
  Cryptix.CertiFRI.P3.Digest64 →
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
        Cryptix.CertiWHIR.ExtraMaskOpening → Cryptix.CertiFRI.P3.GoldilocksExt5 → Instance :=
fun db root point targets em mask =>
  { x := Cryptix.CertiWHIR.Qrom.arrayToFinExt5 23 (point.push em.msbCoord), w := em.msbWeights,
    cols := Cryptix.CertiWHIR.Qrom.dbExtractZkCols db Cryptix.CertiAkita.BlindedHop.cert.params root,
    maskCol := Cryptix.CertiWHIR.Qrom.dbExtractZkMaskCol db Cryptix.CertiAkita.BlindedHop.cert.params root,
    ordinary := Cryptix.CertiWHIR.Qrom.arrayToFinExt5 20 targets,
    dots := Cryptix.CertiWHIR.Qrom.arrayToFinExt5 20 em.rDots, mask := mask.toModel, maskDot := em.maskEval.toModel }
-/
#guard_msgs (whitespace := lax) in
#print fromDb

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Instance.badFirst : Instance → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun s y =>
  match scanFive (wordsOf y) with
  | none => True
  | some (fst, ρ, γ, β, fst_1, snd) =>
    s.badRho ρ.toModel ∨ s.badGamma ρ.toModel γ.toModel ∨ s.badBeta ρ.toModel γ.toModel β.toModel
-/
#guard_msgs (whitespace := lax) in
#print Instance.badFirst

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Instance.badSecond : Instance →
  Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiFRI.P3.Fp5Model →
      Cryptix.CertiFRI.P3.Fp5Model →
        Cryptix.CertiFRI.P3.Fp5Model →
          Cryptix.CertiFRI.P3.Fp5Model →
            Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun s ρ γ β z₀ y₀ z₁ y₁ y =>
  match Cryptix.CertiWHIR.Qrom.xofScanExt5 (wordsOf y) 0 with
  | none => True
  | some (fst, ξ) => s.badXi ρ γ β z₀ y₀ z₁ y₁ ξ.toModel
-/
#guard_msgs (whitespace := lax) in
#print Instance.badSecond

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Instance.ValidOn : Instance → Finset Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun s B =>
  ∃ v g,
    (∀ (i : Fin 20), (v i).degree < ↑rc.cert.d) ∧
      g.degree < ↑rc.cert.d ∧
        (∀ (i : Fin 20), ∀ z ∈ B, s.cols i z = Polynomial.eval z (v i)) ∧
          (∀ z ∈ B, s.maskCol z = Polynomial.eval z g) ∧
            (∀ (i : Fin 20), base s.x (v i) = s.ordinary i) ∧
              base s.x g = s.mask ∧ (∀ (i : Fin 20), high 22 s.w (v i) = s.dots i) ∧ high 22 s.w g = s.maskDot
-/
#guard_msgs (whitespace := lax) in
#print Instance.ValidOn

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Initial : Cryptix.CertiWHIR.WhirHashOracle →
  (Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY) →
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
        Cryptix.CertiWHIR.ExtraMaskOpening →
          ByteArray → Cryptix.CertiFRI.P3.Digest64 → Cryptix.CertiFRI.P3.GoldilocksExt5 → Prop :=
fun H db point targets em proof root mask =>
  have s := fromDb db root point targets em mask;
  ∃ c₁ c₂ c₃ t₃ t₄ t₅ t₆ t₇ ρ γ β ξ claim oods,
    { bytes := proof, front := 4, back := proof.size }.readFrontDigest64 = some (c₁, root) ∧
      c₁.readFrontExt5 = some (c₂, mask) ∧
        Cryptix.CertiWHIR.sampleChallengeExt5With H
              (observe H Cryptix.CertiAkita.BlindedHop.cert.params point targets em root mask) =
            some (t₃, ρ) ∧
          Cryptix.CertiWHIR.sampleChallengeExt5With H t₃ = some (t₄, γ) ∧
            Cryptix.CertiWHIR.sampleChallengeExt5With H t₄ = some (t₅, β) ∧
              Cryptix.CertiWHIR.readOodSamplesWith H c₂ t₅ 2 = some (c₃, t₆, oods) ∧
                oods.size = 2 ∧
                  Cryptix.CertiWHIR.sampleChallengeExt5With H t₆ = some (t₇, ξ) ∧
                    claim.toModel =
                        s.ordinaryTarget ρ.toModel γ.toModel + β.toModel * s.highTarget ρ.toModel γ.toModel +
                            ξ.toModel * oods[0]!.2.toModel +
                          ξ.toModel ^ 2 * oods[1]!.2.toModel ∧
                      (Cryptix.CertiWHIR.runSumcheckRoundsWith H c₃ t₇ claim 3).isSome = true ∧
                        ∀ (B : Finset Cryptix.CertiFRI.P3.Fp5Model) (P : Polynomial Cryptix.CertiFRI.P3.Fp5Model),
                          B ⊆ dom →
                            rc.cert.thrLo ≤ B.card →
                              P.degree < ↑rc.cert.d →
                                (∀ z ∈ B, s.word ρ.toModel γ.toModel z = Polynomial.eval z P) →
                                  Cryptix.CertiWHIR.Qrom.whirClaimSum
                                        (initialWeight s.x s.w β.toModel ξ.toModel oods[0]!.1.toModel
                                          oods[1]!.1.toModel)
                                        (Cryptix.CertiWHIR.Exec.Refines.polyTable 23 P) =
                                      claim.toModel →
                                    s.ValidOn B ∧
                                        Polynomial.eval oods[0]!.1.toModel P = oods[0]!.2.toModel ∧
                                          Polynomial.eval oods[1]!.1.toModel P = oods[1]!.2.toModel ∨
                                      s.badRho ρ.toModel ∨
                                        s.badGamma ρ.toModel γ.toModel ∨
                                          s.badBeta ρ.toModel γ.toModel β.toModel ∨
                                            s.badXi ρ.toModel γ.toModel β.toModel oods[0]!.1.toModel oods[0]!.2.toModel
                                              oods[1]!.1.toModel oods[1]!.2.toModel ξ.toModel
-/
#guard_msgs (whitespace := lax) in
#print Initial

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Stage.bad : {m : ℕ} →
  Stage (m + 1) →
    Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model) → EF → EF → EF → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun {m} s L v a b y =>
  match Cryptix.CertiWHIR.Qrom.xofScanExt5 (wordsOf y) 0 with
  | none => True
  | some (fst, α) =>
    Cryptix.CertiWHIR.Qrom.scStepBad L s.table s.weight (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v)
      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel a) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel b) α.toModel
-/
#guard_msgs (whitespace := lax) in
#print Stage.bad

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Updates.badStep : Updates →
  Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model) →
    ((Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) → Fin 3 → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun u L w x =>
  match (motive := Fin 3 → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop) x with
  | ⟨0, isLt⟩ => (Stage.start w).bad L (u.value 0) (u.c₀ 0) (u.c₂ 0)
  | ⟨1, isLt⟩ => ((Stage.start w).update (u.alpha 0)).bad L (u.value 1) (u.c₀ 1) (u.c₂ 1)
  | ⟨2, isLt⟩ => (((Stage.start w).update (u.alpha 0)).update (u.alpha 1)).bad L (u.value 2) (u.c₀ 2) (u.c₂ 2)
-/
#guard_msgs (whitespace := lax) in
#print Updates.badStep

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Updates.finalClaim : Updates →
  ((Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) → Polynomial Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun u w P => (u.afterThree w).exactAt P (u.value 3)
-/
#guard_msgs (whitespace := lax) in
#print Updates.finalClaim

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Instance.badRho : Instance → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun s =>
  peelBad dom rc.cert.d rc.cert.thrLo ![s.cols 0, s.maskCol] s.x s.w ![s.ordinary 0, s.mask] ![s.dots 0, s.maskDot]
-/
#guard_msgs (whitespace := lax) in
#print Instance.badRho

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Instance.badGamma : Instance →
  Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun s ρ =>
  peelBad dom rc.cert.d rc.cert.thrLo (Cryptix.CertiWHIR.Qrom.zkShiftCols s.cols s.maskCol ρ) s.x s.w
    (Cryptix.CertiWHIR.Qrom.zkShiftTargets s.ordinary s.mask ρ)
    (Cryptix.CertiWHIR.Qrom.zkShiftTargets s.dots s.maskDot ρ)
-/
#guard_msgs (whitespace := lax) in
#print Instance.badGamma

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Instance.badBeta : Instance →
  Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun s ρ γ => betaBad (s.candidates ρ γ) s.x s.w (s.ordinaryTarget ρ γ) (s.highTarget ρ γ)
-/
#guard_msgs (whitespace := lax) in
#print Instance.badBeta

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Instance.badXi : Instance →
  Cryptix.CertiFRI.P3.Fp5Model →
    Cryptix.CertiFRI.P3.Fp5Model →
      Cryptix.CertiFRI.P3.Fp5Model →
        Cryptix.CertiFRI.P3.Fp5Model →
          Cryptix.CertiFRI.P3.Fp5Model →
            Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Prop :=
fun s ρ γ β z₀ y₀ z₁ y₁ => xiBad (s.candidates ρ γ) s.x s.w (s.ordinaryTarget ρ γ) (s.highTarget ρ γ) β z₀ y₀ z₁ y₁
-/
#guard_msgs (whitespace := lax) in
#print Instance.badXi

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Updates.project : Updates →
  ((Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) → EF → Fin 3 → StepTarget :=
fun u w v x =>
  match x with
  | ⟨0, isLt⟩ => Updates.step₀ w v (u.c₀ 0) (u.c₂ 0)
  | ⟨1, isLt⟩ => Updates.step₁ w v (u.c₀ 0) (u.c₂ 0) (u.alpha 0) (u.c₀ 1) (u.c₂ 1)
  | ⟨2, isLt⟩ => Updates.step₂ w v (u.c₀ 0) (u.c₂ 0) (u.alpha 0) (u.c₀ 1) (u.c₂ 1) (u.alpha 1) (u.c₀ 2) (u.c₂ 2)
-/
#guard_msgs (whitespace := lax) in
#print Updates.project

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Updates.Hit : Updates →
  ((Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) →
    EF → Instance → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Table → Prop :=
fun u w v s ρ γ D =>
  ∃ j msg y,
    D (Cryptix.CertiWHIR.Qrom.scHashKey (u.c₀ j) (u.c₂ j)) = some msg ∧
      D (Cryptix.CertiWHIR.Qrom.absorb1Key (2 + (↑j + 1).toUInt64) (u.ch j.castSucc).state (msg 0)) = some y ∧
        (u.project w v j).bad (s.candidates ρ γ) y
-/
#guard_msgs (whitespace := lax) in
#print Updates.Hit

/--
info: @sparse_exec : ∀ {m : ℕ},
  m ≤ 64 →
    ∀ {w z : Array Cryptix.CertiFRI.P3.GoldilocksExt5},
      z.size = m + 1 →
        ∀ {r : Cryptix.CertiFRI.P3.GoldilocksExt5},
          Cryptix.CertiWHIR.evalMsbSparseWeight w z = some r →
            r.toModel =
              Cryptix.CertiWHIR.Multilinear.mleEval (sparse m w) (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 (m + 1) z)
-/
#guard_msgs (whitespace := lax) in
#check @sparse_exec

/--
info: @initial_dot : ∀ {m : ℕ} (x : Fin (m + 1) → Cryptix.CertiFRI.P3.Fp5Model)
  (w : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  w.size ≤ 2 ^ m →
    ∀ (β ξ z₀ z₁ : Cryptix.CertiFRI.P3.Fp5Model) (P : Polynomial Cryptix.CertiFRI.P3.Fp5Model),
      P.degree < ↑(2 ^ (m + 1)) →
        Cryptix.CertiWHIR.Qrom.whirClaimSum (initialWeight x w β ξ z₀ z₁)
            (Cryptix.CertiWHIR.Exec.Refines.polyTable (m + 1) P) =
          base x P + β * high m w P + ξ * Polynomial.eval z₀ P + ξ ^ 2 * Polynomial.eval z₁ P
-/
#guard_msgs (whitespace := lax) in
#check @initial_dot

/--
info: endpoint_eq : ∀ (x z w : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  x.size = 23 →
    z.size = 23 →
      ∀ (eqVal sparseVal β ξ : Cryptix.CertiFRI.P3.GoldilocksExt5)
        (oods : Array (Cryptix.CertiFRI.P3.GoldilocksExt5 × Cryptix.CertiFRI.P3.GoldilocksExt5)),
        oods.size = 2 →
          Cryptix.CertiWHIR.eqEval x z = some eqVal →
            Cryptix.CertiWHIR.evalMsbSparseWeight w z = some sparseVal →
              (endpoint eqVal sparseVal β ξ oods z).toModel =
                Cryptix.CertiWHIR.Multilinear.mleEval
                  (initialWeight (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 23 x) w β.toModel ξ.toModel oods[0]!.1.toModel
                    oods[1]!.1.toModel)
                  (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 23 z)
-/
#guard_msgs (whitespace := lax) in
#check @endpoint_eq

/--
info: @fraction_pair : ∀ {m n : ℕ} (L : Finset (Fin n → Polynomial Cryptix.CertiFRI.P3.Fp5Model))
  (x : Fin (m + 1) → Cryptix.CertiFRI.P3.Fp5Model) (w : Array Cryptix.CertiFRI.P3.GoldilocksExt5)
  (t s : Fin n → Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiFRI.Oracle.FractionLE (pairBad L x w t s)
    (↑((n - 1) * L.card) / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model))
-/
#guard_msgs (whitespace := lax) in
#check @fraction_pair

/--
info: @fraction_peel : ∀ {m n : ℕ} (D : Finset Cryptix.CertiFRI.P3.Fp5Model) (rc : Cryptix.CertiWHIR.WhirMCA.WhirRoundCert),
  rc.QromOK →
    D.card = rc.cert.n →
      ∀ (u : Fin n → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model)
        (x : Fin (m + 1) → Cryptix.CertiFRI.P3.Fp5Model) (w : Array Cryptix.CertiFRI.P3.GoldilocksExt5)
        (t s : Fin n → Cryptix.CertiFRI.P3.Fp5Model),
        Cryptix.CertiFRI.Oracle.FractionLE (peelBad D rc.cert.d rc.cert.thrLo u x w t s)
          (↑(rc.colMcaNum n + (n - 1) * Cryptix.CertiFRI.johnsonListBound rc.cert.n rc.cert.d rc.cert.thrLo) /
            ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model))
-/
#guard_msgs (whitespace := lax) in
#check @fraction_peel

/--
info: Instance.rho_rate : ∀ (s : Instance), Cryptix.CertiFRI.Oracle.FractionLE s.badRho (Instance.rate (charge 2))
-/
#guard_msgs (whitespace := lax) in
#check @Instance.rho_rate

/--
info: Instance.gamma_rate : ∀ (s : Instance) (ρ : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiFRI.Oracle.FractionLE (s.badGamma ρ) (Instance.rate (charge 20))
-/
#guard_msgs (whitespace := lax) in
#check @Instance.gamma_rate

/--
info: Instance.beta_rate : ∀ (s : Instance) (ρ γ : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiFRI.Oracle.FractionLE (s.badBeta ρ γ) (Instance.rate listBound)
-/
#guard_msgs (whitespace := lax) in
#check @Instance.beta_rate

/--
info: Instance.xi_rate : ∀ (s : Instance) (ρ γ β z₀ y₀ z₁ y₁ : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiFRI.Oracle.FractionLE (s.badXi ρ γ β z₀ y₀ z₁ y₁) (Instance.rate (2 * listBound))
-/
#guard_msgs (whitespace := lax) in
#check @Instance.xi_rate

/--
info: costs : rc.cert.n = 134217728 ∧
  rc.cert.d = 8388608 ∧
    rc.cert.thrLo = 36318558 ∧ listBound = 19 ∧ charge 2 = 81182319142498740 ∧ charge 20 = 1542464063707476060
-/
#guard_msgs (whitespace := lax) in
#check @costs

/--
info: Instance.rate_sum : Instance.rate (charge 2) + Instance.rate (charge 20) + Instance.rate listBound +
    Instance.rate (2 * listBound) ≤
  3 / 4 / 2 ^ 259
-/
#guard_msgs (whitespace := lax) in
#check @Instance.rate_sum

/--
info: scanFive_failure : Cryptix.CertiFRI.Oracle.FractionLE (fun ws => scanFive ws = none) (2 ^ 36 / 2 ^ 384)
-/
#guard_msgs (whitespace := lax) in
#check @scanFive_failure

/--
info: Instance.first_rate : ∀ (s : Instance), Cryptix.CertiFRI.Oracle.FractionLE s.badFirst (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @Instance.first_rate

/--
info: Instance.second_rate : ∀ (s : Instance) (ρ γ β z₀ y₀ z₁ y₁ : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiFRI.Oracle.FractionLE (s.badSecond ρ γ β z₀ y₀ z₁ y₁) (1 / 2 ^ 313)
-/
#guard_msgs (whitespace := lax) in
#check @Instance.second_rate

/--
info: Instance.first_clean : ∀ (s : Instance) {H : Cryptix.CertiWHIR.WhirHashOracle} {y : Cryptix.CertiWHIR.Qrom.WhirQromY}
  {ch t₃ t₄ t₅ t₆ : Cryptix.CertiFRI.P3.V7.V7Challenger} {cur cur' : Cryptix.CertiWHIR.TwoCursor}
  {ρ γ β : Cryptix.CertiFRI.P3.GoldilocksExt5}
  {oods : Array (Cryptix.CertiFRI.P3.GoldilocksExt5 × Cryptix.CertiFRI.P3.GoldilocksExt5)},
  Cryptix.CertiWHIR.Qrom.XofStreamAligned H (wordsOf y) (Cryptix.CertiWHIR.chFlushWith H ch) 0 →
    Cryptix.CertiWHIR.sampleChallengeExt5With H ch = some (t₃, ρ) →
      Cryptix.CertiWHIR.sampleChallengeExt5With H t₃ = some (t₄, γ) →
        Cryptix.CertiWHIR.sampleChallengeExt5With H t₄ = some (t₅, β) →
          Cryptix.CertiWHIR.readOodSamplesWith H cur t₅ 2 = some (cur', t₆, oods) →
            ¬s.badFirst y →
              (∃ n, scanFive (wordsOf y) = some (n, ρ, γ, β, oods[0]!.1, oods[1]!.1)) ∧
                ¬s.badRho ρ.toModel ∧ ¬s.badGamma ρ.toModel γ.toModel ∧ ¬s.badBeta ρ.toModel γ.toModel β.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Instance.first_clean

/--
info: Instance.second_clean : ∀ (s : Instance) {H : Cryptix.CertiWHIR.WhirHashOracle} {y : Cryptix.CertiWHIR.Qrom.WhirQromY}
  {ch t₇ : Cryptix.CertiFRI.P3.V7.V7Challenger} {ξ : Cryptix.CertiFRI.P3.GoldilocksExt5}
  {r g b z₀ y₀ z₁ y₁ : Cryptix.CertiFRI.P3.Fp5Model},
  Cryptix.CertiWHIR.Qrom.XofStreamAligned H (wordsOf y) (Cryptix.CertiWHIR.chFlushWith H ch) 0 →
    Cryptix.CertiWHIR.sampleChallengeExt5With H ch = some (t₇, ξ) →
      ¬s.badSecond r g b z₀ y₀ z₁ y₁ y → ¬s.badXi r g b z₀ y₀ z₁ y₁ ξ.toModel
-/
#guard_msgs (whitespace := lax) in
#check @Instance.second_clean

/--
info: Instance.recover : ∀ (s : Instance) {ρ γ β z₀ y₀ z₁ y₁ ξ : Cryptix.CertiFRI.P3.Fp5Model}
  {P : Polynomial Cryptix.CertiFRI.P3.Fp5Model} {B : Finset Cryptix.CertiFRI.P3.Fp5Model},
  s.w.size ≤ 2 ^ 22 →
    B ⊆ dom →
      rc.cert.thrLo ≤ B.card →
        P.degree < ↑rc.cert.d →
          (∀ z ∈ B, s.word ρ γ z = Polynomial.eval z P) →
            Cryptix.CertiWHIR.Qrom.whirClaimSum (initialWeight s.x s.w β ξ z₀ z₁)
                  (Cryptix.CertiWHIR.Exec.Refines.polyTable 23 P) =
                s.ordinaryTarget ρ γ + β * s.highTarget ρ γ + ξ * y₀ + ξ ^ 2 * y₁ →
              ¬s.badRho ρ →
                ¬s.badGamma ρ γ →
                  ¬s.badBeta ρ γ β →
                    ¬s.badXi ρ γ β z₀ y₀ z₁ y₁ ξ → s.ValidOn B ∧ Polynomial.eval z₀ P = y₀ ∧ Polynomial.eval z₁ P = y₁
-/
#guard_msgs (whitespace := lax) in
#check @Instance.recover

/--
info: word_eq : ∀ (db : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY)
  (root : Cryptix.CertiFRI.P3.Digest64) (point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5)
  (em : Cryptix.CertiWHIR.ExtraMaskOpening) (mask ρ γ z₀ z₁ : Cryptix.CertiFRI.P3.GoldilocksExt5),
  (fromDb db root point targets em mask).word ρ.toModel γ.toModel =
    Cryptix.CertiWHIR.Qrom.dbRound0WordGen (Cryptix.CertiAkita.BlindedHop.context point targets) db
      { root0 := root, maskTargetOpt := some mask, zookRhoOpt := some ρ, batchGamma := γ, ood0Pt0 := z₀, ood0Pt1 := z₁ }
-/
#guard_msgs (whitespace := lax) in
#check @word_eq

/--
info: recover_values : ∀ (db : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY)
  (root : Cryptix.CertiFRI.P3.Digest64) (point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5)
  (em : Cryptix.CertiWHIR.ExtraMaskOpening) (mask ρ γ β ξ claim : Cryptix.CertiFRI.P3.GoldilocksExt5)
  (oods : Array (Cryptix.CertiFRI.P3.GoldilocksExt5 × Cryptix.CertiFRI.P3.GoldilocksExt5)),
  targets.size = 20 →
    em.rDots.size = 20 →
      em.msbWeights.size ≤ 2 ^ 22 →
        ∀ (ho : oods.size = 2),
          claim.toModel =
              combined γ ρ mask targets + β.toModel * combined γ ρ em.maskEval em.rDots +
                ∑ i, ξ.toModel ^ (1 + ↑i) * oods[↑i].2.toModel →
            ∀ {P : Polynomial Cryptix.CertiFRI.P3.Fp5Model} {B : Finset Cryptix.CertiFRI.P3.Fp5Model},
              B ⊆ dom →
                rc.cert.thrLo ≤ B.card →
                  P.degree < ↑rc.cert.d →
                    (∀ z ∈ B, (fromDb db root point targets em mask).word ρ.toModel γ.toModel z = Polynomial.eval z P) →
                      Cryptix.CertiWHIR.Qrom.whirClaimSum
                            (initialWeight (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 23 (point.push em.msbCoord))
                              em.msbWeights β.toModel ξ.toModel oods[0]!.1.toModel oods[1]!.1.toModel)
                            (Cryptix.CertiWHIR.Exec.Refines.polyTable 23 P) =
                          claim.toModel →
                        ¬(fromDb db root point targets em mask).badRho ρ.toModel →
                          ¬(fromDb db root point targets em mask).badGamma ρ.toModel γ.toModel →
                            ¬(fromDb db root point targets em mask).badBeta ρ.toModel γ.toModel β.toModel →
                              ¬(fromDb db root point targets em mask).badXi ρ.toModel γ.toModel β.toModel
                                    oods[0]!.1.toModel oods[0]!.2.toModel oods[1]!.1.toModel oods[1]!.2.toModel
                                    ξ.toModel →
                                (fromDb db root point targets em mask).ValidOn B ∧
                                  Polynomial.eval oods[0]!.1.toModel P = oods[0]!.2.toModel ∧
                                    Polynomial.eval oods[1]!.1.toModel P = oods[1]!.2.toModel
-/
#guard_msgs (whitespace := lax) in
#check @recover_values

/--
info: started_initial : ∀ (db : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY)
  {H : Cryptix.CertiWHIR.WhirHashOracle} {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5}
  {em : Cryptix.CertiWHIR.ExtraMaskOpening} {proof : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64}
  {mask : Cryptix.CertiFRI.P3.GoldilocksExt5},
  targets.size = 20 →
    em.rDots.size = 20 →
      em.msbWeights.size ≤ 2 ^ 22 →
        Started H Cryptix.CertiAkita.BlindedHop.cert.params point targets em proof root mask →
          Initial H db point targets em proof root mask
-/
#guard_msgs (whitespace := lax) in
#check @started_initial

/--
info: linked_initial : ∀ (db : Cryptix.CertiWHIR.Qrom.WhirQromX → Option Cryptix.CertiWHIR.Qrom.WhirQromY)
  {H : Cryptix.CertiWHIR.WhirHashOracle} {air body : ByteArray} {out : Cryptix.CertiWHIR.Hop4Air.OuterAirZkResult}
  {mask : Cryptix.CertiFRI.P3.GoldilocksExt5},
  Linked H air body out mask → Initial H db out.zWhir out.targetsExt out.extraMask body out.root0 mask
-/
#guard_msgs (whitespace := lax) in
#check @linked_initial

/--
info: @first_updates : ∀ {H : Answers} {D : Table} {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {claim : EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty → FirstRound H D c t claim → ∃ u, u.Replay D c t claim
-/
#guard_msgs (whitespace := lax) in
#check @first_updates

/--
info: Updates.badStep_rate : ∀ (u : Updates) (L : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model))
  (w : (Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model),
  L.card ≤ listBound → ∀ (j : Fin 3), Cryptix.CertiFRI.Oracle.FractionLE (u.badStep L w j) (1 / 2 ^ 313)
-/
#guard_msgs (whitespace := lax) in
#check @Updates.badStep_rate

/--
info: Updates.backward : ∀ (u : Updates) (L : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model))
  (w : (Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) {D : Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {claim : EF} {P : Polynomial Cryptix.CertiFRI.P3.Fp5Model},
  u.Replay D c t claim →
    P ∈ L →
      (∀ (j : Fin 3), ¬u.badStep L w j (u.block j)) →
        u.finalClaim w P →
          Cryptix.CertiWHIR.Qrom.whirClaimSum w (Cryptix.CertiWHIR.Exec.Refines.polyTable 23 P) =
            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel claim
-/
#guard_msgs (whitespace := lax) in
#check @Updates.backward

/--
info: Updates.discrepancy : ∀ (u : Updates) (L : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model))
  (w : (Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) {D : Table} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger} {claim : EF} {P : Polynomial Cryptix.CertiFRI.P3.Fp5Model},
  u.Replay D c t claim →
    P ∈ L →
      u.finalClaim w P →
        Cryptix.CertiWHIR.Qrom.whirClaimSum w (Cryptix.CertiWHIR.Exec.Refines.polyTable 23 P) ≠
            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel claim →
          ∃ j msg y,
            D (Cryptix.CertiWHIR.Qrom.scHashKey (u.c₀ j) (u.c₂ j)) = some msg ∧
              D (Cryptix.CertiWHIR.Qrom.absorb1Key (2 + (↑j + 1).toUInt64) (u.ch j.castSucc).state (msg 0)) = some y ∧
                u.badStep L w j y
-/
#guard_msgs (whitespace := lax) in
#check @Updates.discrepancy

/--
info: Updates.project_eq : ∀ (u : Updates) (w : (Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) (v : EF) {D : Table}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
  u.Replay D c t v →
    ∀ (L : Finset (Polynomial Cryptix.CertiFRI.P3.Fp5Model)) (j : Fin 3), (u.project w v j).bad L = u.badStep L w j
-/
#guard_msgs (whitespace := lax) in
#check @Updates.project_eq

/--
info: StepTarget.rate : ∀ (r : StepTarget) (s : Instance) (ρ γ : Cryptix.CertiFRI.P3.Fp5Model),
  Cryptix.CertiFRI.Oracle.FractionLE (r.bad (s.candidates ρ γ)) (1 / 2 ^ 313)
-/
#guard_msgs (whitespace := lax) in
#check @StepTarget.rate

/--
info: Updates.backward_or_hit : ∀ (u : Updates) (w : (Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) (v : EF) {D : Table}
  {c : Cryptix.CertiWHIR.TwoCursor} {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
  u.Replay D c t v →
    ∀ {s : Instance} {ρ γ : Cryptix.CertiFRI.P3.Fp5Model} {P : Polynomial Cryptix.CertiFRI.P3.Fp5Model},
      P ∈ s.candidates ρ γ →
        u.finalClaim w P →
          Cryptix.CertiWHIR.Qrom.whirClaimSum w (Cryptix.CertiWHIR.Exec.Refines.polyTable 23 P) =
              Cryptix.CertiFRI.P3.GoldilocksExt5.toModel v ∨
            u.Hit w v s ρ γ D
-/
#guard_msgs (whitespace := lax) in
#check @Updates.backward_or_hit

/--
info: @Ready.after_three : ∀ {H : Answers} {D : Table} {point targets : Array EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {proof : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF},
  Ready H D point targets em proof root mask →
    ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
      targets.size = 20 →
        em.rDots.size = 20 →
          em.msbWeights.size ≤ 2 ^ 22 →
            have s := fromDb D root point targets em mask;
            ∃ c t ρ γ β ξ claim oods u,
              Cryptix.CertiWHIR.Qrom.proofRoot0 proof = some root ∧
                Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty ∧
                  FirstRound H D c t claim ∧
                    oods.size = 2 ∧
                      u.Replay D c t claim ∧
                        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel claim =
                            s.ordinaryTarget (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                                    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) +
                                  Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β *
                                    s.highTarget (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                                      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) +
                                Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ *
                                  Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.2 +
                              Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ ^ 2 *
                                Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.2 ∧
                          have w :=
                            initialWeight s.x s.w (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.1)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.1);
                          ∀ (P : Polynomial Cryptix.CertiFRI.P3.Fp5Model),
                            ∀ B ⊆ dom,
                              rc.cert.thrLo ≤ B.card →
                                P.degree < ↑rc.cert.d →
                                  (∀ z ∈ B,
                                      s.word (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                                          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) z =
                                        Polynomial.eval z P) →
                                    u.finalClaim w P →
                                      s.ValidOn B ∧
                                          Polynomial.eval (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.1) P =
                                              Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.2 ∧
                                            Polynomial.eval (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.1) P =
                                              Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.2 ∨
                                        u.Hit w claim s (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                                          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) D
-/
#guard_msgs (whitespace := lax) in
#check @Ready.after_three

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.sparse_exec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sparse_exec

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.initial_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms initial_dot

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.endpoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.fraction_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fraction_pair

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.fraction_peel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fraction_peel

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Instance.rho_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Instance.rho_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Instance.gamma_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Instance.gamma_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Instance.beta_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Instance.beta_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Instance.xi_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Instance.xi_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.costs' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms costs

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Instance.rate_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Instance.rate_sum

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.scanFive_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scanFive_failure

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Instance.first_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Instance.first_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Instance.second_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Instance.second_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Instance.first_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Instance.first_clean

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Instance.second_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Instance.second_clean

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Instance.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Instance.recover

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.word_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms word_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.recover_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recover_values

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.started_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms started_initial

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.linked_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linked_initial

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.first_updates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_updates

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Updates.badStep_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Updates.badStep_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Updates.backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Updates.backward

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Updates.discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Updates.discrepancy

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Updates.project_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Updates.project_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.StepTarget.rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StepTarget.rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Updates.backward_or_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Updates.backward_or_hit

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Ready.after_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ready.after_three
