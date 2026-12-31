import CryptixProofs.CertiAkita.BlindedHopQrom
import CryptixProofs.CertiAkita.BlindedHopHvzk

/-!
# Statement locks for the revised M22 inner WHIR profile

WHIR opening soundness, algebraic privacy and the classical salted-leaf
game are separate statements. No extra mask, outer extraction or
application theorem is inferred here.
-/

open Cryptix.CertiAkita.BlindedHop

/--
info: def Cryptix.CertiAkita.BlindedHop.cert : Cryptix.CertiWHIR.WhirParamCert :=
{
  params :=
    { logNumRows := 22, numCols := 20, logBlowup0 := 4, foldingFactor := 3, domainShrink := 1, logFinalPolyLen := 7,
      oodSamples := 2, queryPowBits := 28, zkSaltBytes := 64, queries := [123, 80, 60, 48, 40],
      mode := Cryptix.CertiWHIR.WhirMode.zk, capHeight := 0 },
  rounds :=
    [{ kappa := 23, logInvRate := 4, slackNum := 86379, sqrtNum := 274877890559, numQueries := 123, queryPowBits := 28,
        targetBits := 259, prefactorNum := 7, prefactorDen := 8 },
      { kappa := 20, logInvRate := 6, slackNum := 29289, sqrtNum := 137438887935, numQueries := 80, queryPowBits := 28,
        targetBits := 259, prefactorNum := 7, prefactorDen := 8 },
      { kappa := 17, logInvRate := 8, slackNum := 18543, sqrtNum := 68719214591, numQueries := 60, queryPowBits := 28,
        targetBits := 259, prefactorNum := 7, prefactorDen := 8 },
      { kappa := 14, logInvRate := 10, slackNum := 13856, sqrtNum := 34358689775, numQueries := 48, queryPowBits := 28,
        targetBits := 259, prefactorNum := 7, prefactorDen := 8 },
      { kappa := 11, logInvRate := 12, slackNum := 9194, sqrtNum := 17175674367, numQueries := 40, queryPowBits := 28,
        targetBits := 259, prefactorNum := 7, prefactorDen := 8 }] }
-/
#guard_msgs (whitespace := lax) in
#print cert

/--
info: def Cryptix.CertiAkita.BlindedHop.ladder : Cryptix.CertiWHIR.WhirMCA.WhirLadderCert :=
Cryptix.CertiWHIR.Exec.Refines.toMcaLadderCert cert
-/
#guard_msgs (whitespace := lax) in
#print ladder

/--
info: def Cryptix.CertiAkita.BlindedHop.context : Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Cryptix.CertiWHIR.Qrom.WhirQromGenCtx :=
fun point targets => { p := cert.params, rcs := ladder.rounds, evalPointArr := point, targetsArr := targets }
-/
#guard_msgs (whitespace := lax) in
#print context

/--
info: def Cryptix.CertiAkita.BlindedHop.honest : Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
  Array Cryptix.CertiFRI.P3.GoldilocksExt5 → Columns → Prop :=
fun point targets f =>
  point.size = cert.params.logNumRows ∧
    targets.size = cert.params.numCols ∧
      ∀ (c : Fin 20),
        (context point targets).targets c =
          Cryptix.CertiWHIR.Multilinear.mleEval (fun b => Cryptix.CertiFRI.P3.Fp5Model.embedHom (f c ((bits 22) b)))
            (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 22 point)
-/
#guard_msgs (whitespace := lax) in
#print honest

/--
info: def Cryptix.CertiAkita.BlindedHop.real.{u_1} : {k : ℕ} →
  {R : Type u_1} →
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Columns →
        (Fin k → Cryptix.CertiFRI.P3.GoldilocksField) →
          Downstream R → Cryptix.CertiFRI.P3.Fp5Model → Cryptix.CertiFRI.P3.Fp5Model → Columns × Full → View k R :=
fun {k} {R} point f xs rest γ ρ =>
  Cryptix.CertiWHIR.WhirZk.realZkAlgebraicView Cryptix.CertiFRI.P3.Fp5Model.embedHom f xs (weight point) γ ρ (rest γ ρ)
-/
#guard_msgs (whitespace := lax) in
#print real

/--
info: def Cryptix.CertiAkita.BlindedHop.sim.{u_1} : {k : ℕ} →
  {R : Type u_1} →
    Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
      Array Cryptix.CertiFRI.P3.GoldilocksExt5 →
        (Fin k → Cryptix.CertiFRI.P3.GoldilocksField) →
          Downstream R →
            Cryptix.CertiFRI.P3.Fp5Model →
              Cryptix.CertiFRI.P3.Fp5Model → (Fin 20 → Fin k → Cryptix.CertiFRI.P3.GoldilocksField) × Full → View k R :=
fun {k} {R} point targets xs rest γ ρ =>
  Cryptix.CertiWHIR.WhirZk.fullZkAlgebraicView Cryptix.CertiFRI.P3.Fp5Model.embedHom xs (weight point)
    (target point targets γ) γ ρ (rest γ ρ)
-/
#guard_msgs (whitespace := lax) in
#print sim

/--
info: def Cryptix.CertiAkita.BlindedHop.tagged.{u_1, u_3, u_4} : {R : Type u_1} →
  {U : Type u_3} → {A : Type u_4} → (U → R → A) → U × R → U × A :=
fun {R} {U} {A} f p => (p.1, f p.1 p.2)
-/
#guard_msgs (whitespace := lax) in
#print tagged

/--
info: def Cryptix.CertiAkita.BlindedHop.wrapped.{u_1, u_3, u_4, u_5} : {R : Type u_1} →
  {U : Type u_3} → {A : Type u_4} → {B : Type u_5} → (A → U → B) → (R → A) → R × U → B :=
fun {R} {U} {A} {B} wrap f p => wrap (f p.1) p.2
-/
#guard_msgs (whitespace := lax) in
#print wrapped

/--
info: check : cert.checkOK = true
-/
#guard_msgs (whitespace := lax) in
#check @check

/--
info: geometry : have p := cert.params;
p.mode = Cryptix.CertiWHIR.WhirMode.zk ∧
  p.shapeValid = true ∧
    p.zkSaltBytes = 64 ∧
      p.numCols = 20 ∧
        p.logNumRows = 22 ∧
          p.logBlowup0 = 4 ∧
            p.queryPowBits = 28 ∧
              p.queries = [123, 80, 60, 48, 40] ∧
                p.queries.sum = 351 ∧
                  p.activeParams.logNumRows = 23 ∧
                    p.activeParams.logFinalPolyLen = 8 ∧
                      p.activeParams.roundDomain 0 = 27 ∧
                        p.activeParams.roundLeaves 0 = 24 ∧
                          p.queries.headD 0 * 2 ^ p.foldingFactor + 1 = 985 ∧
                            p.queries.headD 0 * 2 ^ p.foldingFactor + 5 * (p.oodSamples + 2) = 1004 ∧
                              p.queries.headD 0 * 2 ^ p.foldingFactor = 2 * 492 ∧
                                List.map (fun x => x.slackNum) cert.rounds = [86379, 29289, 18543, 13856, 9194]
-/
#guard_msgs (whitespace := lax) in
#check @geometry

/--
info: separate_header : cert.params.encodeSeedHeader ≠ Cryptix.CertiWHIR.hop4V7JParams.encodeSeedHeader
-/
#guard_msgs (whitespace := lax) in
#check @separate_header

/--
info: full_ladder : ladder.FullQrom259OK
-/
#guard_msgs (whitespace := lax) in
#check @full_ladder

/--
info: query_budget : have p := cert.params.activeParams;
(∀ k ∈ p.queries, k + 60 ≤ 192) ∧
  (List.map
          (fun x =>
            match x with
            | (k, i) => k * p.roundLeaves i)
          p.queries.zipIdx).sum =
      7920 ∧
    (List.map
            (fun x =>
              match x with
              | (k, i) => k * (2 * p.roundLeaves i + 2))
            p.queries.zipIdx).sum =
        16542 ∧
      16542 ≤ 31000
-/
#guard_msgs (whitespace := lax) in
#check @query_budget

/--
info: context_ok : ∀ (point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5), (context point targets).OK
-/
#guard_msgs (whitespace := lax) in
#check @context_ok

/--
info: query_reserve : Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound = 32768
-/
#guard_msgs (whitespace := lax) in
#check @query_reserve

/--
info: specialize : ∀ (point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (b : ByteArray),
  Cryptix.CertiWHIR.verifyZkMultiWith Cryptix.CertiWHIR.blake2bWhirOracle (context point targets).p
      (context point targets).evalPointArr (context point targets).targetsArr b =
    Cryptix.CertiWHIR.verifyZkMulti cert.params point targets b
-/
#guard_msgs (whitespace := lax) in
#check @specialize

/--
info: @accepted : ∀ {H : Cryptix.CertiWHIR.WhirHashOracle} {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5}
  {b : ByteArray},
  Cryptix.CertiWHIR.verifyZkMultiWith H cert.params point targets b = true →
    point.size = 22 ∧
      targets.size = 20 ∧
        4 ≤ b.size ∧
          b[0]! = 249 ∧
            b[1]! = 5 ∧
              b[2]! = 0 ∧
                b[3]! = 6 ∧
                  ∃ cur0 cur1 cur2 cur3 ch3 ch4 ch5 ch6 claim root mask rho gamma oods comb,
                    cur0 = { bytes := b, front := 4, back := b.size } ∧
                      cur0.readFrontDigest64 = some (cur1, root) ∧
                        cur1.readFrontExt5 = some (cur2, mask) ∧
                          have ch0 := Cryptix.CertiWHIR.initWhirChallengerMultiWith H cert.params point targets;
                          have ch1 := ch0.observeDigest64 root;
                          have ch2 :=
                            Cryptix.CertiWHIR.observeTaggedWith H ch1 Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes ByteArray.empty mask);
                          Cryptix.CertiWHIR.sampleChallengeExt5With H ch2 = some (ch3, rho) ∧
                            Cryptix.CertiWHIR.sampleChallengeExt5With H ch3 = some (ch4, gamma) ∧
                              Cryptix.CertiWHIR.readOodSamplesWith H cur2 ch4 2 = some (cur3, ch5, oods) ∧
                                Cryptix.CertiWHIR.sampleChallengeExt5With H ch5 = some (ch6, comb) ∧
                                  Cryptix.CertiWHIR.verifyWhirCoreWith H cert.params.activeParams cur3 ch6
                                      (point.push Cryptix.CertiFRI.P3.GoldilocksExt5.zero) claim root gamma oods comb
                                      (some rho) =
                                    true
-/
#guard_msgs (whitespace := lax) in
#check @accepted

/--
info: @forge_iff : ∀ {A : Type u_1} (point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (proofOf : A → ByteArray)
  (st : Cryptix.CertiFRI.Qrom.COState A Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY),
  Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (context point targets) proofOf st ↔
    ∃ root,
      Cryptix.CertiWHIR.Qrom.proofRoot0 (proofOf st.1) = some root ∧
        Cryptix.CertiWHIR.verifyZkMultiWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 st.2) cert.params point targets
              (proofOf st.1) =
            true ∧
          ¬Cryptix.CertiWHIR.Qrom.ExistsValidWhirOpeningZk st.2 cert.params ((context point targets).rcAt 0) point
              targets root
-/
#guard_msgs (whitespace := lax) in
#check @forge_iff

/--
info: @qrom_bound : ∀ {W : Type u_1} [inst : Fintype W] (point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5)
  {advU :
    ℕ →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k))
  {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) {Q Nv : ℕ},
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    ∀ (proofOf : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W → ByteArray)
      [inst_1 :
        DecidablePred
          (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (context point targets) fun s =>
            proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))],
      Q + Nv ≤ 2 ^ 128 →
        Cryptix.CertiFRI.Qrom.measProb
            (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (context point targets) fun s =>
              proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
            (Cryptix.CertiWHIR.Qrom.runVerifierInQromGen (context point targets) proofOf hAdvU hψ Q Nv) ≤
          62 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @qrom_bound

/--
info: @qrom_bound_64 : ∀ {W : Type u_1} [inst : Fintype W] (point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5)
  {advU :
    ℕ →
      Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W) →
        Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k))
  {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) {Q Nv : ℕ},
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    ∀ (proofOf : Cryptix.CertiWHIR.Qrom.WhirQromX × Cryptix.CertiWHIR.Qrom.WhirQromY × W → ByteArray)
      [inst_1 :
        DecidablePred
          (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (context point targets) fun s =>
            proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))],
      Q + Nv ≤ 2 ^ 64 →
        Cryptix.CertiFRI.Qrom.measProb
            (Cryptix.CertiWHIR.Qrom.WhirForgeZkGen (context point targets) fun s =>
              proofOf (Cryptix.CertiFRI.Qrom.verSavedAdv s))
            (Cryptix.CertiWHIR.Qrom.runVerifierInQromGen (context point targets) proofOf hAdvU hψ Q Nv) ≤
          1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @qrom_bound_64

/--
info: eval_point : ∀ (point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5),
  (context point targets).evalPt = Fin.snoc (Cryptix.CertiWHIR.Qrom.arrayToFinExt5 22 point) 0
-/
#guard_msgs (whitespace := lax) in
#check @eval_point

/--
info: @honest_extended : ∀ {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5} {f : Columns},
  honest point targets f →
    ∀ (r : Columns) (c : Fin 20),
      Cryptix.CertiWHIR.Multilinear.mleEval
          (fun b =>
            Cryptix.CertiFRI.P3.Fp5Model.embedHom
              (Cryptix.CertiWHIR.WhirZk.msbBlindVec (fun a => f c ((bits 22) a)) (fun a => r c ((bits 22) a)) b))
          (context point targets).evalPt =
        (context point targets).targets c
-/
#guard_msgs (whitespace := lax) in
#check @honest_extended

/--
info: upper_zero : ∀ (point : Array Cryptix.CertiFRI.P3.GoldilocksExt5) (j : Fin (2 * 2 ^ 22)),
  2 ^ 22 ≤ ↑j → weight point j = 0
-/
#guard_msgs (whitespace := lax) in
#check @upper_zero

/--
info: @honest_batched : ∀ {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5} {f : Columns},
  honest point targets f →
    ∀ (γ : Cryptix.CertiFRI.P3.Fp5Model),
      target point targets γ = ∑ c, γ ^ ↑c * ∑ a, weight point ⟨↑a, ⋯⟩ * Cryptix.CertiFRI.P3.Fp5Model.embedHom (f c a)
-/
#guard_msgs (whitespace := lax) in
#check @honest_batched

/--
info: cap : sampleCap = 985 ∧ sampleCap ≤ 2 ^ cert.params.logNumRows
-/
#guard_msgs (whitespace := lax) in
#check @cap

/--
info: antipodal : ∀ (f : Columns) (c : Fin 20) {xs : Fin 492 → Cryptix.CertiFRI.P3.GoldilocksField},
  Function.Injective xs →
    (∀ (i : Fin 492), xs i ≠ 0) →
      (∀ (i j : Fin 492), xs i ≠ -xs j) →
        Cryptix.CertiFRI.Zk.IsUniformPushforward fun r i =>
          (Polynomial.eval (xs i)
                (Cryptix.CertiWHIR.WhirZk.msbBlindPoly (2 ^ 22) (Cryptix.CertiFRI.Zk.polyOfFin (f c)) r) +
              Polynomial.eval (-xs i)
                (Cryptix.CertiWHIR.WhirZk.msbBlindPoly (2 ^ 22) (Cryptix.CertiFRI.Zk.polyOfFin (f c)) r)) *
            2⁻¹
-/
#guard_msgs (whitespace := lax) in
#check @antipodal

/--
info: @fixed : ∀ {k : ℕ} {R : Type u_1} {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5} {f : Columns}
  {xs : Fin k → Cryptix.CertiFRI.P3.GoldilocksField} [inst : Fintype R],
  honest point targets f →
    k ≤ sampleCap →
      Function.Injective xs →
        (∀ (i : Fin k), xs i ≠ 0) →
          ∀ (rest : Downstream R) (γ ρ : Cryptix.CertiFRI.P3.Fp5Model),
            ρ ≠ 0 → Cryptix.CertiFRI.Zk.tvDist (real point f xs rest γ ρ) (sim point targets xs rest γ ρ) = 0
-/
#guard_msgs (whitespace := lax) in
#check @fixed

/--
info: rho_zero_budget : 1 / ↑(Fintype.card Cryptix.CertiFRI.P3.Fp5Model) ≤ 1 / 2 ^ 319
-/
#guard_msgs (whitespace := lax) in
#check @rho_zero_budget

/--
info: @uniform : ∀ {k : ℕ} {R : Type u_1} {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5} {f : Columns}
  {xs : Fin k → Cryptix.CertiFRI.P3.GoldilocksField} [inst : Fintype R],
  honest point targets f →
    k ≤ sampleCap →
      Function.Injective xs →
        (∀ (i : Fin k), xs i ≠ 0) →
          ∀ (rest : Downstream R),
            Cryptix.CertiFRI.Zk.tvDist (tagged fun γ => tagged (real point f xs rest γ))
                (tagged fun γ => tagged (sim point targets xs rest γ)) ≤
              1 / 2 ^ 319
-/
#guard_msgs (whitespace := lax) in
#check @uniform

/--
info: @data_processing : ∀ {R : Type u_1} {S : Type u_2} {U : Type u_3} {A : Type u_4} {B : Type u_5} [inst : Fintype R]
  [inst_1 : Fintype S] [inst_2 : Fintype A] [inst_3 : Fintype B] [inst_4 : Fintype U] [Nonempty U] (wrap : A → U → B)
  (f : R → A) (g : S → A), Cryptix.CertiFRI.Zk.tvDist (wrapped wrap f) (wrapped wrap g) ≤ Cryptix.CertiFRI.Zk.tvDist f g
-/
#guard_msgs (whitespace := lax) in
#check @data_processing

/--
info: @wrapped_uniform : ∀ {k : ℕ} {R : Type u_1} {point targets : Array Cryptix.CertiFRI.P3.GoldilocksExt5} {f : Columns}
  {xs : Fin k → Cryptix.CertiFRI.P3.GoldilocksField} [Fintype R],
  honest point targets f →
    k ≤ sampleCap →
      Function.Injective xs →
        (∀ (i : Fin k), xs i ≠ 0) →
          ∀ (rest : Downstream R) {U : Type u_2} {B : Type u_3} [inst : Fintype U] [Nonempty U] [inst_2 : Fintype B]
            (wrap : Cryptix.CertiFRI.P3.Fp5Model × Cryptix.CertiFRI.P3.Fp5Model × View k R → U → B),
            Cryptix.CertiFRI.Zk.tvDist (wrapped wrap (tagged fun γ => tagged (real point f xs rest γ)))
                (wrapped wrap (tagged fun γ => tagged (sim point targets xs rest γ))) ≤
              1 / 2 ^ 319
-/
#guard_msgs (whitespace := lax) in
#check @wrapped_uniform

/--
info: leaf_shape : leaves = 2 ^ 24 ∧ cert.params.zkSaltBytes = 64
-/
#guard_msgs (whitespace := lax) in
#check @leaf_shape

/--
info: @salted : ∀ {q : ℕ},
  q ≤ 2 ^ 128 →
    ∀ {Row Digest : Type} [inst : DecidableEq Row] [inst_1 : DecidableEq Digest] [inst_2 : Fintype Digest]
      [Nonempty Digest] (rows : Fin leaves → Row) (opened : Finset (Fin leaves))
      (D :
        Cryptix.CertiFRI.Zk.SaltedMerkleView leaves Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened →
          Cryptix.CertiFRI.Oracle.OracleComp
            (Cryptix.CertiFRI.Zk.SaltedMerkleAns leaves Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest) Bool),
      (∀ (v : Cryptix.CertiFRI.Zk.SaltedMerkleView leaves Row Cryptix.CertiWHIR.WhirZk.Salt64 Digest opened),
          (D v).QueryBound q) →
        have depth := cert.params.activeParams.roundLeaves 0;
        |Cryptix.CertiFRI.Zk.realSaltedMerkleGame depth rows opened D -
              Cryptix.CertiFRI.Zk.idealSaltedMerkleGame depth opened (fun i => rows ↑i) D| ≤
          1 / 2 ^ 360
-/
#guard_msgs (whitespace := lax) in
#check @salted

/--
info: 'Cryptix.CertiAkita.BlindedHop.check' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms check

/--
info: 'Cryptix.CertiAkita.BlindedHop.geometry' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms geometry

/--
info: 'Cryptix.CertiAkita.BlindedHop.separate_header' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms separate_header

/--
info: 'Cryptix.CertiAkita.BlindedHop.full_ladder' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms full_ladder

/--
info: 'Cryptix.CertiAkita.BlindedHop.query_budget' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms query_budget

/--
info: 'Cryptix.CertiAkita.BlindedHop.context_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms context_ok

/--
info: 'Cryptix.CertiAkita.BlindedHop.query_reserve' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms query_reserve

/--
info: 'Cryptix.CertiAkita.BlindedHop.specialize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms specialize

/--
info: 'Cryptix.CertiAkita.BlindedHop.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms accepted

/--
info: 'Cryptix.CertiAkita.BlindedHop.forge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forge_iff

/--
info: 'Cryptix.CertiAkita.BlindedHop.qrom_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qrom_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.qrom_bound_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qrom_bound_64

/--
info: 'Cryptix.CertiAkita.BlindedHop.eval_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eval_point

/--
info: 'Cryptix.CertiAkita.BlindedHop.honest_extended' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms honest_extended

/--
info: 'Cryptix.CertiAkita.BlindedHop.upper_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms upper_zero

/--
info: 'Cryptix.CertiAkita.BlindedHop.honest_batched' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms honest_batched

/--
info: 'Cryptix.CertiAkita.BlindedHop.cap' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms cap

/--
info: 'Cryptix.CertiAkita.BlindedHop.antipodal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms antipodal

/--
info: 'Cryptix.CertiAkita.BlindedHop.fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed

/--
info: 'Cryptix.CertiAkita.BlindedHop.rho_zero_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rho_zero_budget

/--
info: 'Cryptix.CertiAkita.BlindedHop.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform

/--
info: 'Cryptix.CertiAkita.BlindedHop.data_processing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms data_processing

/--
info: 'Cryptix.CertiAkita.BlindedHop.wrapped_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wrapped_uniform

/--
info: 'Cryptix.CertiAkita.BlindedHop.leaf_shape' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms leaf_shape

/--
info: 'Cryptix.CertiAkita.BlindedHop.salted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms salted
