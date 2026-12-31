import CryptixProofs.CertiAkita.WeightedRecorderLinkBound
import CryptixProofs.CertiAkita.WeightedRecorderAudit

/-!
# Weighted WHIR setup and changing-database audit

The probability statement ends at algebraic readiness. Public input
alignment is charged for adaptive inputs. Neither the remaining WHIR
rounds nor a verifier AIR extraction theorem follow from this audit.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Aligned : Scope →
  Table → Array EF → Array EF → Cryptix.CertiWHIR.ExtraMaskOpening → Prop :=
fun scope D point targets em =>
  have init :=
    Cryptix.CertiWHIR.initWhirChallengerMultiWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
      Cryptix.CertiAkita.BlindedHop.cert.params point targets;
  scope init.state = { point := point, targets := targets, weights := em.msbWeights }
-/
#guard_msgs (whitespace := lax) in
#print Aligned

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.readFirst : Scope →
  Table → Cryptix.CertiFRI.P3.Digest64 → ByteArray → Option Instance :=
fun scope D init bytes => do
  let p ← Pending.read bytes
  let mask ← Cryptix.CertiWHIR.Qrom.dbPreimageExt5 D Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck p.mask
  let coord ← Cryptix.CertiWHIR.Qrom.dbPreimageExt5 D Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck p.coord
  let dots ← Cryptix.CertiWHIR.Qrom.dbPreimageRes D 20 p.dots
  let value ← Cryptix.CertiWHIR.Qrom.dbPreimageExt5 D Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck p.value
  have a : Parameters := scope init
  pure
      (fromDb D p.root a.point a.targets
        { msbCoord := coord, msbWeights := a.weights, rDots := dots, maskEval := value } mask)
-/
#guard_msgs (whitespace := lax) in
#print readFirst

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.readSecond : Scope →
  Table → Cryptix.CertiFRI.P3.Digest64 → ByteArray → Option Second :=
fun scope D s bytes => do
  let __x ← Cryptix.CertiWHIR.Qrom.dbAbsorbInfo D s
  match __x with
    | (r, init, first, y) =>
      have __do_jp := fun __r => do
        let a ← readFirst scope D init first
        let __x ← scanFive (wordsOf y)
        match __x with
          | (fst, ρ, γ, β, z₀, z₁) => do
            let __x ← Cryptix.CertiWHIR.Qrom.decodeDigest64Pair bytes
            match __x with
              | (d₀, d₁) => do
                let v₀ ← Cryptix.CertiWHIR.Qrom.dbPreimageExt5 D Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirOod d₀
                let v₁ ← Cryptix.CertiWHIR.Qrom.dbPreimageExt5 D Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirOod d₁
                pure { active := a, rho := ρ, gamma := γ, beta := β, z₀ := z₀, y₀ := v₀, z₁ := z₁, y₁ := v₁ };
      if (r != 1) = true then do
        let __r ← failure
        __do_jp __r
      else __do_jp ()
-/
#guard_msgs (whitespace := lax) in
#print readSecond

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.mark : Scope →
  Table → Cryptix.CertiWHIR.Qrom.WhirQromX → Cryptix.CertiWHIR.Qrom.WhirQromY → Prop :=
fun scope D x y =>
  match Cryptix.CertiWHIR.Qrom.absorbKeyInfoOfOpt (some x) with
  | none => False
  | some (round, st, bytes) =>
    if round = 1 then ∃ a, readFirst scope D st bytes = some a ∧ a.badFirst y
    else if round = 2 then ∃ a, readSecond scope D st bytes = some a ∧ a.bad y else False
-/
#guard_msgs (whitespace := lax) in
#print mark

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Ready : Answers →
  Table →
    Array EF → Array EF → Cryptix.CertiWHIR.ExtraMaskOpening → ByteArray → Cryptix.CertiFRI.P3.Digest64 → EF → Prop :=
fun H D point targets em proof root mask =>
  have s := fromDb D root point targets em mask;
  ∃ c t ρ γ β ξ claim oods,
    Cryptix.CertiWHIR.Qrom.proofRoot0 proof = some root ∧
      Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty ∧
        FirstRound H D c t claim ∧
          oods.size = 2 ∧
            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel claim =
                combined γ ρ mask targets +
                    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β * combined γ ρ em.maskEval em.rDots +
                  ∑ i,
                    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ ^ (1 + ↑i) *
                      Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[↑i].2 ∧
              ¬s.badRho (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) ∧
                ¬s.badGamma (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) ∧
                  ¬s.badBeta (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β) ∧
                    ¬s.badXi (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β)
                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.1)
                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.2)
                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.1)
                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.2)
                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ)
-/
#guard_msgs (whitespace := lax) in
#print Ready

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Hit : Scope → Table → Prop :=
fun scope D => ∃ x y, D x = some y ∧ mark scope D x y
-/
#guard_msgs (whitespace := lax) in
#print Hit

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.links : Cryptix.CertiWHIR.Qrom.WhirQromX →
  Finset Cryptix.CertiFRI.P3.Digest64 :=
fun x =>
  (match Cryptix.CertiWHIR.Qrom.absorbKeyInfoOfOpt (some x) with
    | none => []
    | some (r, s, b) => if r = 1 then firstRefs b else if r = 2 then secondRefs s b else []).toFinset
-/
#guard_msgs (whitespace := lax) in
#print links

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.touched : Table → Finset Cryptix.CertiFRI.P3.Digest64 :=
fun D => Cryptix.CertiWHIR.Qrom.dbTouchedDigests D ∪ {x | (D x).isSome = true}.biUnion links
-/
#guard_msgs (whitespace := lax) in
#print touched

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Trouble : Test → Table → Prop :=
fun test D => Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D ∨ ∃ x y, D x = some y ∧ test D x y
-/
#guard_msgs (whitespace := lax) in
#print Trouble

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Stable : Test → Prop :=
fun test =>
  ∀ (D : Table) (x : Cryptix.CertiWHIR.Qrom.WhirQromX) (u : Cryptix.CertiWHIR.Qrom.WhirQromY),
    ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
      D x = none →
        u 0 ∉ touched D →
          ∀ (k : Cryptix.CertiWHIR.Qrom.WhirQromX) (y : Cryptix.CertiWHIR.Qrom.WhirQromY),
            u 0 ∉ avoid k → (test (Function.update D x (some u)) k y ↔ test D k y)
-/
#guard_msgs (whitespace := lax) in
#print Stable

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Unready.{u_1} : {W : Type u_1} →
  (Adv W → Input) → (Nv : ℕ) → Outcome W Nv → Prop :=
fun {W} input Nv st =>
  have b := input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  ∃ root mask,
    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 st.2)
          Cryptix.CertiAkita.BlindedHop.cert.params b.point b.targets (some b.em) b.proof =
        some (root, mask) ∧
      ¬∃ H, Ready H st.2 b.point b.targets b.em b.proof root mask
-/
#guard_msgs (whitespace := lax) in
#print Unready

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.ScopeError.{u_1} : {W : Type u_1} →
  Scope → (Adv W → Input) → (Nv : ℕ) → Outcome W Nv → Prop :=
fun {W} scope input Nv st =>
  have b := input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  ∃ root mask,
    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 st.2)
          Cryptix.CertiAkita.BlindedHop.cert.params b.point b.targets (some b.em) b.proof =
        some (root, mask) ∧
      ¬Aligned scope st.2 b.point b.targets b.em
-/
#guard_msgs (whitespace := lax) in
#print ScopeError

/--
info: @readFirst_eq : ∀ {scope : Scope} {D : Table} {root init : Cryptix.CertiFRI.P3.Digest64} {p : Pending}
  {point targets : Array EF} {mask : EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    scope init = { point := point, targets := targets, weights := em.msbWeights } →
      Tags D p root mask em → readFirst scope D init p.bytes = some (fromDb D root point targets em mask)
-/
#guard_msgs (whitespace := lax) in
#check @readFirst_eq

/--
info: @readSecond_eq : ∀ {scope : Scope} {D : Table} {init : Cryptix.CertiFRI.P3.Digest64} {p : Pending},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ {a : Instance} {o₀ o₁ y : Cryptix.CertiWHIR.Qrom.WhirQromY} {n : ℕ} {ρ γ β z₀ z₁ v₀ v₁ : EF},
      D (p.key init) = some y →
        D (Cryptix.CertiWHIR.Qrom.ext5HashKey Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirOod v₀) = some o₀ →
          D (Cryptix.CertiWHIR.Qrom.ext5HashKey Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirOod v₁) = some o₁ →
            readFirst scope D init p.bytes = some a →
              scanFive (wordsOf y) = some (n, ρ, γ, β, z₀, z₁) →
                readSecond scope D (y 0) (Cryptix.CertiWHIR.Qrom.digest64PairBytes (o₀ 0) (o₁ 0)) =
                  some { active := a, rho := ρ, gamma := γ, beta := β, z₀ := z₀, y₀ := v₀, z₁ := z₁, y₁ := v₁ }
-/
#guard_msgs (whitespace := lax) in
#check @readSecond_eq

/--
info: @first_aligned : ∀ {D : Table} {point targets : Array EF} {root : Cryptix.CertiFRI.P3.Digest64}
  {em : Cryptix.CertiWHIR.ExtraMaskOpening} {mask : EF} {p : Pending} {y₁ : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    Tags D p root mask em →
      D (p.key (initial D point targets).state) = some y₁ →
        have O := Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D;
        have c :=
          Cryptix.CertiWHIR.chFlushWith O
            (observe O Cryptix.CertiAkita.BlindedHop.cert.params point targets em root mask);
        Cryptix.CertiWHIR.Qrom.ChMeta c 1 (y₁ 0) ByteArray.empty ∧
          Cryptix.CertiWHIR.Qrom.XofStreamAligned O (wordsOf y₁) c 0
-/
#guard_msgs (whitespace := lax) in
#check @first_aligned

/--
info: @second_aligned : ∀ {D : Table} {ρ γ β : EF} {y₁ y₂ o₀ o₁ : Cryptix.CertiWHIR.Qrom.WhirQromY},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ {c c' : Cryptix.CertiWHIR.TwoCursor} {t t₃ t₄ t₅ t₆ : Cryptix.CertiFRI.P3.V7.V7Challenger}
      {oods : Array (EF × EF)},
      Cryptix.CertiWHIR.Qrom.ChMeta (Cryptix.CertiWHIR.chFlushWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t) 1
          (y₁ 0) ByteArray.empty →
        Cryptix.CertiWHIR.sampleChallengeExt5With (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t = some (t₃, ρ) →
          Cryptix.CertiWHIR.sampleChallengeExt5With (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t₃ = some (t₄, γ) →
            Cryptix.CertiWHIR.sampleChallengeExt5With (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t₄ = some (t₅, β) →
              Cryptix.CertiWHIR.readOodSamplesWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) c t₅ 2 =
                  some (c', t₆, oods) →
                D (Cryptix.CertiWHIR.Qrom.ext5HashKey Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirOod oods[0]!.2) =
                    some o₀ →
                  D (Cryptix.CertiWHIR.Qrom.ext5HashKey Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirOod oods[1]!.2) =
                      some o₁ →
                    D (Cryptix.CertiWHIR.Qrom.absorb2Key 2 (y₁ 0) (o₀ 0) (o₁ 0)) = some y₂ →
                      Cryptix.CertiWHIR.Qrom.XofStreamAligned (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
                        (wordsOf y₂) (Cryptix.CertiWHIR.chFlushWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t₆) 0
-/
#guard_msgs (whitespace := lax) in
#check @second_aligned

/--
info: mark_rate : ∀ (scope : Scope) (D : Table) (x : Cryptix.CertiWHIR.Qrom.WhirQromX),
  Cryptix.CertiFRI.Oracle.FractionLE (mark scope D x) (3 / 4 / 2 ^ 259)
-/
#guard_msgs (whitespace := lax) in
#check @mark_rate

/--
info: @ready_of_recorded : ∀ {scope : Scope} {H : Answers} {D : Table} {point targets : Array EF}
  {em : Cryptix.CertiWHIR.ExtraMaskOpening} {proof : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    Aligned scope D point targets em →
      ¬Hit scope D → Recorded H D point targets em proof root mask → Ready H D point targets em proof root mask
-/
#guard_msgs (whitespace := lax) in
#check @ready_of_recorded

/--
info: @Ready.recover : ∀ {H : Answers} {D : Table} {point targets : Array EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {proof : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF},
  Ready H D point targets em proof root mask →
    targets.size = 20 →
      em.rDots.size = 20 →
        em.msbWeights.size ≤ 2 ^ 22 →
          have s := fromDb D root point targets em mask;
          ∃ c t ρ γ β ξ claim oods,
            Cryptix.CertiWHIR.Qrom.proofRoot0 proof = some root ∧
              Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty ∧
                FirstRound H D c t claim ∧
                  oods.size = 2 ∧
                    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel claim =
                        combined γ ρ mask targets +
                            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β * combined γ ρ em.maskEval em.rDots +
                          ∑ i,
                            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ ^ (1 + ↑i) *
                              Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[↑i].2 ∧
                      ∀ (P : Polynomial Cryptix.CertiFRI.P3.Fp5Model),
                        ∀ B ⊆ dom,
                          rc.cert.thrLo ≤ B.card →
                            P.degree < ↑rc.cert.d →
                              (∀ z ∈ B,
                                  s.word (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                                      (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) z =
                                    Polynomial.eval z P) →
                                Cryptix.CertiWHIR.Qrom.whirClaimSum
                                      (initialWeight s.x s.w (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β)
                                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ)
                                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.1)
                                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.1))
                                      (Cryptix.CertiWHIR.Exec.Refines.polyTable 23 P) =
                                    Cryptix.CertiFRI.P3.GoldilocksExt5.toModel claim →
                                  s.ValidOn B ∧
                                    Polynomial.eval (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.1) P =
                                        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.2 ∧
                                      Polynomial.eval (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.1) P =
                                        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.2
-/
#guard_msgs (whitespace := lax) in
#check @Ready.recover

/--
info: links_card : ∀ (x : Cryptix.CertiWHIR.Qrom.WhirQromX), (links x).card ≤ 5
-/
#guard_msgs (whitespace := lax) in
#check @links_card

/--
info: touched_card : ∀ (D : Table), (touched D).card ≤ 9 * Cryptix.CertiFRI.Qrom.dbSize D
-/
#guard_msgs (whitespace := lax) in
#check @touched_card

/--
info: @first_stable : ∀ {D : Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX} {u : Cryptix.CertiWHIR.Qrom.WhirQromY}
  (scope : Scope),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ touched D →
        ∀ (st : Cryptix.CertiFRI.P3.Digest64) (b : ByteArray),
          u 0 ∉ firstRefs b → readFirst scope (Function.update D x (some u)) st b = readFirst scope D st b
-/
#guard_msgs (whitespace := lax) in
#check @first_stable

/--
info: @second_stable : ∀ {D : Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX} {u : Cryptix.CertiWHIR.Qrom.WhirQromY}
  (scope : Scope),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ touched D →
        ∀ (st : Cryptix.CertiFRI.P3.Digest64) (b : ByteArray),
          u 0 ∉ secondRefs st b → readSecond scope (Function.update D x (some u)) st b = readSecond scope D st b
-/
#guard_msgs (whitespace := lax) in
#check @second_stable

/--
info: @mark_stable : ∀ {D : Table} {x : Cryptix.CertiWHIR.Qrom.WhirQromX} {u : Cryptix.CertiWHIR.Qrom.WhirQromY}
  (scope : Scope),
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    D x = none →
      u 0 ∉ touched D →
        ∀ (key : Cryptix.CertiWHIR.Qrom.WhirQromX) (y : Cryptix.CertiWHIR.Qrom.WhirQromY),
          u 0 ∉ links key → (mark scope (Function.update D x (some u)) key y ↔ mark scope D key y)
-/
#guard_msgs (whitespace := lax) in
#check @mark_stable

/--
info: stable_setup : ∀ (scope : Scope), Stable (mark scope)
-/
#guard_msgs (whitespace := lax) in
#check @stable_setup

/--
info: @progress : ∀ {test : Test},
  Stable test →
    ∀ {ε : ℝ},
      0 ≤ ε →
        (∀ (D : Table) (x : Cryptix.CertiWHIR.Qrom.WhirQromX), Cryptix.CertiFRI.Oracle.FractionLE (test D x) ε) →
          ∀ {W : Type u_1} [inst : Fintype W]
            {V :
              Cryptix.CertiWHIR.Qrom.WhirQromX →
                Cryptix.CertiWHIR.Qrom.WhirQromY → Cryptix.CertiFRI.Qrom.QState W → Cryptix.CertiFRI.Qrom.QState W},
            (∀ (x : Cryptix.CertiWHIR.Qrom.WhirQromX) (y : Cryptix.CertiWHIR.Qrom.WhirQromY),
                Cryptix.CertiFRI.Qrom.IsUnitary (V x y)) →
              ∀
                (alg :
                  Cryptix.CertiFRI.Qrom.QQueryAlgorithm (Cryptix.CertiWHIR.Qrom.WhirQromX × W)
                    Cryptix.CertiWHIR.Qrom.WhirQromX Cryptix.CertiWHIR.Qrom.WhirQromY),
                (∀ (k : ℕ), alg.oracleU k = Cryptix.CertiFRI.Qrom.compressedOracle V) →
                  ∀ (N : ℕ),
                    Cryptix.CertiFRI.Qrom.measProb (fun s => Trouble test s.2) (Cryptix.CertiFRI.Qrom.runAlg alg N) ≤
                      65 / 64 * 8 * ↑N ^ 2 * ε + 65 * 180 * ↑N ^ 3 / ↑(Fintype.card Cryptix.CertiFRI.P3.Digest64)
-/
#guard_msgs (whitespace := lax) in
#check @progress

/--
info: @setup_error : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Q + Nv ≤ 2 ^ 128 →
    Cryptix.CertiFRI.Qrom.measProb (fun st => Trouble (mark scope) st.2) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      49 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @setup_error

/--
info: @unready_cases : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) (Nv : ℕ) (st : Outcome W Nv),
  Unready input Nv st → ScopeError scope input Nv st ∨ Trouble (mark scope) st.2 ∨ Missing (programOf input) Nv st
-/
#guard_msgs (whitespace := lax) in
#check @unready_cases

/--
info: @readiness_bound : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    Q + Nv ≤ 2 ^ 128 →
      have run := experiment (programOf input) hAdvU hψ Q Nv;
      Cryptix.CertiFRI.Qrom.measProb (Unready input Nv) run ≤
        Cryptix.CertiFRI.Qrom.measProb (ScopeError scope input Nv) run + 50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @readiness_bound

/--
info: @fixed_readiness : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) (p : Parameters),
  (∀ (a : Adv W), p = { point := (input a).point, targets := (input a).targets, weights := (input a).em.msbWeights }) →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      Q + Nv ≤ 2 ^ 128 →
        Cryptix.CertiFRI.Qrom.measProb (Unready input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
          50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @fixed_readiness

/--
info: @fixed_readiness_64 : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) (p : Parameters),
  (∀ (a : Adv W), p = { point := (input a).point, targets := (input a).targets, weights := (input a).em.msbWeights }) →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      Q + Nv ≤ 2 ^ 64 →
        Cryptix.CertiFRI.Qrom.measProb (Unready input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
          50 / 64 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @fixed_readiness_64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.readFirst_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms readFirst_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.readSecond_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms readSecond_eq

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.first_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_aligned

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.second_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms second_aligned

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.mark_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mark_rate

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.ready_of_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ready_of_recorded

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Ready.recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Ready.recover

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.links_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms links_card

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.touched_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms touched_card

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.first_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.second_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms second_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.mark_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mark_stable

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.stable_setup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stable_setup

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.progress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms progress

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.setup_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms setup_error

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.unready_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unready_cases

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.readiness_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms readiness_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.fixed_readiness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_readiness

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.fixed_readiness_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_readiness_64
