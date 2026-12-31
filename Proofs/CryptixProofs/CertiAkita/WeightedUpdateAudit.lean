import CryptixProofs.CertiAkita.PairedBudget

/-!
# Locks for the weighted claim after the third sum-check update

The recorded continuation and the scope-mismatch terms stay explicit.
The combined estimate is a sum of probabilities in two experiments.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.InitialTranscript : Table →
  Array EF →
    Array EF →
      Cryptix.CertiWHIR.ExtraMaskOpening →
        ByteArray →
          Cryptix.CertiFRI.P3.Digest64 →
            EF →
              Cryptix.CertiWHIR.TwoCursor →
                Cryptix.CertiFRI.P3.V7.V7Challenger → EF → EF → EF → EF → Array (EF × EF) → Prop :=
fun D point targets em proof root mask c t ρ γ β ξ oods =>
  have O := Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D;
  ∃ c₁ c₂ t₃ t₄ t₅ t₆,
    { bytes := proof, front := 4, back := proof.size }.readFrontDigest64 = some (c₁, root) ∧
      c₁.readFrontExt5 = some (c₂, mask) ∧
        Cryptix.CertiWHIR.sampleChallengeExt5With O
              (observe O Cryptix.CertiAkita.BlindedHop.cert.params point targets em root mask) =
            some (t₃, ρ) ∧
          Cryptix.CertiWHIR.sampleChallengeExt5With O t₃ = some (t₄, γ) ∧
            Cryptix.CertiWHIR.sampleChallengeExt5With O t₄ = some (t₅, β) ∧
              Cryptix.CertiWHIR.readOodSamplesWith O c₂ t₅ 2 = some (c, t₆, oods) ∧
                Cryptix.CertiWHIR.sampleChallengeExt5With O t₆ = some (t, ξ)
-/
#guard_msgs (whitespace := lax) in
#print InitialTranscript

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.ThroughThree : Answers →
  Table →
    Array EF → Array EF → Cryptix.CertiWHIR.ExtraMaskOpening → ByteArray → Cryptix.CertiFRI.P3.Digest64 → EF → Prop :=
fun H D point targets em proof root mask =>
  have a := fromDb D root point targets em mask;
  ∃ c t ρ γ β ξ claim oods u,
    InitialTranscript D point targets em proof root mask c t ρ γ β ξ oods ∧
      Cryptix.CertiWHIR.Qrom.proofRoot0 proof = some root ∧
        Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty ∧
          FirstRound H D c t claim ∧
            Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D
                (Cryptix.CertiWHIR.Qrom.qWhirCoreGen (Cryptix.CertiAkita.BlindedHop.context point targets) c t 25) ∧
              oods.size = 2 ∧
                u.Replay D c t claim ∧
                  Cryptix.CertiFRI.P3.GoldilocksExt5.toModel claim =
                      a.ordinaryTarget (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) +
                            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β *
                              a.highTarget (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                                (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) +
                          Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ *
                            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.2 +
                        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ ^ 2 *
                          Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.2 ∧
                    have w :=
                      initialWeight a.x a.w (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β)
                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ)
                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.1)
                        (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.1);
                    ∀ (P : Polynomial Cryptix.CertiFRI.P3.Fp5Model),
                      ∀ B ⊆ dom,
                        rc.cert.thrLo ≤ B.card →
                          P.degree < ↑rc.cert.d →
                            (∀ z ∈ B,
                                a.word (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                                    (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) z =
                                  Polynomial.eval z P) →
                              u.finalClaim w P →
                                a.ValidOn B ∧
                                  Polynomial.eval (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.1) P =
                                      Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.2 ∧
                                    Polynomial.eval (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.1) P =
                                      Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.2
-/
#guard_msgs (whitespace := lax) in
#print ThroughThree

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.ReadSetup : Scope →
  Answers →
    Table →
      Array EF → Array EF → Cryptix.CertiWHIR.ExtraMaskOpening → ByteArray → Cryptix.CertiFRI.P3.Digest64 → EF → Prop :=
fun scope H D point targets em proof root mask =>
  have a := fromDb D root point targets em mask;
  ∃ c t ρ γ β ξ claim oods,
    InitialTranscript D point targets em proof root mask c t ρ γ β ξ oods ∧
      Cryptix.CertiWHIR.Qrom.proofRoot0 proof = some root ∧
        Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty ∧
          FirstRound H D c t claim ∧
            Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D
                (Cryptix.CertiWHIR.Qrom.qWhirCoreGen (Cryptix.CertiAkita.BlindedHop.context point targets) c t 25) ∧
              oods.size = 2 ∧
                Cryptix.CertiFRI.P3.GoldilocksExt5.toModel claim =
                    combined γ ρ mask targets +
                        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β * combined γ ρ em.maskEval em.rDots +
                      ∑ i,
                        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ ^ (1 + ↑i) *
                          Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[↑i].2 ∧
                  ¬a.badRho (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) ∧
                    ¬a.badGamma (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) ∧
                      ¬a.badBeta (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                            (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ)
                            (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β) ∧
                        ¬a.badXi (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.1)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.2)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.1)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.2)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ) ∧
                          Steps.readStart scope D t.state =
                            some
                              { active := a, rho := ρ, gamma := γ, beta := β, xi := ξ, z₀ := oods[0]!.1,
                                z₁ := oods[1]!.1, claim := claim }
-/
#guard_msgs (whitespace := lax) in
#print ReadSetup

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.MissingThree.{u_1} : {W : Type u_1} →
  (Adv W → Input) → (Nv : ℕ) → Outcome W Nv → Prop :=
fun {W} input Nv st =>
  have b := input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  ∃ root mask,
    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 st.2)
          Cryptix.CertiAkita.BlindedHop.cert.params b.point b.targets (some b.em) b.proof =
        some (root, mask) ∧
      ¬∃ H, ThroughThree H st.2 b.point b.targets b.em b.proof root mask
-/
#guard_msgs (whitespace := lax) in
#print MissingThree

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.ValidOpening : Table → Input → Cryptix.CertiFRI.P3.Digest64 → EF → Prop :=
fun D i root mask => ∃ B ⊆ dom, rc.cert.thrLo ≤ B.card ∧ (fromDb D root i.point i.targets i.em mask).ValidOn B
-/
#guard_msgs (whitespace := lax) in
#print ValidOpening

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Continued : Instance →
  EF → EF → Updates → ((Fin 23 → Bool) → Cryptix.CertiFRI.P3.Fp5Model) → Prop :=
fun a ρ γ u w =>
  ∃ P,
    ∃ B ⊆ dom,
      rc.cert.thrLo ≤ B.card ∧
        P.degree < ↑rc.cert.d ∧
          (∀ z ∈ B,
              a.word (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ) (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) z =
                Polynomial.eval z P) ∧
            u.finalClaim w P
-/
#guard_msgs (whitespace := lax) in
#print Continued

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Stopped : Answers →
  Table → Input → Cryptix.CertiFRI.P3.Digest64 → EF → Prop :=
fun H D i root mask =>
  have a := fromDb D root i.point i.targets i.em mask;
  ∃ c t ρ γ β ξ claim oods u,
    InitialTranscript D i.point i.targets i.em i.proof root mask c t ρ γ β ξ oods ∧
      Cryptix.CertiWHIR.Qrom.proofRoot0 i.proof = some root ∧
        Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty ∧
          FirstRound H D c t claim ∧
            Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D
                (Cryptix.CertiWHIR.Qrom.qWhirCoreGen (Cryptix.CertiAkita.BlindedHop.context i.point i.targets) c t 25) ∧
              oods.size = 2 ∧
                u.Replay D c t claim ∧
                  Cryptix.CertiFRI.P3.GoldilocksExt5.toModel claim =
                      a.ordinaryTarget (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                              (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) +
                            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β *
                              a.highTarget (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ρ)
                                (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel γ) +
                          Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ *
                            Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.2 +
                        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ ^ 2 *
                          Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.2 ∧
                    ¬Continued a ρ γ u
                        (initialWeight a.x a.w (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β)
                          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ)
                          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[0]!.1)
                          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[1]!.1))
-/
#guard_msgs (whitespace := lax) in
#print Stopped

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Forgery.{u_1} : {W : Type u_1} →
  (Adv W → Input) → (Nv : ℕ) → Outcome W Nv → Prop :=
fun {W} input Nv st =>
  have i := input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  ∃ root mask,
    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 st.2)
          Cryptix.CertiAkita.BlindedHop.cert.params i.point i.targets (some i.em) i.proof =
        some (root, mask) ∧
      ¬ValidOpening st.2 i root mask
-/
#guard_msgs (whitespace := lax) in
#print Forgery

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Residual.{u_1} : {W : Type u_1} →
  (Adv W → Input) → (Nv : ℕ) → Outcome W Nv → Prop :=
fun {W} input Nv st =>
  have i := input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  ∃ root mask,
    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 st.2)
          Cryptix.CertiAkita.BlindedHop.cert.params i.point i.targets (some i.em) i.proof =
        some (root, mask) ∧
      ∃ H, Stopped H st.2 i root mask
-/
#guard_msgs (whitespace := lax) in
#print Residual

/--
info: @read_setup : ∀ {scope : Scope} {H : Answers} {D : Table} {point targets : Array EF}
  {em : Cryptix.CertiWHIR.ExtraMaskOpening} {proof : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    Aligned scope D point targets em →
      ¬Hit scope D →
        targets.size = 20 →
          em.rDots.size = 20 →
            Recorded H D point targets em proof root mask → ReadSetup scope H D point targets em proof root mask
-/
#guard_msgs (whitespace := lax) in
#check @read_setup

/--
info: @transfer_three : ∀ {scope : Scope} {H : Answers} {D : Table} {point targets : Array EF}
  {em : Cryptix.CertiWHIR.ExtraMaskOpening} {proof : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    targets.size = 20 →
      em.rDots.size = 20 →
        em.msbWeights.size ≤ 2 ^ 22 →
          ReadSetup scope H D point targets em proof root mask →
            (∀ {base : Steps.Start} {u : Updates} {c : Cryptix.CertiWHIR.TwoCursor}
                {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
                Steps.readStart scope D t.state = some base →
                  Cryptix.CertiWHIR.Qrom.ChMeta t 2 t.state ByteArray.empty →
                    u.Replay D c t base.claim →
                      ¬u.Hit base.weight base.claim base.active (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel base.rho)
                          (Cryptix.CertiFRI.P3.GoldilocksExt5.toModel base.gamma) D) →
              ThroughThree H D point targets em proof root mask
-/
#guard_msgs (whitespace := lax) in
#check @transfer_three

/--
info: @three_of_accept : ∀ {D : Table} {scope : Scope} {H : Answers} {point targets : Array EF}
  {em : Cryptix.CertiWHIR.ExtraMaskOpening} {proof : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF},
  ¬Trouble (Steps.joint scope) D →
    Aligned scope D point targets em →
      Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
            Cryptix.CertiAkita.BlindedHop.cert.params point targets (some em) proof =
          some (root, mask) →
        Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (recorder point targets em proof) →
          ThroughThree H D point targets em proof root mask
-/
#guard_msgs (whitespace := lax) in
#check @three_of_accept

/--
info: @three_cases : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) (Nv : ℕ) (st : Outcome W Nv),
  MissingThree input Nv st →
    ScopeError scope input Nv st ∨ Trouble (Steps.joint scope) st.2 ∨ Missing (programOf input) Nv st
-/
#guard_msgs (whitespace := lax) in
#check @three_cases

/--
info: @three_bound : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    Q + Nv ≤ 2 ^ 128 →
      have run := experiment (programOf input) hAdvU hψ Q Nv;
      Cryptix.CertiFRI.Qrom.measProb (MissingThree input Nv) run ≤
        Cryptix.CertiFRI.Qrom.measProb (ScopeError scope input Nv) run + 50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @three_bound

/--
info: @three_fixed : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) (p : Parameters),
  (∀ (a : Adv W), p = { point := (input a).point, targets := (input a).targets, weights := (input a).em.msbWeights }) →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      Q + Nv ≤ 2 ^ 128 →
        Cryptix.CertiFRI.Qrom.measProb (MissingThree input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
          50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @three_fixed

/--
info: @three_fixed_at_64 : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) (p : Parameters),
  (∀ (a : Adv W), p = { point := (input a).point, targets := (input a).targets, weights := (input a).em.msbWeights }) →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      Q + Nv ≤ 2 ^ 64 →
        Cryptix.CertiFRI.Qrom.measProb (MissingThree input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
          50 / 64 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @three_fixed_at_64

/--
info: @stop_or_open : ∀ {H : Answers} {D : Table} {i : Input} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF},
  ThroughThree H D i.point i.targets i.em i.proof root mask → Stopped H D i root mask ∨ ValidOpening D i root mask
-/
#guard_msgs (whitespace := lax) in
#check @stop_or_open

/--
info: @forgery_cases : ∀ {W : Type u_1} (input : Adv W → Input) (Nv : ℕ) (st : Outcome W Nv),
  Forgery input Nv st → Residual input Nv st ∨ MissingThree input Nv st
-/
#guard_msgs (whitespace := lax) in
#check @forgery_cases

/--
info: @forgery_bound : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    Q + Nv ≤ 2 ^ 128 →
      have run := experiment (programOf input) hAdvU hψ Q Nv;
      Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) run ≤
        Cryptix.CertiFRI.Qrom.measProb (Residual input Nv) run +
            Cryptix.CertiFRI.Qrom.measProb (ScopeError scope input Nv) run +
          50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @forgery_bound

/--
info: @fixed_forgery_bound : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) (p : Parameters),
  (∀ (a : Adv W), p = { point := (input a).point, targets := (input a).targets, weights := (input a).em.msbWeights }) →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      Q + Nv ≤ 2 ^ 128 →
        have run := experiment (programOf input) hAdvU hψ Q Nv;
        Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) run ≤
          Cryptix.CertiFRI.Qrom.measProb (Residual input Nv) run + 50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2
-/
#guard_msgs (whitespace := lax) in
#check @fixed_forgery_bound

/--
info: combined_cost : ∀ (Q Nv q : ℕ) {N : ℕ},
  q + 101 ≤ N →
    Q + Nv ≤ N →
      21 / 256 * Cryptix.CertiAkita.OuterAir.Paired.Pinned.target q + 50 / 64 * (↑(Q + Nv) / 2 ^ 128) ^ 2 +
          35 / 256 * cap N ≤
        cap N
-/
#guard_msgs (whitespace := lax) in
#check @combined_cost

/--
info: @paired_and_weighted : ∀ {W : Type u_1} (scope : Scope) (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ) {T : Type} [inst_1 : Fintype T] (packet : T → ByteArray)
  (A : Cryptix.CertiAkita.Qrom.Prover Cryptix.CertiAkita.OuterAir.Paired.Pinned.Domain Cryptix.CertiBlake2b.Digest64 T)
  (q : ℕ) {s : Cryptix.CertiAkita.OuterAir.FirstFold.Setup},
  Cryptix.CertiAkita.OuterAir.Example.pin? = some s →
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
      ∀ {N : ℕ},
        q + 101 ≤ N →
          Q + Nv ≤ N →
            N ≤ 2 ^ 64 →
              have run := experiment (programOf input) hAdvU hψ Q Nv;
              Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor q
                        (Cryptix.CertiAkita.OuterAir.Paired.Pinned.bad packet s) +
                      Cryptix.CertiFRI.Qrom.measProb (Forgery input Nv) run +
                    35 / 256 * cap N ≤
                  Cryptix.CertiAkita.Qrom.probability A Cryptix.CertiAkita.Qrom.xor q
                          (Cryptix.CertiAkita.OuterAir.Paired.Pinned.binding packet s) +
                        Cryptix.CertiFRI.Qrom.measProb (Residual input Nv) run +
                      Cryptix.CertiFRI.Qrom.measProb (ScopeError scope input Nv) run +
                    cap N ∧
                cap N ≤ 1 / 2 ^ 128
-/
#guard_msgs (whitespace := lax) in
#check @paired_and_weighted

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.read_setup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_setup

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.transfer_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms transfer_three

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.three_of_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms three_of_accept

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.three_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms three_cases

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.three_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms three_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.three_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms three_fixed

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.three_fixed_at_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms three_fixed_at_64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.stop_or_open' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stop_or_open

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.forgery_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forgery_cases

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.forgery_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forgery_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.fixed_forgery_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_forgery_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.combined_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms combined_cost

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.paired_and_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms paired_and_weighted
