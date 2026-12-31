import CryptixProofs.CertiAkita.WeightedRecorderBound

/-!
# Locks for the weighted WHIR recording experiment

The missed-evidence event is narrower than false-opening acceptance.
The ordinary WHIR QROM theorem does not establish this weighted
opening's knowledge soundness.
-/

open Cryptix.CertiAkita.BlindedHop.Weighted

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.qWeightedObserve : Cryptix.CertiFRI.P3.V7.V7Challenger →
  Cryptix.CertiFRI.P3.Digest64 →
    EF → Cryptix.CertiWHIR.ExtraMaskOpening → Cryptix.CertiWHIR.Qrom.WhirComp Cryptix.CertiFRI.P3.V7.V7Challenger :=
fun ch root mask em =>
  Cryptix.CertiFRI.Oracle.OracleComp.bind
    (Cryptix.CertiWHIR.Qrom.qObserveTagged (ch.observeDigest64 root) Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
      (Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes ByteArray.empty mask))
    fun t =>
    Cryptix.CertiFRI.Oracle.OracleComp.bind
      (Cryptix.CertiWHIR.Qrom.qObserveTagged t Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
        (Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes ByteArray.empty em.msbCoord))
      fun t =>
      Cryptix.CertiFRI.Oracle.OracleComp.bind
        (Cryptix.CertiWHIR.Qrom.qObserveTagged t Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
          (Cryptix.CertiWHIR.Qrom.encodeExt5Arr em.rDots))
        fun t =>
        Cryptix.CertiWHIR.Qrom.qObserveTagged t Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
          (Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes ByteArray.empty em.maskEval)
-/
#guard_msgs (whitespace := lax) in
#print qWeightedObserve

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.qCoins : Array EF →
  Array EF → Cryptix.CertiWHIR.TwoCursor → Cryptix.CertiFRI.P3.V7.V7Challenger → Cryptix.CertiWHIR.Qrom.WhirComp Unit :=
fun point targets cur ch =>
  Cryptix.CertiFRI.Oracle.OracleComp.bind (Cryptix.CertiWHIR.Qrom.qFlush ch) fun p =>
    have H := Cryptix.CertiWHIR.Qrom.xofOnlyOracle p.2;
    match Cryptix.CertiWHIR.sampleChallengeExt5With H p.1 with
    | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
    | some (t₃, snd) =>
      match Cryptix.CertiWHIR.sampleChallengeExt5With H t₃ with
      | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
      | some (t₄, snd) =>
        match Cryptix.CertiWHIR.sampleChallengeExt5With H t₄ with
        | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
        | some (t₅, snd) =>
          Cryptix.CertiFRI.Oracle.OracleComp.bind (Cryptix.CertiWHIR.Qrom.qReadOod2 cur t₅ p.2) fun o =>
            match o with
            | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
            | some (c, t) => qCombine point targets c t
-/
#guard_msgs (whitespace := lax) in
#print qCoins

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.qCombine : Array EF →
  Array EF → Cryptix.CertiWHIR.TwoCursor → Cryptix.CertiFRI.P3.V7.V7Challenger → Cryptix.CertiWHIR.Qrom.WhirComp Unit :=
fun point targets cur ch =>
  Cryptix.CertiFRI.Oracle.OracleComp.bind (Cryptix.CertiWHIR.Qrom.qFlush ch) fun p =>
    match Cryptix.CertiWHIR.sampleChallengeExt5With (Cryptix.CertiWHIR.Qrom.xofOnlyOracle p.2) p.1 with
    | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
    | some (t, snd) =>
      Cryptix.CertiWHIR.Qrom.qWhirCoreGen (Cryptix.CertiAkita.BlindedHop.context point targets) cur t
        (Cryptix.CertiAkita.BlindedHop.cert.params.numCols + 5)
-/
#guard_msgs (whitespace := lax) in
#print qCombine

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.recorder : Array EF →
  Array EF → Cryptix.CertiWHIR.ExtraMaskOpening → ByteArray → Cryptix.CertiWHIR.Qrom.WhirComp Unit :=
fun point targets em proof =>
  if
      point.size ≠ Cryptix.CertiAkita.BlindedHop.cert.params.logNumRows ∨
        targets.size ≠ Cryptix.CertiAkita.BlindedHop.cert.params.numCols then
    Cryptix.CertiFRI.Oracle.OracleComp.pure ()
  else
    match Cryptix.CertiWHIR.TwoCursor.init proof with
    | some (Cryptix.CertiWHIR.WhirMode.zk, cur) =>
      Cryptix.CertiFRI.Oracle.OracleComp.bind
        (Cryptix.CertiWHIR.Qrom.qInitChallenger Cryptix.CertiAkita.BlindedHop.cert.params point targets) fun ch =>
        match cur.readFrontDigest64 with
        | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
        | some (c₁, root) =>
          match c₁.readFrontExt5 with
          | none => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
          | some (c₂, mask) =>
            if
                em.rDots.size ≠ Cryptix.CertiAkita.BlindedHop.cert.params.numCols ∨
                  em.msbWeights.size > 2 ^ Cryptix.CertiAkita.BlindedHop.cert.params.logNumRows then
              Cryptix.CertiFRI.Oracle.OracleComp.bind
                (Cryptix.CertiWHIR.Qrom.qObserveTagged (ch.observeDigest64 root)
                  Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
                  (Cryptix.CertiFRI.P3.GoldilocksExt5.pushBytes ByteArray.empty mask))
                fun x => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
            else Cryptix.CertiFRI.Oracle.OracleComp.bind (qWeightedObserve ch root mask em) (qCoins point targets c₂)
    | x => Cryptix.CertiFRI.Oracle.OracleComp.pure ()
-/
#guard_msgs (whitespace := lax) in
#print recorder

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Pending.bytes : Pending → ByteArray :=
fun p =>
  Cryptix.CertiWHIR.Qrom.digest64PairBytes p.root p.mask ++ Cryptix.CertiWHIR.Qrom.digest64Bytes p.coord ++
      Cryptix.CertiWHIR.Qrom.digest64Bytes p.dots ++
    Cryptix.CertiWHIR.Qrom.digest64Bytes p.value
-/
#guard_msgs (whitespace := lax) in
#print Pending.bytes

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Tags : Table →
  Pending → Cryptix.CertiFRI.P3.Digest64 → EF → Cryptix.CertiWHIR.ExtraMaskOpening → Prop :=
fun D p root mask em =>
  ∃ (sz : em.rDots.size = 20),
    ∃ y₁ y₂ y₃ y₄,
      D (Cryptix.CertiWHIR.Qrom.ext5HashKey Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck mask) = some y₁ ∧
        D (Cryptix.CertiWHIR.Qrom.ext5HashKey Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck em.msbCoord) = some y₂ ∧
          D (Cryptix.CertiWHIR.Qrom.resHashKey em.rDots ⋯) = some y₃ ∧
            D (Cryptix.CertiWHIR.Qrom.ext5HashKey Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck em.maskEval) =
                some y₄ ∧
              p = { root := root, mask := y₁ 0, coord := y₂ 0, dots := y₃ 0, value := y₄ 0 }
-/
#guard_msgs (whitespace := lax) in
#print Tags

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.SetupKeys : Table →
  Pending → Cryptix.CertiFRI.P3.Digest64 → Array (EF × EF) → Cryptix.CertiFRI.P3.V7.V7Challenger → Prop :=
fun D p init oods t =>
  ∃ y₁ o₀ o₁ y₂,
    D (p.key init) = some y₁ ∧
      D (Cryptix.CertiWHIR.Qrom.ext5HashKey Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirOod oods[0]!.2) = some o₀ ∧
        D (Cryptix.CertiWHIR.Qrom.ext5HashKey Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirOod oods[1]!.2) = some o₁ ∧
          D (Cryptix.CertiWHIR.Qrom.absorb2Key 2 (y₁ 0) (o₀ 0) (o₁ 0)) = some y₂ ∧
            Cryptix.CertiWHIR.Qrom.ChMeta t 2 (y₂ 0) ByteArray.empty
-/
#guard_msgs (whitespace := lax) in
#print SetupKeys

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.FirstRound : Answers →
  Table → Cryptix.CertiWHIR.TwoCursor → Cryptix.CertiFRI.P3.V7.V7Challenger → EF → Prop :=
fun H D c t claim =>
  ∃ cs ts v a b xs,
    ∃ (len : xs.size = 3),
      cs 0 = c ∧
        ts 0 = t ∧
          v 0 = claim ∧
            Cryptix.CertiWHIR.runSumcheckRoundsWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) c t claim 3 =
                some (cs 3, ts 3, v 3, xs) ∧
              Cryptix.CertiFRI.Oracle.OracleComp.run H (Cryptix.CertiWHIR.Qrom.qRunSumcheckRounds 3 c t) =
                  some (cs 3, ts 3) ∧
                Cryptix.CertiWHIR.Qrom.ChMeta (ts 3) 5 (ts 3).state ByteArray.empty ∧
                  Cryptix.CertiWHIR.Qrom.AllScStepsInDb D 2 3 a b ts ∧
                    ∀ (j : Fin 3),
                      ∃ mid,
                        (cs j.castSucc).readFrontExt5 = some (mid, a j) ∧
                          mid.readFrontExt5 = some (cs j.succ, b j) ∧
                            Cryptix.CertiWHIR.sampleChallengeExt5With (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
                                  (Cryptix.CertiWHIR.observeTaggedWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
                                    (ts j.castSucc) Cryptix.CertiFRI.P3.V7.Blake2bDomain.whirSumcheck
                                    (Cryptix.CertiWHIR.encodeSumcheckRound (a j) (b j))) =
                                some (ts j.succ, xs[↑j]) ∧
                              v j.succ =
                                Cryptix.CertiWHIR.sumcheckEvalDeg2 (a j)
                                  (Cryptix.CertiWHIR.sumcheckRecoverC1 (v j.castSucc) (a j) (b j)) (b j) xs[↑j]
-/
#guard_msgs (whitespace := lax) in
#print FirstRound

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Recorded : Answers →
  Table →
    Array EF → Array EF → Cryptix.CertiWHIR.ExtraMaskOpening → ByteArray → Cryptix.CertiFRI.P3.Digest64 → EF → Prop :=
fun H D point targets em proof root mask =>
  have O := Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D;
  have init := Cryptix.CertiWHIR.initWhirChallengerMultiWith O Cryptix.CertiAkita.BlindedHop.cert.params point targets;
  ∃ c₁ c₂ c₃ t₃ t₄ t₅ t₆ t₇ ρ γ β ξ claim oods pending,
    Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D
        (Cryptix.CertiWHIR.Qrom.qInitChallenger Cryptix.CertiAkita.BlindedHop.cert.params point targets) ∧
      { bytes := proof, front := 4, back := proof.size }.readFrontDigest64 = some (c₁, root) ∧
        c₁.readFrontExt5 = some (c₂, mask) ∧
          Tags D pending root mask em ∧
            Cryptix.CertiWHIR.sampleChallengeExt5With O
                  (observe O Cryptix.CertiAkita.BlindedHop.cert.params point targets em root mask) =
                some (t₃, ρ) ∧
              Cryptix.CertiWHIR.sampleChallengeExt5With O t₃ = some (t₄, γ) ∧
                Cryptix.CertiWHIR.sampleChallengeExt5With O t₄ = some (t₅, β) ∧
                  Cryptix.CertiWHIR.readOodSamplesWith O c₂ t₅ 2 = some (c₃, t₆, oods) ∧
                    Cryptix.CertiWHIR.sampleChallengeExt5With O t₆ = some (t₇, ξ) ∧
                      SetupKeys D pending init.state oods t₇ ∧
                        Cryptix.CertiFRI.P3.GoldilocksExt5.toModel claim =
                            combined γ ρ mask targets +
                                Cryptix.CertiFRI.P3.GoldilocksExt5.toModel β * combined γ ρ em.maskEval em.rDots +
                              ∑ i,
                                Cryptix.CertiFRI.P3.GoldilocksExt5.toModel ξ ^ (1 + ↑i) *
                                  Cryptix.CertiFRI.P3.GoldilocksExt5.toModel oods[↑i].2 ∧
                          FirstRound H D c₃ t₇ claim ∧
                            Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D
                              (Cryptix.CertiWHIR.Qrom.qWhirCoreGen (Cryptix.CertiAkita.BlindedHop.context point targets)
                                c₃ t₇ 25)
-/
#guard_msgs (whitespace := lax) in
#print Recorded

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.experiment.{u_1} : {W : Type u_1} →
  [inst : Fintype W] →
    (Adv W → Cryptix.CertiWHIR.Qrom.WhirComp Unit) →
      {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)} →
        (∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) →
          {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)} →
            Cryptix.CertiFRI.Qrom.IsUnitState ψ₀ → ℕ → (Nv : ℕ) → Cryptix.CertiFRI.Qrom.QState (Outcome W Nv) :=
fun {W} [Fintype W] comp {advU} hAdvU {ψ₀} hψ Q Nv =>
  Cryptix.CertiFRI.Qrom.liftAdv (Cryptix.CertiFRI.Qrom.verFinalOfComp Cryptix.CertiWHIR.Qrom.whirX0 Nv)
    (Cryptix.CertiFRI.Qrom.runAlg
      (Cryptix.CertiFRI.Qrom.verCOAlg comp Cryptix.CertiWHIR.Qrom.whirOpY Cryptix.CertiWHIR.Qrom.whirX0
        Cryptix.CertiWHIR.Qrom.whirY0 hAdvU hψ Q Nv)
      (Q + Nv))
-/
#guard_msgs (whitespace := lax) in
#print experiment

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Missing.{u_1} : {W : Type u_1} →
  (Adv W → Cryptix.CertiWHIR.Qrom.WhirComp Unit) → (Nv : ℕ) → Outcome W Nv → Prop :=
fun {W} comp Nv st => ¬∃ H, Cryptix.CertiWHIR.Qrom.AllQueriesInDb H st.2 (comp (Cryptix.CertiFRI.Qrom.verSavedAdv st.1))
-/
#guard_msgs (whitespace := lax) in
#print Missing

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.programOf.{u_1} : {W : Type u_1} →
  (Adv W → Input) → Adv W → Cryptix.CertiWHIR.Qrom.WhirComp Unit :=
fun {W} input a =>
  have b := input a;
  recorder b.point b.targets b.em b.proof
-/
#guard_msgs (whitespace := lax) in
#print programOf

/--
info: def Cryptix.CertiAkita.BlindedHop.Weighted.Missed.{u_1} : {W : Type u_1} →
  (Adv W → Input) → (Nv : ℕ) → Outcome W Nv → Prop :=
fun {W} input Nv st =>
  have b := input (Cryptix.CertiFRI.Qrom.verSavedAdv st.1);
  ∃ root mask,
    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 st.2)
          Cryptix.CertiAkita.BlindedHop.cert.params b.point b.targets (some b.em) b.proof =
        some (root, mask) ∧
      ¬∃ H, Recorded H st.2 b.point b.targets b.em b.proof root mask
-/
#guard_msgs (whitespace := lax) in
#print Missed

/--
info: recorder_cost : ∀ (point targets : Array EF) (em : Cryptix.CertiWHIR.ExtraMaskOpening) (proof : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (recorder point targets em proof) 32010
-/
#guard_msgs (whitespace := lax) in
#check @recorder_cost

/--
info: recorder_bound : ∀ (point targets : Array EF) (em : Cryptix.CertiWHIR.ExtraMaskOpening) (proof : ByteArray),
  Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (recorder point targets em proof)
    Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound
-/
#guard_msgs (whitespace := lax) in
#check @recorder_bound

/--
info: Pending.injective : Function.Injective Pending.bytes
-/
#guard_msgs (whitespace := lax) in
#check @Pending.injective

/--
info: Pending.read_bytes : ∀ (p : Pending), Pending.read p.bytes = some p
-/
#guard_msgs (whitespace := lax) in
#check @Pending.read_bytes

/--
info: Pending.absorb_size : ∀ (p : Pending) (s : Cryptix.CertiFRI.P3.Digest64),
  (Cryptix.CertiFRI.P3.V7.absorbMsg 1 s p.bytes).size = 392
-/
#guard_msgs (whitespace := lax) in
#check @Pending.absorb_size

/--
info: dots_size : ∀ (em : Cryptix.CertiWHIR.ExtraMaskOpening),
  em.rDots.size = 20 → (Cryptix.CertiWHIR.Qrom.encodeExt5Arr em.rDots).size = 800
-/
#guard_msgs (whitespace := lax) in
#check @dots_size

/--
info: @observations : ∀ {H : Answers} {D : Table} {ch : Cryptix.CertiFRI.P3.V7.V7Challenger}
  {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening},
  em.rDots.size = 20 →
    Cryptix.CertiWHIR.Qrom.ChMeta ch 0 ch.state ByteArray.empty →
      Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (qWeightedObserve ch root mask em) →
        have t := observed (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) ch root mask em;
        Cryptix.CertiFRI.Oracle.OracleComp.run H (qWeightedObserve ch root mask em) = t ∧
          ∃ p, Tags D p root mask em ∧ Cryptix.CertiWHIR.Qrom.ChMeta t 0 ch.state p.bytes
-/
#guard_msgs (whitespace := lax) in
#check @observations

/--
info: @setup_keys : ∀ {H : Answers} {D : Table} {point targets : Array EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ {p : Pending} {init : Cryptix.CertiFRI.P3.Digest64} {c₂ c₃ : Cryptix.CertiWHIR.TwoCursor}
      {ch t₃ t₄ t₅ t₆ t₇ : Cryptix.CertiFRI.P3.V7.V7Challenger} {ρ γ β ξ : EF} {oods : Array (EF × EF)},
      Cryptix.CertiWHIR.Qrom.ChMeta ch 0 init p.bytes →
        Cryptix.CertiWHIR.sampleChallengeExt5With (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) ch = some (t₃, ρ) →
          Cryptix.CertiWHIR.sampleChallengeExt5With (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t₃ = some (t₄, γ) →
            Cryptix.CertiWHIR.sampleChallengeExt5With (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t₄ = some (t₅, β) →
              Cryptix.CertiWHIR.readOodSamplesWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) c₂ t₅ 2 =
                  some (c₃, t₆, oods) →
                Cryptix.CertiWHIR.sampleChallengeExt5With (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) t₆ =
                    some (t₇, ξ) →
                  Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (qCoins point targets c₂ ch) →
                    SetupKeys D p init oods t₇ ∧
                      Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D
                        (Cryptix.CertiWHIR.Qrom.qWhirCoreGen (Cryptix.CertiAkita.BlindedHop.context point targets) c₃ t₇
                          25)
-/
#guard_msgs (whitespace := lax) in
#check @setup_keys

/--
info: @first_keys : ∀ {H : Answers} {D : Table} {point targets : Array EF} {c : Cryptix.CertiWHIR.TwoCursor}
  {t : Cryptix.CertiFRI.P3.V7.V7Challenger},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    ∀ {s : Cryptix.CertiFRI.P3.Digest64} {claim : EF},
      Cryptix.CertiWHIR.Qrom.ChMeta t 2 s ByteArray.empty →
        (Cryptix.CertiWHIR.runSumcheckRoundsWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D) c t claim 3).isSome =
            true →
          Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D
              (Cryptix.CertiWHIR.Qrom.qWhirCoreGen (Cryptix.CertiAkita.BlindedHop.context point targets) c t 25) →
            FirstRound H D c t claim
-/
#guard_msgs (whitespace := lax) in
#check @first_keys

/--
info: @recorder_sound : ∀ {H : Answers} {D : Table} {point targets : Array EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {proof : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
          Cryptix.CertiAkita.BlindedHop.cert.params point targets (some em) proof =
        some (root, mask) →
      Cryptix.CertiWHIR.Qrom.AllQueriesInDb H D (recorder point targets em proof) →
        Recorded H D point targets em proof root mask
-/
#guard_msgs (whitespace := lax) in
#check @recorder_sound

/--
info: @recorded_trace : ∀ {H : Answers} {D : Table} {point targets : Array EF} {em : Cryptix.CertiWHIR.ExtraMaskOpening}
  {proof : ByteArray} {root : Cryptix.CertiFRI.P3.Digest64} {mask : EF},
  ¬Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs D →
    Cryptix.CertiWHIR.verifyWhirZkWithWeightWith (Cryptix.CertiWHIR.Qrom.whirOracleOfDbFor 5 D)
          Cryptix.CertiAkita.BlindedHop.cert.params point targets (some em) proof =
        some (root, mask) →
      ∀ {Nv : ℕ},
        Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
          ∀ (ans : ℕ → Cryptix.CertiWHIR.Qrom.WhirQromY),
            (∀ k < Nv,
                ∀ (x : Cryptix.CertiWHIR.Qrom.WhirQromX),
                  Cryptix.CertiFRI.Qrom.nextQueryAt ans k (recorder point targets em proof) = some x →
                    ans k = H x ∧ D x = some (H x)) →
              Recorded H D point targets em proof root mask
-/
#guard_msgs (whitespace := lax) in
#check @recorded_trace

/--
info: @recording_error : ∀ {W : Type u_1} [inst : Fintype W] (comp : Adv W → Cryptix.CertiWHIR.Qrom.WhirComp Unit)
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  (∀ (a : Adv W), Cryptix.CertiFRI.Oracle.OracleComp.QueryBound (comp a) Nv) →
    Cryptix.CertiFRI.Qrom.measProb (Missing comp Nv) (experiment comp hAdvU hψ Q Nv) ≤
      2 * ↑Nv / ↑(Fintype.card Cryptix.CertiWHIR.Qrom.WhirQromY)
-/
#guard_msgs (whitespace := lax) in
#check @recording_error

/--
info: @collision_error : ∀ {W : Type u_1} [inst : Fintype W] (comp : Adv W → Cryptix.CertiWHIR.Qrom.WhirComp Unit)
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Cryptix.CertiFRI.Qrom.measProb (fun st => Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs st.2)
      (experiment comp hAdvU hψ Q Nv) ≤
    16 * ↑(Q + Nv) ^ 3 / 2 ^ 512
-/
#guard_msgs (whitespace := lax) in
#check @collision_error

/--
info: @missed_cases : ∀ {W : Type u_1} (input : Adv W → Input) (Nv : ℕ) (st : Outcome W Nv),
  Missed input Nv st →
    Cryptix.CertiFRI.Qrom.DbHasCollision Cryptix.CertiWHIR.Qrom.whirObs st.2 ∨ Missing (programOf input) Nv st
-/
#guard_msgs (whitespace := lax) in
#check @missed_cases

/--
info: @recording_bound : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    Cryptix.CertiFRI.Qrom.measProb (Missed input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤
      16 * ↑(Q + Nv) ^ 3 / 2 ^ 512 + 2 * ↑Nv / ↑(Fintype.card Cryptix.CertiWHIR.Qrom.WhirQromY)
-/
#guard_msgs (whitespace := lax) in
#check @recording_bound

/--
info: @recording_bound_64 : ∀ {W : Type u_1} (input : Adv W → Input) [inst : Fintype W]
  {advU : ℕ → Cryptix.CertiFRI.Qrom.QState (Adv W) → Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hAdvU : ∀ (k : ℕ), Cryptix.CertiFRI.Qrom.IsUnitary (advU k)) {ψ₀ : Cryptix.CertiFRI.Qrom.QState (Adv W)}
  (hψ : Cryptix.CertiFRI.Qrom.IsUnitState ψ₀) (Q Nv : ℕ),
  Cryptix.CertiWHIR.Qrom.whirVerifierQueryBound ≤ Nv →
    Q + Nv ≤ 2 ^ 64 →
      Cryptix.CertiFRI.Qrom.measProb (Missed input Nv) (experiment (programOf input) hAdvU hψ Q Nv) ≤ 1 / 2 ^ 315
-/
#guard_msgs (whitespace := lax) in
#check @recording_bound_64

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.recorder_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recorder_cost

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.recorder_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recorder_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Pending.injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pending.injective

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Pending.read_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pending.read_bytes

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.Pending.absorb_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Pending.absorb_size

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.dots_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dots_size

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.observations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms observations

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.setup_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms setup_keys

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.first_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_keys

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.recorder_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recorder_sound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.recorded_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recorded_trace

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.recording_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recording_error

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.collision_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_error

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.missed_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms missed_cases

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.recording_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recording_bound

/--
info: 'Cryptix.CertiAkita.BlindedHop.Weighted.recording_bound_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recording_bound_64
