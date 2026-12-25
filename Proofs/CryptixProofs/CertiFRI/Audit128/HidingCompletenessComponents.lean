import CryptixProofs.CertiFRI.Exec.Zk.HidingCompletePowAvg
import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteEngine
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfLevelWPer

/-!
# Components of hiding single-proof completeness

The honest engine writes canonical grinding witnesses. Its failure probability in a
generated-key experiment is bounded for each salt table and after averaging over salts.
The per-circuit FRI level identity requires a layout matching the opening groups.
The conditional completeness theorem additionally requires the AIR and quotient identity.
-/

namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: Zk.HidingComplete.powWitnessCanonicalZk_honest : ∀ (Pf : Stark.Profile) (G : P3.DomainSep.KeyedInput → P3.Digest)
  (pk : Zk.HidingProver.ProvingKey) (a : Zk.HidingProver.HidingAlg) (salts : Zk.HidingProver.HidingSalts)
  (claims : P3.ByteZk.Claims) (fuel : ℕ),
  pk.pub.sys.fri = Pf.fri →
    Pf.powWitnessCanonicalZk (Zk.HidingProver.hidingSingleProofOf G pk a salts claims fuel) = true
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.HidingComplete.powWitnessCanonicalZk_honest

/--
info: 'Cryptix.CertiFRI.Zk.HidingComplete.powWitnessCanonicalZk_honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.HidingComplete.powWitnessCanonicalZk_honest

/--
info: Zk.HidingComplete.singleChecksZk_honest : ∀ (Pf : Stark.Profile) (G : P3.DomainSep.KeyedInput → P3.Digest)
  (pk : Zk.HidingProver.ProvingKey) (a : Zk.HidingProver.HidingAlg) (salts : Zk.HidingProver.HidingSalts)
  (claims : P3.ByteZk.Claims) (fuel : ℕ),
  pk.pub.sys.fri = Pf.fri →
    Pf.singleChecksZk pk.pub.sys claims (Zk.HidingProver.hidingSingleProofOf G pk a salts claims fuel) =
      Zk.HidingComplete.singleChecksKey Pf pk.pub claims
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.HidingComplete.singleChecksZk_honest

/--
info: 'Cryptix.CertiFRI.Zk.HidingComplete.singleChecksZk_honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.HidingComplete.singleChecksZk_honest

/--
info: @Zk.HidingComplete.engineComponents_engN : ∀ {n w S P R WR kOpen mw mo nR : ℕ} (G : P3.DomainSep.KeyedInput → P3.Digest)
  (pk : Zk.HidingProver.ProvingKey) (C₀ : Zk.HidingHeights.HCircuit P3.GoldilocksField P3.Fp3Model 3 n w S P R)
  (numAt : P3.Fp3Model → P3.Fp3Model → P3.Fp3Model → P3.Fp3Model → Zk.WholeProof.NumFam n w P)
  (cl : Fin n → Zk.WholeProof.ColLayout w) (pre : Zk.HidingProver.StarkChal → Array (Array (Array Zk.HidingProver.Ext)))
  (L : P3.DecodeZk.Layout n w S P R) (W : Zk.WholeProof.AlgWidths) (Dg : ℕ)
  (fx :
    Zk.WholeProof.Rec kOpen mw mo nR pk.pub.sys.fri.numQueries (Zk.WholeProof.pubLogMaxHeight pk.pub) →
      ℕ → Polynomial P3.Fp3Model)
  (claimsOf : Zk.WholeProof.WitBG n w P → P3.ByteZk.Claims) (wt : Zk.WholeProof.WitBG n w P)
  (r : Zk.HidingHeights.Rand C₀ WR) (salts : Zk.HidingProver.HidingSalts) (fuel : ℕ) (Pf : Stark.Profile)
  (den : Zk.HidingProver.Ext → Zk.HidingProver.Ext → Prop),
  pk.pub.sys.fri = Pf.fri →
    ∀ {N : ℕ},
      Zk.WholeProof.PreFixed pre →
        Zk.HidingComplete.HonestWidths cl S P WR W →
          P3.ZkCompleteChecks.completeKeyB pk.pub.sys pk.pub.active pk.pub.logDegrees Pf (claimsOf wt)
                pk.pub.key.hidingParams W.stage1 W.stage2 W.quotient W.round P Dg N
                (Zk.HidingComplete.toB (Zk.WholeProof.zeroRef cl pre)) =
              true →
            Zk.HidingComplete.FixedOk pk (Zk.WholeProof.zeroRef cl pre) →
              (Zk.HidingComplete.ZetaGood G pk (Zk.HidingComplete.engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
                    (claimsOf wt) fuel →
                  Zk.HidingComplete.DenGood G pk (Zk.HidingComplete.engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r)
                      salts (claimsOf wt) den →
                    Zk.HidingComplete.ConstraintsOk G pk
                      (Zk.HidingComplete.engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt) fuel) →
                Zk.HidingComplete.EngineComponents Pf den G pk
                  (Zk.HidingComplete.engN pk C₀ numAt cl pre L W Dg fx claimsOf wt r) salts (claimsOf wt) fuel
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.HidingComplete.engineComponents_engN

/--
info: 'Cryptix.CertiFRI.Zk.HidingComplete.engineComponents_engN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.HidingComplete.engineComponents_engN

/--
info: @Zk.HidingComplete.hidingSingle_complete_concrete : ∀ {n w S P R WR kOpen mw mo nR : ℕ}
  (ms : List (Merkle.Matrix (P3.Goldilocks ⊕ P3.DomainSep.Salt))) (pkOf : P3.Digest → Zk.HidingProver.ProvingKey)
  (C₀ : Zk.HidingHeights.HCircuit P3.GoldilocksField P3.Fp3Model 3 n w S P R)
  (numAt : P3.Fp3Model → P3.Fp3Model → P3.Fp3Model → P3.Fp3Model → Zk.WholeProof.NumFam n w P)
  (cl : Fin n → Zk.WholeProof.ColLayout w)
  (pre : P3.Digest → Zk.HidingProver.StarkChal → Array (Array (Array Zk.HidingProver.Ext)))
  (L : P3.DecodeZk.Layout n w S P R) (W : Zk.WholeProof.AlgWidths) (Dg : ℕ)
  (fx :
    (d : P3.Digest) →
      Zk.WholeProof.Rec kOpen mw mo nR (pkOf d).pub.sys.fri.numQueries (Zk.WholeProof.pubLogMaxHeight (pkOf d).pub) →
        ℕ → Polynomial P3.Fp3Model)
  (fp : P3.Digest → ℕ → List (Polynomial P3.GoldilocksField)) (claimsOf : Zk.WholeProof.WitBG n w P → P3.ByteZk.Claims)
  (wt : Zk.WholeProof.WitBG n w P) (r : Zk.HidingHeights.Rand C₀ WR) (salts : Zk.HidingProver.HidingSalts) (fuel : ℕ)
  (Pf : Stark.Profile) (vkOf : P3.Digest → ByteArray) (claimsBytes : ByteArray)
  (den : Zk.HidingProver.Ext → Zk.HidingProver.Ext → Prop) (ε : ℝ),
  Pf.multiArity = true →
    Pf.zk = true →
      Pf.stage1Pinning = false →
        (∀ (d : P3.Digest), Zk.HidingProver.saltedMats (pkOf d).fixed (pkOf d).fixedSalt = ms) →
          (∀ (d c : P3.Digest), (pkOf d).pub.sys.preprocessedCommit = some c → c = d) →
            (∀ (d : P3.Digest), P3.Wire.decodeZkKey (vkOf d) = some (pkOf d).pub.key) →
              (∀ (d : P3.Digest), (pkOf d).pub.key.toSystem = some (pkOf d).pub.sys) →
                (∀ (d : P3.Digest), (pkOf d).pub.sys.fri = Pf.fri) →
                  P3.Wire.decodeClaims claimsBytes = some (claimsOf wt) →
                    (∀ (d : P3.Digest), Pf.statementAdmitted (pkOf d).pub.sys (claimsOf wt) #[] = true) →
                      (∀ (d : P3.Digest), Zk.WholeProof.KeyOk3 C₀ (pkOf d) (pre d) (fp d)) →
                        (∀ (d : P3.Digest), Zk.WholeProof.pubLogMaxHeight (pkOf d).pub ≤ 32) →
                          (∀ (d : P3.Digest),
                              (Zk.WholeProof.pubSchedule (pkOf d).pub).sum ≤
                                Zk.WholeProof.pubLogMaxHeight (pkOf d).pub) →
                            (∀ (d : P3.Digest), ∀ a ∈ Zk.WholeProof.pubSchedule (pkOf d).pub, 0 < a) →
                              (∀ (d : P3.Digest), (Zk.WholeProof.pubSchedule (pkOf d).pub).length ≤ nR) →
                                (∀ (G : P3.DomainSep.KeyedInput → P3.Digest),
                                    Zk.WholeProof.LevelMatch3 (pkOf (Zk.HidingComplete.rootOf ms G)) C₀ numAt cl
                                      (pre (Zk.HidingComplete.rootOf ms G)) L (fx (Zk.HidingComplete.rootOf ms G))
                                      (fp (Zk.HidingComplete.rootOf ms G)) claimsOf wt r
                                      (Zk.HidingComplete.chalN G (pkOf (Zk.HidingComplete.rootOf ms G)) C₀ numAt cl
                                        (pre (Zk.HidingComplete.rootOf ms G)) L W Dg
                                        (fx (Zk.HidingComplete.rootOf ms G)) claimsOf wt r salts fuel)) →
                                  (∀ (G : P3.DomainSep.KeyedInput → P3.Digest),
                                      (Zk.WholeProof.layerOf3 (pkOf (Zk.HidingComplete.rootOf ms G)) C₀ numAt L
                                            (Zk.WholeProof.recSc (pkOf (Zk.HidingComplete.rootOf ms G)).pub R)
                                            (fx (Zk.HidingComplete.rootOf ms G)) wt r
                                            (Zk.WholeProof.toCRec (pkOf (Zk.HidingComplete.rootOf ms G)) (claimsOf wt)
                                              (Zk.HidingComplete.chalN G (pkOf (Zk.HidingComplete.rootOf ms G)) C₀ numAt
                                                cl (pre (Zk.HidingComplete.rootOf ms G)) L W Dg
                                                (fx (Zk.HidingComplete.rootOf ms G)) claimsOf wt r salts fuel))
                                            (Zk.WholeProof.pubSchedule
                                                (pkOf (Zk.HidingComplete.rootOf ms G)).pub).length).natDegree <
                                        Dg) →
                                    (∀ (G : P3.DomainSep.KeyedInput → P3.Digest),
                                        Zk.HidingComplete.EngineComponents Pf den G
                                          (pkOf (Zk.HidingComplete.rootOf ms G))
                                          (Zk.HidingComplete.engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r
                                            (Zk.HidingComplete.rootOf ms G))
                                          salts (claimsOf wt) fuel) →
                                      Zk.HidingComplete.PowFailBound ms pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r
                                          salts fuel ε →
                                        Oracle.OracleComp.prob (Zk.HidingComplete.RejectEv Pf vkOf claimsBytes)
                                            (Zk.HidingComplete.completeExp ms pkOf
                                              (Zk.HidingComplete.engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r)
                                              salts (claimsOf wt) fuel)
                                            [] ≤
                                          ε +
                                              Oracle.OracleComp.prob
                                                (fun x l =>
                                                  ¬Zk.HidingComplete.AtLog
                                                      (fun G d =>
                                                        Zk.HidingComplete.ZetaGood G (pkOf d)
                                                          (Zk.HidingComplete.engOf pkOf C₀ numAt cl pre L W Dg fx
                                                            claimsOf wt r d)
                                                          salts (claimsOf wt) fuel)
                                                      x l)
                                                (Zk.HidingComplete.completeExp ms pkOf
                                                  (Zk.HidingComplete.engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r)
                                                  salts (claimsOf wt) fuel)
                                                [] +
                                            Oracle.OracleComp.prob
                                              (fun x l =>
                                                ¬Zk.HidingComplete.AtLog
                                                    (fun G d =>
                                                      Zk.HidingComplete.DenGood G (pkOf d)
                                                        (Zk.HidingComplete.engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf
                                                          wt r d)
                                                        salts (claimsOf wt) den)
                                                    x l)
                                              (Zk.HidingComplete.completeExp ms pkOf
                                                (Zk.HidingComplete.engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r)
                                                salts (claimsOf wt) fuel)
                                              []
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.HidingComplete.hidingSingle_complete_concrete

/--
info: 'Cryptix.CertiFRI.Zk.HidingComplete.hidingSingle_complete_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.HidingComplete.hidingSingle_complete_concrete

/--
info: @Zk.WholeProof.prob_not_powOk_completeExp : ∀ {nF H L : ℕ}
  (ms : List (Merkle.Matrix (P3.Goldilocks ⊕ P3.DomainSep.Salt))) (pkOf : P3.Digest → Zk.HidingProver.ProvingKey)
  (algOf : P3.Digest → Zk.HidingProver.HidingAlg) (claims : P3.ByteZk.Claims) (fuel : ℕ)
  {hfix h LS NN hF LSF NNF nR TS b : ℕ},
  fuel < P3.Goldilocks.order →
    b ≤ 64 →
      (∀ (d : P3.Digest), (pkOf d).pub.sys.fri.commitPowBits ≤ b) →
        (∀ (d : P3.Digest), (pkOf d).pub.sys.fri.queryPowBits ≤ b) →
          Merkle.maxLogHeight (Merkle.dimsOf ms).toList ≤ hfix →
            (∀ (d : P3.Digest), Zk.WholeProof.StarkTreesOk (algOf d) H L h LS NN) →
              (∀ (d : P3.Digest), Zk.WholeProof.FriTreesOk (algOf d) H L hF LSF NNF) →
                (∀ (d : P3.Digest) (st : Zk.HidingProver.StarkRun),
                    Zk.WholeProof.friRounds (pkOf d) (algOf d) st ≤ nR ∧
                      Fri.tensorNumChallenges
                            (Fri.maxWidth (Fri.claimShape (Zk.WholeProof.friClaims (pkOf d) (algOf d) st))) +
                          Fri.tensorNumChallenges
                            (Fri.maxOpeningsPerHeight (pkOf d).pub.sys.fri.logBlowup
                              (Fri.claimShape (Zk.WholeProof.friClaims (pkOf d) (algOf d) st))) ≤
                        TS) →
                  (∀ (d : P3.Digest) (st : Zk.HidingProver.StarkRun),
                      2 ≤
                          Fri.tensorNumChallenges
                            (Fri.maxWidth (Fri.claimShape (Zk.WholeProof.friClaims (pkOf d) (algOf d) st))) ∧
                        (Fri.claimValues (Zk.WholeProof.friClaims (pkOf d) (algOf d) st)).toList ≠ []) →
                    ∀ (σ : Zk.WholeProof.SaltRnd nF H L),
                      Oracle.OracleComp.prob
                          (fun x l =>
                            ¬Zk.HidingComplete.AtLog
                                (fun G d =>
                                  Zk.HidingComplete.PowOk G (pkOf d) (algOf d) (Zk.WholeProof.saltsOf σ) claims fuel)
                                x l)
                          (Zk.HidingComplete.completeExp ms pkOf algOf (Zk.WholeProof.saltsOf σ) claims fuel) [] ≤
                        (↑nR + 1) * (1 - 1 / 2 ^ b) ^ fuel +
                          Zk.WholeProof.powLoss (Zk.WholeProof.treeQ hfix) h hF nR TS fuel
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProof.prob_not_powOk_completeExp

/--
info: 'Cryptix.CertiFRI.Zk.WholeProof.prob_not_powOk_completeExp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.prob_not_powOk_completeExp

/--
info: @Zk.WholeProof.avg_prob_not_powOk_completeExp : ∀ {nF H L : ℕ}
  (ms : List (Merkle.Matrix (P3.Goldilocks ⊕ P3.DomainSep.Salt))) (pkOf : P3.Digest → Zk.HidingProver.ProvingKey)
  (algOf : P3.Digest → Zk.HidingProver.HidingAlg) (claims : P3.ByteZk.Claims) (fuel : ℕ)
  {hfix h LS NN hF LSF NNF nR TS b : ℕ},
  fuel < P3.Goldilocks.order →
    b ≤ 64 →
      (∀ (d : P3.Digest), (pkOf d).pub.sys.fri.commitPowBits ≤ b) →
        (∀ (d : P3.Digest), (pkOf d).pub.sys.fri.queryPowBits ≤ b) →
          Merkle.maxLogHeight (Merkle.dimsOf ms).toList ≤ hfix →
            (∀ (d : P3.Digest), Zk.WholeProof.StarkTreesOk (algOf d) H L h LS NN) →
              (∀ (d : P3.Digest), Zk.WholeProof.FriTreesOk (algOf d) H L hF LSF NNF) →
                (∀ (d : P3.Digest) (st : Zk.HidingProver.StarkRun),
                    Zk.WholeProof.friRounds (pkOf d) (algOf d) st ≤ nR ∧
                      Fri.tensorNumChallenges
                            (Fri.maxWidth (Fri.claimShape (Zk.WholeProof.friClaims (pkOf d) (algOf d) st))) +
                          Fri.tensorNumChallenges
                            (Fri.maxOpeningsPerHeight (pkOf d).pub.sys.fri.logBlowup
                              (Fri.claimShape (Zk.WholeProof.friClaims (pkOf d) (algOf d) st))) ≤
                        TS) →
                  (∀ (d : P3.Digest) (st : Zk.HidingProver.StarkRun),
                      2 ≤
                          Fri.tensorNumChallenges
                            (Fri.maxWidth (Fri.claimShape (Zk.WholeProof.friClaims (pkOf d) (algOf d) st))) ∧
                        (Fri.claimValues (Zk.WholeProof.friClaims (pkOf d) (algOf d) st)).toList ≠ []) →
                    (Oracle.Program.avg fun σ =>
                        Oracle.OracleComp.prob
                          (fun x l =>
                            ¬Zk.HidingComplete.AtLog
                                (fun G d =>
                                  Zk.HidingComplete.PowOk G (pkOf d) (algOf d) (Zk.WholeProof.saltsOf σ) claims fuel)
                                x l)
                          (Zk.HidingComplete.completeExp ms pkOf algOf (Zk.WholeProof.saltsOf σ) claims fuel) []) ≤
                      (↑nR + 1) * (1 - 1 / 2 ^ b) ^ fuel +
                        Zk.WholeProof.powLoss (Zk.WholeProof.treeQ hfix) h hF nR TS fuel
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProof.avg_prob_not_powOk_completeExp

/--
info: 'Cryptix.CertiFRI.Zk.WholeProof.avg_prob_not_powOk_completeExp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProof.avg_prob_not_powOk_completeExp

/--
info: @Zk.WholeProofPer.levelW_of : ∀ {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR : ℕ} (pk : Zk.HidingProver.ProvingKey)
  (C₀ : Zk.HidingHeightsPer.HCircuitPer P3.GoldilocksField P3.Fp3Model 3 n w S P R)
  (numAt : P3.Fp3Model → P3.Fp3Model → P3.Fp3Model → P3.Fp3Model → Zk.WholeProofPer.NumFam n w P)
  (cl : (c : Fin n) → Zk.WholeProof.ColLayout (w c))
  (pre : Zk.HidingProver.StarkChal → Array (Array (Array Zk.HidingProver.Ext))) (L : P3.DecodeZkPer.Layout n w S P R)
  (fp : ℕ → List (Polynomial P3.GoldilocksField)) (claimsOf : Zk.WholeProofPer.WitBG n w P → P3.ByteZk.Claims)
  (wt : Zk.WholeProofPer.WitBG n w P) (r : Zk.HidingHeightsPer.Rand C₀ WR) (c : Zk.HidingProver.RunChal),
  Zk.WholeProofPer.PreFixed pre →
    Zk.WholeProofPer.MainFixed cl wt →
      Fri.maxWidth (Zk.WholeProofPer.refShape pk cl pre) ≤ mw →
        Fri.maxOpeningsPerHeight pk.pub.sys.fri.logBlowup (Zk.WholeProofPer.refShape pk cl pre) ≤ mo →
          (∀ (h : Fin (R + 1)), Zk.WholeProofPer.LayMatch pk C₀ cl pre L h) →
            Zk.WholeProof.layersAtRoundsB pk.pub = true →
              P3.ZkInputLevels.inAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true →
                1 ≤ (Zk.WholeProof.pubSchedule pk.pub).length →
                  (∀ a ∈ Zk.WholeProof.pubSchedule pk.pub, 0 < a) →
                    Zk.WholeProof.rOf pk ≤ R →
                      ∀ j ≤ (Zk.WholeProof.pubSchedule pk.pub).length,
                        Zk.WholeProofPer.lvlPolyIf (fun x => x ≠ 3)
                            (Zk.WholeProofPer.colPoly3 C₀ numAt cl (claimsOf wt) wt r fp c.stark) c.sched
                            (Fri.claimPoints (Zk.WholeProofPer.hcls C₀ numAt cl (claimsOf wt) wt r pk pre c))
                            (Zk.WholeProofPer.hops pk C₀ numAt cl pre claimsOf wt r c j) =
                          Zk.WholeProof.rollAt
                            (Zk.WholeProofPer.topOf pk.pub C₀ numAt L wt r (Zk.WholeProof.toCRec pk (claimsOf wt) c)).2
                            (Zk.WholeProofPer.topOf pk.pub C₀ numAt L wt r (Zk.WholeProof.toCRec pk (claimsOf wt) c)).1
                            j
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProofPer.levelW_of

/--
info: 'Cryptix.CertiFRI.Zk.WholeProofPer.levelW_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProofPer.levelW_of

/--
info: @Zk.WholeProofPer.levelMatch3_fixDeep : ∀ {n : ℕ} {w S : Fin n → ℕ} {P R WR kOpen mw mo nR : ℕ}
  (pk : Zk.HidingProver.ProvingKey) (C₀ : Zk.HidingHeightsPer.HCircuitPer P3.GoldilocksField P3.Fp3Model 3 n w S P R)
  (numAt : P3.Fp3Model → P3.Fp3Model → P3.Fp3Model → P3.Fp3Model → Zk.WholeProofPer.NumFam n w P)
  (cl : (c : Fin n) → Zk.WholeProof.ColLayout (w c))
  (pre : Zk.HidingProver.StarkChal → Array (Array (Array Zk.HidingProver.Ext))) (L : P3.DecodeZkPer.Layout n w S P R)
  (fp : ℕ → List (Polynomial P3.GoldilocksField)) (claimsOf : Zk.WholeProofPer.WitBG n w P → P3.ByteZk.Claims)
  (wt : Zk.WholeProofPer.WitBG n w P) (r : Zk.HidingHeightsPer.Rand C₀ WR) (c : Zk.HidingProver.RunChal),
  Zk.WholeProofPer.PreFixed pre →
    Zk.WholeProofPer.MainFixed cl wt →
      Fri.maxWidth (Zk.WholeProofPer.refShape pk cl pre) ≤ mw →
        Fri.maxOpeningsPerHeight pk.pub.sys.fri.logBlowup (Zk.WholeProofPer.refShape pk cl pre) ≤ mo →
          (∀ (h : Fin (R + 1)), Zk.WholeProofPer.LayMatch pk C₀ cl pre L h) →
            Zk.WholeProof.layersAtRoundsB pk.pub = true →
              P3.ZkInputLevels.inAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true →
                P3.ZkFixedLevels.fixAtLayersB pk.pub.sys pk.pub.active pk.pub.logDegrees = true →
                  1 ≤ (Zk.WholeProof.pubSchedule pk.pub).length →
                    (∀ a ∈ Zk.WholeProof.pubSchedule pk.pub, 0 < a) →
                      Zk.WholeProof.rOf pk ≤ R →
                        Zk.WholeProofPer.LevelMatch3 pk C₀ numAt cl pre L (Zk.WholeProofPer.fixDeep pk cl pre fp) fp
                          claimsOf wt r c
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProofPer.levelMatch3_fixDeep

/--
info: 'Cryptix.CertiFRI.Zk.WholeProofPer.levelMatch3_fixDeep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProofPer.levelMatch3_fixDeep

end Cryptix.CertiFRI.Audit128
