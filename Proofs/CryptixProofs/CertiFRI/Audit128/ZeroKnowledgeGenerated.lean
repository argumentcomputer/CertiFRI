import CryptixProofs.CertiFRI.Exec.Zk.HidingGeneratedPrivacy

/-!
# Adaptive privacy of the hiding prover with fixed-trace key generation

The key given to the first adversary contains the sampled root. The real prover
and simulator continue from the same setup log with that generated key. For each
compatible oracle, its root and memoized nodes are those of the fixed traces.
-/

namespace Cryptix.CertiFRI.Audit128

set_option pp.deepTerms true
set_option pp.maxSteps 10000000

/--
info: def Cryptix.CertiFRI.Oracle.Program.PrivateAfter.{u_1, u_2, u_3, u_4, u_5, u_6, u_7} : {X : Type u_1} →
  {Y : X → Type u_2} →
    [DecidableEq X] →
      [(x : X) → Fintype (Y x)] →
        {S : Type u_3} →
          {Wt : Type u_4} →
            {Pf : Type u_5} →
              {R : Type u_6} →
                {R' : Type u_7} →
                  [Fintype R] →
                    [Fintype R'] →
                      (S → Wt → Prop) →
                        (S → Wt → R → Oracle.OracleComp Y Pf) → (S → R' → Pf × Oracle.Log Y) → ℕ → ℕ → ℝ → Prop :=
fun {X} {Y} [DecidableEq X] [(x : X) → Fintype (Y x)] {S} {Wt} {Pf} {R} {R'} [Fintype R] [Fintype R'] Rel prove sim M Q2
    ε =>
  0 ≤ ε ∧
    ∀ (s : S) (w : Wt),
      Rel s w →
        ∀ (l : Oracle.Log Y),
          (List.keys l).length ≤ M →
            ∀ (A : Pf → Oracle.OracleComp Y Bool),
              (∀ (π : Pf), (A π).QueryBound Q2) →
                |(Oracle.Program.avg fun r => Oracle.OracleComp.expect Oracle.Program.accept ((prove s w r).bind A) l) -
                      Oracle.Program.avg fun r' =>
                        Oracle.OracleComp.expect Oracle.Program.accept (A (sim s r').1) (l ++ (sim s r').2)| ≤
                  ε
-/
#guard_msgs in
#print Cryptix.CertiFRI.Oracle.Program.PrivateAfter

/--
info: 'Cryptix.CertiFRI.Oracle.Program.PrivateAfter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Oracle.Program.PrivateAfter

/--
info: def Cryptix.CertiFRI.Oracle.Program.setupRealGame.{u_1, u_2, u_3, u_4, u_5, u_6, u_7, u_8} : {X : Type u_1} →
  {Y : X → Type u_2} →
    [DecidableEq X] →
      [(x : X) → Fintype (Y x)] →
        {I : Type u_3} →
          {St : Type u_4} →
            {Pf : Type u_5} →
              {S : I → Type u_6} →
                {Wt : I → Type u_7} →
                  {R : I → Type u_8} →
                    [(i : I) → Fintype (R i)] →
                      (Rel : (i : I) → S i → Wt i → Prop) →
                        [(i : I) → DecidableRel (Rel i)] →
                          Oracle.OracleComp Y ((i : I) × S i × Wt i × St) →
                            (St → Pf → Oracle.OracleComp Y Bool) →
                              ((i : I) → S i → Wt i → R i → Oracle.OracleComp Y Pf) → ℝ :=
fun {X} {Y} [DecidableEq X] [(x : X) → Fintype (Y x)] {I} {St} {Pf} {S} {Wt} {R} [(i : I) → Fintype (R i)] Rel
    [(i : I) → DecidableRel (Rel i)] A1 A2 prove =>
  Oracle.OracleComp.expect
    (fun z l =>
      if Rel z.fst z.snd.1 z.snd.2.1 then
        Oracle.Program.avg fun r =>
          Oracle.OracleComp.expect Oracle.Program.accept ((prove z.fst z.snd.1 z.snd.2.1 r).bind (A2 z.snd.2.2)) l
      else 0)
    A1 []
-/
#guard_msgs in
#print Cryptix.CertiFRI.Oracle.Program.setupRealGame

/--
info: 'Cryptix.CertiFRI.Oracle.Program.setupRealGame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Oracle.Program.setupRealGame

/--
info: def Cryptix.CertiFRI.Oracle.Program.setupSimGame.{u_1, u_2, u_3, u_4, u_5, u_6, u_7, u_9} : {X : Type u_1} →
  {Y : X → Type u_2} →
    [DecidableEq X] →
      [(x : X) → Fintype (Y x)] →
        {I : Type u_3} →
          {St : Type u_4} →
            {Pf : Type u_5} →
              {S : I → Type u_6} →
                {Wt : I → Type u_7} →
                  {R' : I → Type u_9} →
                    [(i : I) → Fintype (R' i)] →
                      (Rel : (i : I) → S i → Wt i → Prop) →
                        [(i : I) → DecidableRel (Rel i)] →
                          Oracle.OracleComp Y ((i : I) × S i × Wt i × St) →
                            (St → Pf → Oracle.OracleComp Y Bool) → ((i : I) → S i → R' i → Pf × Oracle.Log Y) → ℝ :=
fun {X} {Y} [DecidableEq X] [(x : X) → Fintype (Y x)] {I} {St} {Pf} {S} {Wt} {R'} [(i : I) → Fintype (R' i)] Rel
    [(i : I) → DecidableRel (Rel i)] A1 A2 sim =>
  Oracle.OracleComp.expect
    (fun z l =>
      if Rel z.fst z.snd.1 z.snd.2.1 then
        Oracle.Program.avg fun r =>
          Oracle.OracleComp.expect Oracle.Program.accept (A2 z.snd.2.2 (sim z.fst z.snd.1 r).1)
            (l ++ (sim z.fst z.snd.1 r).2)
      else 0)
    A1 []
-/
#guard_msgs in
#print Cryptix.CertiFRI.Oracle.Program.setupSimGame

/--
info: 'Cryptix.CertiFRI.Oracle.Program.setupSimGame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Oracle.Program.setupSimGame

/--
info: def Cryptix.CertiFRI.Zk.RootSetup.generatedKey : P3.ByteZk.SinglePublic →
  P3.FixedKeygen.FixedTrace P3.Goldilocks → P3.Digest → Zk.HidingProver.ProvingKey :=
fun pub T d =>
  {
    pub :=
      { key := P3.KeygenZk.zkKeyWith pub.key d, sys := pub.sys.withFixedCommit d, active := pub.active,
        logDegrees := pub.logDegrees },
    fixed := Exec.Stark.fixedMatsZkF P3.GoldilocksExt3.starkModel pub.sys T, fixedSalt := P3.KeygenZk.preprocessedSalt }
-/
#guard_msgs in
#print Cryptix.CertiFRI.Zk.RootSetup.generatedKey

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.generatedKey' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.generatedKey

/--
info: def Cryptix.CertiFRI.Zk.RootSetup.setupPhase : P3.ByteZk.SinglePublic →
  P3.FixedKeygen.FixedTrace P3.Goldilocks →
    {Wt : P3.Digest → Type} →
      {St : Type} →
        ((d : P3.Digest) → ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns (P3.ByteZk.Claims × Wt d × St)) →
          Oracle.OracleComp P3.ByteOracle.ByteAns ((d : P3.Digest) × Zk.WholeProof.KStmt × Wt d × St) :=
fun pub T {Wt} {St} A =>
  (Zk.HidingProverKeyed.keygenTableOf (P3.VerifyBytesZkKeyed.fixedTreeZkB pub.sys T)).bind fun dt =>
    (A dt.1 (P3.Wire.encodeZkKey (Zk.RootSetup.generatedKey pub T dt.1).pub.key)).bind fun z =>
      Oracle.OracleComp.pure ⟨dt.1, ((z.1, dt.2), z.2.1, z.2.2)⟩
-/
#guard_msgs in
#print Cryptix.CertiFRI.Zk.RootSetup.setupPhase

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.setupPhase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.setupPhase

/--
info: @[reducible] def Cryptix.CertiFRI.Zk.WholeProofPer.Generated.relation : (pub : P3.ByteZk.SinglePublic) →
  (T : P3.FixedKeygen.FixedTrace P3.Goldilocks) →
    (ℕ → ℕ) →
      {P : ℕ} →
        Zk.WholeProofPer.NumFam (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T default))
            (Zk.WholeProof.keyWPer (Zk.RootSetup.generatedKey pub T default)) P →
          (Zk.WholeProofPer.WitBG (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T default))
                (Zk.WholeProof.keyWPer (Zk.RootSetup.generatedKey pub T default)) P →
              P3.ByteZk.Claims) →
            (d : P3.Digest) →
              Zk.WholeProof.KStmt →
                Zk.WholeProofPer.WitBG (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T d))
                    (Zk.WholeProof.keyWPer (Zk.RootSetup.generatedKey pub T d)) P →
                  Prop :=
fun pub T Sn {P} Num₀ claimsOf d =>
  let pk := Zk.RootSetup.generatedKey pub T d;
  have D := Zk.WholeProof.keyDataPer pk (Zk.WholeProof.fvT pk T);
  Zk.WholeProofPer.concreteRel (Zk.WholeProof.keyShape pk.pub) Num₀ D claimsOf pk (Zk.WholeProofPer.lookupLoss D)
-/
#guard_msgs in
#print Cryptix.CertiFRI.Zk.WholeProofPer.Generated.relation

/--
info: 'Cryptix.CertiFRI.Zk.WholeProofPer.Generated.relation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProofPer.Generated.relation

/--
info: @[reducible] def Cryptix.CertiFRI.Zk.WholeProofPer.Generated.prover : (pub : P3.ByteZk.SinglePublic) →
  (T : P3.FixedKeygen.FixedTrace P3.Goldilocks) →
    (Sn : ℕ → ℕ) →
      {P : ℕ} →
        P3.DecodeZkPer.Layout (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T default))
            (Zk.WholeProof.keyWPer (Zk.RootSetup.generatedKey pub T default)) (fun c => Sn ↑c) P
            (Zk.WholeProof.rOf (Zk.RootSetup.generatedKey pub T default)) →
          Zk.WholeProof.AlgWidths →
            ℕ →
              (Zk.WholeProofPer.WitBG (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T default))
                    (Zk.WholeProof.keyWPer (Zk.RootSetup.generatedKey pub T default)) P →
                  P3.ByteZk.Claims) →
                ℕ →
                  (nF : ℕ) →
                    (d : P3.Digest) →
                      Zk.WholeProof.KStmt →
                        Zk.WholeProofPer.WitBG (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T d))
                            (Zk.WholeProof.keyWPer (Zk.RootSetup.generatedKey pub T d)) P →
                          Zk.HidingHeightsPer.Rand
                                (Zk.WholeProofPer.circK (Zk.RootSetup.generatedKey pub T d)
                                  (Zk.WholeProof.keyDataPer (Zk.RootSetup.generatedKey pub T d)
                                    (Zk.WholeProof.fvT (Zk.RootSetup.generatedKey pub T d) T)))
                                (Zk.WholeProofPer.wrK (Zk.RootSetup.generatedKey pub T d)) ×
                              Zk.WholeProof.SaltRnd nF
                                (Zk.WholeProof.pubLogMaxHeight (Zk.RootSetup.generatedKey pub T d).pub + 1)
                                (2 ^ Zk.WholeProof.pubLogMaxHeight (Zk.RootSetup.generatedKey pub T d).pub) →
                            Oracle.OracleComp P3.ByteOracle.ByteAns ByteArray :=
fun pub T Sn {P} L W Dfin claimsOf fuel nF d =>
  let pk := Zk.RootSetup.generatedKey pub T d;
  have fv := Zk.WholeProof.fvT pk T;
  have fvi := Zk.WholeProof.fviT T;
  have D := Zk.WholeProof.keyDataPer pk fv;
  have C := Zk.WholeProofPer.circK pk D;
  have pre := Zk.WholeProof.keyPre2 pk fv fvi;
  have fx := Zk.WholeProofPer.fixDeep pk D.cl pre (Zk.WholeProof.fpOf pk fv fvi);
  Zk.WholeProofPer.wholeProve C pk fuel
    (Zk.WholeProofPer.algHonest3N pk C (Zk.WholeProofPer.numAtOf D) D.cl pre L W
      (Zk.WholeProof.recSc pk.pub (Zk.WholeProof.rOf pk)) Dfin fx claimsOf)
    nF (Zk.WholeProof.pubLogMaxHeight pk.pub + 1) (2 ^ Zk.WholeProof.pubLogMaxHeight pk.pub)
-/
#guard_msgs in
#print Cryptix.CertiFRI.Zk.WholeProofPer.Generated.prover

/--
info: 'Cryptix.CertiFRI.Zk.WholeProofPer.Generated.prover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProofPer.Generated.prover

/--
info: @[reducible] def Cryptix.CertiFRI.Zk.WholeProofPer.Generated.simulator : (pub : P3.ByteZk.SinglePublic) →
  (T : P3.FixedKeygen.FixedTrace P3.Goldilocks) →
    (Sn : ℕ → ℕ) →
      {P : ℕ} →
        (L :
            P3.DecodeZkPer.Layout (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T default))
              (Zk.WholeProof.keyWPer (Zk.RootSetup.generatedKey pub T default)) (fun c => Sn ↑c) P
              (Zk.WholeProof.rOf (Zk.RootSetup.generatedKey pub T default))) →
          Zk.WholeProof.AlgWidths →
            ℕ →
              (fuel nF : ℕ) →
                (d : P3.Digest) →
                  Zk.WholeProof.KStmt →
                    ((x :
                            Zk.WholeProof.Rec (Zk.WholeProofPer.kOpenK (Zk.RootSetup.generatedKey pub T d) Sn)
                              (Zk.WholeProofPer.mwK (Zk.RootSetup.generatedKey pub T d) Sn)
                              (Zk.WholeProofPer.moK (Zk.RootSetup.generatedKey pub T d) Sn)
                              (Zk.WholeProofPer.nRK (Zk.RootSetup.generatedKey pub T d))
                              (Zk.RootSetup.generatedKey pub T d).pub.sys.fri.numQueries
                              (Zk.WholeProof.pubLogMaxHeight (Zk.RootSetup.generatedKey pub T d).pub)) →
                          Zk.HidingHeightsPerMask.HCoreM Zk.WholeProof.MaskFloor.rdAdj
                            (Zk.WholeProofPer.decOf
                              (Zk.WholeProofPer.circK (Zk.RootSetup.generatedKey pub T d)
                                (Zk.WholeProof.keyDataPer (Zk.RootSetup.generatedKey pub T d)
                                  (Zk.WholeProof.fvT (Zk.RootSetup.generatedKey pub T d) T)))
                              (Zk.WholeProofPer.numAtOf
                                (Zk.WholeProof.keyDataPer (Zk.RootSetup.generatedKey pub T d)
                                  (Zk.WholeProof.fvT (Zk.RootSetup.generatedKey pub T d) T)))
                              L x)) ×
                        Zk.WholeProof.SaltRnd nF
                            (Zk.WholeProof.pubLogMaxHeight (Zk.RootSetup.generatedKey pub T d).pub + 1)
                            (2 ^ Zk.WholeProof.pubLogMaxHeight (Zk.RootSetup.generatedKey pub T d).pub) ×
                          (Fin (Zk.WholeProofPer.hidingStreamBudget (Zk.RootSetup.generatedKey pub T d) Sn fuel) →
                            P3.Digest) →
                      ByteArray × Oracle.Log P3.ByteOracle.ByteAns :=
fun pub T Sn {P} L W Dfin fuel nF d =>
  let pk := Zk.RootSetup.generatedKey pub T d;
  have fv := Zk.WholeProof.fvT pk T;
  have fvi := Zk.WholeProof.fviT T;
  have D := Zk.WholeProof.keyDataPer pk fv;
  have C := Zk.WholeProofPer.circK pk D;
  have pre := Zk.WholeProof.keyPre2 pk fv fvi;
  have fx := Zk.WholeProofPer.fixDeep pk D.cl pre (Zk.WholeProof.fpOf pk fv fvi);
  Zk.WholeProofPer.wholeProofSim C (Zk.WholeProofPer.numOfRec (Zk.WholeProofPer.numAtOf D))
    Zk.WholeProof.MaskFloor.rdAdj pk fuel
    (Zk.WholeProofPer.algDummyN pk (Zk.WholeProof.nOf pk) (fun c => Sn ↑c) P (Zk.WholeProofPer.wrK pk) D.cl pre W Dfin)
    (Zk.WholeProof.toCRec pk) (Zk.WholeProofPer.decOf C (Zk.WholeProofPer.numAtOf D) L)
    (Zk.WholeProof.viewMap3 pk (Zk.WholeProof.recSc pk.pub (Zk.WholeProof.rOf pk)) (Zk.WholeProofPer.pqK pk.pub) fx)
    (Zk.WholeProofPer.algLay2N pk C (Zk.WholeProofPer.numAtOf D) D.cl pre L W Dfin) nF
    (Zk.WholeProof.pubLogMaxHeight pk.pub + 1) (2 ^ Zk.WholeProof.pubLogMaxHeight pk.pub)
    (Zk.WholeProofPer.hidingStreamBudget pk Sn fuel)
-/
#guard_msgs in
#print Cryptix.CertiFRI.Zk.WholeProofPer.Generated.simulator

/--
info: 'Cryptix.CertiFRI.Zk.WholeProofPer.Generated.simulator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProofPer.Generated.simulator

/--
info: @[reducible] def Cryptix.CertiFRI.Zk.WholeProofPer.Generated.loss : P3.ByteZk.SinglePublic →
  P3.FixedKeygen.FixedTrace P3.Goldilocks → (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → P3.Digest → ℝ :=
fun pub T Sn fuel nF hfix Q1 Q2 d =>
  have pk := Zk.RootSetup.generatedKey pub T d;
  Zk.WholeProof.zkLossD (Zk.WholeProof.pubLogMaxHeight pk.pub) pk.pub.sys.fri.numQueries
    (Zk.WholeProof.pubSchedule pk.pub).length
    (P3.ZkSizeChecks.tsPer pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (Zk.WholeProofPer.wrK pk))
    (P3.ZkSizeChecks.c1Per pk.pub.sys pk.pub.active pk.pub.logDegrees Sn (Zk.WholeProofPer.wrK pk))
    (Zk.WholeProofPer.kOpenK pk Sn) fuel pk.pub.sys.fri.commitPowBits nF
    (Zk.WholeProofPer.hidingStreamBudget pk Sn fuel) hfix Q1 Q2
    (Zk.WholeProofPer.lookupLoss (Zk.WholeProof.keyDataPer pk (Zk.WholeProof.fvT pk T)))
-/
#guard_msgs in
#print Cryptix.CertiFRI.Zk.WholeProofPer.Generated.loss

/--
info: 'Cryptix.CertiFRI.Zk.WholeProofPer.Generated.loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProofPer.Generated.loss

/--
info: Zk.RootSetup.generatedKey_toSystem : ∀ (pub : P3.ByteZk.SinglePublic) (T : P3.FixedKeygen.FixedTrace P3.Goldilocks),
  pub.key.toSystem = some pub.sys →
    ∀ {d₀ : P3.Digest},
      pub.key.key.preprocessedCommit = some #[d₀] →
        ∀ (d : P3.Digest),
          (Zk.RootSetup.generatedKey pub T d).pub.key.toSystem = some (Zk.RootSetup.generatedKey pub T d).pub.sys
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.generatedKey_toSystem

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.generatedKey_toSystem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.generatedKey_toSystem

/--
info: Zk.RootSetup.decode_generatedKey : ∀ (pub : P3.ByteZk.SinglePublic) (T : P3.FixedKeygen.FixedTrace P3.Goldilocks),
  pub.key.key.wireOk = true →
    pub.key.randomizerWidth < 65536 →
      pub.key.minLogDegree < 65536 →
        (P3.KeygenZk.zkKeyWith pub.key default).check = true →
          ∀ (d : P3.Digest),
            P3.Wire.decodeZkKey (P3.Wire.encodeZkKey (Zk.RootSetup.generatedKey pub T d).pub.key) =
              some (Zk.RootSetup.generatedKey pub T d).pub.key
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.decode_generatedKey

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.decode_generatedKey' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.decode_generatedKey

/--
info: @Oracle.Program.setupGames_le : ∀ {X : Type u_1} {Y : X → Type u_2} [inst : DecidableEq X]
  [inst_1 : (x : X) → Fintype (Y x)] [∀ (x : X), Nonempty (Y x)] {I : Type u_3} {St : Type u_4} {Pf : Type u_5}
  {S : I → Type u_6} {Wt : I → Type u_7} {R : I → Type u_8} {R' : I → Type u_9} [inst_3 : (i : I) → Fintype (R i)]
  [inst_4 : (i : I) → Fintype (R' i)] (Rel : (i : I) → S i → Wt i → Prop) [inst_5 : (i : I) → DecidableRel (Rel i)]
  (A1 : Oracle.OracleComp Y ((i : I) × S i × Wt i × St)) (A2 : St → Pf → Oracle.OracleComp Y Bool)
  (prove : (i : I) → S i → Wt i → R i → Oracle.OracleComp Y Pf) (sim : (i : I) → S i → R' i → Pf × Oracle.Log Y)
  {M Q2 : ℕ} {ε : ℝ},
  0 ≤ ε →
    A1.QueryBound M →
      (∀ (st : St) (π : Pf), (A2 st π).QueryBound Q2) →
        (∀ (i : I), Oracle.Program.PrivateAfter (Rel i) (prove i) (sim i) M Q2 ε) →
          |Oracle.Program.setupRealGame Rel A1 A2 prove - Oracle.Program.setupSimGame Rel A1 A2 sim| ≤ ε
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Oracle.Program.setupGames_le

/--
info: 'Cryptix.CertiFRI.Oracle.Program.setupGames_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Oracle.Program.setupGames_le

/--
info: Zk.RootSetup.generatedKey_matrices : ∀ (pub : P3.ByteZk.SinglePublic) (T : P3.FixedKeygen.FixedTrace P3.Goldilocks)
  (d : P3.Digest),
  Zk.HidingProver.saltedMats (Zk.RootSetup.generatedKey pub T d).fixed (Zk.RootSetup.generatedKey pub T d).fixedSalt =
    P3.VerifyBytesZkKeyed.fixedTreeZkB pub.sys T
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.generatedKey_matrices

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.generatedKey_matrices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.generatedKey_matrices

/--
info: Zk.RootSetup.generatedKey_fixedMessage : ∀ (pub : P3.ByteZk.SinglePublic) (T : P3.FixedKeygen.FixedTrace P3.Goldilocks)
  (d : P3.Digest), Stark.fixedMessage (Zk.RootSetup.generatedKey pub T d).pub.sys = [Observation.digest d]
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.generatedKey_fixedMessage

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.generatedKey_fixedMessage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.generatedKey_fixedMessage

/--
info: Zk.RootSetup.setupPhase_fixedTree : ∀ (pub : P3.ByteZk.SinglePublic) (T : P3.FixedKeygen.FixedTrace P3.Goldilocks)
  {Wt : P3.Digest → Type} {St : Type}
  (A : (d : P3.Digest) → ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns (P3.ByteZk.Claims × Wt d × St))
  {out : (d : P3.Digest) × Zk.WholeProof.KStmt × Wt d × St} {l : Oracle.Log P3.ByteOracle.ByteAns},
  (Zk.RootSetup.setupPhase pub T A).Outcome [] out l →
    ∀ (G : P3.DomainSep.KeyedInput → P3.Digest),
      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) →
        out.fst = P3.KeygenZk.fixedRootZkWith G pub.sys T ∧
          Zk.WholeProof.Cover
              (Zk.HidingProver.saltedMats (Zk.RootSetup.generatedKey pub T out.fst).fixed
                (Zk.RootSetup.generatedKey pub T out.fst).fixedSalt)
              out.snd.1.2 ∧
            Zk.HidingProver.TableOk (Zk.HidingProver.inH G)
              (Zk.HidingProver.saltedMats (Zk.RootSetup.generatedKey pub T out.fst).fixed
                (Zk.RootSetup.generatedKey pub T out.fst).fixedSalt)
              out.snd.1.2
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.setupPhase_fixedTree

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.setupPhase_fixedTree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.setupPhase_fixedTree

/--
info: Zk.RootSetup.setupPhase_importedKey : ∀ (pub : P3.ByteZk.SinglePublic) (T : P3.FixedKeygen.FixedTrace P3.Goldilocks)
  {Wt : P3.Digest → Type} {St : Type}
  (A : (d : P3.Digest) → ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns (P3.ByteZk.Claims × Wt d × St)),
  pub.key.key.preprocessedCommit = some #[P3.KeygenZk.fixedRootZk pub.sys T] →
    ∀ {out : (d : P3.Digest) × Zk.WholeProof.KStmt × Wt d × St} {l : Oracle.Log P3.ByteOracle.ByteAns},
      (Zk.RootSetup.setupPhase pub T A).Outcome [] out l →
        (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x),
            List.dlookup x l = some y → P3.keyedBlake3 x = y) →
          (Zk.RootSetup.generatedKey pub T out.fst).pub.key = pub.key
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.setupPhase_importedKey

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.setupPhase_importedKey' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.setupPhase_importedKey

/--
info: Zk.RootSetup.prover_run_of_setupPhase : ∀ (pub : P3.ByteZk.SinglePublic) (T : P3.FixedKeygen.FixedTrace P3.Goldilocks)
  {Wt : P3.Digest → Type} {St : Type}
  (A : (d : P3.Digest) → ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns (P3.ByteZk.Claims × Wt d × St))
  {out : (d : P3.Digest) × Zk.WholeProof.KStmt × Wt d × St} {l : Oracle.Log P3.ByteOracle.ByteAns},
  (Zk.RootSetup.setupPhase pub T A).Outcome [] out l →
    ∀ (G : P3.DomainSep.KeyedInput → P3.Digest),
      (∀ (x : P3.DomainSep.KeyedInput) (y : P3.ByteOracle.ByteAns x), List.dlookup x l = some y → G x = y) →
        ∀ (alg : Zk.HidingProver.HidingAlg) (salts : Zk.HidingProver.HidingSalts) (fuel : ℕ),
          Oracle.OracleComp.run G
              (Zk.WholeProof.codeK (Zk.RootSetup.generatedKey pub T out.fst) fuel out.snd.1 alg salts) =
            P3.Wire.encodeZkSingle
              (Zk.HidingProver.hidingSingleProofOf G (Zk.RootSetup.generatedKey pub T out.fst) alg salts out.snd.1.1
                fuel)
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.RootSetup.prover_run_of_setupPhase

/--
info: 'Cryptix.CertiFRI.Zk.RootSetup.prover_run_of_setupPhase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.RootSetup.prover_run_of_setupPhase

/--
info: Zk.WholeProofPer.Generated.privacy : ∀ (pub : P3.ByteZk.SinglePublic) (T : P3.FixedKeygen.FixedTrace P3.Goldilocks)
  (Sn : ℕ → ℕ) {P : ℕ}
  (Num₀ :
    Zk.WholeProofPer.NumFam (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T default))
      (Zk.WholeProof.keyWPer (Zk.RootSetup.generatedKey pub T default)) P)
  (L :
    P3.DecodeZkPer.Layout (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T default))
      (Zk.WholeProof.keyWPer (Zk.RootSetup.generatedKey pub T default)) (fun c => Sn ↑c) P
      (Zk.WholeProof.rOf (Zk.RootSetup.generatedKey pub T default)))
  (W : Zk.WholeProof.AlgWidths) (Dfin : ℕ)
  (claimsOf :
    Zk.WholeProofPer.WitBG (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T default))
        (Zk.WholeProof.keyWPer (Zk.RootSetup.generatedKey pub T default)) P →
      P3.ByteZk.Claims)
  (fuel nF : ℕ),
  L.lvl = Zk.WholeProof.keyLvl (Zk.RootSetup.generatedKey pub T default).pub →
    P3.ZkConcreteChecks.keyOkBTight (Zk.RootSetup.generatedKey pub T default).pub.sys
          (Zk.RootSetup.generatedKey pub T default).pub.active (Zk.RootSetup.generatedKey pub T default).pub.logDegrees
          Sn P fuel nF =
        true →
      Zk.WholeProof.layersAtRoundsB (Zk.RootSetup.generatedKey pub T default).pub = true →
        P3.ZkConcreteChecks.streamKeyB (Zk.RootSetup.generatedKey pub T default).pub.sys
              (Zk.RootSetup.generatedKey pub T default).pub.active
              (Zk.RootSetup.generatedKey pub T default).pub.logDegrees =
            true →
          P3.ZkSizeChecks.sizeB (Zk.RootSetup.generatedKey pub T default).pub.sys
                (Zk.RootSetup.generatedKey pub T default).pub.active
                (Zk.RootSetup.generatedKey pub T default).pub.logDegrees Sn
                (Zk.WholeProofPer.wrK (Zk.RootSetup.generatedKey pub T default)) =
              true →
            P3.ZkSizeChecks.oRB (Zk.RootSetup.generatedKey pub T default).pub.sys
                  (Zk.RootSetup.generatedKey pub T default).pub.active
                  (Zk.RootSetup.generatedKey pub T default).pub.logDegrees Sn
                  (Zk.WholeProofPer.wrK (Zk.RootSetup.generatedKey pub T default)) L.oR =
                true →
              P3.ZkSizeChecks.fixedHB (Zk.RootSetup.generatedKey pub T default).pub.sys
                    (Zk.RootSetup.generatedKey pub T default).pub.active
                    (Zk.RootSetup.generatedKey pub T default).pub.logDegrees
                    (Merkle.dimsOf (Zk.RootSetup.generatedKey pub T default).fixed).toList =
                  true →
                ∀ {hfix Q1 Q2 : ℕ},
                  Merkle.maxLogHeight (Merkle.dimsOf (P3.VerifyBytesZkKeyed.fixedTreeZkB pub.sys T)).toList ≤ hfix →
                    ∀ {St : Type}
                      (A1 :
                        ByteArray →
                          Oracle.OracleComp P3.ByteOracle.ByteAns
                            (P3.ByteZk.Claims ×
                              Zk.WholeProofPer.WitBG (Zk.WholeProof.nOf (Zk.RootSetup.generatedKey pub T default))
                                  (Zk.WholeProof.keyWPer (Zk.RootSetup.generatedKey pub T default)) P ×
                                St))
                      (A2 : St → ByteArray → Oracle.OracleComp P3.ByteOracle.ByteAns Bool),
                      (∀ (vk : ByteArray), (A1 vk).QueryBound Q1) →
                        (∀ (st : St) (π : ByteArray), (A2 st π).QueryBound Q2) →
                          |Oracle.Program.setupRealGame (Zk.WholeProofPer.Generated.relation pub T Sn Num₀ claimsOf)
                                  (Zk.RootSetup.setupPhase pub T fun x => A1) A2
                                  (Zk.WholeProofPer.Generated.prover pub T Sn L W Dfin claimsOf fuel nF) -
                                Oracle.Program.setupSimGame (Zk.WholeProofPer.Generated.relation pub T Sn Num₀ claimsOf)
                                  (Zk.RootSetup.setupPhase pub T fun x => A1) A2
                                  (Zk.WholeProofPer.Generated.simulator pub T Sn L W Dfin fuel nF)| ≤
                            Zk.WholeProofPer.Generated.loss pub T Sn fuel nF hfix Q1 Q2 default
-/
#guard_msgs in
#check @Cryptix.CertiFRI.Zk.WholeProofPer.Generated.privacy

/--
info: 'Cryptix.CertiFRI.Zk.WholeProofPer.Generated.privacy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cryptix.CertiFRI.Zk.WholeProofPer.Generated.privacy

end Cryptix.CertiFRI.Audit128
