import CryptixProofs.CertiFRI.Theory.Oracle.SetupPrivacy
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofHybridPer
import CryptixProofs.CertiFRI.P3.VerifyBytesZkSingleImported

/-!
# Fixed-trace key generation in the hiding privacy game

The two games retain the root and node table produced by one setup computation.
The prover, simulator and adversary use the key whose commitment is that root.
The matrices and their public salt tape come from the supplied fixed traces.
-/

namespace Cryptix.CertiFRI.Zk.RootSetup

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingProverKeyed Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.P3.GoldilocksExt3 (starkModel)
open VerifyBytesZkKeyed (fixedTreeZkB)

variable (pub : SinglePublic) (T : FixedKeygen.FixedTrace Goldilocks)

/-- Install the generated digest in the serialized key and the system used by the
transcript. The fixed-tree matrices are the low-degree extensions of `T`. -/
noncomputable def generatedKey (d : Digest) : ProvingKey where
  pub := { pub with key := KeygenZk.zkKeyWith pub.key d, sys := pub.sys.withFixedCommit d }
  fixed := fixedMatsZkF starkModel pub.sys T
  fixedSalt := KeygenZk.preprocessedSalt

theorem generatedKey_matrices (d : Digest) :
    saltedMats (generatedKey pub T d).fixed (generatedKey pub T d).fixedSalt =
      fixedTreeZkB pub.sys T := rfl

/-- An imported key's validated system changes only in its fixed commitment. -/
theorem generatedKey_toSystem (h : pub.key.toSystem = some pub.sys) {d₀ : Digest}
    (hc : pub.key.key.preprocessedCommit = some #[d₀]) (d : Digest) :
    (generatedKey pub T d).pub.key.toSystem = some (generatedKey pub T d).pub.sys :=
  VerifyBytesZkSingleImported.toSystem_zkKeyWith h hc d

theorem generatedKey_fixedMessage (d : Digest) :
    fixedMessage (EF := GoldilocksExt3) (generatedKey pub T d).pub.sys = [.digest d] := rfl

theorem decode_generatedKey (hw : pub.key.key.wireOk = true)
    (hrw : pub.key.randomizerWidth < 65536) (hml : pub.key.minLogDegree < 65536)
    (hc : (KeygenZk.zkKeyWith pub.key default).check = true) (d : Digest) :
    decodeZkKey (encodeZkKey (generatedKey pub T d).pub.key) =
      some (generatedKey pub T d).pub.key :=
  VerifyBytesZkKeyed.decodeZkKey_zkKeyWith hw hrw hml hc d

/-- Setup gives the first-stage adversary the serialized key and retains the same
digest to select the second-stage experiment. -/
noncomputable def setupPhase {Wt : Digest → Type} {St : Type}
    (A : ∀ d, ByteArray → OracleComp ByteAns (Claims × Wt d × St)) :
    OracleComp ByteAns (Σ d, KStmt × Wt d × St) :=
  (keygenTableOf (fixedTreeZkB pub.sys T)).bind fun dt =>
    (A dt.1 (encodeZkKey (generatedKey pub T dt.1).pub.key)).bind fun z =>
      .pure ⟨dt.1, (z.1, dt.2), z.2.1, z.2.2⟩

theorem setupPhase_queryBound {Wt : Digest → Type} {St : Type}
    (A : ∀ d, ByteArray → OracleComp ByteAns (Claims × Wt d × St)) {hfix Q1 : ℕ}
    (hh : Merkle.maxLogHeight (Merkle.dimsOf (fixedTreeZkB pub.sys T)).toList ≤ hfix)
    (hA : ∀ d k, (A d k).QueryBound Q1) :
    (setupPhase pub T A).QueryBound (treeQ hfix + Q1) :=
  (qb_keygenTableOf _ hh).bind fun dt =>
    ((hA dt.1 _).bind fun _ => queryBound_pure _ 0).mono (by omega)

/-- Every oracle compatible with the final log gives the selected key exactly
the executable fixed-table root. The setup table records the actual nodes. -/
theorem setupPhase_fixedTree {Wt : Digest → Type} {St : Type}
    (A : ∀ d, ByteArray → OracleComp ByteAns (Claims × Wt d × St))
    {out : Σ d, KStmt × Wt d × St} {l : Log ByteAns}
    (hout : Outcome (setupPhase pub T A) [] out l)
    (G : DomainSep.KeyedInput → Digest) (hG : ∀ x y, l.dlookup x = some y → G x = y) :
    out.1 = KeygenZk.fixedRootZkWith G pub.sys T ∧
      Cover (saltedMats (generatedKey pub T out.1).fixed (generatedKey pub T out.1).fixedSalt)
        out.2.1.2 ∧
      TableOk (inH G) (saltedMats (generatedKey pub T out.1).fixed
        (generatedKey pub T out.1).fixedSalt) out.2.1.2 := by
  obtain ⟨dt, l₀, hk, hrest⟩ := outcome_bind.mp hout
  have hpre := hrest.prefix
  obtain ⟨z, l₁, _, hp⟩ := outcome_bind.mp hrest
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp hp
  have hf := tableOk_of_outcome_keygenTableOf _ hk G
    (fun x y h => hG x y (dlookup_of_prefix h hpre))
  rw [generatedKey_matrices, KeygenZkEq.fixedRootZkWith_eq]
  exact ⟨hf.1, cover_of_outcome_keygenTableOf _ hk, hf.2⟩

/-- If the first phase used keyed BLAKE3 and the imported key contains the recomputed
root of `T`, the key selected for this very run is that imported key. -/
theorem setupPhase_importedKey {Wt : Digest → Type} {St : Type}
    (A : ∀ d, ByteArray → OracleComp ByteAns (Claims × Wt d × St))
    (hr : pub.key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk pub.sys T])
    {out : Σ d, KStmt × Wt d × St} {l : Log ByteAns}
    (hout : Outcome (setupPhase pub T A) [] out l)
    (hG : ∀ x y, l.dlookup x = some y → keyedBlake3 x = y) :
    (generatedKey pub T out.1).pub.key = pub.key := by
  obtain ⟨hd, _, _⟩ := setupPhase_fixedTree pub T A hout keyedBlake3 hG
  rw [hd]
  exact VerifyBytesZkSingleImported.zkKeyWith_eq_self hr

/-- Reusing setup's table produces the honest bincode proof for its generated key
against any oracle agreeing with the first-phase log. -/
theorem prover_run_of_setupPhase {Wt : Digest → Type} {St : Type}
    (A : ∀ d, ByteArray → OracleComp ByteAns (Claims × Wt d × St))
    {out : Σ d, KStmt × Wt d × St} {l : Log ByteAns}
    (hout : Outcome (setupPhase pub T A) [] out l)
    (G : DomainSep.KeyedInput → Digest) (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (alg : HidingAlg) (salts : HidingSalts) (fuel : ℕ) :
    (codeK (generatedKey pub T out.1) fuel out.2.1 alg salts).run G =
      encodeZkSingle (hidingSingleProofOf G (generatedKey pub T out.1) alg salts
        out.2.1.1 fuel) := by
  have ht := (setupPhase_fixedTree pub T A hout G hG).2.2
  unfold codeK hidingSingleProveMOWith
  simp only [OracleComp.run_bind, OracleComp.run_pure, run_hidingSingleProofMOWith _ _ _ _ _ _ _ ht]

/-- Adaptive privacy for this exact key-generation procedure. The key-indexed
prover, simulator and relation may have different randomness or witness types.
A bound after every possible prefix is charged once for the shared first phase. -/
theorem setupPrivacy {Wt R R' : Digest → Type} [∀ d, Fintype (R d)] [∀ d, Fintype (R' d)]
    {St : Type} (Rel : ∀ d, KStmt → Wt d → Prop) [∀ d, DecidableRel (Rel d)]
    (prove : ∀ d, KStmt → Wt d → R d → OracleComp ByteAns ByteArray)
    (sim : ∀ d, KStmt → R' d → ByteArray × Log ByteAns)
    (A1 : ∀ d, ByteArray → OracleComp ByteAns (Claims × Wt d × St))
    (A2 : St → ByteArray → OracleComp ByteAns Bool) {hfix Q1 Q2 : ℕ} {ε : ℝ}
    (hh : Merkle.maxLogHeight (Merkle.dimsOf (fixedTreeZkB pub.sys T)).toList ≤ hfix)
    (hA1 : ∀ d k, (A1 d k).QueryBound Q1) (hA2 : ∀ st π, (A2 st π).QueryBound Q2)
    (h : ∀ d, PrivateAfter (Rel d) (prove d) (sim d) (treeQ hfix + Q1) Q2 ε) :
    |setupRealGame Rel (setupPhase pub T A1) A2 prove -
      setupSimGame Rel (setupPhase pub T A1) A2 sim| ≤ ε :=
  setupGames_le Rel _ A2 prove sim (h default).1 (setupPhase_queryBound pub T A1 hh hA1) hA2 h

end Cryptix.CertiFRI.Zk.RootSetup
