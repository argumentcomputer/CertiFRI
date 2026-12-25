import CryptixProofs.CertiFRI.Exec.Zk.HidingCompleteConcrete

/-!
# Completeness of the hiding single prover on a generated key, in the lazy random oracle

The completeness experiment (`completeExp`): key generation keeps the node digests of the salted
fixed tree over `ms`; the memoized honest prover runs the engine with `n` published sums
(`engN`) on the proving key `pkOf d` of the generated root `d`; the byte-level hiding verifier
checks the bytes against the oracle of the final log, for the key bytes `vkOf d`.

* `EngineComponents`: the named components of the engine against an oracle (size and wire
  bounds, shape, constraints given good challenges, input shapes, `FaithfulQueries`);
* `PowFailBound ε`: the probability that a proof-of-work check of the run fails is at most `ε`;
  `powFailBound_one`: it holds at `ε = 1`;
* `hidingSingle_complete_concrete`: **the verifier rejects the honest proof with probability at
  most `ε + Pr[ζ bad] + Pr[denominator bad]`**, with `LevelMatch3` an explicit hypothesis at the
  run challenges of every oracle.

The proof-of-work term is a parameter. The product `(len + 1) (1 - 2 ^ -bits) ^ fuel` (one search
per folding round and one for the queries, each failing on `fuel` fresh candidates) bounds it
only under side conditions: a check from an exhausted challenger state fails whatever the
witness, the candidates `0, …, fuel - 1` repeat beyond the order of Goldilocks, and a candidate's
transcript query may already be in the log.
-/

namespace Cryptix.CertiFRI.Zk.HidingComplete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingHeights Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Zk.HidingProverKeyed
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)
open Polynomial

/-- **The named components of an algebraic part against an oracle `G`**: the profile's size
checks and the wire bounds of the honest proof, its shape, residual and tensor cap, the AIR and
quotient identity at `ζ` when `ζ` is good and no denominator vanishes, the shapes of the input
batches, and `FaithfulQueries`. -/
def EngineComponents (Pf : Profile) (den : Ext → Ext → Prop) (G : DomainSep.KeyedInput → Digest)
    (pk : ProvingKey) (a : HidingAlg) (salts : HidingSalts) (claims : Claims) (fuel : ℕ) :
    Prop :=
  Pf.singleChecksZk pk.pub.sys claims (hidingSingleProofOf G pk a salts claims fuel) = true ∧
    ZkSingleWireOk (hidingSingleProofOf G pk a salts claims fuel) ∧
    StarkShapeOk G pk a salts claims fuel pk.pub.key.hidingParams ∧
    (ZetaGood G pk a salts claims fuel → DenGood G pk a salts claims den →
      ConstraintsOk G pk a salts claims fuel) ∧
    InputShapeOk G pk a salts claims fuel ∧
    FaithfulQueries G pk a salts claims fuel

section Final

variable {n w S P R WR kOpen mw mo nR : ℕ}
  (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) (pkOf : Digest → ProvingKey)
  (C₀ : HCircuit GoldilocksField Fp3Model 3 n w S P R)
  (numAt : Fp3Model → Fp3Model → Fp3Model → Fp3Model → NumFam n w P)
  (cl : Fin n → ColLayout w) (pre : Digest → StarkChal → Array (Array (Array Ext)))
  (L : DecodeZk.Layout n w S P R) (W : AlgWidths) (Dg : ℕ)
  (fx : (d : Digest) → Rec kOpen mw mo nR (pkOf d).pub.sys.fri.numQueries
    (pubLogMaxHeight (pkOf d).pub) → ℕ → Fp3Model[X])
  (fp : Digest → ℕ → List GoldilocksField[X])
  (claimsOf : WitBG n w P → ByteZk.Claims) (wt : WitBG n w P) (r : Rand C₀ WR)
  (salts : HidingSalts) (fuel : ℕ)

/-- The engine on the key of the generated root `d`. -/
noncomputable abbrev engOf (d : Digest) : HidingAlg :=
  engN (pkOf d) C₀ numAt cl (pre d) L W Dg (fx d) claimsOf wt r

/-- **The probability that a proof-of-work check fails** in the completeness experiment is at
most `ε`. -/
def PowFailBound (ε : ℝ) : Prop :=
  prob (fun x l => ¬ AtLog (fun G d =>
      PowOk G (pkOf d) (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r d) salts
        (claimsOf wt) fuel) x l)
    (completeExp ms pkOf (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
      (claimsOf wt) fuel) [] ≤ ε

theorem powFailBound_one :
    PowFailBound ms pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r salts fuel 1 :=
  prob_le_one _ _ _

/-- **Completeness of the honest hiding single prover in the lazy random oracle.** On the key
`pkOf d` of the generated root `d`, whose fixed tree is the tree of key generation and whose
fixed commitment is `d`, with key bytes `vkOf d` and claim bytes that decode to those of the
prover, for a multi-arity hiding profile: if, on every oracle `G`, `LevelMatch3` holds at the
run challenges, the key-level facts, the shape of the schedule and the degree of the last layer
hold, and the named components of the engine hold, then the byte-level verifier rejects the
honest proof with probability at most the bound `ε` on a failed proof of work, plus the
probability that `ζ` is bad, plus the probability that a denominator vanishes. -/
theorem hidingSingle_complete_concrete (Pf : Profile) (vkOf : Digest → ByteArray)
    (claimsBytes : ByteArray) (den : Ext → Ext → Prop) (ε : ℝ)
    (hmulti : Pf.multiArity = true) (hzk : Pf.zk = true) (hpin : Pf.stage1Pinning = false)
    (hmats : ∀ d, saltedMats (pkOf d).fixed (pkOf d).fixedSalt = ms)
    (hcommit : ∀ d c, (pkOf d).pub.sys.preprocessedCommit = some c → c = d)
    (hkey : ∀ d, decodeZkKey (vkOf d) = some (pkOf d).pub.key)
    (hsys : ∀ d, (pkOf d).pub.key.toSystem = some (pkOf d).pub.sys)
    (hfri : ∀ d, (pkOf d).pub.sys.fri = Pf.fri)
    (hcl : decodeClaims claimsBytes = some (claimsOf wt))
    (hst : ∀ d, Pf.statementAdmitted (pkOf d).pub.sys (claimsOf wt) #[] = true)
    (hk : ∀ d, KeyOk3 C₀ (pkOf d) (pre d) (fp d))
    (hn : ∀ d, pubLogMaxHeight (pkOf d).pub ≤ 32)
    (hsum : ∀ d, (pubSchedule (pkOf d).pub).sum ≤ pubLogMaxHeight (pkOf d).pub)
    (hpos : ∀ d, ∀ a ∈ pubSchedule (pkOf d).pub, 0 < a)
    (hnR : ∀ d, (pubSchedule (pkOf d).pub).length ≤ nR)
    (hm : ∀ G, LevelMatch3 (pkOf (rootOf ms G)) C₀ numAt cl (pre (rootOf ms G)) L
      (fx (rootOf ms G)) (fp (rootOf ms G)) claimsOf wt r
      (chalN G (pkOf (rootOf ms G)) C₀ numAt cl (pre (rootOf ms G)) L W Dg (fx (rootOf ms G))
        claimsOf wt r salts fuel))
    (hdeg : ∀ G, (layerOf3 (pkOf (rootOf ms G)) C₀ numAt L (recSc (pkOf (rootOf ms G)).pub R)
      (fx (rootOf ms G)) wt r (toCRec (pkOf (rootOf ms G)) (claimsOf wt)
        (chalN G (pkOf (rootOf ms G)) C₀ numAt cl (pre (rootOf ms G)) L W Dg (fx (rootOf ms G))
          claimsOf wt r salts fuel))
      (pubSchedule (pkOf (rootOf ms G)).pub).length).natDegree < Dg)
    (hcomp : ∀ G, EngineComponents Pf den G (pkOf (rootOf ms G))
      (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r (rootOf ms G)) salts (claimsOf wt)
      fuel)
    (hpow : PowFailBound ms pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r salts fuel ε) :
    prob (RejectEv Pf vkOf claimsBytes)
        (completeExp ms pkOf (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
          (claimsOf wt) fuel) [] ≤
      ε + prob (fun x l => ¬ AtLog (fun G d =>
            ZetaGood G (pkOf d) (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r d) salts
              (claimsOf wt) fuel) x l)
          (completeExp ms pkOf (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
            (claimsOf wt) fuel) [] +
        prob (fun x l => ¬ AtLog (fun G d =>
            DenGood G (pkOf d) (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r d) salts
              (claimsOf wt) den) x l)
          (completeExp ms pkOf (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
            (claimsOf wt) fuel) [] := by
  refine (prob_reject_le ms pkOf (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r) salts
    (claimsOf wt) fuel Pf vkOf claimsBytes hmats
    (fun G d => PowOk G (pkOf d) (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r d) salts
      (claimsOf wt) fuel)
    (fun G d => ZetaGood G (pkOf d) (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r d) salts
      (claimsOf wt) fuel)
    (fun G d => DenGood G (pkOf d) (engOf pkOf C₀ numAt cl pre L W Dg fx claimsOf wt r d) salts
      (claimsOf wt) den) ?_).trans (add_le_add (add_le_add hpow le_rfl) le_rfl)
  intro G hpw hζ hden
  obtain ⟨hsize, hwire, hshape, hcons, hin, hfq⟩ := hcomp G
  refine verifyBytesZkSingleOf_honest Pf G _ _ salts (claimsOf wt) fuel hzk hpin
    (hkey _) (hsys _) (hfri _) hcl hwire (hst _) ?_
  refine hidingSingle_complete_det G (pkOf (rootOf ms G)) C₀ numAt cl (pre (rootOf ms G)) L W
    Dg (fx (rootOf ms G)) (fp (rootOf ms G)) claimsOf wt r salts fuel Pf hmulti den (hk _)
    (hn _) (hsum _) (hpos _) (hnR _) (hm G) (hdeg G) hsize ?_ hshape (hcons hζ hden) hin hfq
    hpw hζ hden
  intro c hc
  rw [hcommit _ c hc, hmats]
  rfl

end Final

end Cryptix.CertiFRI.Zk.HidingComplete
