import CryptixProofs.CertiFRI.Exec.Zk.HidingProverKeyed
import CryptixProofs.CertiFRI.Exec.Zk.HidingCompletePruned
import CryptixProofs.CertiFRI.P3.WireZkSingleRoundTrip

/-!
# Completeness of the hiding prover in the lazily sampled random oracle

The completeness experiment: key generation keeps the node digests of the salted fixed tree over
`ms` (`keygenTableOf`), and the memoized honest prover runs on the key of the generated root `d`
(`pkOf d`), reading the fixed tree from the table (`hidingSingleProveMOWith`). Every query is
answered by the lazily sampled oracle; the verifier is evaluated against the oracle of the final
log (`logOracle`), which answers every query the honest run made as it was answered.

* `outcome_completeExp`: on every outcome, the root is the root of the salted tree over `ms`
  against the final oracle, and the bytes are those of `hidingSingleProofOf` against it;
* `verifyBytesZkSingleOf_honest`: the byte-level verifier accepts the bytes of a proof that the
  single check accepts, when the key and the claims decode to those of the prover, the proof is
  within the wire bounds and the claims pass the statement checks;
* `prob_reject_le`: **the rejection probability is at most the sum of the probabilities of three
  bad events**, if outside them the verifier accepts the honest proof on every oracle.
-/

namespace Cryptix.CertiFRI.Zk.HidingComplete

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingProverKeyed Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## The byte-level verdict -/

section Bytes

/-- **The byte-level verifier accepts the honest bytes** when the single check accepts the
proof, the key and the claims decode to those of the prover, the profile is hiding and not
pinned, the key's system has the profile's FRI parameters, the proof is within the wire bounds
and the claims pass the statement checks. -/
theorem verifyBytesZkSingleOf_honest (Pf : Profile) (G : DomainSep.KeyedInput → Digest)
    (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts) (claims : Claims) (fuel : ℕ)
    {vkBytes claimsBytes : ByteArray} (hzk : Pf.zk = true) (hpin : Pf.stage1Pinning = false)
    (hk : decodeZkKey vkBytes = some pk.pub.key) (hs : pk.pub.key.toSystem = some pk.pub.sys)
    (hf : pk.pub.sys.fri = Pf.fri) (hc : decodeClaims claimsBytes = some claims)
    (hw : ZkSingleWireOk (hidingSingleProofOf G pk alg salts claims fuel))
    (hst : Pf.statementAdmitted pk.pub.sys claims #[] = true)
    (hcomp : HidingSingleComplete Pf G pk alg salts claims fuel) :
    Pf.verifyBytesZkSingleOf G vkBytes claimsBytes
      (encodeZkSingle (hidingSingleProofOf G pk alg salts claims fuel)) = true := by
  unfold Profile.verifyBytesZkSingleOf
  rw [decodeZkSingle_encodeZkSingle _ hw]
  simp only [hzk, hpin, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hk, hs,
    hf, ne_eq, not_true_eq_false, hc]
  unfold HidingSingleComplete at hcomp
  rw [hcomp, hst]
  rfl

end Bytes

/-! ## The experiment -/

section Exp

variable (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) (pkOf : Digest → ProvingKey)
  (algOf : Digest → HidingAlg) (salts : HidingSalts) (claims : Claims) (fuel : ℕ)

/-- The root of the salted fixed tree over `ms` against `G`. -/
def rootOf (G : DomainSep.KeyedInput → Digest) : Digest :=
  Merkle.root (zkBaseHasherOf .v6ZkBatch G) ms

/-- **The completeness experiment**: key generation keeping the node digests, then the memoized
honest prover on the key of the generated root, with the table of key generation. -/
def completeExp : OracleComp ByteAns ((Digest × NodeTable) × ByteArray) :=
  (keygenTableOf ms).bind fun dt =>
    (hidingSingleProveMOWith (pkOf dt.1) (algOf dt.1) salts claims fuel dt.2).bind fun b =>
      .pure (dt, b)

/-- **An outcome of the experiment**: the root is that of the salted fixed tree, and the bytes
are those of the honest proof, both against the oracle of the final log. -/
theorem outcome_completeExp (hmats : ∀ d, saltedMats (pkOf d).fixed (pkOf d).fixedSalt = ms)
    {r : (Digest × NodeTable) × ByteArray} {l : Log ByteAns}
    (h : Outcome (completeExp ms pkOf algOf salts claims fuel) [] r l) :
    r.1.1 = rootOf ms (logOracle l) ∧
      r.2 = encodeZkSingle (hidingSingleProofOf (logOracle l) (pkOf r.1.1) (algOf r.1.1) salts
        claims fuel) := by
  obtain ⟨dt, l₀, hk, hrest⟩ := outcome_bind.mp h
  obtain ⟨b, l₁, hp, hpure⟩ := outcome_bind.mp hrest
  obtain ⟨hr, hl⟩ := hpure
  subst hr
  rw [← hl] at hp
  have hG : ∀ x y, l.dlookup x = some y → logOracle l x = y :=
    fun _ _ hxy => Log.toFun_of_dlookup _ hxy
  have hG₀ : ∀ x y, l₀.dlookup x = some y → logOracle l x = y :=
    fun x y hxy => hG x y (dlookup_of_prefix hxy hp.prefix)
  obtain ⟨hroot, htab⟩ := tableOk_of_outcome_keygenTableOf ms hk (logOracle l) hG₀
  refine ⟨hroot, ?_⟩
  have hrun := hp.run_eq hG
  unfold hidingSingleProveMOWith at hrun
  simp only [OracleComp.run_bind, OracleComp.run_pure] at hrun
  rw [← hrun, run_hidingSingleProofMOWith]
  rw [hmats]
  exact htab

/-- The verifier rejects the bytes of the run against the oracle of the final log, for the key
bytes `vkOf d` of the generated root `d`. -/
def RejectEv (Pf : Profile) (vkOf : Digest → ByteArray) (claimsBytes : ByteArray)
    (r : (Digest × NodeTable) × ByteArray) (l : Log ByteAns) : Prop :=
  Pf.verifyBytesZkSingleOf (logOracle l) (vkOf r.1.1) claimsBytes r.2 = false

/-- A property of the run read at the oracle of the final log and the generated root. -/
def AtLog (E : (DomainSep.KeyedInput → Digest) → Digest → Prop)
    (r : (Digest × NodeTable) × ByteArray) (l : Log ByteAns) : Prop :=
  E (logOracle l) r.1.1

/-- **The rejection probability is at most the sum of the probabilities of three bad events.**
If, on every oracle `G` and for the root of the salted fixed tree against `G`, the byte-level
verifier accepts the bytes of the honest proof whenever the good events `E₁`, `E₂`, `E₃` hold,
then the verifier rejects with probability at most the probability that one of them fails. -/
theorem prob_reject_le (Pf : Profile) (vkOf : Digest → ByteArray) (claimsBytes : ByteArray)
    (hmats : ∀ d, saltedMats (pkOf d).fixed (pkOf d).fixedSalt = ms)
    (E₁ E₂ E₃ : (DomainSep.KeyedInput → Digest) → Digest → Prop)
    (hdet : ∀ G, E₁ G (rootOf ms G) → E₂ G (rootOf ms G) → E₃ G (rootOf ms G) →
      Pf.verifyBytesZkSingleOf G (vkOf (rootOf ms G)) claimsBytes
        (encodeZkSingle (hidingSingleProofOf G (pkOf (rootOf ms G)) (algOf (rootOf ms G)) salts
          claims fuel)) = true) :
    prob (RejectEv Pf vkOf claimsBytes) (completeExp ms pkOf algOf salts claims fuel) [] ≤
      prob (fun r l => ¬ AtLog E₁ r l) (completeExp ms pkOf algOf salts claims fuel) [] +
        prob (fun r l => ¬ AtLog E₂ r l) (completeExp ms pkOf algOf salts claims fuel) [] +
        prob (fun r l => ¬ AtLog E₃ r l) (completeExp ms pkOf algOf salts claims fuel) [] := by
  have hsub : prob (RejectEv Pf vkOf claimsBytes) (completeExp ms pkOf algOf salts claims fuel)
      [] ≤ prob (fun r l => (¬ AtLog E₁ r l ∨ ¬ AtLog E₂ r l) ∨ ¬ AtLog E₃ r l)
        (completeExp ms pkOf algOf salts claims fuel) [] := by
    refine prob_mono_of_outcome fun r l hout hrej => ?_
    obtain ⟨hroot, hbytes⟩ := outcome_completeExp ms pkOf algOf salts claims fuel hmats hout
    by_contra hne
    simp only [not_or, not_not] at hne
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hne
    unfold AtLog at h₁ h₂ h₃
    rw [hroot] at h₁ h₂ h₃
    have hacc := hdet (logOracle l) h₁ h₂ h₃
    unfold RejectEv at hrej
    rw [hbytes, hroot, hacc] at hrej
    exact absurd hrej (by decide)
  refine hsub.trans ((prob_or_le _ _ _ _).trans ?_)
  exact add_le_add_left (prob_or_le _ _ _ _) _

end Exp

end Cryptix.CertiFRI.Zk.HidingComplete
