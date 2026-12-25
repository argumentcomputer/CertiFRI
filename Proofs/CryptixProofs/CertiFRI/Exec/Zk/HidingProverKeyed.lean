import CryptixProofs.CertiFRI.Exec.Zk.HidingProverMemo
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofResiduals
import CryptixProofs.CertiFRI.Exec.Stark.FixedKey

/-!
# The memoized honest prover on a generated key

The salted tree of the fixed traces is computed once, at key generation, and the key keeps the
digest of every node of it. The prover opens the fixed batch from those digests and makes no
query of the fixed tree. Everything here is stated for any list `ms` of salted fixed matrices;
`HidingProverKeyedZk.lean` takes `ms = fixedTreeZkB sys T`, the tree of the keyed soundness
experiment.

* `byteIfaceS sep`: the byte-level interface of salted Goldilocks rows (that of the keyed
  soundness experiment, `VerifyBytesZkKeyed.byteIfaceZ`).
* `keygenTableOf ms`: key generation, the root of the salted tree over `ms` with the digest of
  every node (`nodeFromTO`). `bind_fst_keygenTableOf`: its root alone is
  `merkleRootComp (byteIfaceS .v6ZkBatch) ms`, query for query.
* `tableOk_of_outcome_keygenTableOf`: an outcome `(d, fx)` of key generation with final log `l₀`
  gives, against every oracle that agrees with `l₀`, the root `d` and the node digests `fx` of the
  salted tree (`TableOk`).
* `hidingSingleProveMOWith`: the bytes of the memoized prover reading the fixed tree from a table.
* `progRun_hidingSingleProveMOWith_keyed`: for a proving key whose fixed batch is the tree of key
  generation (`saltedMats pk.fixed pk.fixedSalt = ms`), the programmed run of the prover from the
  key-generation log `l₀`, with the table of key generation, outputs the encoding of
  `hidingSingleProofOf G` for `G` the oracle of its own final log, which extends `l₀`.

The prover's queries are then those of its own salted trees, its transcript and its proof of work:
every digest of the fixed tree is read from the key.
-/

namespace Cryptix.CertiFRI.Zk.HidingProverKeyed

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.WholeProof
open Cryptix.CertiFRI.Exec.Stark (HashIface nodeFromComp merkleRootComp)
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Key generation that keeps the nodes -/

section Keygen

/-- The byte-level queries of a salted tree over Goldilocks rows: a row with its salt is a leaf
input of its bytes, two digests a node input. -/
def byteIfaceS (sep : DomainSep) :
    HashIface DomainSep.KeyedInput ByteAns (Goldilocks ⊕ DomainSep.Salt) Digest where
  rowsQ xs := sep.leafInput (saltedEntriesBytes xs)
  nodeQ a b := sep.nodeInput a b
  ofRows _ y := y
  ofNode _ _ y := y

/-- The digests of `nodeFromTO`, without the table, are the computation `nodeFromComp` of the
byte-level interface: the same queries in the same order. -/
theorem bind_fst_nodeFromTO (sep : DomainSep)
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) : ∀ dist h j,
    (nodeFromTO sep saltedEntriesBytes ms dist h j).bind (fun p => .pure p.1) =
      nodeFromComp (byteIfaceS sep) ms dist h j
  | 0, _, _ => rfl
  | dist + 1, h, j => by
    rw [nodeFromComp, ← bind_fst_nodeFromTO sep ms dist (h + 1) (2 * j),
      ← bind_fst_nodeFromTO sep ms dist (h + 1) (2 * j + 1)]
    simp only [nodeFromTO, OracleComp.bind_assoc, OracleComp.pure_bind, OracleComp.bind_pure]
    try rfl

variable (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))

/-- **Key generation keeping the nodes**: the root of the salted tree over `ms` with the digest of
every node, computed by byte-level queries. -/
def keygenTableOf : OracleComp ByteAns (Digest × NodeTable) :=
  nodeFromTO .v6ZkBatch saltedEntriesBytes ms (Merkle.maxLogHeight (dimsOf ms).toList) 0 0

/-- The root of `keygenTableOf` is the root computation of the keyed soundness experiment. -/
theorem bind_fst_keygenTableOf :
    (keygenTableOf ms).bind (fun p => .pure p.1) = merkleRootComp (byteIfaceS .v6ZkBatch) ms :=
  bind_fst_nodeFromTO .v6ZkBatch ms _ 0 0

/-- **An outcome of key generation fixes the tree under every oracle agreeing with its log**: the
root and every recorded node digest are those of the salted tree over `ms`. -/
theorem tableOk_of_outcome_keygenTableOf {l l₀ : Log ByteAns} {dt : Digest × NodeTable}
    (h : Outcome (keygenTableOf ms) l dt l₀) (G : DomainSep.KeyedInput → Digest)
    (hG : ∀ x y, l₀.dlookup x = some y → G x = y) :
    dt.1 = Merkle.root (zkBaseHasherOf .v6ZkBatch G) ms ∧
      TableOk (zkBaseHasherOf .v6ZkBatch G) ms dt.2 := by
  have hrun : (keygenTableOf ms).run G = dt := h.run_eq hG
  obtain ⟨h1, h2⟩ := run_nodeFromTO .v6ZkBatch G saltedEntriesBytes ms
    (Merkle.maxLogHeight (dimsOf ms).toList) 0 0
  unfold keygenTableOf at hrun
  rw [hrun] at h1 h2
  refine ⟨h1.trans rfl, ?_⟩
  intro e he
  obtain ⟨-, -, h3⟩ := h2 e he
  rw [h3, Nat.add_zero]
  rfl

end Keygen

/-! ## The prover on a generated key -/

section Prover

/-- The bytes of the memoized prover, the fixed tree read from the table `fx`. -/
def hidingSingleProveMOWith (pk : ProvingKey) (alg : HidingAlg) (salts : HidingSalts)
    (claims : Claims) (fuel : ℕ) (fx : NodeTable) : OracleComp ByteAns ByteArray :=
  (hidingSingleProofMOWith pk alg salts claims fuel fx).bind fun p =>
    .pure (Wire.encodeZkSingle p)

/-- **The programmed run of the prover on a generated key.** If the fixed batch of `pk` is the
salted tree of key generation, the programmed run of the prover from the log `l₀` of an outcome
`(d, fx)` of key generation, with the table `fx`, outputs the bytes of the honest single proof
against the oracle of its own final log. -/
theorem progRun_hidingSingleProveMOWith_keyed
    (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt))) (pk : ProvingKey)
    (hmats : saltedMats pk.fixed pk.fixedSalt = ms)
    {l l₀ : Log ByteAns} {dt : Digest × NodeTable} (hout : Outcome (keygenTableOf ms) l dt l₀)
    (alg : HidingAlg) (salts : HidingSalts) (claims : Claims) (fuel : ℕ) (ω : List Digest) :
    (progRun (hidingSingleProveMOWith pk alg salts claims fuel dt.2) l₀ ω).1 =
      Wire.encodeZkSingle (hidingSingleProofOf
        (logOracle (progRun (hidingSingleProveMOWith pk alg salts claims fuel dt.2) l₀ ω).2)
        pk alg salts claims fuel) := by
  unfold hidingSingleProveMOWith
  simp only [progRun_bind_pure]
  congr 1
  rw [progRun_fst_eq_run _ l₀ ω (fun _ => default)]
  refine run_hidingSingleProofMOWith _ pk alg salts claims fuel dt.2 ?_
  have hpre := prefix_progRun (hidingSingleProofMOWith pk alg salts claims fuel dt.2) l₀ ω
  have hok := (tableOk_of_outcome_keygenTableOf ms hout
    (logOracle (progRun (hidingSingleProofMOWith pk alg salts claims fuel dt.2) l₀ ω).2)
    fun x y hxy => Log.toFun_of_dlookup _ (dlookup_of_prefix hxy hpre)).2
  rw [hmats]
  exact hok

end Prover

end Cryptix.CertiFRI.Zk.HidingProverKeyed
