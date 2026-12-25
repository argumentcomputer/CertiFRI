import CryptixProofs.CertiFRI.P3.ByteZkStreamFresh
import CryptixProofs.CertiFRI.Exec.Zk.HidingProverKeyed

/-!
# Key generation makes no single-proof transcript query

The invariants of the transcript samples (`P3/ByteZkStreamFresh.lean`) start from a log with no
transcript query of the single-proof domain. Key generation computes a salted tree in the
batch domain, whose leaf and node keys differ from the single-proof transcript key (the batch
domain shares the `v6-zk` Merkle keys, `DomainSep.leafKey_ne_transcriptKey`,
`compressKey_ne_transcriptKey`). Hence:

* `onlyKeys_nodeFromComp`, `onlyKeys_nodeFromTO_of`: a tree through the oracle queries only its
  leaf and node keys.
* `keygenTableOf_nonT`, `merkleRootComp_nonT`: every outcome of key generation, keeping the
  nodes or not, from a log without single-proof transcript queries, leaves such a log; in particular
  from the empty log (`keygenTableOf_nonT_nil`). The root computation of the keyed soundness
  experiment, `merkleRootComp (byteIfaceZ .v6ZkBatch)`, has the same queries as
  `merkleRootComp (byteIfaceS .v6ZkBatch)`; for it, `onlyKeys_nodeFromComp` applies the same way.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof


open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver Cryptix.CertiFRI.Zk.HidingProverKeyed
open Cryptix.CertiFRI.Exec.Stark (HashIface nodeFromComp merkleRootComp hashRowsComp compressComp)
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Key generation -/

section Keygen

variable {P : DomainSep.KeyedInput → Prop}

theorem onlyKeys_nodeFromComp {A : Type} (I : HashIface DomainSep.KeyedInput ByteAns A Digest)
    (hR : ∀ xs, P (I.rowsQ xs)) (hN : ∀ a b, P (I.nodeQ a b)) (ms : List (Matrix A)) :
    ∀ dist h j, OnlyKeys P (nodeFromComp I ms dist h j)
  | 0, _, _ => ⟨hR _, fun _ => trivial⟩
  | dist + 1, h, j =>
    (onlyKeys_nodeFromComp I hR hN ms dist (h + 1) (2 * j)).bind fun a =>
      (onlyKeys_nodeFromComp I hR hN ms dist (h + 1) (2 * j + 1)).bind fun b =>
        (show OnlyKeys P (compressComp I a b) from ⟨hN a b, fun _ => trivial⟩).bind fun c => by
          split
          · exact (show OnlyKeys P (hashRowsComp I _) from ⟨hR _, fun _ => trivial⟩).bind
              fun r => ⟨hN c r, fun _ => trivial⟩
          · trivial

variable (sep sep' : DomainSep) {R : Type} (enc : Array R → ByteArray) (ms : List (Matrix R))

theorem leafInput_ne_transcriptInput' (hl : sep.leafKey ≠ sep'.transcriptKey)
    (payload input : ByteArray) : sep.leafInput payload ≠ sep'.transcriptInput input :=
  fun h => hl (congrArg DomainSep.KeyedInput.contextKey h)

theorem nodeInput_ne_transcriptInput' (hc : sep.compressKey ≠ sep'.transcriptKey)
    (a b : Digest) (input : ByteArray) : sep.nodeInput a b ≠ sep'.transcriptInput input :=
  fun h => hc (congrArg DomainSep.KeyedInput.contextKey h)

/-- A tree of the domain `sep`, keeping its nodes, makes no transcript query of `sep'` when the
keys differ. -/
theorem onlyKeys_nodeFromTO_of (hl : sep.leafKey ≠ sep'.transcriptKey)
    (hc : sep.compressKey ≠ sep'.transcriptKey) :
    ∀ dist h j, OnlyKeys (NonT sep') (nodeFromTO sep enc ms dist h j)
  | 0, _, _ =>
    (show OnlyKeys (NonT sep') (hashRowsO sep enc _) from
      ⟨fun i => leafInput_ne_transcriptInput' sep sep' hl _ i, fun _ => trivial⟩).bind
      fun _ => trivial
  | dist + 1, h, j =>
    (onlyKeys_nodeFromTO_of hl hc dist (h + 1) (2 * j)).bind fun a =>
      (onlyKeys_nodeFromTO_of hl hc dist (h + 1) (2 * j + 1)).bind fun b =>
        (show OnlyKeys (NonT sep') (compressO sep a.1 b.1) from
          ⟨fun i => nodeInput_ne_transcriptInput' sep sep' hc _ _ i, fun _ => trivial⟩).bind
          fun c => by
            refine OnlyKeys.bind ?_ fun _ => trivial
            unfold injectAtO
            split
            · exact (show OnlyKeys (NonT sep') (hashRowsO sep enc _) from
                ⟨fun i => leafInput_ne_transcriptInput' sep sep' hl _ i,
                  fun _ => trivial⟩).bind fun r =>
                ⟨fun i => nodeInput_ne_transcriptInput' sep sep' hc _ _ i, fun _ => trivial⟩
            · trivial

theorem batch_leafKey_ne : DomainSep.v6ZkBatch.leafKey ≠ DomainSep.v6ZkSingle.transcriptKey :=
  DomainSep.v6ZkSingle.leafKey_ne_transcriptKey

theorem batch_compressKey_ne :
    DomainSep.v6ZkBatch.compressKey ≠ DomainSep.v6ZkSingle.transcriptKey :=
  DomainSep.v6ZkSingle.compressKey_ne_transcriptKey

/-- A log with no single-proof transcript query. -/
def NoTranscript (l : Log ByteAns) : Prop := ∀ e ∈ l, NonT .v6ZkSingle e.1

theorem noTranscript_nil : NoTranscript [] := fun _ h => absurd h List.not_mem_nil

theorem NoTranscript.of_onlyKeys {α : Type} {c : OracleComp ByteAns α} {l l' : Log ByteAns}
    {a : α} (hl : NoTranscript l) (hc : OnlyKeys (NonT .v6ZkSingle) c) (ho : Outcome c l a l') :
    NoTranscript l' := by
  obtain ⟨t, rfl, ht⟩ := hc.outcome ho
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hl e he
  · exact ht e he

/-- **Key generation keeping the nodes adds no single-proof transcript query.** -/
theorem keygenTableOf_nonT (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {l l₀ : Log ByteAns} {dt : Digest × NodeTable} (hl : NoTranscript l)
    (ho : Outcome (keygenTableOf ms) l dt l₀) : NoTranscript l₀ :=
  hl.of_onlyKeys (onlyKeys_nodeFromTO_of .v6ZkBatch .v6ZkSingle saltedEntriesBytes ms
    batch_leafKey_ne batch_compressKey_ne _ 0 0) ho

theorem keygenTableOf_nonT_nil (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {l₀ : Log ByteAns} {dt : Digest × NodeTable} (ho : Outcome (keygenTableOf ms) [] dt l₀) :
    NoTranscript l₀ :=
  keygenTableOf_nonT ms noTranscript_nil ho

/-- **Key generation adds no single-proof transcript query.** -/
theorem merkleRootComp_nonT (ms : List (Matrix (Goldilocks ⊕ DomainSep.Salt)))
    {l l₀ : Log ByteAns} {d : Digest} (hl : NoTranscript l)
    (ho : Outcome (merkleRootComp (byteIfaceS .v6ZkBatch) ms) l d l₀) : NoTranscript l₀ :=
  hl.of_onlyKeys (onlyKeys_nodeFromComp (byteIfaceS .v6ZkBatch)
    (fun _ i => leafInput_ne_transcriptInput' .v6ZkBatch .v6ZkSingle batch_leafKey_ne _ i)
    (fun _ _ i =>
      nodeInput_ne_transcriptInput' .v6ZkBatch .v6ZkSingle batch_compressKey_ne _ _ i)
    _ _ 0 0) ho

end Keygen

end Cryptix.CertiFRI.Zk.WholeProof
