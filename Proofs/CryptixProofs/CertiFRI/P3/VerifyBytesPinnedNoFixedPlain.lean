import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedNoFixed
import CryptixProofs.CertiFRI.Exec.Stark.StatementPlain

/-!
# Pinned byte-level soundness for keys without fixed traces, constraints on every row

`verifyBytesPinned_soundness_v6_569_noFixed_plain`: the bound of
`verifyBytesPinned_soundness_v6_569_noFixed`, for a key whose constraints read neither the lookup
trace nor a public value (the executable check `Admissible.constraintsPlainOk`), on the event
that an accepted batch fails `BatchStatementHoldsPlain` for the empty fixed traces: every
constraint of every active circuit vanishes on every row of the main columns, for no particular
lookup challenges. It is the statement of `verifyBytesPinned_soundness_v6_569_keyed_plain` at
`T = emptyTrace sys`.

`heights_of_pinnedBatchCheckOf`: a batch accepted by the byte-level check gives every active
circuit with a fixed trace the height of that fixed trace (`shapeOk`).
-/

namespace Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (balanceKeyOk)
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned Cryptix.CertiFRI.P3.Wire GoldilocksExt3

/-- `heights_of_pinnedBatchCheckOf`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem heights_of_pinnedBatchCheckOfWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {pb : PinnedBatch}
    (hchk : P.pinnedBatchCheckOfWith qlog key sys G pb = true) :
    ∀ q ∈ shardPairs pb.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight := by
  intro q hq
  obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
  obtain ⟨i, hh⟩ := Array.mem_iff_getElem?.mp hhdr
  simp only [Profile.pinnedBatchCheckOfWith, Bool.and_eq_true] at hchk
  have hacc := hchk.2
  simp only
    [verifyBatchPinnedOfWith, Stark.verifyBatchPinnedWith, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq] at hacc
  obtain ⟨⟨⟨-, hszb⟩, -⟩, ⟨-, hall⟩, -⟩ := hacc
  have hsz : pb.batch.preamble.headers.size = pb.batch.proofs.size := beq_iff_eq.mp hszb
  have hi : i < pb.batch.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hh).1
  have h := hall ((q.2.1, pb.batch.proofs[i]), i) (by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hh, Array.getElem?_eq_getElem hi⟩)
  simp only [shardOkPinnedWith, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hshape, hactive⟩, -⟩, hlogs⟩, -⟩ := h
  rw [hactive] at hp
  rw [hlogs]
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.or_eq_true] at hshape
  exact (hshape.2 _ hp).1.1.1.1.2

/-- **A batch accepted by the byte-level check has the heights of the fixed traces**: every
active circuit with a fixed trace of every header has trace height `preprocessedHeight`, read off
the shape check of the pinned verifier. -/
theorem heights_of_pinnedBatchCheckOf {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {G : DomainSep.KeyedInput → Digest} {pb : PinnedBatch}
    (hchk : P.pinnedBatchCheckOf key sys G pb = true) :
    ∀ q ∈ shardPairs pb.batch.preamble,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
          (sys.circuits.getD q.2.2.1 default).preprocessedHeight :=
  heights_of_pinnedBatchCheckOfWith (qlog := Stark.quotientLog) (hchk := hchk)

/-- **Random-oracle soundness of `Profile.verifyBytesPinned` for keys without fixed traces, with
every constraint enforced on every row**, for a key whose constraints pass
`Admissible.constraintsPlainOk`.

The bound, with `N = pinnedBatchQueries q S`, `SQ = S · shardQueriesPinnedSponge` and
`c = S + 11`: `(5 (Q + N) + SQ) / 2 ^ 128 + 3 (c (Q + N) + SQ) ^ 2 / 2 ^ 257
+ ((Q + N)(Q + N - 1) + (Q + N)) / 2 ^ 256 + c (Q + N) (c (Q + N) + 1) / 2 ^ 257`.

The key condition: none beyond the checks above; the key commits to no fixed trace, and the
adversary receives the bytes of `k` itself. -/
theorem verifyBytesPinned_soundness_v6_569_noFixed_plain {P : Profile} {k : Key}
    {sys : System Goldilocks Digest}
    (hw : k.wireOk = true) (hck : k.check = true) (hks : k.toPinnedSystem = some sys)
    (hnf : sys.preprocessedIndices.all Option.isNone = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hkey : balanceKeyOk Goldilocks.order P.bounds sys = true)
    (hstmt : P.statementChecks = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM, ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf k sys G pb) N verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey k) (output out.1).1 (output out.1).2.1
                  (output out.1).2.2 = true) ∧
              ¬ BatchStatementHoldsPlain starkModel sys (emptyTrace sys) P.bounds
                (pinnedBatchOf (output out.1).2.2).batch.preamble)
            (byteExperiment verifyM (adv (encodeKey k)) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
            ((5 * (Q + N) + SQ : ℕ) : ℝ) / 2 ^ 128 +
              3 * ((c * (Q + N) + SQ : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              (((Q + N : ℕ) : ℝ) * ((Q + N : ℕ) - 1) + (Q + N : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * (Q + N) : ℕ) : ℝ) * (((c * (Q + N) : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨verifyM, hcomp, hbound⟩ := verifyBytesPinned_soundness_v6_569_noFixed hw hck hks hnf
    hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hkey hstmt s₀
  have hdec : decodeKey (encodeKey k) = some k := decodeKey_encodeKey k (Key.wireOk_spec hw) hck
  have hT := fixedTraceOk_emptyTrace_of_key hw hks hnf
  refine ⟨verifyM, hcomp, fun A adv Q hadv output =>
    (prob_mono (fun out _ hE => ⟨hE.1, fun hS => hE.2 ?_⟩) _ _).trans
      (hbound A adv Q hadv output)⟩
  obtain ⟨G, -, hacc⟩ := hE.1
  obtain ⟨-, -, key', sys', -, -, pb, hk', hs', -, -, -, hb, -, hchk, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdec] at hk'
  cases hk'
  rw [hks] at hs'
  cases hs'
  have hbo : pinnedBatchOf (output out.1).2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hbo] at hS ⊢
  exact BatchStatementHolds.plain hS hplainC hT (heights_of_pinnedBatchCheckOf hchk)

end Cryptix.CertiFRI.P3.VerifyBytesPinnedNoFixed
