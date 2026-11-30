import CertiFriProofs.P3.ByteOracle
import CertiFriProofs.Exec.Stark.PrunedTensor

/-!
# The number of oracle queries of the byte-level verifier

`P3/ByteOracle.lean` defines the byte-level verifiers `verifyBatchOf` and
`verifyBatchMultiArityOf`: the executable verifiers with every keyed BLAKE3
evaluation answered by an oracle `G`. They are functions of `G`. This file
shows that each is computed by an oracle computation that queries `G` a
bounded number of times, and computes the bound.

## Query complexity of a function of the oracle

`QueryComputable V n` says that the function `V` of the oracle is computed by
an `OracleComp` with at most `n` queries on every path. The notion is closed
under the operations a program is built from: constants, a single query, and
sequential composition (`QueryComputable.bind`), where the query counts add.
Bounds for the verifier follow its code.

## The bounds

* Transcript. The challenger hashes only when it samples a byte with an empty
  output buffer, and then refills the buffer with the 31 remaining bytes of
  the digest. So sampling a word of eight bytes hashes at most once
  (`qc_sampleWord`), a base element by rejection at most `rejectionFuel` times,
  an element of the cubic extension at most `extSampleQueries = 3 * 256` times,
  and absorbing hashes nothing.
* Merkle. The pruned commitment scheme restores the authentication paths and
  checks them, each at most `numQueries * (3 * h + 1)` hashes for a tree of
  height `h` (`queryBound_restorePathsM`, `queryBound_verifyOpeningsM`).
* One shard. The heights are at most `twoAdicity = 32` (the shape check), the
  folding rounds at most 32, the batching challenges at most 32 (the tensor
  cap check), and there are at most four committed batches. The bound is
  `byteShardQueries sys`.
* A batch of at most `S` shards: `byteBatchQueries sys S`, the two lookup
  challenges plus `S` shards. The verifier itself does not bound the number of
  shards, so the computation is of `verifyBatchBoundedOf S`, which rejects a
  batch with more than `S` headers before running the verifier.

The transcript term counts the worst case of rejection sampling: every word
rejected until the fuel runs out. It is therefore larger than the number of
sponge steps `starkSpongeMaxSteps` the field-level experiment charges for the
same rounds.
-/

namespace CertiFri.P3.ByteQueries

open CertiFri.Oracle CertiFri.Oracle.OracleComp
open Encoding ByteOracle CertiFri.Fri

universe u v w

/-! ## Query complexity -/

section QC

variable {X : Type u} {Y : X → Type v} {α β : Type w}

/-- The function `V` of the oracle is computed by an oracle computation with at
most `n` queries on every path. -/
def QueryComputable (V : (∀ x, Y x) → α) (n : ℕ) : Prop :=
  ∃ c : OracleComp Y α, c.QueryBound n ∧ ∀ G, c.run G = V G

namespace QueryComputable

theorem const (a : α) : QueryComputable (Y := Y) (fun _ => a) 0 :=
  ⟨.pure a, trivial, fun _ => rfl⟩

theorem query (x : X) : QueryComputable (Y := Y) (α := Y x) (fun G => G x) 1 :=
  ⟨OracleComp.query x, queryBound_query x, fun _ => rfl⟩

theorem mono {V : (∀ x, Y x) → α} {n m : ℕ} (h : QueryComputable V n) (hnm : n ≤ m) :
    QueryComputable V m := by
  obtain ⟨c, hc, hrun⟩ := h
  exact ⟨c, hc.mono hnm, hrun⟩

theorem congr {V V' : (∀ x, Y x) → α} {n : ℕ} (h : QueryComputable V n)
    (e : ∀ G, V G = V' G) : QueryComputable V' n := by
  obtain ⟨c, hc, hrun⟩ := h
  exact ⟨c, hc, fun G => (hrun G).trans (e G)⟩

/-- Sequential composition: compute `U`, then `W` of its value. -/
theorem bind {U : (∀ x, Y x) → β} {W : β → (∀ x, Y x) → α} {n m : ℕ}
    (hU : QueryComputable U n) (hW : ∀ b, QueryComputable (W b) m) :
    QueryComputable (fun G => W (U G) G) (n + m) := by
  obtain ⟨c, hc, hrun⟩ := hU
  choose k hk hkrun using hW
  refine ⟨c.bind k, hc.bind hk, fun G => ?_⟩
  rw [run_bind, hrun, hkrun]

/-- `bind` with the composite given up to pointwise equality. -/
theorem bind' {U : (∀ x, Y x) → β} {W : β → (∀ x, Y x) → α} {V : (∀ x, Y x) → α} {n m k : ℕ}
    (hU : QueryComputable U n) (hW : ∀ b, QueryComputable (W b) m)
    (e : ∀ G, W (U G) G = V G) (hk : n + m ≤ k) : QueryComputable V k :=
  ((hU.bind hW).congr e).mono hk

theorem map {U : (∀ x, Y x) → β} {n : ℕ} (hU : QueryComputable U n) (g : β → α) :
    QueryComputable (fun G => g (U G)) n := by
  have := hU.bind (W := fun b _ => g b) (m := 0) fun b => const (g b)
  simpa using this

theorem and {U V : (∀ x, Y x) → Bool} {n m : ℕ} (hU : QueryComputable U n)
    (hV : QueryComputable V m) : QueryComputable (fun G => U G && V G) (n + m) :=
  hU.bind (W := fun b G => b && V G) fun b => hV.map (fun v => b && v)

/-- A conjunction over a list, each conjunct with at most `m` queries. -/
theorem listAll {γ : Type w} (p : (∀ x, Y x) → γ → Bool) {m : ℕ} :
    ∀ (l : List γ), (∀ a ∈ l, QueryComputable (fun G => p G a) m) →
      QueryComputable (fun G => l.all (p G)) (l.length * m)
  | [], _ => by simpa using const (Y := Y) true
  | a :: l, h => by
    have h₁ := h a List.mem_cons_self
    have h₂ := listAll p l fun b hb => h b (List.mem_cons_of_mem a hb)
    refine ((h₁.and h₂).congr fun G => ?_).mono ?_
    · simp [List.all_cons]
    · rw [List.length_cons, Nat.succ_mul]; omega

end QueryComputable

end QC

/-! ## Mapping the queries of an oracle computation -/

section MapQueries

variable {X X' : Type} {Y : X → Type} {Y' : X' → Type} {α : Type}

/-- Answer each query `x` of `c` by the query `φ x` of another oracle, reading
the answer back with `ψ x`. -/
def mapQueries (φ : X → X') (ψ : ∀ x, Y' (φ x) → Y x) : OracleComp Y α → OracleComp Y' α
  | .pure a => .pure a
  | .queryBind x k => .queryBind (φ x) fun y => mapQueries φ ψ (k (ψ x y))

theorem run_mapQueries (φ : X → X') (ψ : ∀ x, Y' (φ x) → Y x) (G : ∀ x', Y' x') :
    ∀ c : OracleComp Y α, (mapQueries φ ψ c).run G = c.run fun x => ψ x (G (φ x))
  | .pure _ => rfl
  | .queryBind x k => by
    simp only [mapQueries, run_queryBind]
    exact run_mapQueries φ ψ G _

theorem queryBound_mapQueries (φ : X → X') (ψ : ∀ x, Y' (φ x) → Y x) :
    ∀ (c : OracleComp Y α) (n : ℕ), c.QueryBound n → (mapQueries φ ψ c).QueryBound n
  | .pure _, _, _ => trivial
  | .queryBind _ _, 0, h => h.elim
  | .queryBind x _, n + 1, h => fun y => queryBound_mapQueries φ ψ _ n (h (ψ x y))

/-- A computation against a field-level oracle whose queries are all
translated into byte-level ones gives a byte-level `QueryComputable` bound. -/
theorem QueryComputable.of_mapQueries (φ : X → X') (ψ : ∀ x, Y' (φ x) → Y x)
    {c : OracleComp Y α} {n : ℕ} (hc : c.QueryBound n) {V : (∀ x', Y' x') → α}
    (hV : ∀ G, c.run (fun x => ψ x (G (φ x))) = V G) : QueryComputable V n :=
  ⟨mapQueries φ ψ c, queryBound_mapQueries φ ψ c n hc, fun G => by
    rw [run_mapQueries]; exact hV G⟩

end MapQueries

/-! ## The transcript -/

theorem byteArray_toList_loop_length (bs : ByteArray) (i : ℕ) (r : List UInt8) :
    (ByteArray.toList.loop bs i r).length = r.length + (bs.size - i) := by
  induction h : bs.size - i generalizing i r with
  | zero =>
    rw [ByteArray.toList.loop]
    have : ¬ i < bs.size := by omega
    simp [this]
  | succ k ih =>
    rw [ByteArray.toList.loop]
    have : i < bs.size := by omega
    simp only [this, ↓reduceIte]
    rw [ih (i + 1) _ (by omega)]
    simp only [List.length_cons]
    omega

theorem byteArray_toList_length (bs : ByteArray) : bs.toList.length = bs.size := by
  unfold ByteArray.toList
  simpa using byteArray_toList_loop_length bs 0 []

section Transcript

variable (sep : DomainSep)

/-- A function of the byte-level oracle with at most `n` queries. -/
abbrev BQC {α : Type} (V : (DomainSep.KeyedInput → Digest) → α) (n : ℕ) : Prop :=
  QueryComputable (Y := ByteAns) V n

/-- What `sampleByte` does with a fresh digest: the last byte is sampled, the
digest becomes the input buffer and the 31 other bytes the output buffer. -/
def afterHash (digest : ByteArray) : UInt8 × ChallengerState :=
  match digest.toList.reverse with
  | byte :: output => (byte, { input := digest, output := output })
  | [] => (0, { input := digest, output := [] })

theorem afterHash_output_length (d : Digest) : (afterHash d.toBytes).2.output.length = 31 := by
  have h : d.toBytes.toList.reverse.length = 32 := by
    rw [List.length_reverse, byteArray_toList_length, digest_toBytes_size]
  unfold afterHash
  split
  · next byte output heq => rw [heq] at h; simpa using h
  · next heq => rw [heq] at h; simp at h

theorem sampleByte_of_output_nil (G : DomainSep.KeyedInput → Digest) {s : ChallengerState}
    (hs : s.output = []) :
    ChallengerState.sampleByte (transcriptOf sep G) s =
      afterHash (G ((HashCall.transcript s.input).input sep)).toBytes := by
  unfold ChallengerState.sampleByte afterHash
  rw [hs]
  rfl

/-- Sampling `count ≤ 32` bytes hashes at most once, and not at all when the
output buffer holds them. -/
theorem qc_sampleBytes :
    ∀ (count : ℕ) (shift acc : UInt64) (s : ChallengerState), count ≤ 32 →
      BQC (fun G => ChallengerState.sampleBytes (transcriptOf sep G) count shift acc s)
        (if count ≤ s.output.length then 0 else 1)
  | 0, _, acc, s, _ => ((QueryComputable.const (acc, s)).congr fun _ => rfl).mono (Nat.zero_le _)
  | count + 1, shift, acc, s, hc => by
    rcases ho : s.output with _ | ⟨b, rest⟩
    · have hW : ∀ d : Digest, BQC (fun G => ChallengerState.sampleBytes (transcriptOf sep G) count
          (shift + 8) (acc ||| ((afterHash d.toBytes).1.toUInt64 <<< shift))
          (afterHash d.toBytes).2) 0 := fun d => by
        have := qc_sampleBytes count (shift + 8)
          (acc ||| ((afterHash d.toBytes).1.toUInt64 <<< shift)) (afterHash d.toBytes).2
          (by omega)
        rw [afterHash_output_length] at this
        simpa [show count ≤ 31 by omega] using this
      refine QueryComputable.bind' (QueryComputable.query (Y := ByteAns)
        ((HashCall.transcript s.input).input sep)) hW (fun G => ?_) (by simp)
      show _ = ChallengerState.sampleBytes _ (count + 1) shift acc s
      rw [ChallengerState.sampleBytes, sampleByte_of_output_nil sep G ho]
    · have h := qc_sampleBytes count (shift + 8) (acc ||| (b.toUInt64 <<< shift))
        { s with output := rest } (by omega)
      refine (h.congr fun G => ?_).mono ?_
      · rw [ChallengerState.sampleBytes]
        unfold ChallengerState.sampleByte
        rw [ho]
      · simp only [List.length_cons]
        split_ifs <;> omega

/-- Sampling a word hashes at most once. -/
theorem qc_sampleWord (s : ChallengerState) :
    BQC (fun G => ChallengerState.sampleWord (transcriptOf sep G) s) 1 :=
  (qc_sampleBytes sep 8 0 0 s (by omega)).mono (by split_ifs <;> omega)

/-- Rejection sampling with fuel `n` hashes at most `n` times. -/
theorem qc_sampleBaseWith :
    ∀ (n : ℕ) (s : ChallengerState),
      BQC (fun G => ChallengerState.sampleBaseWith (transcriptOf sep G) n s) n
  | 0, s => (QueryComputable.const none).congr fun _ => rfl
  | n + 1, s => by
    by_cases hs : s.exhausted = true
    · refine ((QueryComputable.const none).congr fun G => ?_).mono (Nat.zero_le _)
      rw [ChallengerState.sampleBaseWith]
      simp only [hs, ↓reduceIte]
    · refine QueryComputable.bind' (qc_sampleWord sep s) (m := n)
        (W := fun p G => match Goldilocks.ofCanonical? p.1 with
          | some a => some (a, p.2)
          | none => ChallengerState.sampleBaseWith (transcriptOf sep G) n p.2)
        (fun p => ?_) (fun G => ?_) (by omega)
      · rcases Goldilocks.ofCanonical? p.1 with _ | a
        · exact qc_sampleBaseWith n p.2
        · exact ((QueryComputable.const _).congr fun _ => rfl).mono (Nat.zero_le _)
      · rw [ChallengerState.sampleBaseWith]
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rfl

/-- The number of hashes of sampling one cubic-extension element, at most:
three base elements, each with fuel `rejectionFuel`. -/
def extSampleQueries : ℕ := 3 * ChallengerState.rejectionFuel

theorem qc_sampleBase (s : ChallengerState) :
    BQC (fun G => ChallengerState.sampleBase (transcriptOf sep G) s)
      ChallengerState.rejectionFuel :=
  qc_sampleBaseWith sep _ s

/-- Compose with a function of the oracle returning an option, failing at
`none`. -/
theorem QueryComputable.optBind {β γ : Type} {U : (DomainSep.KeyedInput → Digest) → Option β}
    {W : β → (DomainSep.KeyedInput → Digest) → Option γ} {n m : ℕ} (hU : BQC U n)
    (hW : ∀ b, BQC (W b) m) :
    BQC (fun G => match U G with
      | none => none
      | some b => W b G) (n + m) :=
  hU.bind (W := fun o G => match o with
    | none => none
    | some b => W b G) fun o => by
      rcases o with _ | b
      · exact ((QueryComputable.const none).congr fun _ => rfl).mono (Nat.zero_le _)
      · exact hW b

theorem qc_sampleExt3? (s : ChallengerState) :
    BQC (fun G => ChallengerState.sampleExt3? (transcriptOf sep G) s) extSampleQueries := by
  have h := QueryComputable.optBind (qc_sampleBase sep s) fun p =>
    QueryComputable.optBind (qc_sampleBase sep p.2) fun q =>
      QueryComputable.optBind (qc_sampleBase sep q.2) fun r =>
        QueryComputable.const (Y := ByteAns)
          (some ((⟨p.1, q.1, r.1⟩ : GoldilocksExt3), r.2))
  refine (h.congr fun G => ?_).mono (by unfold extSampleQueries; omega)
  unfold ChallengerState.sampleExt3?
  rcases ChallengerState.sampleBase (transcriptOf sep G) s with _ | ⟨c0, s1⟩
  · rfl
  · dsimp only
    rcases ChallengerState.sampleBase (transcriptOf sep G) s1 with _ | ⟨c1, s2⟩
    · rfl
    · dsimp only
      rcases ChallengerState.sampleBase (transcriptOf sep G) s2 with _ | ⟨c2, s3⟩
      · rfl
      · rfl

theorem qc_sampleExt (s : ChallengerState) :
    BQC (fun G => (challengerOf sep G).sampleExt s) extSampleQueries :=
  ((qc_sampleExt3? sep s).map fun o => match o with
    | some res => res
    | none => (0, { s with output := [], exhausted := true })).congr fun G => by
      show _ = ChallengerState.sampleExt3 _ s
      unfold ChallengerState.sampleExt3
      rcases ChallengerState.sampleExt3? (transcriptOf sep G) s with _ | _ <;> rfl

theorem qc_sampleBits (s : ChallengerState) (bits : ℕ) :
    BQC (fun G => (challengerOf sep G).sampleBits s bits) 1 :=
  ((qc_sampleWord sep s).map fun p => (p.1.toNat % 2 ^ bits, p.2)).congr fun _ => rfl

theorem qc_checkWitness (s : ChallengerState) (bits : ℕ) (w : Goldilocks) :
    BQC (fun G => (challengerOf sep G).checkWitness s bits w) 1 := by
  by_cases h₁ : s.exhausted = true
  · refine ((QueryComputable.const (false, s)).congr fun G => ?_).mono (Nat.zero_le _)
    simp [Challenger.checkWitness, challengerOf, challenger3With, h₁]
  · by_cases h₂ : bits = 0
    · refine ((QueryComputable.const (true, s)).congr fun G => ?_).mono (Nat.zero_le _)
      simp [Challenger.checkWitness, challengerOf, challenger3With, h₁, h₂]
    · refine ((qc_sampleBits sep (s.observe3 (.base w)) bits).map fun p =>
        ((!p.2.exhausted) && (p.1 == 0), p.2)).congr fun G => ?_
      have h₁' : s.exhausted = false := by simpa using h₁
      simp only [Challenger.checkWitness, challengerOf, challenger3With, h₁', h₂,
        Bool.not_false, ↓reduceIte]
      rfl

theorem qc_sampleIndices (bits : ℕ) :
    ∀ (count : ℕ) (s : ChallengerState),
      BQC (fun G => (challengerOf sep G).sampleIndices bits count s) count
  | 0, _ => (QueryComputable.const []).congr fun _ => rfl
  | count + 1, s =>
    QueryComputable.bind' (qc_sampleBits sep s bits)
      (W := fun p G => p.1 :: (challengerOf sep G).sampleIndices bits count p.2)
      (fun p => (qc_sampleIndices bits count p.2).map (List.cons p.1)) (fun _ => rfl)
      (by omega)

theorem qc_sampleExtMany :
    ∀ (k : ℕ) (s : ChallengerState),
      BQC (fun G => Fri.sampleExtMany (challengerOf sep G) k s) (k * extSampleQueries)
  | 0, _ => (QueryComputable.const ([], _)).congr fun _ => rfl
  | k + 1, s =>
    QueryComputable.bind' (qc_sampleExt sep s)
      (W := fun p G =>
        ((p.1 :: (Fri.sampleExtMany (challengerOf sep G) k p.2).1),
          (Fri.sampleExtMany (challengerOf sep G) k p.2).2))
      (fun p => (qc_sampleExtMany k p.2).map fun q => (p.1 :: q.1, q.2)) (fun _ => rfl)
      (by rw [Nat.succ_mul]; omega)

end Transcript

/-! ## The Merkle checks -/

section Merkle

variable (sep : DomainSep) {T : Type} (enc : Array T → Array Goldilocks)

/-- The field-level Merkle oracle whose queries are translated: a placeholder
for the absent challenge queries. -/
abbrev MAns (T : Type) := MerkleAnswer PUnit (fun _ => PUnit) T Digest

/-- The byte-level query of a Merkle query: the leaf of the encoded row, or the
node of two digests. -/
def merkleQuery : FSQuery PUnit (fun _ => PUnit) (HashQuery T Digest) → DomainSep.KeyedInput
  | .chal _ _ => (HashCall.transcript ByteArray.empty).input sep
  | .other (.rows xs) => (HashCall.leaf (enc xs)).input sep
  | .other (.node a b) => (HashCall.node a b).input sep

/-- The answer of a Merkle query read from the byte-level answer. -/
def merkleAnswer : ∀ x : FSQuery PUnit (fun _ => PUnit) (HashQuery T Digest),
    ByteAns (merkleQuery sep enc x) → MAns T x
  | .chal _ _, _ => PUnit.unit
  | .other (.rows _), d => d
  | .other (.node _ _), d => d

/-- The hasher of rows encoded by `enc`, with keyed BLAKE3 answered by `G`. -/
def hasherFrom (G : DomainSep.KeyedInput → Digest) : MerkleHasher T Digest where
  hashRows xs := G ((HashCall.leaf (enc xs)).input sep)
  compress a b := G ((HashCall.node a b).input sep)

theorem hasherOf_merkleAnswer (G : DomainSep.KeyedInput → Digest) :
    hasherOf (fun x => merkleAnswer sep enc x (G (merkleQuery sep enc x))) =
      hasherFrom sep enc G := rfl

theorem baseHasherOf_eq (G : DomainSep.KeyedInput → Digest) :
    baseHasherOf sep G = hasherFrom sep id G := rfl

theorem ext3HasherOf_eq (G : DomainSep.KeyedInput → Digest) :
    ext3HasherOf sep G = hasherFrom sep flatten3 G := rfl

theorem qc_restorePaths (dims : Array Dimensions) (indices : Array ℕ)
    (rows : Array (Array (Array T))) (proof : PrunedPaths Digest) :
    BQC (fun G => restorePaths (hasherFrom sep enc G) dims indices rows proof)
      (indices.size * (3 * Merkle.maxLogHeight dims.toList + 1)) :=
  QueryComputable.of_mapQueries (merkleQuery sep enc) (merkleAnswer sep enc)
    (Exec.Stark.queryBound_restorePathsM dims indices rows proof) fun G => by
      rw [Exec.Stark.run_restorePathsM, hasherOf_merkleAnswer]

theorem qc_verifyOpenings (root : Digest) (dims : Array Dimensions) (indices : Array ℕ)
    (rows : Array (Array (Array T))) (paths : Array (List Digest)) :
    BQC (fun G => Merkle.verifyOpenings (hasherFrom sep enc G) root dims indices rows paths)
      (indices.size * (3 * Merkle.maxLogHeight dims.toList + 1)) :=
  QueryComputable.of_mapQueries (merkleQuery sep enc) (merkleAnswer sep enc)
    (queryBound_verifyOpeningsM root dims indices rows paths) fun G => by
      rw [run_verifyOpeningsM, hasherOf_merkleAnswer]

/-- The pruned commitment scheme restores the paths and checks them: twice the
hashes of one check. -/
theorem qc_prunedVerify (root : Digest) (dims : Array Dimensions) (indices : Array ℕ)
    (rows : Array (Array (Array T))) (proof : PrunedPaths Digest) :
    BQC (fun G => (prunedMmcs (hasherFrom sep enc G)).verifyMultiBatch root dims indices rows proof)
      (2 * (indices.size * (3 * Merkle.maxLogHeight dims.toList + 1))) :=
  QueryComputable.bind' (qc_restorePaths sep enc dims indices rows proof)
    (m := indices.size * (3 * Merkle.maxLogHeight dims.toList + 1))
    (W := fun o G => match o with
      | some paths => Merkle.verifyOpenings (hasherFrom sep enc G) root dims indices rows paths
      | none => false)
    (fun o => by
      rcases o with _ | paths
      · exact ((QueryComputable.const false).congr fun _ => rfl).mono (Nat.zero_le _)
      · exact qc_verifyOpenings sep enc root dims indices rows paths)
    (fun G => by
      rcases h : restorePaths (hasherFrom sep enc G) dims indices rows proof with _ | p <;>
        simp [prunedMmcs, h])
    (by omega)

theorem maxLogHeight_singleton (d : Dimensions) : Merkle.maxLogHeight [d] = d.logHeight := by
  simp [Merkle.maxLogHeight]

end Merkle

/-! ## The FRI transcript -/

section FriTranscript

variable (sep : DomainSep)

theorem qc_commitPhase (bits : ℕ) (commits : Array Digest) (wits : Array Goldilocks) :
    ∀ (rounds : ℕ) (s : ChallengerState),
      BQC (fun G => Fri.commitPhase (challengerOf sep G) bits commits wits rounds s)
        (rounds * (1 + extSampleQueries))
  | 0, s => ((QueryComputable.const (#[], true, s)).congr fun _ => rfl).mono (by simp)
  | i + 1, s =>
    QueryComputable.bind' (qc_commitPhase bits commits wits i s) (m := 1 + extSampleQueries)
      (W := fun prev G =>
        let pow := (challengerOf sep G).checkWitness
          (prev.2.2.observe3 (.digest (commits.getD i default))) bits (wits.getD i 0)
        let beta := (challengerOf sep G).sampleExt pow.2
        (prev.1.push beta.1, prev.2.1 && pow.1, beta.2))
      (fun prev => QueryComputable.bind'
        (qc_checkWitness sep (prev.2.2.observe3 (.digest (commits.getD i default))) bits
          (wits.getD i 0))
        (W := fun pow G =>
          let beta := (challengerOf sep G).sampleExt pow.2
          (prev.1.push beta.1, prev.2.1 && pow.1, beta.2))
        (fun pow => (qc_sampleExt sep pow.2).map fun beta =>
          (prev.1.push beta.1, prev.2.1 && pow.1, beta.2))
        (fun _ => rfl) le_rfl)
      (fun _ => rfl) (by rw [Nat.succ_mul])

theorem qc_tensorScheduleSample (s : ChallengerState) (mw mo : ℕ) :
    BQC (fun G => Fri.TensorSchedule.sample (challengerOf sep G) s mw mo)
      ((Fri.tensorNumChallenges mw + Fri.tensorNumChallenges mo) * extSampleQueries) :=
  QueryComputable.bind' (qc_sampleExtMany sep (Fri.tensorNumChallenges mw) s)
    (m := Fri.tensorNumChallenges mo * extSampleQueries)
    (W := fun p G =>
      let q := Fri.sampleExtMany (challengerOf sep G) (Fri.tensorNumChallenges mo) p.2
      (({ colChallenges := p.1.toArray
          openChallenges := q.1.toArray
          colWeights := Fri.tensorWeights p.1.toArray mw
          openWeights := Fri.tensorWeights q.1.toArray mo } : Fri.TensorSchedule GoldilocksExt3),
        q.2))
    (fun p => (qc_sampleExtMany sep _ p.2).map fun q =>
      (({ colChallenges := p.1.toArray
          openChallenges := q.1.toArray
          colWeights := Fri.tensorWeights p.1.toArray mw
          openWeights := Fri.tensorWeights q.1.toArray mo } : Fri.TensorSchedule GoldilocksExt3),
        q.2))
    (fun _ => rfl) (by rw [Nat.add_mul])

variable {InputProof CommitProof : Type} {σ : Type}

/-- The tensor-batched FRI transcript after the batching challenges, with
`rounds` folding rounds and the final message `finalMsg`. -/
def tailAfterSchedule (chal : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (params : FriParams) (shape : ClaimShape)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) (rounds : ℕ)
    (finalMsg : List (Observation Goldilocks GoldilocksExt3 Digest))
    (sched : TensorSchedule GoldilocksExt3 × σ) : TensorChallenges GoldilocksExt3 :=
  let commit := commitPhase chal params.commitPowBits proof.commitPhaseCommits
    proof.commitPowWitnesses rounds sched.2
  let pow := chal.checkWitness (chal.observeAll commit.2.2 finalMsg) params.queryPowBits
    proof.queryPowWitness
  { schedule := sched.1
    betas := commit.1
    powOk := commit.2.1 && pow.1
    indices := (chal.sampleIndices (logMaxHeight params.logBlowup shape) params.numQueries
      pow.2).toArray }

theorem transcriptTailTensor_eq (chal : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (s : σ) (params : FriParams) (shape : ClaimShape)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    transcriptTailTensor chal s params shape proof =
      tailAfterSchedule chal params shape proof (numRounds params shape)
        (finalMessage (numRounds params shape) proof.finalPoly)
        (TensorSchedule.sample chal s (maxWidth shape)
          (maxOpeningsPerHeight params.logBlowup shape)) := rfl

theorem transcriptTailTensorMulti_eq
    (chal : Challenger σ Goldilocks GoldilocksExt3 Digest)
    (s : σ) (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    transcriptTailTensorMulti chal s params shape arities proof =
      tailAfterSchedule chal params shape proof arities.length
        (finalMessageMulti arities proof.finalPoly)
        (TensorSchedule.sample chal s (maxWidth shape)
          (maxOpeningsPerHeight params.logBlowup shape)) := rfl

theorem qc_tailAfterSchedule (params : FriParams) (shape : ClaimShape)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) (rounds : ℕ)
    (finalMsg : List (Observation Goldilocks GoldilocksExt3 Digest))
    (sched : TensorSchedule GoldilocksExt3 × ChallengerState) :
    BQC (fun G => tailAfterSchedule (challengerOf sep G) params shape proof rounds finalMsg sched)
      (rounds * (1 + extSampleQueries) + 1 + params.numQueries) := by
  refine QueryComputable.bind'
    (qc_commitPhase sep params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
      rounds sched.2)
    (W := fun commit G =>
      let pow := (challengerOf sep G).checkWitness
        ((challengerOf sep G).observeAll commit.2.2 finalMsg) params.queryPowBits
        proof.queryPowWitness
      ({ schedule := sched.1
         betas := commit.1
         powOk := commit.2.1 && pow.1
         indices := ((challengerOf sep G).sampleIndices (logMaxHeight params.logBlowup shape)
           params.numQueries pow.2).toArray } : TensorChallenges GoldilocksExt3))
    (fun commit => ?_) (fun _ => rfl) (m := 1 + params.numQueries) (by omega)
  refine QueryComputable.bind'
    (qc_checkWitness sep (finalMsg.foldl ChallengerState.observe3 commit.2.2)
      params.queryPowBits proof.queryPowWitness)
    (W := fun pow G =>
      ({ schedule := sched.1
         betas := commit.1
         powOk := commit.2.1 && pow.1
         indices := ((challengerOf sep G).sampleIndices (logMaxHeight params.logBlowup shape)
           params.numQueries pow.2).toArray } : TensorChallenges GoldilocksExt3))
    (fun pow => ?_) (fun _ => rfl) (m := params.numQueries) le_rfl
  exact (qc_sampleIndices sep (logMaxHeight params.logBlowup shape) params.numQueries
    pow.2).map fun idx =>
      ({ schedule := sched.1
         betas := commit.1
         powOk := commit.2.1 && pow.1
         indices := idx.toArray } : TensorChallenges GoldilocksExt3)

/-- The hashes of the tensor-batched FRI transcript from the batching
challenges on: the batching challenges, one witness check and one folding
challenge per round, the query witness check and one word per query index. -/
def tailQueries (k rounds numQueries : ℕ) : ℕ :=
  k * extSampleQueries + (rounds * (1 + extSampleQueries) + 1 + numQueries)

theorem qc_transcriptTailTensor (s : ChallengerState) (params : FriParams) (shape : ClaimShape)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    BQC (fun G => transcriptTailTensor (challengerOf sep G) s params shape proof)
      (tailQueries (tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
        (numRounds params shape) params.numQueries) :=
  QueryComputable.bind' (qc_tensorScheduleSample sep s _ _)
    (W := fun sched G => tailAfterSchedule (challengerOf sep G) params shape proof
      (numRounds params shape) (finalMessage (numRounds params shape) proof.finalPoly) sched)
    (fun sched => qc_tailAfterSchedule sep params shape proof _ _ sched)
    (fun _ => rfl) le_rfl

theorem qc_transcriptTailTensorMulti (s : ChallengerState) (params : FriParams)
    (shape : ClaimShape) (arities : List ℕ)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    BQC (fun G => transcriptTailTensorMulti (challengerOf sep G) s params shape arities proof)
      (tailQueries (tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
        arities.length params.numQueries) :=
  QueryComputable.bind' (qc_tensorScheduleSample sep s _ _)
    (W := fun sched G => tailAfterSchedule (challengerOf sep G) params shape proof
      arities.length (finalMessageMulti arities proof.finalPoly) sched)
    (fun sched => qc_tailAfterSchedule sep params shape proof _ _ sched)
    (fun _ => rfl) le_rfl

end FriTranscript

/-! ## The FRI verifier -/

section FriVerifier

variable (sep : DomainSep)

theorem QueryComputable.and4 {U W : (DomainSep.KeyedInput → Digest) → Bool} {n m : ℕ} (a d : Bool)
    (hU : BQC U n) (hW : BQC W m) : BQC (fun G => a && U G && d && W G) (n + m) :=
  (((((QueryComputable.const a).and hU).and (QueryComputable.const d)).and hW)).mono
    (by omega)

/-- `Fri.inputChecks` with the check of one batch given as a function `V`. -/
def inputChecksWith
    (V : Digest → Array Dimensions → Array ℕ → Array (Array (Array Goldilocks)) →
      PrunedPaths Digest → Bool)
    (params : FriParams) (shape : ClaimShape) (commitments : Array Digest)
    (inputOpenings : Array (BatchOpening Goldilocks (PrunedPaths Digest))) (indices : Array ℕ) :
    Bool :=
  (List.range shape.length).all fun b =>
    match commitments[b]?, inputOpenings[b]? with
    | some root, some opening =>
      V root (batchDims params.logBlowup (shape.getD b []))
        (Array.ofFn (n := params.numQueries) fun t =>
          indices.getD t.val 0 >>> (logMaxHeight params.logBlowup shape -
            Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD b [])).toList))
        opening.openedValues opening.openingProof
    | _, _ => false

theorem inputChecks_eq (H : MerkleHasher Goldilocks Digest) (params : FriParams)
    (shape : ClaimShape) (commitments : Array Digest)
    (inputOpenings : Array (BatchOpening Goldilocks (PrunedPaths Digest))) (indices : Array ℕ) :
    inputChecks (prunedMmcs H) params shape commitments inputOpenings indices =
      inputChecksWith (prunedMmcs H).verifyMultiBatch params shape commitments inputOpenings
        indices := by
  unfold inputChecks inputChecksWith
  dsimp only
  congr 1
  funext b
  rcases commitments[b]? with _ | root
  · rfl
  by_cases hb : b < inputOpenings.size
  · rw [Array.getElem?_eq_getElem hb]; erw [Array.getElem?_eq_getElem hb]
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hb)]
    erw [Array.getElem?_eq_none (Nat.le_of_not_lt hb)]

/-- `Fri.commitChecks` with the check of one round given as a function `V`. -/
def commitChecksWith
    (V : Digest → Array Dimensions → Array ℕ → Array (Array (Array GoldilocksExt3)) →
      PrunedPaths Digest → Bool)
    (numQueries n rounds : ℕ) (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (GoldilocksExt3 × GoldilocksExt3))) : Bool :=
  (List.range rounds).all fun i =>
    match commits[i]?, openings[i]? with
    | some root, some opening =>
      V root #[⟨2, n - i - 1⟩]
        (Array.ofFn (n := numQueries) fun t => indices.getD t.val 0 >>> (i + 1))
        (Array.ofFn (n := numQueries) fun t =>
          #[#[((rows.getD t.val []).getD i (0, 0)).1, ((rows.getD t.val []).getD i (0, 0)).2]])
        opening.openingProof
    | _, _ => false

theorem commitChecks_eq (H : MerkleHasher GoldilocksExt3 Digest) (numQueries n rounds : ℕ)
    (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (GoldilocksExt3 × GoldilocksExt3))) :
    commitChecks (prunedMmcs H) numQueries n rounds commits openings indices rows =
      commitChecksWith (prunedMmcs H).verifyMultiBatch numQueries n rounds commits openings
        indices rows := by
  unfold commitChecks commitChecksWith
  congr 1
  funext i
  rcases commits[i]? with _ | root
  · rfl
  by_cases hi : i < openings.size
  · rw [Array.getElem?_eq_getElem hi]; erw [Array.getElem?_eq_getElem hi]
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
    erw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)]

/-- `Fri.commitChecksMulti` with the check of one round given as a function `V`. -/
def commitChecksMultiWith
    (V : Digest → Array Dimensions → Array ℕ → Array (Array (Array GoldilocksExt3)) →
      PrunedPaths Digest → Bool)
    (numQueries n : ℕ) (arities : List ℕ) (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (Array GoldilocksExt3))) : Bool :=
  (List.range arities.length).all fun i =>
    match commits[i]?, openings[i]? with
    | some root, some opening =>
      V root #[⟨2 ^ arities.getD i 1, n - cumLogArity arities (i + 1)⟩]
        (Array.ofFn (n := numQueries) fun t => indices.getD t.val 0 >>> cumLogArity arities (i + 1))
        (Array.ofFn (n := numQueries) fun t => #[(rows.getD t.val []).getD i #[]])
        opening.openingProof
    | _, _ => false

theorem commitChecksMulti_eq (H : MerkleHasher GoldilocksExt3 Digest) (numQueries n : ℕ)
    (arities : List ℕ) (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (Array GoldilocksExt3))) :
    commitChecksMulti (prunedMmcs H) numQueries n arities commits openings indices rows =
      commitChecksMultiWith (prunedMmcs H).verifyMultiBatch numQueries n arities commits openings
        indices rows := by
  unfold commitChecksMulti commitChecksMultiWith
  dsimp only
  congr 1
  funext i
  rcases commits[i]? with _ | root
  · rfl
  by_cases hi : i < openings.size
  · rw [Array.getElem?_eq_getElem hi]; erw [Array.getElem?_eq_getElem hi]
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
    erw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)]

theorem maxLogHeight_toList_singleton (d : Dimensions) :
    Merkle.maxLogHeight (#[d] : Array Dimensions).toList = d.logHeight :=
  maxLogHeight_singleton d

/-- The commitment checks of the input batches hash at most twice the hashes of
one Merkle check per batch. -/
theorem qc_inputChecks (params : FriParams) (shape : ClaimShape) (commitments : Array Digest)
    (inputOpenings : Array (BatchOpening Goldilocks (PrunedPaths Digest))) (indices : Array ℕ) :
    BQC (fun G => inputChecks (prunedMmcs (baseHasherOf sep G)) params shape commitments
        inputOpenings indices)
      (shape.length * (2 * (params.numQueries * (3 * logMaxHeight params.logBlowup shape + 1)))) := by
  refine QueryComputable.congr ?_ fun G => (inputChecks_eq _ params shape commitments
    inputOpenings indices).symm
  unfold inputChecksWith
  refine (QueryComputable.listAll (Y := ByteAns) (m := 2 * (params.numQueries *
      (3 * logMaxHeight params.logBlowup shape + 1))) _ (List.range shape.length)
    (fun b _ => ?_)).mono (by rw [List.length_range])
  rcases commitments[b]? with _ | root
  · exact (QueryComputable.const false).mono (Nat.zero_le _)
  rcases inputOpenings[b]? with _ | opening
  · exact (QueryComputable.const false).mono (Nat.zero_le _)
  refine (qc_prunedVerify sep id root _ _ opening.openedValues opening.openingProof).mono ?_
  rw [Array.size_ofFn]
  have := Exec.maxLogHeight_batchDims_le (lb := params.logBlowup) (shape := shape) b
  gcongr

/-- The commitment checks of the folding rounds of arity two. -/
theorem qc_commitChecks (numQueries n rounds : ℕ) (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (GoldilocksExt3 × GoldilocksExt3))) :
    BQC (fun G => commitChecks (prunedMmcs (ext3HasherOf sep G)) numQueries n rounds commits
        openings indices rows)
      (rounds * (2 * (numQueries * (3 * n + 1)))) := by
  refine QueryComputable.congr ?_ fun G => (commitChecks_eq _ numQueries n rounds commits
    openings indices rows).symm
  unfold commitChecksWith
  refine (QueryComputable.listAll (Y := ByteAns) (m := 2 * (numQueries * (3 * n + 1))) _
    (List.range rounds) (fun i _ => ?_)).mono (by rw [List.length_range])
  rcases commits[i]? with _ | root
  · exact (QueryComputable.const false).mono (Nat.zero_le _)
  rcases openings[i]? with _ | opening
  · exact (QueryComputable.const false).mono (Nat.zero_le _)
  refine (qc_prunedVerify sep flatten3 root _ _ _ opening.openingProof).mono ?_
  rw [Array.size_ofFn, maxLogHeight_toList_singleton]
  gcongr
  dsimp only
  omega

/-- The commitment checks of the folding rounds of arbitrary arity. -/
theorem qc_commitChecksMulti (numQueries n : ℕ) (arities : List ℕ) (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (Array GoldilocksExt3))) :
    BQC (fun G => commitChecksMulti (prunedMmcs (ext3HasherOf sep G)) numQueries n arities commits
        openings indices rows)
      (arities.length * (2 * (numQueries * (3 * n + 1)))) := by
  refine QueryComputable.congr ?_ fun G => (commitChecksMulti_eq _ numQueries n arities commits
    openings indices rows).symm
  unfold commitChecksMultiWith
  refine (QueryComputable.listAll (Y := ByteAns) (m := 2 * (numQueries * (3 * n + 1))) _
    (List.range arities.length) (fun i _ => ?_)).mono (by rw [List.length_range])
  rcases commits[i]? with _ | root
  · exact (QueryComputable.const false).mono (Nat.zero_le _)
  rcases openings[i]? with _ | opening
  · exact (QueryComputable.const false).mono (Nat.zero_le _)
  refine (qc_prunedVerify sep flatten3 root _ _ _ opening.openingProof).mono ?_
  rw [Array.size_ofFn, maxLogHeight_toList_singleton]
  gcongr
  dsimp only
  omega

/-- The Merkle hashes of one FRI opening proof: input batches and folding
rounds, each checked with the pruned scheme. -/
def merkleQueries (batches rounds numQueries n : ℕ) : ℕ :=
  (batches + rounds) * (2 * (numQueries * (3 * n + 1)))

theorem qc_verifyWithTensor (params : FriParams) (shape : ClaimShape) (commitments : Array Digest)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (ch : TensorChallenges GoldilocksExt3) :
    BQC (fun G => verifyWithTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) params shape commitments points values proof ch)
      (merkleQueries shape.length (numRounds params shape) params.numQueries
        (logMaxHeight params.logBlowup shape)) := by
  unfold verifyWithTensor
  dsimp only
  have h2 := qc_commitChecks sep params.numQueries
    (logMaxHeight params.logBlowup shape) (numRounds params shape) proof.commitPhaseCommits
    proof.commitPhaseOpenings ch.indices
    ((Array.ofFn (n := params.numQueries) fun t =>
      checkQueryTensor (F := Goldilocks) params shape
        (fun j => (Array.ofFn (n := numRounds params shape + 1) fun j =>
          levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape) j.val).getD
            j []) points values proof ch t.val (ch.indices.getD t.val 0)).map (·.rows))
  have h1 := qc_inputChecks sep params shape commitments proof.inputOpenings ch.indices
  have := QueryComputable.and4 (ch.powOk && ch.indices.size == params.numQueries
    && (List.range params.numQueries).all (fun t => decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape)))
    ((Array.ofFn (n := params.numQueries) fun t =>
      checkQueryTensor (F := Goldilocks) params shape
        (fun j => (Array.ofFn (n := numRounds params shape + 1) fun j =>
          levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape) j.val).getD
            j []) points values proof ch t.val (ch.indices.getD t.val 0)).all (·.ok)) h1 h2
  refine (this.congr fun G => ?_).mono ?_
  · rfl
  · unfold merkleQueries; rw [Nat.add_mul]

theorem qc_verifyWithTensorMulti (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (ch : TensorChallenges GoldilocksExt3) :
    BQC (fun G => verifyWithTensorMulti (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) params shape arities commitments points values proof ch)
      (merkleQueries shape.length arities.length params.numQueries
        (logMaxHeight params.logBlowup shape)) := by
  have h2 := qc_commitChecksMulti sep params.numQueries
    (logMaxHeight params.logBlowup shape) arities proof.commitPhaseCommits
    proof.commitPhaseOpenings ch.indices
    ((Array.ofFn (n := params.numQueries) fun t =>
      checkQueryTensorMulti (F := Goldilocks) params shape arities
        (fun r => (Array.ofFn (n := arities.length + 1) fun r =>
          levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape)
            (cumLogArity arities r.val)).getD r []) points values proof ch t.val
        (ch.indices.getD t.val 0)).map (·.rows))
  have h1 := qc_inputChecks sep params shape commitments proof.inputOpenings ch.indices
  have := QueryComputable.and4 (ch.powOk && ch.indices.size == params.numQueries
    && (List.range params.numQueries).all
      (fun t => decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape)))
    ((Array.ofFn (n := params.numQueries) fun t =>
      checkQueryTensorMulti (F := Goldilocks) params shape arities
        (fun r => (Array.ofFn (n := arities.length + 1) fun r =>
          levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape)
            (cumLogArity arities r.val)).getD r []) points values proof ch t.val
        (ch.indices.getD t.val 0)).all (·.ok)) h1 h2
  refine (this.congr fun G => ?_).mono ?_
  · rfl
  · unfold merkleQueries; rw [Nat.add_mul]

end FriVerifier

/-! ## The FRI verifier inside a STARK shard -/

section FriFrom

variable (sep : DomainSep)

/-- The hashes of one FRI opening proof within the limits the STARK verifier
checks: at most 32 batching challenges, at most 32 folding rounds, at most
four committed batches and trees of height at most 32. -/
def friByteQueries (numQueries : ℕ) : ℕ :=
  tailQueries 32 32 numQueries + merkleQueries 4 32 numQueries 32

theorem length_le_sum_of_one_le : ∀ (l : List ℕ), (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum
  | [], _ => le_rfl
  | a :: l, h => by
    have := length_le_sum_of_one_le l fun b hb => h b (List.mem_cons_of_mem a hb)
    have := h a List.mem_cons_self
    simp only [List.length_cons, List.sum_cons]
    omega

theorem logMaxHeight_le_of_shapeOk {InputProof CommitProof : Type} {params : FriParams}
    {shape : ClaimShape} {commitments : Array Digest} {points values : Array GoldilocksExt3}
    {proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof}
    (h : shapeOk (F := Goldilocks) params shape commitments points values proof = true) :
    logMaxHeight params.logBlowup shape ≤ 32 := by
  simp only [shapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.2

theorem logMaxHeight_le_of_shapeOkMultiArity {InputProof CommitProof : Type} {arities : List ℕ}
    {params : FriParams} {shape : ClaimShape} {commitments : Array Digest}
    {points values : Array GoldilocksExt3}
    {proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof}
    (h : shapeOkMultiArity (F := Goldilocks) arities params shape commitments points values proof =
      true) :
    logMaxHeight params.logBlowup shape ≤ 32 ∧ arities.length ≤ logMaxHeight params.logBlowup shape := by
  simp only [shapeOkMultiArity, Bool.and_eq_true, decide_eq_true_eq] at h
  have h5 : logMaxHeight params.logBlowup shape ≤ 32 := h.1.1.1.1.1.1.1.1.1.1.1.2
  have h6 := h.1.1.1.1.1.1.1.1.1.1.2
  simp only [scheduleValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h6
  have := length_le_sum_of_one_le arities fun a ha => (h6.1.1 a ha).1
  exact ⟨h5, by omega⟩

theorem bound_le_friByteQueries {k r len n q : ℕ} (hk : k ≤ 32) (hr : r ≤ 32) (hlen : len ≤ 4)
    (hn : n ≤ 32) : tailQueries k r q + merkleQueries len r q n ≤ friByteQueries q := by
  unfold friByteQueries tailQueries merkleQueries
  gcongr

theorem qc_verifyFromTensor (s : ChallengerState) (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hk : tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32)
    (hlen : shape.length ≤ 4) :
    BQC (fun G => verifyFromTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) s params shape commitments points
        values proof)
      (friByteQueries params.numQueries) := by
  by_cases hs : shapeOk (F := Goldilocks) params shape commitments points values proof = true
  · have hn := logMaxHeight_le_of_shapeOk hs
    refine QueryComputable.bind' (qc_transcriptTailTensor sep
      ((values.toList.map Observation.ext).foldl ChallengerState.observe3 s) params shape proof)
      (W := fun ch G => shapeOk (F := Goldilocks) params shape commitments points values proof &&
        verifyWithTensor (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
          params shape commitments points values proof ch)
      (fun ch => (qc_verifyWithTensor sep params shape commitments points values proof ch).map
        fun b => shapeOk (F := Goldilocks) params shape commitments points values proof && b)
      (fun _ => rfl) ?_
    exact bound_le_friByteQueries hk ((Nat.sub_le _ _).trans hn) hlen hn
  · have hs' : shapeOk (F := Goldilocks) params shape commitments points values proof = false := by
      simpa using hs
    refine ((QueryComputable.const false).congr fun G => ?_).mono (Nat.zero_le _)
    show false = (shapeOk (F := Goldilocks) params shape commitments points values proof && _)
    rw [hs', Bool.false_and]

theorem qc_verifyFromTensorMultiArity (s : ChallengerState) (params : FriParams)
    (shape : ClaimShape) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hk : tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32)
    (hlen : shape.length ≤ 4) :
    BQC (fun G => verifyFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) s params shape commitments points
        values proof)
      (friByteQueries params.numQueries) := by
  by_cases hs : shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
      commitments points values proof = true
  · obtain ⟨hn, hr⟩ := logMaxHeight_le_of_shapeOkMultiArity hs
    refine QueryComputable.bind' (qc_transcriptTailTensorMulti sep
      ((values.toList.map Observation.ext).foldl ChallengerState.observe3 s) params shape
      (scheduleOfShape params shape) proof)
      (W := fun ch G => shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params
        shape commitments points values proof &&
        verifyWithTensorMulti (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
          params shape (scheduleOfShape params shape) commitments points values proof ch)
      (fun ch => (qc_verifyWithTensorMulti sep params shape (scheduleOfShape params shape)
        commitments points values proof ch).map fun b =>
          shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
            commitments points values proof && b)
      (fun _ => rfl) ?_
    exact bound_le_friByteQueries hk (hr.trans hn) hlen hn
  · have hs' : shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
        commitments points values proof = false := by
      simpa using hs
    refine ((QueryComputable.const false).congr fun G => ?_).mono (Nat.zero_le _)
    show false = (shapeOkMultiArity (F := Goldilocks) (scheduleOfShape params shape) params shape
      commitments points values proof && _)
    rw [hs', Bool.false_and]

end FriFrom

/-! ## The STARK verifier -/

section Stark

variable (sep : DomainSep)

open CertiFri.Stark

/-- The proofs of the byte-level verifier: pruned Merkle proofs for both
commitment schemes. -/
abbrev PProof := Proof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)

/-- The batches of the byte-level verifier. -/
abbrev PBatch :=
  BatchProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)

/-- The hashes of one shard, at most: the constraint challenge and the
out-of-domain point, then the opening proof. -/
def byteShardQueries (numQueries : ℕ) : ℕ :=
  2 * extSampleQueries + friByteQueries numQueries

/-- The hashes of a batch of at most `S` shards, at most: the two lookup
challenges, then every shard. -/
def byteBatchQueries (numQueries S : ℕ) : ℕ :=
  2 * extSampleQueries + S * byteShardQueries numQueries

theorem byteShardQueries_eq (q : ℕ) : byteShardQueries q = 50721 + 6985 * q := by
  simp only [byteShardQueries, friByteQueries, tailQueries, merkleQueries, extSampleQueries,
    ChallengerState.rejectionFuel]
  ring

theorem byteBatchQueries_eq (q S : ℕ) :
    byteBatchQueries q S = 1536 + S * (50721 + 6985 * q) := by
  rw [byteBatchQueries, byteShardQueries_eq]
  simp only [extSampleQueries, ChallengerState.rejectionFuel]

theorem qc_lookupChallenges (s : ChallengerState) :
    BQC (fun G => lookupChallenges (challengerOf sep G) s) (2 * extSampleQueries) :=
  QueryComputable.bind' (qc_sampleExt sep s) (m := extSampleQueries)
    (W := fun beta G =>
      let gamma := (challengerOf sep G).sampleExt (beta.2.observe3 (.ext beta.1))
      (beta.1, gamma.1, gamma.2.observe3 (.ext gamma.1)))
    (fun beta => (qc_sampleExt sep (beta.2.observe3 (.ext beta.1))).map fun gamma =>
      (beta.1, gamma.1, gamma.2.observe3 (.ext gamma.1)))
    (fun _ => rfl) (by omega)

theorem qc_mainChallenges (s : ChallengerState) (proof : PProof) :
    BQC (fun G => mainChallenges (challengerOf sep G) s proof) (2 * extSampleQueries) :=
  QueryComputable.bind'
    (qc_sampleExt sep ((secondMessage (F := Goldilocks) proof).foldl ChallengerState.observe3 s))
    (m := extSampleQueries)
    (W := fun alpha G =>
      let zeta := (challengerOf sep G).sampleExt (alpha.2.observe3 (.digest proof.quotientCommit))
      ({ alpha := alpha.1, zeta := zeta.1, state := zeta.2 } :
        Challenges ChallengerState GoldilocksExt3))
    (fun alpha => (qc_sampleExt sep (alpha.2.observe3 (.digest proof.quotientCommit))).map
      fun zeta => ({ alpha := alpha.1, zeta := zeta.1, state := zeta.2 } :
        Challenges ChallengerState GoldilocksExt3))
    (fun _ => rfl) (by omega)

theorem size_openingClaims (sys : System Goldilocks Digest) (proof : PProof)
    (zeta : GoldilocksExt3) : (openingClaims sys proof zeta).size ≤ 4 := by
  unfold openingClaims
  split <;> simp

theorem length_claimShape_openingClaims (sys : System Goldilocks Digest) (proof : PProof)
    (zeta : GoldilocksExt3) : (claimShape (openingClaims sys proof zeta)).length ≤ 4 := by
  unfold claimShape
  rw [List.length_map, Array.length_toList]
  exact size_openingClaims sys proof zeta

theorem tensor_le_of_tensorCapOk {params : FriParams} {shape : ClaimShape}
    (h : tensorCapOk params shape = true) :
    tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32 := by
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at h
  exact of_decide_eq_true h.2

theorem qc_checkAfterChallengesTensor (sys : System Goldilocks Digest) (proof : PProof)
    (s : ChallengerState) (beta gamma acc : GoldilocksExt3) :
    BQC (fun G => checkAfterChallengesTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys proof s beta gamma acc)
      (byteShardQueries sys.fri.numQueries) := by
  refine QueryComputable.bind' (qc_mainChallenges sep s proof)
    (m := friByteQueries sys.fri.numQueries)
    (W := fun ch G =>
      (zetaOk proof ch.zeta && tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta)))
        && verifyClaimsFromTensor (prunedMmcs (baseHasherOf sep G))
          (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) ch.state sys.fri
          (openingClaims sys proof ch.zeta) proof.openingProof
        && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta)
    (fun ch => ?_) (fun G => by unfold checkAfterChallengesTensor; rfl) le_rfl
  by_cases hz : (zetaOk proof ch.zeta &&
      tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta))) = true
  · have hk := tensor_le_of_tensorCapOk (Bool.and_eq_true_iff.mp hz).2
    have hv := (qc_verifyFromTensor sep ch.state sys.fri
      (claimShape (openingClaims sys proof ch.zeta))
      ((openingClaims sys proof ch.zeta).map (·.commitment))
      (claimPoints (openingClaims sys proof ch.zeta))
      (claimValues (openingClaims sys proof ch.zeta)) proof.openingProof hk
      (length_claimShape_openingClaims sys proof ch.zeta)).map fun v =>
        (zetaOk proof ch.zeta &&
          tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta)))
        && (widthsUniform (openingClaims sys proof ch.zeta) && v)
        && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta
    exact hv.congr fun _ => rfl
  · have hz' : (zetaOk proof ch.zeta &&
        tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta))) = false := by
      simpa using hz
    refine ((QueryComputable.const false).congr fun G => ?_).mono (Nat.zero_le _)
    rw [hz', Bool.false_and, Bool.false_and]

theorem qc_shardOkTensor (sys : System Goldilocks Digest) (s : ChallengerState)
    (beta gamma : GoldilocksExt3) (shard : ℕ) (header : ShardHeader Goldilocks Digest)
    (proof : PProof) :
    BQC (fun G => shardOkTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys s beta gamma shard header proof)
      (byteShardQueries sys.fri.numQueries) :=
  ((qc_checkAfterChallengesTensor sep sys proof
    (s.observe3 (observeNat shard)) beta gamma
    (claimsAccumulator beta gamma header.claims).2).map fun v =>
      shapeOk sys proof && header.active == proof.active
        && header.stage1Commit == proof.stage1Commit && header.logDegrees == proof.logDegrees
        && ((claimsAccumulator beta gamma header.claims).1 && v)).congr fun _ => rfl

theorem qc_checkAfterChallengesTensorMultiArity (sys : System Goldilocks Digest) (proof : PProof)
    (s : ChallengerState) (beta gamma acc : GoldilocksExt3) :
    BQC (fun G => checkAfterChallengesTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys proof s beta gamma acc)
      (byteShardQueries sys.fri.numQueries) := by
  refine QueryComputable.bind' (qc_mainChallenges sep s proof)
    (m := friByteQueries sys.fri.numQueries)
    (W := fun ch G =>
      (zetaOk proof ch.zeta && tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta)))
        && verifyClaimsFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
          (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) ch.state sys.fri
          (openingClaims sys proof ch.zeta) proof.openingProof
        && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta)
    (fun ch => ?_) (fun G => by unfold checkAfterChallengesTensorMultiArity; rfl) le_rfl
  by_cases hz : (zetaOk proof ch.zeta &&
      tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta))) = true
  · have hk := tensor_le_of_tensorCapOk (Bool.and_eq_true_iff.mp hz).2
    have hv := (qc_verifyFromTensorMultiArity sep ch.state sys.fri
      (claimShape (openingClaims sys proof ch.zeta))
      ((openingClaims sys proof ch.zeta).map (·.commitment))
      (claimPoints (openingClaims sys proof ch.zeta))
      (claimValues (openingClaims sys proof ch.zeta)) proof.openingProof hk
      (length_claimShape_openingClaims sys proof ch.zeta)).map fun v =>
        (zetaOk proof ch.zeta &&
          tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta)))
        && (widthsUniform (openingClaims sys proof ch.zeta) && v)
        && constraintsOk sys proof beta gamma acc ch.alpha ch.zeta
    exact hv.congr fun _ => rfl
  · have hz' : (zetaOk proof ch.zeta &&
        tensorCapOk sys.fri (claimShape (openingClaims sys proof ch.zeta))) = false := by
      simpa using hz
    refine ((QueryComputable.const false).congr fun G => ?_).mono (Nat.zero_le _)
    rw [hz', Bool.false_and, Bool.false_and]

theorem qc_shardOkTensorMultiArity (sys : System Goldilocks Digest) (s : ChallengerState)
    (beta gamma : GoldilocksExt3) (shard : ℕ) (header : ShardHeader Goldilocks Digest)
    (proof : PProof) :
    BQC (fun G => shardOkTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys s beta gamma shard header proof)
      (byteShardQueries sys.fri.numQueries) :=
  ((qc_checkAfterChallengesTensorMultiArity sep sys proof
    (s.observe3 (observeNat shard)) beta gamma
    (claimsAccumulator beta gamma header.claims).2).map fun v =>
      shapeOk sys proof && header.active == proof.active
        && header.stage1Commit == proof.stage1Commit && header.logDegrees == proof.logDegrees
        && ((claimsAccumulator beta gamma header.claims).1 && v)).congr fun _ => rfl

end Stark

/-! ## The batch verifier -/

section Batch

variable (sep : DomainSep)

open CertiFri.Stark

theorem qc_verifyBatchTensor (init : ChallengerState) (sys : System Goldilocks Digest)
    (batch : PBatch) :
    BQC (fun G => verifyBatchTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys batch)
      (2 * extSampleQueries +
        batch.preamble.headers.size * byteShardQueries sys.fri.numQueries) := by
  refine QueryComputable.bind' (qc_lookupChallenges sep
      ((batchFirstMessage sys batch.preamble).foldl ChallengerState.observe3 init))
    (m := batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
    (W := fun lc G =>
      (batch.preamble.headers.size != 0 && batch.preamble.headers.size == batch.proofs.size) &&
        ((messagesAccumulator lc.1 lc.2.1
            (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
          && (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx.all (fun x =>
            shardOkTensor (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
              (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
          && batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0))
    (fun lc => ?_) (fun G => by unfold verifyBatchTensor; rfl) le_rfl
  have hl := QueryComputable.listAll (Y := ByteAns) (m := byteShardQueries sys.fri.numQueries)
    (fun G (x : (ShardHeader Goldilocks Digest × PProof) × ℕ) =>
      shardOkTensor (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
        (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
    ((batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx)
    (fun x _ => qc_shardOkTensor sep sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
  refine ((hl.map fun v =>
      (batch.preamble.headers.size != 0 && batch.preamble.headers.size == batch.proofs.size) &&
        ((messagesAccumulator lc.1 lc.2.1
            (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 && v
          && batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)).congr
    fun _ => rfl).mono ?_
  rw [List.length_zipIdx, List.length_zip, Array.length_toList, Array.length_toList]
  exact Nat.mul_le_mul_right _ (min_le_left _ _)

theorem qc_verifyBatchTensorMultiArity (init : ChallengerState) (sys : System Goldilocks Digest)
    (batch : PBatch) :
    BQC (fun G => verifyBatchTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys batch)
      (2 * extSampleQueries +
        batch.preamble.headers.size * byteShardQueries sys.fri.numQueries) := by
  refine QueryComputable.bind' (qc_lookupChallenges sep
      ((batchFirstMessage sys batch.preamble).foldl ChallengerState.observe3 init))
    (m := batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
    (W := fun lc G =>
      (batch.preamble.headers.size != 0 && batch.preamble.headers.size == batch.proofs.size) &&
        ((messagesAccumulator lc.1 lc.2.1
            (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1
          && (batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx.all (fun x =>
            shardOkTensorMultiArity (prunedMmcs (baseHasherOf sep G))
              (prunedMmcs (ext3HasherOf sep G))
              (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
          && batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0))
    (fun lc => ?_) (fun G => by unfold verifyBatchTensorMultiArity; rfl) le_rfl
  have hl := QueryComputable.listAll (Y := ByteAns) (m := byteShardQueries sys.fri.numQueries)
    (fun G (x : (ShardHeader Goldilocks Digest × PProof) × ℕ) =>
      shardOkTensorMultiArity (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G))
        (challengerOf sep G) sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
    ((batch.preamble.headers.toList.zip batch.proofs.toList).zipIdx)
    (fun x _ => qc_shardOkTensorMultiArity sep sys lc.2.2 lc.1 lc.2.1 x.2 x.1.1 x.1.2)
  refine ((hl.map fun v =>
      (batch.preamble.headers.size != 0 && batch.preamble.headers.size == batch.proofs.size) &&
        ((messagesAccumulator lc.1 lc.2.1
            (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 && v
          && batch.proofs.foldl (fun total proof => total + residual proof)
            (messagesAccumulator lc.1 lc.2.1
              (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0)).congr
    fun _ => rfl).mono ?_
  rw [List.length_zipIdx, List.length_zip, Array.length_toList, Array.length_toList]
  exact Nat.mul_le_mul_right _ (min_le_left _ _)

/-- **Query count of the byte-level verifier.** For a batch of at most `S`
shards, the byte-level verifier is computed by an oracle computation with at
most `byteBatchQueries sys.fri.numQueries S` queries. -/
theorem qc_verifyBatchBoundedOf (S : ℕ) (init : ChallengerState)
    (sys : System Goldilocks Digest) (batch : PBatch) :
    BQC (fun G => verifyBatchBoundedOf S sep G init sys batch)
      (byteBatchQueries sys.fri.numQueries S) := by
  by_cases h : batch.preamble.headers.size ≤ S
  · refine (((qc_verifyBatchTensor sep init sys batch).map fun v =>
      decide (batch.preamble.headers.size ≤ S) && v).congr fun _ => rfl).mono ?_
    unfold byteBatchQueries
    gcongr
  · refine ((QueryComputable.const false).congr fun G => ?_).mono (Nat.zero_le _)
    simp [verifyBatchBoundedOf, h]

/-- **Query count of the multi-arity byte-level verifier.** -/
theorem qc_verifyBatchMultiArityBoundedOf (S : ℕ) (init : ChallengerState)
    (sys : System Goldilocks Digest) (batch : PBatch) :
    BQC (fun G => verifyBatchMultiArityBoundedOf S sep G init sys batch)
      (byteBatchQueries sys.fri.numQueries S) := by
  by_cases h : batch.preamble.headers.size ≤ S
  · refine (((qc_verifyBatchTensorMultiArity sep init sys batch).map fun v =>
      decide (batch.preamble.headers.size ≤ S) && v).congr fun _ => rfl).mono ?_
    unfold byteBatchQueries
    gcongr
  · refine ((QueryComputable.const false).congr fun G => ?_).mono (Nat.zero_le _)
    simp [verifyBatchMultiArityBoundedOf, h]

end Batch

end CertiFri.P3.ByteQueries
