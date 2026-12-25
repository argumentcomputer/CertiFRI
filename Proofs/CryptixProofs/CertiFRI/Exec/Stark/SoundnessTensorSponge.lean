import CryptixProofs.CertiFRI.Exec.Stark.SpongeGoodLogTensor
import CryptixProofs.CertiFRI.Exec.Stark.PrunedTensor
import CryptixProofs.CertiFRI.Exec.MultiArity.StarkSoundness

/-!
# End-to-End Incremental Sponge Soundness (`c = 3 / 2`) for Tensor-Batched STARKs

Lifts all executable tensor-batched STARK soundness theorems (binary and multi-arity,
single-shard and multi-shard batch, unpruned `merkleMmcs` and Plonky3 `prunedMmcs`,
AIR constraints and LogUp lookup balance) from full-transcript Fiat–Shamir
(`c = ((B.shards + 1) * maxRounds + 3) / 2`) to incremental sponge chaining
(`Theory/Oracle/SpongeCommitted.lean`, `entryCap = 1`, **`c = 3 / 2`** completely
independent of `B.shards` and `maxRounds`!).

Every theorem proves:
```
prob (cheat) experiment [] ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D)
```
where `N` is the total oracle query count, giving literal `≤ N / 2 ^ 128` on
64-byte `Digest64` (`BLAKE2b-512`) and `N * εmax + 3 * N ^ 2 / 2 ^ 257` on 32-byte
`Digest` (`BLAKE3-256`) regardless of the number of shards or FRI folding rounds.
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
  Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp Polynomial
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Cryptix.CertiFRI.Sponge (HashOnlyAnswer mapHashToSponge projHashLog projHashFun
  projHashLog_append projHashLog_dlookup queryBound_mapHashToSponge run_mapHashToSponge
  outcome_projHashLog logCollision_projHashLog_iff committedRow_projHashLog)

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## 1. Sponge Digest Budgets, Query Bounds, and Shared Helpers -/

section SpongeHelpers

/-- Per-logical-round Merkle digest budget for an incremental-sponge STARK shard:
round 0 absorbs up to `B.shards + 1` input/preprocessed roots (one per sponge step),
rounds 2, 3, and `5 + i` absorb at most 1 root each, and rounds 1 and 4 absorb 0 roots. -/
def starkSpongeDigCap (B : Bounds) : ℕ → ℕ
  | 0 => B.shards + 1
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | _ + 5 => 1

/-- Maximum number of single-digest sponge steps in one shard with at most `n` folding rounds. -/
def starkSpongeMaxSteps (B : Bounds) (n : ℕ) : ℕ :=
  deriveSpongeQueries (starkSpongeDigCap B) (4 + (n + 2))

/-- Total oracle queries of verifying one unpruned tensor STARK shard against a sponge oracle. -/
def shardQueriesSponge (sys : System F D) (B : Bounds) (n : ℕ) : ℕ :=
  starkSpongeMaxSteps B n + (4 + n) * (sys.fri.numQueries * (3 * n + 1))

/-- Total oracle queries of verifying one pruned tensor STARK shard against a sponge oracle. -/
def shardQueriesPrunedSponge (sys : System F D) (B : Bounds) (n : ℕ) : ℕ :=
  starkSpongeMaxSteps B n + 2 * ((4 + n) * (sys.fri.numQueries * (3 * n + 1)))

theorem deriveSpongeQueries_mono (digCap : ℕ → ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    deriveSpongeQueries digCap k₁ ≤ deriveSpongeQueries digCap k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [deriveSpongeQueries]
    omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem projHashLog_prefix {l₁ l : Log (STAnsSponge F EF D K fslots slots width)}
    (hl : l₁ <+: l) : projHashLog l₁ <+: projHashLog l := by
  obtain ⟨t, rfl⟩ := hl
  rw [projHashLog_append]
  exact List.prefix_append _ _

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
theorem projHashFun_of_dlookup {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    {l₁ l : Log (STAnsSponge F EF D K fslots slots width)} (hl₁ : l₁ <+: l)
    (hf : ∀ x y, l.dlookup x = some y → f x = y) :
    ∀ x y, (projHashLog l₁).dlookup x = some y → projHashFun f x = y := by
  intro x y hxy
  cases x with
  | chal _ m => exact Empty.elim m
  | other q =>
    rw [projHashLog_dlookup] at hxy
    exact hf (.other q) y (dlookup_of_prefix hxy hl₁)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem digestsOf_eq_digestsIn (B : Bounds) {m : RawMsg F EF D}
    (h : (digestsIn m).length ≤ B.shards + 1) : digestsOf B m = digestsIn m :=
  List.take_of_length_le h

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] in
/-- When every logical round's message respects `digCap`, `deriveSpongeA` cannot return `none`. -/
theorem outcome_deriveSpongeA_ne_none {s₀ : D}
    {next : ∀ i, Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) i → RawMsg F EF D}
    {digCap : ℕ → ℕ}
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) :
    ∀ {k : ℕ} {l l' : Log (STAnsSponge F EF D K fslots slots width)},
      Outcome (deriveSpongeA s₀ next digCap k) l none l' →
      (∀ x y, l'.dlookup x = some y → f x = y) →
      (∀ j < k, (digestsIn (next j (fsTranscriptA (spongeToFS s₀ f) next j))).length ≤ digCap j) →
      False
  | 0, _, _, hout, _, _ => by
    obtain ⟨hno, _⟩ := outcome_pure.mp hout; cases hno
  | k + 1, l, l', hout, hf, hcap => by
    rw [deriveSpongeA, outcome_bind] at hout
    obtain ⟨opt, l₁, h₁, h₂⟩ := hout
    cases opt with
    | none =>
      obtain ⟨_, rfl⟩ := outcome_pure.mp h₂
      exact outcome_deriveSpongeA_ne_none f h₁ hf fun j hj => hcap j (Nat.lt_succ_of_lt hj)
    | some p =>
      rcases p with ⟨sc, tl⟩
      dsimp only at h₂
      split_ifs at h₂ with hle
      · rw [outcome_bind] at h₂
        obtain ⟨sc₁, l₂, _, hpure⟩ := h₂
        obtain ⟨hno, _⟩ := outcome_pure.mp hpure; cases hno
      · obtain ⟨_, rfl⟩ := outcome_pure.mp h₂
        obtain ⟨_, _, htl, _, _⟩ :=
          outcome_deriveSpongeA (l_fin := l') (r := deriveSpongeQueries digCap k) f h₁ hf le_rfl
        have hk := hcap k (Nat.lt_succ_self k)
        rw [← htl] at hk
        exact hle hk

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
theorem digestsIn_base_nil {mid : RawMsg F EF D}
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a) : digestsIn mid = [] := by
  rw [digestsIn, List.filterMap_eq_nil_iff]
  intro o ho; obtain ⟨a, rfl⟩ := hmid o ho; rfl

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
/-- The digests the first message of a batch absorbs: the commitment to the fixed traces, if
any, then the commitment to the main traces of each shard. -/
theorem digestsIn_batchFirstMessageS (sys : System F D) (pre : BatchPreamble F D) :
    digestsIn (batchFirstMessage (EF := EF) sys pre) =
      sys.preprocessedCommit.toList ++ pre.headers.toList.map (·.stage1Commit) := by
  have happ : ∀ m m' : RawMsg F EF D, digestsIn (m ++ m') = digestsIn m ++ digestsIn m' :=
    fun _ _ => List.filterMap_append
  have hcons : ∀ (n : ℕ) (m : RawMsg F EF D), digestsIn (observeNat n :: m) = digestsIn m :=
    fun _ _ => rfl
  have hshape : digestsIn (shapeMessage (EF := EF) sys) = [] :=
    digestsIn_base_nil fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨_, rfl⟩
      · obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hfixed : digestsIn (fixedMessage (EF := EF) sys) = sys.preprocessedCommit.toList := by
    unfold fixedMessage; cases sys.preprocessedCommit <;> rfl
  have hactive : ∀ active : Array Bool,
      digestsIn (activeMessage (F := F) (EF := EF) (D := D) active) = [] := fun active =>
    digestsIn_base_nil fun o ho => by obtain ⟨b, -, rfl⟩ := List.mem_map.mp ho; exact ⟨_, rfl⟩
  have hlogs : ∀ logs : Array ℕ,
      digestsIn (logs.toList.map (observeNat (F := F) (EF := EF) (D := D))) = [] := fun logs =>
    digestsIn_base_nil fun o ho => by obtain ⟨n, -, rfl⟩ := List.mem_map.mp ho; exact ⟨_, rfl⟩
  have hclaims : ∀ claims : Array (Array F),
      digestsIn (claimsMessage (EF := EF) (D := D) claims) = [] := fun claims =>
    digestsIn_base_nil fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨_, rfl⟩
      · obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp ho
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨_, rfl⟩
        · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc; exact ⟨_, rfl⟩
  have hheaders : ∀ hs : List (ShardHeader F D),
      digestsIn (hs.flatMap fun h =>
        (activeMessage h.active ++ [.digest h.stage1Commit]
          ++ observeNat h.logDegrees.size :: h.logDegrees.toList.map observeNat
          ++ claimsMessage h.claims : RawMsg F EF D)) = hs.map (·.stage1Commit) := by
    intro hs
    induction hs with
    | nil => rfl
    | cons h hs ih =>
      rw [List.flatMap_cons, happ, ih, happ, happ, happ, hactive, hcons, hlogs, hclaims]; rfl
  have hmessages : ∀ ms : List (BatchMessage F),
      digestsIn (ms.flatMap fun m =>
        (observeNat m.args.size :: m.args.toList.map .base ++ [.base m.multiplicity] :
          RawMsg F EF D)) = [] := fun ms =>
    digestsIn_base_nil fun o ho => by
      obtain ⟨m, -, hm⟩ := List.mem_flatMap.mp ho
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨_, rfl⟩
        · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm; exact ⟨_, rfl⟩
      · exact ⟨_, List.mem_singleton.mp hm⟩
  rw [batchFirstMessage, happ, happ, happ, hshape, hfixed, hcons, hcons, hheaders, hmessages,
    List.nil_append, List.append_nil]

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
theorem digestsIn_firstMessage_eq {InputProof CommitProof : Type} (sys : System F D)
    (proof : Proof F EF D InputProof CommitProof) (claims : Array (Array F)) :
    digestsIn (firstMessage sys proof claims) =
      sys.preprocessedCommit.toList ++ [proof.stage1Commit] := by
  have happ : ∀ m m' : RawMsg F EF D, digestsIn (m ++ m') = digestsIn m ++ digestsIn m' :=
    fun _ _ => List.filterMap_append
  have hshape : digestsIn (shapeMessage (EF := EF) sys) = [] := digestsIn_base_nil fun o ho => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨_, rfl⟩
    · obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hactive : digestsIn (activeMessage (F := F) (EF := EF) (D := D) proof.active) = [] :=
    digestsIn_base_nil fun o ho => by obtain ⟨b, -, rfl⟩ := List.mem_map.mp ho; exact ⟨_, rfl⟩
  have hfixed : digestsIn (fixedMessage (EF := EF) sys) = sys.preprocessedCommit.toList := by
    unfold fixedMessage; cases sys.preprocessedCommit <;> rfl
  have hlogs : digestsIn (proof.logDegrees.toList.map (observeNat (F := F) (EF := EF) (D := D))) = [] :=
    digestsIn_base_nil fun o ho => by obtain ⟨n, -, rfl⟩ := List.mem_map.mp ho; exact ⟨_, rfl⟩
  have hclaims : digestsIn (claimsMessage (EF := EF) (D := D) claims) = [] :=
    digestsIn_base_nil fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨_, rfl⟩
      · obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp ho
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨_, rfl⟩
        · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc; exact ⟨_, rfl⟩
  rw [Stark.firstMessage, happ, happ, happ, happ, happ, hshape, hactive, hfixed, hlogs, hclaims,
    List.nil_append, List.append_nil, List.append_nil]
  rfl

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
theorem digestsIn_firstMessage_le {InputProof CommitProof : Type} (sys : System F D)
    (B : Bounds) (hshards : 1 ≤ B.shards)
    (proof : Proof F EF D InputProof CommitProof) (claims : Array (Array F)) :
    (digestsIn (firstMessage sys proof claims)).length ≤ B.shards + 1 := by
  rw [digestsIn_firstMessage_eq]
  cases sys.preprocessedCommit with
  | none => simp
  | some _ => simp; omega

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
theorem digestsIn_batchFirstMessage_le (sys : System F D) (B : Bounds)
    {pre : BatchPreamble F D} (hsh : pre.headers.size ≤ B.shards) :
    (digestsIn (batchFirstMessage (EF := EF) sys pre)).length ≤ B.shards + 1 := by
  rw [digestsIn_batchFirstMessageS, List.length_append, List.length_map, Array.length_toList]
  cases sys.preprocessedCommit with
  | none => simp; omega
  | some _ => simp; omega

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
private theorem digestsIn_messages_le_one {InputProof CommitProof : Type} (params : FriParams)
    (shape : ClaimShape) (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) (j : ℕ) :
    (digestsIn (messages params shape commitments points values proof (j + 1))).length ≤ 1 := by
  rw [messages, ite_eq_right (Nat.succ_ne_zero j)]
  split_ifs with hlt hcp hqp
  · simp [digestsIn]
  · simp [digestsIn]
  · simp [digestsIn, finalMessage, List.filterMap_map]
  · simp [digestsIn, finalMessage, List.filterMap_append, List.filterMap_map]

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq D] [DecidableEq F]
  [DecidableEq EF] in
theorem digestsIn_messagesMulti_le_one {InputProof CommitProof : Type} (params : FriParams)
    (arities : List ℕ) (commitments : Array D) (points values : Array EF)
    (proof : FriProof F EF D InputProof CommitProof) (j : ℕ) :
    (digestsIn (messagesMulti params arities commitments points values proof (j + 1))).length ≤ 1 := by
  rw [messagesMulti, ite_eq_right (Nat.succ_ne_zero j)]
  split_ifs with hlt hcp hqp
  · simp [digestsIn]
  · simp [digestsIn]
  · simp [digestsIn, finalMessageMulti, List.filterMap_map]
  · simp [digestsIn, finalMessageMulti, List.filterMap_append, List.filterMap_map]

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem digestsIn_nextMsgTensor_le (M : StarkModel F EF K) (sys : System F D)
    (B : Bounds) (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (j : ℕ) (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) j) :
    (digestsIn (nextMsgTensor M sys proof m0 mid j t)).length ≤ starkSpongeDigCap B j := by
  match j with
  | 0 => exact hm0
  | 1 => simp [nextMsgTensor, digestsIn, starkSpongeDigCap]
  | 2 =>
    have hnil := digestsIn_base_nil hmid
    simp only [digestsIn] at hnil
    simp [nextMsgTensor, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map,
      hnil, starkSpongeDigCap]
  | 3 => simp [nextMsgTensor, digestsIn, starkSpongeDigCap]
  | 4 => simp [nextMsgTensor, digestsIn, List.filterMap_map, starkSpongeDigCap]
  | k + 5 => exact digestsIn_messages_le_one sys.fri _ #[] #[] #[] proof.openingProof k

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem digestsIn_nextMsgTensorMulti_le (M : StarkModel F EF K) (sys : System F D)
    (B : Bounds) (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1) (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (j : ℕ) (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) j) :
    (digestsIn (nextMsgTensorMulti M sys proof m0 mid j t)).length ≤ starkSpongeDigCap B j := by
  match j with
  | 0 => exact hm0
  | 1 => simp [nextMsgTensorMulti, digestsIn, starkSpongeDigCap]
  | 2 =>
    have hnil := digestsIn_base_nil hmid
    simp only [digestsIn] at hnil
    simp [nextMsgTensorMulti, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map,
      hnil, starkSpongeDigCap]
  | 3 => simp [nextMsgTensorMulti, digestsIn, starkSpongeDigCap]
  | 4 => simp [nextMsgTensorMulti, digestsIn, List.filterMap_map, starkSpongeDigCap]
  | k + 5 => exact digestsIn_messagesMulti_le_one sys.fri _ #[] #[] #[] proof.openingProof k

omit [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- `headerOk_of_shapeOkS`, for the shape check with any quotient-domain bound `qlog` (`Stark.shapeOkWith`). -/
theorem headerOk_of_shapeOkSWith {qlog : Stark.Circuit F → ℕ} {InputProof CommitProof : Type} (sys : System F D)
    (B : Bounds) {proof : Proof F EF D InputProof CommitProof}
    (hshape : Stark.shapeOkWith qlog sys proof = true) {claims : Array (Array F)}
    (hclaims : claims.size ≤ B.claims) (hlen : ∀ c ∈ claims, c.size ≤ B.len) :
    HeaderOk sys B ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ := by
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hshape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hsize⟩, -⟩, hlogs⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hact⟩ := hshape
  refine ⟨hsize, hlogs, fun pos => ?_, hclaims, hlen⟩
  show proof.logDegrees.getD pos 0 ≤ sys.maxLogDegree
  by_cases hpos : pos < (activeIndices proof.active).length
  · have hmem : ((activeIndices proof.active)[pos], pos) ∈ (activeIndices proof.active).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      exact List.getElem?_eq_getElem hpos
    exact (hact _ hmem).1.1.1.1.1.1
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.zero_le _

omit [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem headerOk_of_shapeOkS {InputProof CommitProof : Type} (sys : System F D)
    (B : Bounds) {proof : Proof F EF D InputProof CommitProof}
    (hshape : Stark.shapeOk sys proof = true) {claims : Array (Array F)}
    (hclaims : claims.size ≤ B.claims) (hlen : ∀ c ∈ claims, c.size ≤ B.len) :
    HeaderOk sys B ⟨proof.active, proof.stage1Commit, proof.logDegrees, claims⟩ :=
  headerOk_of_shapeOkSWith (qlog := Stark.quotientLog) (sys := sys) (B := B) (hshape := hshape) (hclaims := hclaims) (hlen := hlen)

omit [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- `headerOk_of_shardOkS`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem headerOk_of_shardOkSWith {qlog : Circuit F → ℕ}
    {InputProof CommitProof : Type} (sys : System F D)
    (B : Bounds) {proof : Proof F EF D InputProof CommitProof}
    (hshape : Stark.shapeOkWith qlog sys proof = true) {hdr : ShardHeader F D}
    (hactive : hdr.active = proof.active) (hlogs : hdr.logDegrees = proof.logDegrees)
    (hclaims : hdr.claims.size ≤ B.claims) (hlen : ∀ c ∈ hdr.claims, c.size ≤ B.len) :
    HeaderOk sys B hdr := by
  simp only [Stark.shapeOkWith, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hshape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hsize⟩, -⟩, hlogs'⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hact⟩ := hshape
  refine ⟨by rw [hactive]; exact hsize, by rw [hlogs, hactive]; exact hlogs', fun pos => ?_,
    hclaims, hlen⟩
  rw [hlogs]
  by_cases hpos : pos < (activeIndices proof.active).length
  · have hmem : ((activeIndices proof.active)[pos], pos) ∈ (activeIndices proof.active).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      exact List.getElem?_eq_getElem hpos
    exact (hact _ hmem).1.1.1.1.1.1
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.zero_le _

omit [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- A proof that passes the shape check, with a header that agrees with it and claims within
the bounds, has a header within the bounds. -/
theorem headerOk_of_shardOkS {InputProof CommitProof : Type} (sys : System F D)
    (B : Bounds) {proof : Proof F EF D InputProof CommitProof}
    (hshape : Stark.shapeOk sys proof = true) {hdr : ShardHeader F D}
    (hactive : hdr.active = proof.active) (hlogs : hdr.logDegrees = proof.logDegrees)
    (hclaims : hdr.claims.size ≤ B.claims) (hlen : ∀ c ∈ hdr.claims, c.size ≤ B.len) :
    HeaderOk sys B hdr :=
  headerOk_of_shardOkSWith (qlog := Stark.quotientLog) (sys := sys) (B := B) (hshape := hshape)
    (hactive := hactive) (hlogs := hlogs) (hclaims := hclaims) (hlen := hlen) ..

omit [FieldOps F] [TwoAdicOps F] [Inhabited D] [DecidableEq D] [DecidableEq F] in
theorem length_starkShape_leS (sys : System F D) (d : ℕ) (active : Array Bool)
    (logDegrees : Array ℕ) : (starkShape sys d active logDegrees).length ≤ 4 := by
  unfold starkShape
  cases sys.preprocessedCommit <;> exact Nat.le_of_ble_eq_true rfl

omit [DecidableEq K] in
theorem tAnsAt_chalsOf_fsTranscriptA_S {Msg X' : Type} {Y' : X' → Type}
    (f : ∀ x : FSQuery Msg (UTensorChal K fslots slots width) X',
      FSAnswer (UTensorChal K fslots slots width) Y' x)
    (next : ∀ i, Transcript Msg (UTensorChal K fslots slots width) i → Msg) {i j : ℕ} (hj : j < i) :
    tAnsAt (chalsOf (fsTranscriptA f next i)) j =
      answer f (fun i => next i (fsTranscriptA f next i)) j := by
  have hlen : ∀ {n : ℕ} (tr : Transcript Msg (UTensorChal K fslots slots width) n),
      (chalsOf tr).length = n := by
    intro n tr
    induction tr with
    | nil => rfl
    | snoc _ _ _ ih =>
      show (chalsOf _ ++ [_]).length = _
      rw [List.length_append, ih, List.length_singleton]
  set ms : ℕ → Msg := fun i => next i (fsTranscriptA f next i)
  rw [fsTranscriptA_eq_fsTranscript]
  induction i with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ i ih =>
    show ((chalsOf (fsTranscript f ms i) ++ [answer f ms i])[j]?).getD _ = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [List.getElem?_append_left (by rw [hlen]; exact hlt)]
      exact ih hlt
    · have heq := List.getElem?_concat_length (l := chalsOf (fsTranscript f ms j))
        (a := answer f ms j)
      rw [hlen] at heq
      rw [heq]; rfl

omit [DecidableEq K] in
theorem tLastField_fsTranscriptA_S {Msg X' : Type} {Y' : X' → Type}
    (f : ∀ x : FSQuery Msg (UTensorChal K fslots slots width) X',
      FSAnswer (UTensorChal K fslots slots width) Y' x)
    (next : ∀ i, Transcript Msg (UTensorChal K fslots slots width) i → Msg) (j : ℕ) :
    tLastField (fsTranscriptA f next (j + 1)) =
      (answer f (fun i => next i (fsTranscriptA f next i)) j).field := by
  show UTensorAns.field (f (.chal (fsTranscriptA f next j) (next j (fsTranscriptA f next j)))) =
    UTensorAns.field (f (.chal (fsTranscript f (fun i => next i (fsTranscriptA f next i)) j)
      (next j (fsTranscriptA f next j))))
  rw [← fsTranscriptA_eq_fsTranscript]

omit [Field K] [DecidableEq K] in
theorem getElem?_msgs_fsTranscriptA_S {Msg X' : Type} {Y' : X' → Type}
    (f : ∀ x : FSQuery Msg (UTensorChal K fslots slots width) X',
      FSAnswer (UTensorChal K fslots slots width) Y' x)
    (next : ∀ i, Transcript Msg (UTensorChal K fslots slots width) i → Msg) {i j : ℕ} (hj : j < i) :
    (fsTranscriptA f next i).msgs[j]? = some (next j (fsTranscriptA f next j)) := by
  induction i with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ i ih =>
    have hsnoc : (fsTranscriptA f next (i + 1)).msgs =
        (fsTranscriptA f next i).msgs ++ [next i (fsTranscriptA f next i)] := rfl
    rw [hsnoc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [List.getElem?_append_left (by rw [Transcript.length_msgs]; exact hlt)]
      exact ih hlt
    · have heq := List.getElem?_concat_length (l := (fsTranscriptA f next j).msgs)
        (a := next j (fsTranscriptA f next j))
      rwa [Transcript.length_msgs] at heq

omit [DecidableEq F] [DecidableEq EF] in
private theorem sdoomedTensorL_nil (M : StarkModel F EF K) (sys : System F D)
    (V : Variant F EF D) (θ : ℝ) (B : Bounds) :
    sdoomedTensorL (fslots := fslots) (slots := slots) (width := width) M sys V θ B [] [] :=
  fun _ _ _ => ⟨fun _ => ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩,
    fun h => absurd h (by simp)⟩

omit [DecidableEq F] [DecidableEq EF] in
private theorem sdoomedTensorMultiL_nil (M : StarkModel F EF K) (sys : System F D)
    (hcap : 0 < sys.fri.maxLogArity) (V : Variant F EF D) (θ : ℝ) (B : Bounds) :
    sdoomedTensorMultiL (fslots := fslots) (slots := slots) (width := width) M sys hcap V θ B
      [] [] :=
  fun _ _ _ => ⟨fun _ => ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩,
    fun h => absurd h (by simp)⟩

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
private theorem sums_of_batchTensorAcceptsS (M : StarkModel F EF K) (sys : System F D)
    {f : ∀ x, STAns F EF D K fslots slots width x} {a : BAttempt F EF D}
    (hacc : batchTensorAccepts M sys f a = true) :
    a.preamble.headers.size ≠ 0 ∧
      (messagesAccumulator (batchLookupOfTensor M sys f a).1 (batchLookupOfTensor M sys f a).2
        (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true ∧
      (∀ (i : ℕ) (hdr : ShardHeader F D)
        (proof : Proof F EF D (Array (List D)) (Array (List D))),
        a.preamble.headers[i]? = some hdr → a.proofs[i]? = some proof →
        (claimsAccumulator (batchLookupOfTensor M sys f a).1 (batchLookupOfTensor M sys f a).2
          hdr.claims).1 = true) ∧
      (a.proofs.foldl (fun total proof => total + Stark.residual proof)
        (messagesAccumulator (batchLookupOfTensor M sys f a).1 (batchLookupOfTensor M sys f a).2
          (a.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) = true := by
  simp only [batchTensorAccepts, Stark.verifyBatchTensor, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne, ne_eq] at hacc
  obtain ⟨⟨hne, -⟩, ⟨hmsgs, hall⟩, hzero⟩ := hacc
  refine ⟨hne, hmsgs, fun i hdr proof hhdr hproof => ?_, hzero⟩
  have hmem : ((hdr, proof), i) ∈ (a.preamble.headers.toList.zip a.proofs.toList).zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
      Array.getElem?_toList]
    exact ⟨hhdr, hproof⟩
  have h := hall _ hmem
  simp only [Stark.shardOkTensor, Bool.and_eq_true] at h
  exact h.2.1

end SpongeHelpers

/-! ## 2. Binary-Arity Incremental Sponge STARK Soundness (`c = 3 / 2`, Unpruned) -/

section BinarySponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- **Deterministic sponge shard soundness (binary arity):** given `GoodLogSponge`, a
`deriveSpongeA` outcome, and a subsequent `mapHashToSponge (P.verifyWithTensor ...)` outcome,
an accepted shard violates no constraint and its lookup challenges do not vanish on `balPoly`. -/
theorem shard_goodTensorSponge_of_derive_verify (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorL M sys V θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    {l₀ l' l'' l₁ : Log (STAnsSponge F EF D K fslots slots width)}
    {sc : SpongeChain F EF D K fslots slots width}
    {t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))}
    {b : Bool}
    (hder : Outcome (deriveSpongeA s₀ (nextMsgTensor M sys proof m0 mid) (starkSpongeDigCap B)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))) l₀ (some (sc, t)) l')
    (hl' : l' <+: l'')
    (hver : Outcome (mapHashToSponge ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
      (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShape sys M.extData.d proof.active proof.logDegrees))
      (tensorCoord sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      (modelProof M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees) proof.openingProof)
      (fun j => view M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (messages sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
          ((openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j))
      (tensorChalOfAns (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
        (maxOpeningsPerHeight sys.fri.logBlowup
          (starkShape sys M.extData.d proof.active proof.logDegrees)) (tAnsAt (chalsOf t) 4))
      (fun i => if i < (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds then tFieldAt (chalsOf t) (5 + i) else 0)
      (fun k => (tAnsAt (chalsOf t) (5 + (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (modelParams M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (M.wellFormed sys.fri _ htwo)).n))) l'' b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensor M sys proof m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = proof.active) (hstage1 : hdr.stage1Commit = proof.stage1Commit)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (hdig : proof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensor M sys proof m0 mid j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) s 2
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensor
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys proof s β γ acc = true) :
    ¬ ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (¬ Balanced (allItems M sys θ (M.baseRows (readMsg B m0 (spongeCommittedRow l)).2) pre) →
        ((balPoly (allItems M sys θ (M.baseRows (readMsg B m0 (spongeCommittedRow l)).2) pre)).eval
          (C (M.ext.toModel β))).eval (M.ext.toModel γ) ≠ 0) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hstage1 hlogs hacc
  subst hactive hstage1 hlogs
  set fFS := spongeToFS s₀ f
  set next := nextMsgTensor (fslots := fslots) (slots := slots) (width := width) M sys proof m0 mid
  set ms := fun j => next j (fsTranscriptA fFS next j)
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  set rMax := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  have hl'₁ : l' <+: l₁ := hl'.trans hver.prefix
  have hl'_l : l' <+: l := hl'₁.trans hl₁
  have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
    hf x y (dlookup_of_prefix hxy hl'_l)
  obtain ⟨hsup, hsc_le, htl_eq, _, hcol_sc⟩ :=
    outcome_deriveSpongeA (l_fin := l) (r := rMax) f hder hfl' hr_le
  have hdl := doomedL_of_goodLogSponge hgood (sdoomedTensorL_nil M sys V θ B)
    (hsc_le.trans hr_le) (hsup.of_prefix hl'_l)
  rw [hcol_sc] at hdl
  dsimp only at hdl
  set msgs : List (IMsg F EF D K) := t.msgs.map fun m =>
    (m, fun root => if root ∈ digestsIn m then spongeCommittedRow l root else fun _ _ _ => none)
  have hlen : msgs.length = 4 + (P.rounds + 2) := by
    simp only [msgs, List.length_map, Transcript.length_msgs]; rfl
  have hraw : ∀ j < msgs.length, rawAt msgs j = ms j := fun j hj => by
    have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
    simp only [rawAt, msgs, List.getElem?_map]
    rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
    rfl
  have hcom : ∀ j < msgs.length, comAt msgs j =
      (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root else fun _ _ _ => none) :=
    fun j hj => by
      have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
      simp only [comAt, msgs, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
      rfl
  have hans : ∀ j < msgs.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
    rw [htl_eq]
    exact tAnsAt_chalsOf_fsTranscriptA_S fFS next (hlen ▸ hj)
  have hfield : ∀ j < msgs.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hlast := tLastField_fsTranscriptA_S fFS next
  have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
    fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
  have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l := committedRow_projHashLog l
  have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
    committedRow_projHashLog l₁
  have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
  have hres := shard_goodTensor_of_doomedL M sys V θ B hfixed hheightOk hθ
    (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
    (hasherOf_spongeToFS s₀ f).symm proof m0 mid hmid hdec hpre hhdr rfl htwo rfl hlen hraw
    hans hdl
    (fun root hroot => by
      rw [hcom 0 (by omega), hcom_proj]
      have hmem : root ∈ digestsIn (ms 0) := hroot.elim (fun h => h ▸ hdig) (hdigFixed root)
      exact ite_eq_left hmem)
    (by
      rw [hcom 2 (by omega), hcom_proj]
      have h2eq : ms 2 = .ext γ :: (mid ++ secondMessage proof) := by
        show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
          (mid ++ secondMessage proof) = _
        rw [hlast 1, hγ]; rfl
      have hnil := digestsIn_base_nil hmid
      simp only [digestsIn] at hnil
      have hmem : proof.stage2Commit ∈ digestsIn (ms 2) := by
        simp [h2eq, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map, hnil]
      exact ite_eq_left hmem)
    (by
      rw [hcom 3 (by omega), hcom_proj]
      have hmem : proof.quotientCommit ∈ digestsIn (ms 3) := by
        show proof.quotientCommit ∈ digestsIn [.digest proof.quotientCommit]
        simp [digestsIn]
      exact ite_eq_left hmem)
    (fun k hk => by
      have hkP : k < P.rounds := hk
      have hj : 4 + (k + 1) < msgs.length := by omega
      have hms : ms (4 + (k + 1)) = messages sys.fri shape #[] #[] #[] proof.openingProof (k + 1) := by
        rw [show 4 + (k + 1) = 5 + k by omega, Nat.add_comm 5 k]; rfl
      have hlt : k < numRounds sys.fri shape := hk
      have hmem_dig : proof.openingProof.commitPhaseCommits.getD k default ∈ digestsIn (ms (4 + (k + 1))) := by
        rw [hms, messages, ite_eq_right (Nat.succ_ne_zero k), ite_eq_left (Nat.succ_le_of_lt hlt),
          Nat.add_sub_cancel]
        simp [digestsIn]
      have hmem_msg : ms (4 + (k + 1)) ∈ t.msgs := by
        rw [htl_eq]
        exact List.mem_of_getElem? (getElem?_msgs_fsTranscriptA_S fFS next (hlen ▸ hj))
      have hp₁ : SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) rMax l₁
          (proof.openingProof.commitPhaseCommits.getD k default) :=
        (hpres _ hmem_msg _ hmem_dig).mono hl'₁.subset
      rw [hcom _ hj, hcom_proj₁]
      dsimp only
      rw [ite_eq_left hmem_dig]
      exact spongeCommittedRow_eq_of_prefix hl₁ hgood.2 hp₁)
    hshape β γ acc s hβ hγ (congrArg (rep M) (hfield 3 (by omega))) rfl
    (by
      show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
        (mid ++ secondMessage proof) = _
      rw [hlast 1, hγ]; rfl)
    rfl
    (by
      show List.map Observation.ext (claimValues (openingClaims sys proof
        (rep M (tLastField (fsTranscriptA fFS next 4))))).toList = _
      rw [hlast 3, hfield 3 (by omega)])
    (fun j => by rw [Nat.add_comm 5 j]; rfl)
    hs hacc hcheck
    (congrArg (tensorChalOfAns _ _) (hans 4 (by omega)))
    (fun i => ite_congr rfl (fun hi => have hiP : i < P.rounds := hi; hfield (5 + i) (by omega)) fun _ => rfl)
    (fun k => congrArg (fun u : UTensorAns K fslots slots width => u.bits _ _)
      (hans (5 + P.rounds) (by omega)))
    (outcome_projHashLog hver)
  have hcom0_eq : comAt msgs 0 = (readMsg B m0 (spongeCommittedRow l)).2 := by
    rw [hcom 0 (by omega)]
    funext root
    show (if root ∈ digestsIn m0 then spongeCommittedRow l root else fun _ _ _ => none) =
      if root ∈ digestsOf B m0 then spongeCommittedRow l root else fun _ _ _ => none
    rw [digestsOf_eq_digestsIn B hm0]
  rw [hcom_proj, hcom0_eq] at hres
  exact hres

/-- Oracle queries of verifying one unpruned binary tensor STARK shard on a sponge oracle. -/
noncomputable def shardCompTensorSponge (proof : Proof F EF D (Array (List D)) (Array (List D)))
    (m0 mid : RawMsg F EF D) : OracleComp (STAnsSponge F EF D K fslots slots width) Bool :=
  if h : logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees)
      ≤ TwoAdicOps.twoAdicity (F := F) then
    let shape := starkShape sys M.extData.d proof.active proof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ h)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    (deriveSpongeA s₀ (nextMsgTensor M sys proof m0 mid) (starkSpongeDigCap B)
      (4 + (P.rounds + 2))).bind fun
      | none => .pure false
      | some (_, t) =>
        mapHashToSponge
          (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen (tensorCoord sys.fri shape)
            (modelProof M.toFieldModel sys.fri shape proof.openingProof)
            (fun j => view M.toFieldModel sys.fri shape
              (messages sys.fri shape
                ((openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
                (claimPoints (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
                (claimValues (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
                proof.openingProof j))
            (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 4))
            (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0)
            (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
              (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n))
  else .pure false

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_shardCompTensorSponge (proof : Proof F EF D (Array (List D)) (Array (List D)))
    (m0 mid : RawMsg F EF D) :
    (shardCompTensorSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B proof m0 mid).QueryBound
      (shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  unfold shardCompTensorSponge
  split
  · next h =>
    dsimp only
    let P := modelParams M.toFieldModel sys.fri
      (starkShape sys M.extData.d proof.active proof.logDegrees) (M.wellFormed sys.fri _ h)
    have hrounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans h
    have hbatches : P.batches ≤ 4 := length_starkShape_leS sys M.extData.d proof.active proof.logDegrees
    have hsteps : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤
        starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
      deriveSpongeQueries_mono _ (by omega)
    have hvq : P.verifierQueries ≤
        (4 + TwoAdicOps.twoAdicity (F := F)) *
          (sys.fri.numQueries * (3 * TwoAdicOps.twoAdicity (F := F) + 1)) := by
      unfold Compiled.Params.verifierQueries
      exact Nat.mul_le_mul (Nat.add_le_add hbatches hrounds)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1))
    refine QueryBound.mono
      ((queryBound_deriveSpongeA s₀ _ _ _).bind (m := P.verifierQueries) fun
        | none => queryBound_pure _ _
        | some (_, t) => queryBound_mapHashToSponge
            (P.queryBound_verifyWithTensor _ _ _ _ _ _ _ _)) ?_
    exact Nat.add_le_add hsteps hvq
  · exact queryBound_pure _ _

/-- **`Stark.verifyTensor` against an incremental sponge oracle `f` (starting from `s₀`).** -/
noncomputable def verifyTensorSpongeAccepts (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (a : SAttempt F EF D) : Bool :=
  verifyTensorAccepts M sys (spongeToFS s₀ f) a

/-- Constraint violation predicate against `spongeCommittedRow l`. -/
def ViolatesTensorSponge (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttempt F EF D) : Prop :=
  ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) a.proof.active a.proof.logDegrees
    a.proof.stage1Commit a.proof.stage2Commit a.proof.quotientCommit
    (M.ext.toModel (lookupOfTensor M sys (spongeToFS s₀ f) a).1)
    (M.ext.toModel (lookupOfTensor M sys (spongeToFS s₀ f) a).2)
    (M.ext.toModel (claimsAccumulator (lookupOfTensor M sys (spongeToFS s₀ f) a).1
      (lookupOfTensor M sys (spongeToFS s₀ f) a).2 a.claims).2)
    (a.proof.intermediateAccumulators.map M.ext.toModel)

/-- Lookup balance predicate against `spongeCommittedRow l`. -/
def LookupsBalancedTensorSponge (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : SAttempt F EF D) : Prop :=
  Balanced (allItems M sys θ
    (M.baseRows (readMsg B (firstMessage sys a.proof a.claims) (spongeCommittedRow l)).2) a.preamble)

/-- Soundness experiment for `Stark.verifyTensor` on an incremental sponge oracle. -/
noncomputable def experimentTensorStarkSponge {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → SAttempt F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (shardCompTensorSponge s₀ M sys B (attempt a).proof
      (firstMessage sys (attempt a).proof (attempt a).claims) []).bind fun b => .pure (a, b)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_experimentTensorStarkSponge {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttempt F EF D) :
    (experimentTensorStarkSponge s₀ M sys B adv attempt).QueryBound
      (Q + shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    (queryBound_shardCompTensorSponge s₀ M sys B _ _ _).bind fun _ => queryBound_pure _ 0

omit [DecidableEq K] [DecidableEq F] [DecidableEq EF] in
/-- Helper: extract `htwo` from `checkAfterChallengesTensor = true`. -/
private theorem htwo_of_checkAfterChallengesTensor (fFS : ∀ x, STAns F EF D K fslots slots width x)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hγ : γ = Function.surjInv M.surj
      (answer fFS (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA fFS (nextMsgTensor M sys proof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensor M sys proof m0 mid j
      (fsTranscriptA fFS (nextMsgTensor M sys proof m0 mid) j)) s 2 (.ext γ :: mid) false 0 0)
    (hcheck : checkAfterChallengesTensor (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) (uChallengerTensor fFS M.toFieldModel)
      sys proof s β γ acc = true) :
    logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees) ≤
      TwoAdicOps.twoAdicity (F := F) := by
  set next := nextMsgTensor (fslots := fslots) (slots := slots) (width := width) M sys proof m0 mid
  set ms := fun j => next j (fsTranscriptA fFS next j)
  have hlast := tLastField_fsTranscriptA_S fFS next
  have hsh : claimShape (openingClaims
      (InputProof := (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      (CommitProof := (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))).MultiProof)
      sys proof (Function.surjInv M.surj (answer fFS ms 3).field)) =
      starkShape sys M.extData.d proof.active proof.logDegrees := by
    change claimShape (openingClaims sys proof _) = _
    rw [claimShape_openingClaims sys proof hshape, ← M.degree_eq]
  obtain ⟨-, -, -, hfs, -⟩ :=
    checkAfterChallengesTensor_ufreeTensor M fFS
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf fFS)))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf fFS))) sys proof hshape β γ acc hs
      (by
        show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
          (mid ++ secondMessage proof) = _
        rw [hlast 1, hγ]; rfl)
      rfl
      (by
        show List.map Observation.ext (claimValues (openingClaims sys proof
          (rep M (tLastField (fsTranscriptA fFS next 4))))).toList = _
        rw [hlast 3]; rfl)
      (fun i hi => by
        rw [hsh] at hi
        rw [Nat.add_comm 5 i]
        show messages sys.fri _ #[] #[] #[] proof.openingProof (i + 1) = _
        rw [messages, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left (Nat.succ_le_of_lt hi),
          Nat.add_sub_cancel])
      (by
        rw [hsh, Nat.add_comm 5]
        show messages sys.fri _ #[] #[] #[] proof.openingProof (_ + 1) = _
        rw [messages, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.not_succ_le_self _)])
      hcheck
  rw [hsh] at hfs
  simp only [Fri.shapeOk, Bool.and_eq_true, decide_eq_true_eq] at hfs
  exact hfs.1.1.1.1.1.1.1.1.1.1.2

/-- Deterministic soundness of `shardCompTensorSponge` in a `GoodLogSponge`. -/
theorem shard_goodTensorSponge (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorL M sys V θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorSponge s₀ M sys B proof m0 mid) l₀ b l₁) (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensor M sys proof m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = proof.active) (hstage1 : hdr.stage1Commit = proof.stage1Commit)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (hdig : proof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensor M sys proof m0 mid j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) s 2
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensor
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys proof s β γ acc = true) :
    ¬ ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (¬ Balanced (allItems M sys θ (M.baseRows (readMsg B m0 (spongeCommittedRow l)).2) pre) →
        ((balPoly (allItems M sys θ (M.baseRows (readMsg B m0 (spongeCommittedRow l)).2) pre)).eval
          (C (M.ext.toModel β))).eval (M.ext.toModel γ) ≠ 0) := by
  have htwo := htwo_of_checkAfterChallengesTensor M sys (spongeToFS s₀ f) proof m0 mid hshape β γ
    acc s hγ hs hcheck
  unfold shardCompTensorSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨opt, l', hder, hrest⟩ := hout
  cases opt with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgTensor_le M sys B proof m0 mid hm0 hmid j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    exact shard_goodTensorSponge_of_derive_verify s₀ M sys θ B V hfixed hheightOk hθ hgood hf
      proof m0 mid hm0 hmid htwo hder (List.prefix_refl l') hrest hl₁ hdec hpre hhdr hactive
      hstage1 hlogs hdig hdigFixed hshape β γ acc s hβ hγ hs hacc hcheck

/-- Deterministic single-shard sponge soundness (`Stark.verifyTensor`). -/
theorem verifyTensorSponge_good (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorL M sys (singleVariant sys B) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttempt F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorSponge s₀ M sys B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorSpongeAccepts s₀ M sys f a = true) (hcov : Covered B a) :
    ¬ ViolatesTensorSponge s₀ M sys θ l f a ∧
      (¬ LookupsBalancedTensorSponge M sys θ B l a →
        ((balPoly (allItems M sys θ
          (M.baseRows (readMsg B (firstMessage sys a.proof a.claims) (spongeCommittedRow l)).2)
          a.preamble)).eval
            (C (M.ext.toModel (lookupOfTensor M sys (spongeToFS s₀ f) a).1))).eval
          (M.ext.toModel (lookupOfTensor M sys (spongeToFS s₀ f) a).2) ≠ 0) := by
  simp only [verifyTensorSpongeAccepts, verifyTensorAccepts, Stark.verifyTensor,
    Bool.and_eq_true] at hacc
  obtain ⟨⟨hshape, -⟩, -, hcheck⟩ := hacc
  have hhdr := headerOk_of_shapeOkS sys B hshape hcov.claims hcov.claim_len
  have hdec : (singleVariant (EF := EF) sys B).dec0 (firstMessage sys a.proof a.claims) =
      some a.preamble := by
    rw [firstMessage_eq]
    exact singleVariant_dec0 M.base hN hcast hhdr
  have hpre : PreOk sys B a.preamble :=
    ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
  have hm0 := digestsIn_firstMessage_le (EF := EF) sys B hshards a.proof a.claims
  have a0 : UAtTensor (fun j => nextMsgTensor M sys a.proof (firstMessage sys a.proof a.claims) [] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys a.proof (firstMessage sys a.proof a.claims) []) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims)) 0 (firstMessage sys a.proof a.claims) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (firstMessage sys a.proof a.claims)
    (ms := fun j => nextMsgTensor M sys a.proof (firstMessage sys a.proof a.claims) [] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys a.proof (firstMessage sys a.proof a.claims) []) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  exact shard_goodTensorSponge s₀ M sys θ B (singleVariant sys B) hfixed hheightOk hθ hgood hf
    a.proof (firstMessage sys a.proof a.claims) [] hm0 (fun o ho => absurd ho List.not_mem_nil)
    hout (List.prefix_refl l) hdec hpre
    (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩) rfl rfl rfl rfl
    (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs rfl hcheck

/-- **Incremental-sponge (`c = 3 / 2`) soundness of `Stark.verifyTensor`** under any
tensor-PCS `RbrSound` bound `εpcs`. -/
theorem soundness_verifyTensorSponge [Fintype K] [Fintype D] [Nonempty D] (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs) (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : Supported M sys θ v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (starkTensorCoord M sys hs)
            θ hs.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttempt F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorSpongeAccepts s₀ M sys f (attempt out.1) = true ∧ Covered B (attempt out.1) ∧
          ViolatesTensorSponge s₀ M sys θ l f (attempt out.1))
      (experimentTensorStarkSponge s₀ M sys B adv attempt) [] ≤
      (Q + shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSponge_le M sys (singleVariant sys B) θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs htwo hfslots hslots hcommit
      hquery hwidth hpcs hε h0 (queryBound_experimentTensorStarkSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyTensorSponge_good s₀ M sys θ B hfixed hheightOk hshards hN hcast hθ hgood hf
    (attempt a) hcomp hacc hcov).1 hviol

/-- **Incremental-sponge (`c = 3 / 2`) lookup balance for `Stark.verifyTensor`.** -/
theorem soundness_verifyTensorSponge_lookups [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs) (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : Supported M sys θ v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (starkTensorCoord M sys hs)
            θ hs.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttempt F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorSpongeAccepts s₀ M sys f (attempt out.1) = true ∧ Covered B (attempt out.1) ∧
          ¬ LookupsBalancedTensorSponge M sys θ B l (attempt out.1))
      (experimentTensorStarkSponge s₀ M sys B adv attempt) [] ≤
      (Q + shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSponge_le M sys (singleVariant sys B) θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs htwo hfslots hslots hcommit
      hquery hwidth hpcs hε h0 (queryBound_experimentTensorStarkSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnb⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨hviol, hbal⟩ := verifyTensorSponge_good s₀ M sys θ B hfixed hheightOk hshards hN hcast hθ
    hgood hf (attempt a) hcomp hacc hcov
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero (hbal hnb)
  simp only [verifyTensorSpongeAccepts, verifyTensorAccepts, Stark.verifyTensor,
    Bool.and_eq_true] at hacc
  obtain ⟨⟨hshape, hres⟩, hclaims, -⟩ := hacc
  have hitems : allItems M sys θ
      (M.baseRows (readMsg B (firstMessage sys (attempt a).proof (attempt a).claims)
        (spongeCommittedRow l)).2) (attempt a).preamble =
      headerItems M sys θ
        (M.baseRows (readMsg B (firstMessage sys (attempt a).proof (attempt a).claims)
          (spongeCommittedRow l)).2)
        ⟨(attempt a).proof.active, (attempt a).proof.stage1Commit, (attempt a).proof.logDegrees,
          (attempt a).claims⟩ := by
    rw [allItems]; exact (List.append_nil _).trans (List.flatMap_singleton _ _)
  rw [hitems] at hne hsum
  have hdigs := digestsOf_firstMessage (EF := EF) sys B hshards (attempt a).proof (attempt a).claims
  have hlast := toModel_residualT M sys θ (com := M.baseRows (spongeCommittedRow l))
    (hdr := ⟨(attempt a).proof.active, (attempt a).proof.stage1Commit,
      (attempt a).proof.logDegrees, (attempt a).claims⟩)
    (β := (lookupOfTensor M sys (spongeToFS s₀ f) (attempt a)).1)
    (γ := (lookupOfTensor M sys (spongeToFS s₀ f) (attempt a)).2)
    hplain h2 hshape rfl rfl rfl
    (baseRows_readMsgT M B _ (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self))
    (fun root hroot => baseRows_readMsgT M B _
      (by rw [hdigs, hroot]; exact List.mem_append_left _ List.mem_cons_self))
    htwo hclaims hviol hne
  exact hsum (hlast.symm.trans (((M.ext.beq_iff _ _).mp hres).trans M.ext.map_zero))

/-! ### Multi-shard batch (`Stark.verifyBatchTensor`, `c = 3 / 2`) -/

/-- **`Stark.verifyBatchTensor` against an incremental sponge oracle `f`.** -/
noncomputable def batchTensorSpongeAccepts (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (a : BAttempt F EF D) : Bool :=
  batchTensorAccepts M sys (spongeToFS s₀ f) a

/-- Multi-shard constraint violation against `spongeCommittedRow l`. -/
def BatchViolatesTensorSponge (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttempt F EF D) : Prop :=
  ∃ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D (Array (List D)) (Array (List D))),
    a.preamble.headers[i]? = some hdr ∧ a.proofs[i]? = some proof ∧
    ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
      proof.stage1Commit proof.stage2Commit proof.quotientCommit
      (M.ext.toModel (batchLookupOfTensor M sys (spongeToFS s₀ f) a).1)
      (M.ext.toModel (batchLookupOfTensor M sys (spongeToFS s₀ f) a).2)
      (M.ext.toModel (claimsAccumulator (batchLookupOfTensor M sys (spongeToFS s₀ f) a).1
        (batchLookupOfTensor M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel)

/-- Batch lookup balance against `spongeCommittedRow l`. -/
def BatchLookupsBalancedTensorSponge (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : BAttempt F EF D) : Prop :=
  Balanced (allItems M sys θ
    (M.baseRows (readMsg B (batchFirstMessage sys a.preamble : RawMsg F EF D)
      (spongeCommittedRow l)).2) a.preamble)

/-- Sequential sponge verification queries of a batch of unpruned shards. -/
noncomputable def shardsCompTensorSponge (m0 : RawMsg F EF D) :
    List (Proof F EF D (Array (List D)) (Array (List D))) → ℕ →
      OracleComp (STAnsSponge F EF D K fslots slots width) Bool
  | [], _ => .pure true
  | proof :: rest, i =>
    (shardCompTensorSponge s₀ M sys B proof m0 [observeNat i]).bind fun b =>
      (shardsCompTensorSponge m0 rest (i + 1)).bind fun b' => .pure (b && b')

/-- Batch soundness experiment for `Stark.verifyBatchTensor` on an incremental sponge oracle. -/
noncomputable def batchExperimentTensorStarkSponge {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → BAttempt F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (shardsCompTensorSponge s₀ M sys B (batchFirstMessage sys (attempt a).preamble)
      ((attempt a).proofs.toList.take B.shards) 0).bind fun b => .pure (a, b)

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardsCompTensorSponge (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (Array (List D)) (Array (List D)))) (i : ℕ) :
    (shardsCompTensorSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B m0 proofs i).QueryBound
      (proofs.length * shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  induction proofs generalizing i with
  | nil => exact queryBound_pure _ _
  | cons proof rest ih =>
    have h : (shardsCompTensorSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ M sys B m0 (proof :: rest) i).QueryBound
        (shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          (rest.length * shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) + 0)) :=
      (queryBound_shardCompTensorSponge s₀ M sys B proof m0 _).bind fun _ =>
        (ih (i + 1)).bind fun _ => queryBound_pure _ _
    exact h.mono (by rw [List.length_cons, Nat.succ_mul]; omega)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_batchExperimentTensorStarkSponge {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttempt F EF D) :
    (batchExperimentTensorStarkSponge s₀ M sys B adv attempt).QueryBound
      (Q + B.shards * shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    ((queryBound_shardsCompTensorSponge s₀ M sys B _ _ 0).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))).bind fun _ => queryBound_pure _ 0

private theorem outcome_shardsCompTensorSponge (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (Array (List D)) (Array (List D)))) (i₀ : ℕ)
    {l l' : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (h : Outcome (shardsCompTensorSponge s₀ M sys B m0 proofs i₀) l b l') (k : ℕ)
    {proof : Proof F EF D (Array (List D)) (Array (List D))} (hk : proofs[k]? = some proof) :
    ∃ (l₀ : Log (STAnsSponge F EF D K fslots slots width)) (b' : Bool)
      (l₁ : Log (STAnsSponge F EF D K fslots slots width)),
      Outcome (shardCompTensorSponge s₀ M sys B proof m0 [observeNat (i₀ + k)]) l₀ b' l₁ ∧
        l₁ <+: l' := by
  induction proofs generalizing i₀ l b k with
  | nil => exact absurd hk (by simp)
  | cons p rest ih =>
    rw [shardsCompTensorSponge] at h
    obtain ⟨b₁, l₁, h₁, h⟩ := outcome_bind.mp h
    obtain ⟨b₂, l₂, h₂, h₃⟩ := outcome_bind.mp h
    obtain ⟨-, rfl⟩ := h₃
    cases k with
    | zero =>
      obtain rfl : p = proof := by simpa using hk
      exact ⟨l, b₁, l₁, h₁, h₂.prefix⟩
    | succ k =>
      obtain ⟨l₀, b', l₁', h', hp⟩ := ih (i₀ + 1) h₂ k (by simpa using hk)
      have e : i₀ + 1 + k = i₀ + (k + 1) := by omega
      rw [e] at h'
      exact ⟨l₀, b', l₁', h', hp⟩

/-- Deterministic batch sponge soundness (`Stark.verifyBatchTensor`). -/
theorem verifyBatchTensorSponge_good (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorL M sys (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttempt F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorSponge s₀ M sys B (batchFirstMessage sys a.preamble)
      (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorSpongeAccepts s₀ M sys f a = true) (hcov : BatchCovered B a) {i : ℕ}
    {hdr : ShardHeader F D} {proof : Proof F EF D (Array (List D)) (Array (List D))}
    (hhdr : a.preamble.headers[i]? = some hdr) (hproof : a.proofs[i]? = some proof) :
    ¬ ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel (batchLookupOfTensor M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensor M sys (spongeToFS s₀ f) a).2)
        (M.ext.toModel (claimsAccumulator (batchLookupOfTensor M sys (spongeToFS s₀ f) a).1
          (batchLookupOfTensor M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (¬ BatchLookupsBalancedTensorSponge M sys θ B l a →
        ((balPoly (allItems M sys θ
          (M.baseRows (readMsg B (batchFirstMessage sys a.preamble : RawMsg F EF D)
            (spongeCommittedRow l)).2) a.preamble)).eval
            (C (M.ext.toModel (batchLookupOfTensor M sys (spongeToFS s₀ f) a).1))).eval
          (M.ext.toModel (batchLookupOfTensor M sys (spongeToFS s₀ f) a).2) ≠ 0) := by
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorAccepts M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall i hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have hi : i < B.shards :=
    lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hhdr).1 hcov.shards
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.shards
  have hk : (a.proofs.toList.take B.shards)[i]? = some proof := by
    rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hproof
  obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ := outcome_shardsCompTensorSponge s₀ M sys B _ _ 0 hout i hk
  rw [Nat.zero_add] at hcomp
  have a0 : UAtTensor (fun j => nextMsgTensor M sys proof
        (batchFirstMessage sys a.preamble) [observeNat i] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys proof (batchFirstMessage sys a.preamble) [observeNat i]) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys a.preamble)) 0 (batchFirstMessage sys a.preamble) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (batchFirstMessage sys a.preamble)
    (ms := fun j => nextMsgTensor M sys proof (batchFirstMessage sys a.preamble) [observeNat i] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys proof (batchFirstMessage sys a.preamble) [observeNat i]) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hs' := hs.observe (spongeToFS s₀ f) M.toFieldModel (observeNat i)
  have hshard : (batchVariant (EF := EF) sys B N).shard
      (nextMsgTensor M sys proof (batchFirstMessage sys a.preamble) [observeNat i] 2
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys proof (batchFirstMessage sys a.preamble) [observeNat i]) 2)) = i :=
    batchVariant_shard M.base sys B hcast _ (hi.le.trans hN.shards) _
  exact shard_goodTensorSponge s₀ M sys θ B (batchVariant sys B N) hfixed hheightOk hθ hgood hf
    proof (batchFirstMessage sys a.preamble) [observeNat i] hm0
    (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre (hdr := hdr)
    (by rw [hshard]; exact hhdr) hactive hstage1 hlogs
    (by
      rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs' rfl hcheck

/-- **Incremental-sponge (`c = 3 / 2`) soundness of `Stark.verifyBatchTensor`** under any
tensor-PCS `RbrSound` bound `εpcs`. Collision term `3 * N ^ 2 / (2 * |D|)` is completely
independent of `B.shards` and `maxRounds`! -/
theorem soundness_verifyBatchTensorSponge [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs) (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : Supported M sys θ v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (starkTensorCoord M sys hs)
            θ hs.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttempt F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCovered B (attempt out.1) ∧
          BatchViolatesTensorSponge s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorStarkSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSponge_le M sys (batchVariant sys B N) θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs htwo hfslots hslots hcommit
      hquery hwidth hpcs hε h0 (queryBound_batchExperimentTensorStarkSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, i, hdr, proof, hhdr, hproof, hfail⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyBatchTensorSponge_good s₀ M sys θ B hfixed hheightOk hN hcast hθ hgood hf
    (attempt a) hcomp hacc hcov hhdr hproof).1 hfail

/-- **Incremental-sponge (`c = 3 / 2`) lookup balance for `Stark.verifyBatchTensor`.** -/
theorem soundness_verifyBatchTensorSponge_lookups [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs) (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : Supported M sys θ v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (starkTensorCoord M sys hs)
            θ hs.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttempt F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCovered B (attempt out.1) ∧
          ¬ BatchLookupsBalancedTensorSponge M sys θ B l (attempt out.1))
      (batchExperimentTensorStarkSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSponge_le M sys (batchVariant sys B N) θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs htwo hfslots hslots hcommit
      hquery hwidth hpcs hε h0 (queryBound_batchExperimentTensorStarkSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnb⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorAccepts M sys hacc
  obtain ⟨hne0, hmsgs, hclaims, hzero⟩ := sums_of_batchTensorAcceptsS M sys hacc
  have hshardGood := fun {i : ℕ} {hdr : ShardHeader F D}
      {proof : Proof F EF D (Array (List D)) (Array (List D))}
      (hhdr : (attempt a).preamble.headers[i]? = some hdr)
      (hproof : (attempt a).proofs[i]? = some proof) =>
    verifyBatchTensorSponge_good s₀ M sys θ B hfixed hheightOk hN hcast hθ hgood hf (attempt a)
      hcomp hacc hcov hhdr hproof
  have h0' : 0 < (attempt a).preamble.headers.size := Nat.pos_of_ne_zero hne0
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero
    ((hshardGood (Array.getElem?_eq_getElem h0') (Array.getElem?_eq_getElem (hsz ▸ h0'))).2 hnb)
  have hdigs := digestsOf_batchFirstMessage (EF := EF) sys B hcov.shards
  have hshard : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D (Array (List D)) (Array (List D))),
      (attempt a).preamble.headers.toList[i]? = some hdr →
      (attempt a).proofs.toList[i]? = some proof →
      M.ext.toModel (Stark.residual proof) =
        lookupSum (M.ext.toModel (batchLookupOfTensor M sys (spongeToFS s₀ f) (attempt a)).1)
          (M.ext.toModel (batchLookupOfTensor M sys (spongeToFS s₀ f) (attempt a)).2)
          (headerItems M sys θ
            (M.baseRows (readMsg B (batchFirstMessage sys (attempt a).preamble : RawMsg F EF D)
              (spongeCommittedRow l)).2) hdr) := by
    intro i hdr proof hhdr hproof
    rw [Array.getElem?_toList] at hhdr hproof
    obtain ⟨hshape, hactive, hstage1, hlogs, -⟩ := hall i hdr proof hhdr hproof
    have hmem : hdr ∈ (attempt a).preamble.headers := Array.mem_of_getElem? hhdr
    refine toModel_residualT M sys θ (com := M.baseRows (spongeCommittedRow l)) hplain h2 hshape
      hactive hstage1 hlogs (baseRows_readMsgT M B _ ?_) (fun root hroot => baseRows_readMsgT M B _ ?_)
      htwo (hclaims i hdr proof hhdr hproof) (hshardGood hhdr hproof).1 fun it hit => hne it ?_
    · rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩)
    · rw [hdigs, hroot]
      exact List.mem_append_left _ List.mem_cons_self
    · rw [allItems]
      exact List.mem_append_left _
        (List.mem_flatMap.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, hit⟩)
  have hm : M.ext.toModel (messagesAccumulator
      (batchLookupOfTensor M sys (spongeToFS s₀ f) (attempt a)).1
      (batchLookupOfTensor M sys (spongeToFS s₀ f) (attempt a)).2
      ((attempt a).preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel (batchLookupOfTensor M sys (spongeToFS s₀ f) (attempt a)).1)
        (M.ext.toModel (batchLookupOfTensor M sys (spongeToFS s₀ f) (attempt a)).2)
        ((attempt a).preamble.messages.toList.map fun m =>
          (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  have hfold := toModel_foldl_residualT M _ _ (headerItems M sys θ _)
    (attempt a).preamble.headers.toList (attempt a).proofs.toList
    (by rw [Array.length_toList, Array.length_toList, hsz]) hshard
    (messagesAccumulator (batchLookupOfTensor M sys (spongeToFS s₀ f) (attempt a)).1
      (batchLookupOfTensor M sys (spongeToFS s₀ f) (attempt a)).2
      ((attempt a).preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
  refine hsum ?_
  rw [allItems, lookupSum_append, add_comm, ← hm, ← hfold, Array.foldl_toList]
  exact ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero

/-- Unconditional UD sponge (`c = 3 / 2`) soundness of `Stark.verifyTensor`. -/
theorem soundness_verifyTensorSponge_ud [Fintype K] [Fintype D] [Nonempty D] {δ : ℝ}
    (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttempt F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorSpongeAccepts s₀ M sys f (attempt out.1) = true ∧ Covered B (attempt out.1) ∧
          ViolatesTensorSponge s₀ M sys (1 - δ) l f (attempt out.1))
      (experimentTensorStarkSponge s₀ M sys B adv attempt) [] ≤
      (Q + shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrTensor M sys B δ +
        3 * ((Q + shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyTensorSponge s₀ M sys (1 - δ) B hfixed hheightOk hshards hN hcast (by linarith)
    (pcsErrTensor_nonneg (K := K) sys M.extData.d hδ) htwo hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensor_ud M sys hδ hrate.le v hs.active hs)
    (roundErr_le_starkErrTensor M sys B δ) (starkErrTensor_nonneg M sys B hδ) hadv attempt

/-- Unconditional UD sponge (`c = 3 / 2`) soundness of `Stark.verifyBatchTensor`. -/
theorem soundness_verifyBatchTensorSponge_ud [Fintype K] [Fintype D] [Nonempty D] {δ : ℝ}
    (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttempt F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCovered B (attempt out.1) ∧
          BatchViolatesTensorSponge s₀ M sys (1 - δ) l f (attempt out.1))
      (batchExperimentTensorStarkSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrTensor M sys B δ +
        3 * ((Q + B.shards * shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorSponge s₀ M sys (1 - δ) B hfixed hheightOk hN hcast (by linarith)
    (pcsErrTensor_nonneg (K := K) sys M.extData.d hδ) htwo hfslots hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensor_ud M sys hδ hrate.le v hs.active hs)
    (roundErr_le_starkErrTensor M sys B δ) (starkErrTensor_nonneg M sys B hδ) hadv attempt

/-- Unconditional UD sponge (`c = 3 / 2`) lookup balance of `Stark.verifyTensor`. -/
theorem soundness_verifyTensorSponge_lookups_ud [Fintype K] [Fintype D] [Nonempty D] {δ : ℝ}
    (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttempt F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorSpongeAccepts s₀ M sys f (attempt out.1) = true ∧ Covered B (attempt out.1) ∧
          ¬ LookupsBalancedTensorSponge M sys (1 - δ) B l (attempt out.1))
      (experimentTensorStarkSponge s₀ M sys B adv attempt) [] ≤
      (Q + shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrTensor M sys B δ +
        3 * ((Q + shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyTensorSponge_lookups s₀ M sys (1 - δ) B hplain h2 hfixed hheightOk hshards hN
    hcast (by linarith) (pcsErrTensor_nonneg (K := K) sys M.extData.d hδ) htwo hfslots hslots
    hcommit hquery hwidth (fun v hs => rbrSound_pcsTensor_ud M sys hδ hrate.le v hs.active hs)
    (roundErr_le_starkErrTensor M sys B δ) (starkErrTensor_nonneg M sys B hδ) hadv attempt

/-- Unconditional UD sponge (`c = 3 / 2`) lookup balance of `Stark.verifyBatchTensor`. -/
theorem soundness_verifyBatchTensorSponge_lookups_ud [Fintype K] [Fintype D] [Nonempty D] {δ : ℝ}
    (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttempt F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCovered B (attempt out.1) ∧
          ¬ BatchLookupsBalancedTensorSponge M sys (1 - δ) B l (attempt out.1))
      (batchExperimentTensorStarkSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrTensor M sys B δ +
        3 * ((Q + B.shards * shardQueriesSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorSponge_lookups s₀ M sys (1 - δ) B hplain h2 hfixed hheightOk hN hcast
    (by linarith) (pcsErrTensor_nonneg (K := K) sys M.extData.d hδ) htwo hfslots hslots hcommit
    hquery hwidth (fun v hs => rbrSound_pcsTensor_ud M sys hδ hrate.le v hs.active hs)
    (roundErr_le_starkErrTensor M sys B δ) (starkErrTensor_nonneg M sys B hδ) hadv attempt

end BinarySponge

/-! ## 3. Binary-Arity Pruned-MMCS (`prunedMmcs`) Incremental Sponge Soundness (`c = 3 / 2`) -/

section BinaryPrunedSponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- Hash-only version of `restoreShardPathsM` for lifting via `mapHashToSponge`. -/
noncomputable def restoreShardPathsHashM
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))) :
    OracleComp (HashOnlyAnswer K D) (Option (Array (Array (List D)) × Array (Array (List D)))) :=
  let shape := starkShape sys M.extData.d pproof.active pproof.logDegrees
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ htwo)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  let basePf := modelProof M.toFieldModel sys.fri shape (pproof.withPaths #[] #[]).openingProof
  let ζ := rep M (tFieldAt (chalsOf t) 3)
  let msg0 := view M.toFieldModel sys.fri shape
    (messages sys.fri shape
      ((openingClaims sys pproof ζ).map (·.commitment))
      (claimPoints (openingClaims sys pproof ζ))
      (claimValues (openingClaims sys pproof ζ)) pproof.openingProof 0)
  let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 4)
  let β := fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0
  let idx := fun k : Fin P.queries => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
  let inComp := mapM_oc (fun b : Fin P.batches =>
    let dims := P.dims b
    let indices := Array.ofFn fun k : Fin P.queries =>
      idx k >>> (P.n - Merkle.maxLogHeight dims.toList)
    let rows := Array.ofFn (basePf.inputRows b)
    let ppr : PrunedPaths D :=
      match pproof.openingProof.inputOpenings[b.val]? with
      | some o => o.openingProof
      | none => ⟨#[]⟩
    restorePathsM (Msg := Empty) (Chal := fun _ => PUnit) dims indices rows ppr)
    (List.finRange P.batches)
  let comComp := mapM_oc (fun i : ℕ =>
    let dims := P.commitDims i
    let indices := Array.ofFn fun k : Fin P.queries => idx k >>> (i + 1)
    let rows := Array.ofFn fun k : Fin P.queries =>
      #[P.encRow #[(P.commitRowTensor W Mopen (tensorCoord sys.fri shape) basePf msg0 rT β (idx k) k i).1,
          (P.commitRowTensor W Mopen (tensorCoord sys.fri shape) basePf msg0 rT β (idx k) k i).2]]
    let ppr : PrunedPaths D :=
      match pproof.openingProof.commitPhaseOpenings[i]? with
      | some o => o.openingProof
      | none => ⟨#[]⟩
    restorePathsM (Msg := Empty) (Chal := fun _ => PUnit) dims indices rows ppr)
    (List.range P.rounds)
  inComp.bind fun inOpts =>
    comComp.bind fun comOpts =>
      match inOpts.mapM id, comOpts.mapM id with
      | some inPaths, some comPaths => .pure (some (inPaths.toArray, comPaths.toArray))
      | _, _ => .pure none

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem run_restoreShardPathsHashM
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))) :
    (mapHashToSponge (restoreShardPathsHashM M sys pproof htwo t)).run f =
      (restoreShardPathsM M sys pproof htwo t).run (spongeToFS s₀ f) := by
  rw [run_mapHashToSponge]
  unfold restoreShardPathsHashM restoreShardPathsM
  simp only [run_bind, run_mapM_oc, run_restorePathsM, hasherOf_spongeToFS]
  generalize List.mapM (m := Option) id (List.map _ (List.finRange _)) = x
  generalize List.mapM (m := Option) id (List.map _ (List.range _)) = y
  cases x <;> cases y <;> rfl

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_restoreShardPathsHashM
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))) :
    (restoreShardPathsHashM M sys pproof htwo t).QueryBound
      (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d pproof.active pproof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).verifierQueries := by
  unfold restoreShardPathsHashM
  dsimp only
  set P := modelParams M.toFieldModel sys.fri
    (starkShape sys M.extData.d pproof.active pproof.logDegrees) (M.wellFormed sys.fri _ htwo)
  refine (QueryBound.bind
    (n := P.batches * (P.queries * (3 * P.n + 1)))
    (m := P.rounds * (P.queries * (3 * P.n + 1)) + 0)
    ?_ fun _ =>
      QueryBound.bind (n := P.rounds * (P.queries * (3 * P.n + 1))) (m := 0)
        ?_ fun _ => ?_).mono ?_
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1)) (fun b => by
      refine (queryBound_restorePathsM _ _ _ _).mono ?_
      rw [Array.size_ofFn]
      have hle := P.height_le b
      dsimp only [P] at hle ⊢
      exact Nat.mul_le_mul_left _ (by omega)) (List.finRange _)).mono ?_
    rw [List.length_finRange]
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1)) (fun i => by
      refine (queryBound_restorePathsM _ _ _ _).mono ?_
      rw [Array.size_ofFn]
      have hdim : Merkle.maxLogHeight (P.commitDims i).toList ≤ P.n := by
        simp only [Compiled.Params.commitDims, List.toList_toArray, Merkle.maxLogHeight]
        omega
      dsimp only [P] at hdim ⊢
      exact Nat.mul_le_mul_left _ (by omega)) (List.range _)).mono ?_
    rw [List.length_range]
  · split <;> exact queryBound_pure _ 0
  · dsimp only [P]; simp only [Compiled.Params.verifierQueries]; ring_nf; omega

/-- Oracle queries of verifying one pruned binary tensor STARK shard on a sponge oracle. -/
noncomputable def shardCompTensorPrunedSponge
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) Bool :=
  if h : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) then
    let shape := starkShape sys M.extData.d pproof.active pproof.logDegrees
    let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri _ h)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    (deriveSpongeA s₀ (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) (starkSpongeDigCap B)
      (4 + (P.rounds + 2))).bind fun
      | none => .pure false
      | some (_, t) =>
        (mapHashToSponge (restoreShardPathsHashM M sys pproof h t)).bind fun
          | none => .pure false
          | some (inPaths, comPaths) =>
            let proof := pproof.withPaths inPaths comPaths
            mapHashToSponge
              (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen
                (tensorCoord sys.fri shape)
                (modelProof M.toFieldModel sys.fri shape proof.openingProof)
                (fun j => view M.toFieldModel sys.fri shape
                  (messages sys.fri shape
                    ((openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
                    (claimPoints (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
                    (claimValues (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
                    proof.openingProof j))
                (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 4))
                (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0)
                (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
                  (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n))
  else .pure false

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_shardCompTensorPrunedSponge
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D) :
    (shardCompTensorPrunedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B pproof m0 mid).QueryBound
      (shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  unfold shardCompTensorPrunedSponge
  split
  · next h =>
    dsimp only
    let P := modelParams M.toFieldModel sys.fri
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) (M.wellFormed sys.fri _ h)
    have hrounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans h
    have hbatches : P.batches ≤ 4 :=
      length_starkShape_leS sys M.extData.d pproof.active pproof.logDegrees
    have hsteps : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤
        starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
      deriveSpongeQueries_mono _ (by omega)
    have hvq : P.verifierQueries ≤
        (4 + TwoAdicOps.twoAdicity (F := F)) *
          (sys.fri.numQueries * (3 * TwoAdicOps.twoAdicity (F := F) + 1)) := by
      unfold Compiled.Params.verifierQueries
      exact Nat.mul_le_mul (Nat.add_le_add hbatches hrounds)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1))
    refine QueryBound.mono
      ((queryBound_deriveSpongeA s₀ _ _ _).bind (m := P.verifierQueries + P.verifierQueries)
        fun optD => ?_) ?_
    · rcases optD with _ | ⟨_, t⟩
      · exact queryBound_pure _ _
      · refine (queryBound_mapHashToSponge (queryBound_restoreShardPathsHashM M sys pproof h t)).bind
          (m := P.verifierQueries) fun optR => ?_
        rcases optR with _ | ⟨inPaths, comPaths⟩
        · exact queryBound_pure _ _
        · exact queryBound_mapHashToSponge (P.queryBound_verifyWithTensor _ _ _ _ _ _ _ _)
    · exact Nat.add_le_add hsteps (by omega)
  · exact queryBound_pure _ _

/-- Deterministic pruned-MMCS sponge shard soundness (binary arity). -/
theorem shard_goodTensorPrunedSponge (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorL M sys V θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorPrunedSponge s₀ M sys B pproof m0 mid) l₀ b l₁) (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys pproof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) s 2 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensor
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc = true) :
    ¬ ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      (¬ Balanced (allItems M sys θ (M.baseRows (readMsg B m0 (spongeCommittedRow l)).2) pre) →
        ((balPoly (allItems M sys θ (M.baseRows (readMsg B m0 (spongeCommittedRow l)).2) pre)).eval
          (C (M.ext.toModel β))).eval (M.ext.toModel γ) ≠ 0) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    unprune_of_checkAfterChallengesTensor_pruned M sys (spongeToFS s₀ f) pproof m0 mid hshape β γ
      acc s hγ hs hcheck
  have hnextEq : nextMsgTensor (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths inPaths comPaths) m0 mid =
      nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid := by
    funext j t
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => rfl
            | succ _ => rfl
  unfold shardCompTensorPrunedSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgTensor_le M sys B _ m0 mid hm0 hmid j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hl'l : l' <+: l := (hrestOut.prefix.trans (hver.prefix.trans hl₁))
    have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'l)
    have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy (hver.prefix.trans hl₁))
    obtain ⟨_, _, htl_eq, _, _⟩ :=
      outcome_deriveSpongeA (l_fin := l)
        (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) f hder hfl'
        (deriveSpongeQueries_mono _ (by
          have := (modelParams M.toFieldModel sys.fri
            (starkShape sys M.extData.d pproof.active pproof.logDegrees)
            (M.wellFormed sys.fri _ htwo)).rounds_le.trans htwo
          omega))
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl''
      rw [run_restoreShardPathsHashM s₀ M sys f pproof htwo t, htl_eq] at h1
      exact h1.symm.trans hrestRun
    subst hoptEq
    have hshapeU : Stark.shapeOk sys (pproof.withPaths inPaths comPaths) = true := hshape
    rw [← hnextEq] at hder hhdr hβ hγ hs
    exact shard_goodTensorSponge_of_derive_verify s₀ M sys θ B V hfixed hheightOk hθ hgood hf
      (pproof.withPaths inPaths comPaths) m0 mid hm0 hmid htwo hder hrestOut.prefix hver hl₁ hdec
      hpre hhdr hactive hstage1 hlogs hdig hdigFixed hshapeU β γ acc s hβ hγ hs hacc hcheckUnp

/-- **`Stark.verifyTensor` with `prunedMmcs` against an incremental sponge oracle `f`.** -/
noncomputable def verifyTensorPrunedSpongeAccepts
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPruned F EF D) : Bool :=
  verifyTensorPrunedAccepts M sys (spongeToFS s₀ f) a

def ViolatesTensorPrunedSponge (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPruned F EF D) : Prop :=
  ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) a.proof.active a.proof.logDegrees
    a.proof.stage1Commit a.proof.stage2Commit a.proof.quotientCommit
    (M.ext.toModel (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
    (M.ext.toModel (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
    (M.ext.toModel (claimsAccumulator (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 a.claims).2)
    (a.proof.intermediateAccumulators.map M.ext.toModel)

def LookupsBalancedTensorPrunedSponge (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : SAttemptPruned F EF D) : Prop :=
  Balanced (allItems M sys θ
    (M.baseRows (readMsg B (firstMessage sys a.proof a.claims) (spongeCommittedRow l)).2) a.preamble)

noncomputable def experimentTensorStarkPrunedSponge {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → SAttemptPruned F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (shardCompTensorPrunedSponge s₀ M sys B (attempt a).proof
      (firstMessage sys (attempt a).proof (attempt a).claims) []).bind fun b => .pure (a, b)

/-- **`Stark.verifyBatchTensor` with `prunedMmcs` against an incremental sponge oracle `f`.** -/
noncomputable def batchTensorPrunedSpongeAccepts
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPruned F EF D) : Bool :=
  batchTensorPrunedAccepts M sys (spongeToFS s₀ f) a

/-- `batchTensorPrunedSpongeAccepts` with the shape check `shapeOkWith qlog`. -/
noncomputable def batchTensorPrunedSpongeAcceptsWith (qlog : Stark.Circuit F → ℕ)
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPruned F EF D) : Bool :=
  batchTensorPrunedAcceptsWith (qlog := qlog) M sys (spongeToFS s₀ f) a

def BatchViolatesTensorPrunedSponge (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPruned F EF D) : Prop :=
  ∃ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
    a.preamble.headers[i]? = some hdr ∧ a.proofs[i]? = some proof ∧
    ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
      proof.stage1Commit proof.stage2Commit proof.quotientCommit
      (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
      (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
      (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
        (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel)

def BatchLookupsBalancedTensorPrunedSponge (l : Log (STAnsSponge F EF D K fslots slots width))
    (a : BAttemptPruned F EF D) : Prop :=
  Balanced (allItems M sys θ
    (M.baseRows (readMsg B (batchFirstMessage sys a.preamble : RawMsg F EF D)
      (spongeCommittedRow l)).2) a.preamble)

noncomputable def shardsCompTensorPrunedSponge (m0 : RawMsg F EF D) :
    List (Proof F EF D (PrunedPaths D) (PrunedPaths D)) → ℕ →
      OracleComp (STAnsSponge F EF D K fslots slots width) Bool
  | [], _ => .pure true
  | pproof :: rest, i =>
    (shardCompTensorPrunedSponge s₀ M sys B pproof m0 [observeNat i]).bind fun b =>
      (shardsCompTensorPrunedSponge m0 rest (i + 1)).bind fun b' => .pure (b && b')

noncomputable def batchExperimentTensorStarkPrunedSponge {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → BAttemptPruned F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (shardsCompTensorPrunedSponge s₀ M sys B (batchFirstMessage sys (attempt a).preamble)
      ((attempt a).proofs.toList.take B.shards) 0).bind fun b => .pure (a, b)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_experimentTensorStarkPrunedSponge {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned F EF D) :
    (experimentTensorStarkPrunedSponge s₀ M sys B adv attempt).QueryBound
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    (queryBound_shardCompTensorPrunedSponge s₀ M sys B _ _ _).bind fun _ => queryBound_pure _ 0

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardsCompTensorPrunedSponge (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i : ℕ) :
    (shardsCompTensorPrunedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys B m0 proofs i).QueryBound
      (proofs.length * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  induction proofs generalizing i with
  | nil => exact queryBound_pure _ _
  | cons pproof rest ih =>
    have h : (shardsCompTensorPrunedSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ M sys B m0 (pproof :: rest) i).QueryBound
        (shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          (rest.length * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) + 0)) :=
      (queryBound_shardCompTensorPrunedSponge s₀ M sys B pproof m0 _).bind fun _ =>
        (ih (i + 1)).bind fun _ => queryBound_pure _ _
    exact h.mono (by rw [List.length_cons, Nat.succ_mul]; omega)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_batchExperimentTensorStarkPrunedSponge {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt).QueryBound
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    ((queryBound_shardsCompTensorPrunedSponge s₀ M sys B _ _ 0).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))).bind fun _ => queryBound_pure _ 0

theorem outcome_shardsCompTensorPrunedSponge (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i₀ : ℕ)
    {l l' : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (h : Outcome (shardsCompTensorPrunedSponge s₀ M sys B m0 proofs i₀) l b l') (k : ℕ)
    {pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)} (hk : proofs[k]? = some pproof) :
    ∃ (l₀ : Log (STAnsSponge F EF D K fslots slots width)) (b' : Bool)
      (l₁ : Log (STAnsSponge F EF D K fslots slots width)),
      Outcome (shardCompTensorPrunedSponge s₀ M sys B pproof m0 [observeNat (i₀ + k)]) l₀ b' l₁ ∧
        l₁ <+: l' := by
  induction proofs generalizing i₀ l b k with
  | nil => exact absurd hk (by simp)
  | cons p rest ih =>
    rw [shardsCompTensorPrunedSponge] at h
    obtain ⟨b₁, l₁, h₁, h⟩ := outcome_bind.mp h
    obtain ⟨b₂, l₂, h₂, h₃⟩ := outcome_bind.mp h
    obtain ⟨-, rfl⟩ := h₃
    cases k with
    | zero =>
      obtain rfl : p = pproof := by simpa using hk
      exact ⟨l, b₁, l₁, h₁, h₂.prefix⟩
    | succ k =>
      obtain ⟨l₀, b', l₁', h', hp⟩ := ih (i₀ + 1) h₂ k (by simpa using hk)
      have e : i₀ + 1 + k = i₀ + (k + 1) := by omega
      rw [e] at h'
      exact ⟨l₀, b', l₁', h', hp⟩

/-- Deterministic pruned single-shard sponge soundness. -/
theorem verifyTensorPrunedSponge_good (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorL M sys (singleVariant sys B) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorPrunedSponge s₀ M sys B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorPrunedSpongeAccepts s₀ M sys f a = true) (hcov : CoveredPruned B a) :
    ¬ ViolatesTensorPrunedSponge s₀ M sys θ l f a ∧
      (¬ LookupsBalancedTensorPrunedSponge M sys θ B l a →
        ((balPoly (allItems M sys θ
          (M.baseRows (readMsg B (firstMessage sys a.proof a.claims) (spongeCommittedRow l)).2)
          a.preamble)).eval
            (C (M.ext.toModel (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1))).eval
          (M.ext.toModel (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2) ≠ 0) := by
  simp only [verifyTensorPrunedSpongeAccepts, verifyTensorPrunedAccepts, Stark.verifyTensor,
    Bool.and_eq_true] at hacc
  obtain ⟨⟨hshape, -⟩, -, hcheck⟩ := hacc
  have hhdr := headerOk_of_shapeOkS sys B hshape hcov.claims hcov.claim_len
  have hdec : (singleVariant (EF := EF) sys B).dec0 (firstMessage sys a.proof a.claims) =
      some a.preamble := by
    rw [firstMessage_eq]
    exact singleVariant_dec0 M.base hN hcast hhdr
  have hpre : PreOk sys B a.preamble :=
    ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
  have hm0 := digestsIn_firstMessage_le (EF := EF) sys B hshards a.proof a.claims
  have a0 : UAtTensor (fun j => nextMsgTensor M sys (a.proof.withPaths #[] #[])
        (firstMessage sys a.proof a.claims) [] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (a.proof.withPaths #[] #[])
            (firstMessage sys a.proof a.claims) []) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims)) 0 (firstMessage sys a.proof a.claims) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (firstMessage sys a.proof a.claims)
    (ms := fun j => nextMsgTensor M sys (a.proof.withPaths #[] #[])
      (firstMessage sys a.proof a.claims) [] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (a.proof.withPaths #[] #[])
          (firstMessage sys a.proof a.claims) []) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  exact shard_goodTensorPrunedSponge s₀ M sys θ B (singleVariant sys B) hfixed hheightOk hθ hgood
    hf a.proof (firstMessage sys a.proof a.claims) [] hm0 (fun o ho => absurd ho List.not_mem_nil)
    hout (List.prefix_refl l) hdec hpre
    (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩) rfl rfl rfl rfl
    (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs rfl hcheck

/-- Deterministic pruned batch sponge soundness. -/
theorem verifyBatchTensorPrunedSponge_good (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorL M sys (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorPrunedSponge s₀ M sys B (batchFirstMessage sys a.preamble)
      (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorPrunedSpongeAccepts s₀ M sys f a = true) (hcov : BatchCoveredPruned B a)
    {i : ℕ} {hdr : ShardHeader F D} {proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)}
    (hhdr : a.preamble.headers[i]? = some hdr) (hproof : a.proofs[i]? = some proof) :
    ¬ ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
        (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (¬ BatchLookupsBalancedTensorPrunedSponge M sys θ B l a →
        ((balPoly (allItems M sys θ
          (M.baseRows (readMsg B (batchFirstMessage sys a.preamble : RawMsg F EF D)
            (spongeCommittedRow l)).2) a.preamble)).eval
            (C (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1))).eval
          (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2) ≠ 0) := by
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorPrunedAccepts M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall i hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have hi : i < B.shards :=
    lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hhdr).1 hcov.shards
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.shards
  have hk : (a.proofs.toList.take B.shards)[i]? = some proof := by
    rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hproof
  obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
    outcome_shardsCompTensorPrunedSponge s₀ M sys B _ _ 0 hout i hk
  rw [Nat.zero_add] at hcomp
  have a0 : UAtTensor (fun j => nextMsgTensor M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat i] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat i]) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys a.preamble)) 0 (batchFirstMessage sys a.preamble) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (batchFirstMessage sys a.preamble)
    (ms := fun j => nextMsgTensor M sys (proof.withPaths #[] #[])
      (batchFirstMessage sys a.preamble) [observeNat i] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (proof.withPaths #[] #[])
          (batchFirstMessage sys a.preamble) [observeNat i]) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hs' := hs.observe (spongeToFS s₀ f) M.toFieldModel (observeNat i)
  have hshard : (batchVariant (EF := EF) sys B N).shard
      (nextMsgTensor M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat i] 2
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat i]) 2)) = i :=
    batchVariant_shard M.base sys B hcast _ (hi.le.trans hN.shards) _
  exact shard_goodTensorPrunedSponge s₀ M sys θ B (batchVariant sys B N) hfixed hheightOk hθ hgood
    hf proof (batchFirstMessage sys a.preamble) [observeNat i] hm0
    (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre (hdr := hdr)
    (by rw [hshard]; exact hhdr) hactive hstage1 hlogs
    (by
      rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs' rfl hcheck

/-- **Incremental-sponge (`c = 3 / 2`) soundness of pruned `Stark.verifyTensor`** under any
tensor-PCS `RbrSound` bound `εpcs`. -/
theorem soundness_verifyTensorPrunedSponge [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs) (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : Supported M sys θ v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (starkTensorCoord M sys hs)
            θ hs.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          CoveredPruned B (attempt out.1) ∧
          ViolatesTensorPrunedSponge s₀ M sys θ l f (attempt out.1))
      (experimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSponge_le M sys (singleVariant sys B) θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs htwo hfslots hslots hcommit
      hquery hwidth hpcs hε h0 (queryBound_experimentTensorStarkPrunedSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyTensorPrunedSponge_good s₀ M sys θ B hfixed hheightOk hshards hN hcast hθ hgood hf
    (attempt a) hcomp hacc hcov).1 hviol

/-- **Incremental-sponge (`c = 3 / 2`) soundness of pruned `Stark.verifyBatchTensor`** under any
tensor-PCS `RbrSound` bound `εpcs`. -/
theorem soundness_verifyBatchTensorPrunedSponge [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs) (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : Supported M sys θ v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (starkTensorCoord M sys hs)
            θ hs.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesTensorPrunedSponge s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSponge_le M sys (batchVariant sys B N) θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs htwo hfslots hslots hcommit
      hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorStarkPrunedSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, i, hdr, proof, hhdr, hproof, hfail⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyBatchTensorPrunedSponge_good s₀ M sys θ B hfixed hheightOk hN hcast hθ hgood hf
    (attempt a) hcomp hacc hcov hhdr hproof).1 hfail

/-- **Incremental-sponge (`c = 3 / 2`) lookup balance for pruned `Stark.verifyBatchTensor`.** -/
theorem soundness_verifyBatchTensorPrunedSponge_lookups [Fintype K] [Fintype D] [Nonempty D]
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs) (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : Supported M sys θ v),
      RbrSound (hs.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.params.ldt hs.params.shift (starkTensorCoord M sys hs)
            θ hs.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          ¬ BatchLookupsBalancedTensorPrunedSponge M sys θ B l (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSponge_le M sys (batchVariant sys B N) θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs htwo hfslots hslots hcommit
      hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorStarkPrunedSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnb⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorPrunedAccepts M sys hacc
  have hsums : (attempt a).preamble.headers.size ≠ 0 ∧
      (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1
        (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2
        ((attempt a).preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true ∧
      (∀ (i : ℕ) (hdr : ShardHeader F D)
        (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
        (attempt a).preamble.headers[i]? = some hdr → (attempt a).proofs[i]? = some proof →
        (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2 hdr.claims).1 = true) ∧
      ((attempt a).proofs.foldl (fun total proof => total + Stark.residual proof)
        (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2
          ((attempt a).preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) =
        true := by
    have hacc' := hacc
    simp only [batchTensorPrunedSpongeAccepts, batchTensorPrunedAccepts, Stark.verifyBatchTensor,
      Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hacc'
    obtain ⟨⟨hne, -⟩, ⟨hmsgs, hall'⟩, hzero⟩ := hacc'
    refine ⟨hne, hmsgs, fun i hdr proof hhdr hproof => ?_, hzero⟩
    have hmem : ((hdr, proof), i) ∈
        ((attempt a).preamble.headers.toList.zip (attempt a).proofs.toList).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hhdr, hproof⟩
    have h := hall' _ hmem
    simp only [Stark.shardOkTensor, Bool.and_eq_true] at h
    exact h.2.1
  obtain ⟨hne0, hmsgs, hclaims, hzero⟩ := hsums
  have hshardGood := fun {i : ℕ} {hdr : ShardHeader F D}
      {proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)}
      (hhdr : (attempt a).preamble.headers[i]? = some hdr)
      (hproof : (attempt a).proofs[i]? = some proof) =>
    verifyBatchTensorPrunedSponge_good s₀ M sys θ B hfixed hheightOk hN hcast hθ hgood hf
      (attempt a) hcomp hacc hcov hhdr hproof
  have h0' : 0 < (attempt a).preamble.headers.size := Nat.pos_of_ne_zero hne0
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero
    ((hshardGood (Array.getElem?_eq_getElem h0') (Array.getElem?_eq_getElem (hsz ▸ h0'))).2 hnb)
  have hdigs := digestsOf_batchFirstMessage (EF := EF) sys B hcov.shards
  have hshard : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      (attempt a).preamble.headers.toList[i]? = some hdr →
      (attempt a).proofs.toList[i]? = some proof →
      M.ext.toModel (Stark.residual proof) =
        lookupSum (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1)
          (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2)
          (headerItems M sys θ
            (M.baseRows (readMsg B (batchFirstMessage sys (attempt a).preamble : RawMsg F EF D)
              (spongeCommittedRow l)).2) hdr) := by
    intro i hdr proof hhdr hproof
    rw [Array.getElem?_toList] at hhdr hproof
    obtain ⟨hshape, hactive, hstage1, hlogs, -⟩ := hall i hdr proof hhdr hproof
    have hmem : hdr ∈ (attempt a).preamble.headers := Array.mem_of_getElem? hhdr
    refine toModel_residualT M sys θ (com := M.baseRows (spongeCommittedRow l)) hplain h2 hshape
      hactive hstage1 hlogs (baseRows_readMsgT M B _ ?_) (fun root hroot => baseRows_readMsgT M B _ ?_)
      htwo (hclaims i hdr proof hhdr hproof) (hshardGood hhdr hproof).1 fun it hit => hne it ?_
    · rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩)
    · rw [hdigs, hroot]
      exact List.mem_append_left _ List.mem_cons_self
    · rw [allItems]
      exact List.mem_append_left _
        (List.mem_flatMap.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, hit⟩)
  have hm : M.ext.toModel (messagesAccumulator
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2
      ((attempt a).preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2)
        ((attempt a).preamble.messages.toList.map fun m =>
          (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  have hfold := toModel_foldl_residualT M _ _ (headerItems M sys θ _)
    (attempt a).preamble.headers.toList (attempt a).proofs.toList
    (by rw [Array.length_toList, Array.length_toList, hsz]) hshard
    (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2
      ((attempt a).preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
  refine hsum ?_
  rw [allItems, lookupSum_append, add_comm, ← hm, ← hfold, Array.foldl_toList]
  exact ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero

/-- Unconditional UD sponge (`c = 3 / 2`) soundness of pruned `Stark.verifyTensor`. -/
theorem soundness_verifyTensorPrunedSponge_ud [Fintype K] [Fintype D] [Nonempty D] {δ : ℝ}
    (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          CoveredPruned B (attempt out.1) ∧
          ViolatesTensorPrunedSponge s₀ M sys (1 - δ) l f (attempt out.1))
      (experimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrTensor M sys B δ +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyTensorPrunedSponge s₀ M sys (1 - δ) B hfixed hheightOk hshards hN hcast
    (by linarith) (pcsErrTensor_nonneg (K := K) sys M.extData.d hδ) htwo hfslots hslots hcommit
    hquery hwidth (fun v hs => rbrSound_pcsTensor_ud M sys hδ hrate.le v hs.active hs)
    (roundErr_le_starkErrTensor M sys B δ) (starkErrTensor_nonneg M sys B hδ) hadv attempt

/-- Unconditional UD sponge (`c = 3 / 2`) soundness of pruned `Stark.verifyBatchTensor`. -/
theorem soundness_verifyBatchTensorPrunedSponge_ud [Fintype K] [Fintype D] [Nonempty D] {δ : ℝ}
    (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesTensorPrunedSponge s₀ M sys (1 - δ) l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrTensor M sys B δ +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPrunedSponge s₀ M sys (1 - δ) B hfixed hheightOk hN hcast
    (by linarith) (pcsErrTensor_nonneg (K := K) sys M.extData.d hδ) htwo hfslots hslots hcommit
    hquery hwidth (fun v hs => rbrSound_pcsTensor_ud M sys hδ hrate.le v hs.active hs)
    (roundErr_le_starkErrTensor M sys B δ) (starkErrTensor_nonneg M sys B hδ) hadv attempt

/-- Unconditional UD sponge (`c = 3 / 2`) lookup balance of pruned `Stark.verifyBatchTensor`. -/
theorem soundness_verifyBatchTensorPrunedSponge_lookups_ud [Fintype K] [Fintype D] [Nonempty D]
    {δ : ℝ} (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          ¬ BatchLookupsBalancedTensorPrunedSponge M sys (1 - δ) B l (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrTensor M sys B δ +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorPrunedSponge_lookups s₀ M sys (1 - δ) B hplain h2 hfixed hheightOk
    hN hcast (by linarith) (pcsErrTensor_nonneg (K := K) sys M.extData.d hδ) htwo hfslots hslots
    hcommit hquery hwidth (fun v hs => rbrSound_pcsTensor_ud M sys hδ hrate.le v hs.active hs)
    (roundErr_le_starkErrTensor M sys B δ) (starkErrTensor_nonneg M sys B hδ) hadv attempt

end BinaryPrunedSponge

/-! ## 4. Multi-Arity Incremental Sponge STARK Soundness (`c = 3 / 2`, Unpruned & Pruned) -/

section MultiAritySponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (θ : ℝ) (B : Bounds)

/-- **Deterministic multi-arity sponge shard soundness:** given `GoodLogSponge` on
`sdoomedTensorMultiL`, a `deriveSpongeA` outcome, and a subsequent `mapHashToSponge
(P.verifyWithTensor ...)` outcome, an accepted shard violates no constraint and its lookup
challenges do not vanish on `balPoly`. -/
theorem shard_goodTensorMultiSponge_of_derive_verify (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiL M sys hcap V θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    {l₀ l' l'' l₁ : Log (STAnsSponge F EF D K fslots slots width)}
    {sc : SpongeChain F EF D K fslots slots width}
    {t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))}
    {b : Bool}
    (hder : Outcome (deriveSpongeA s₀ (nextMsgTensorMulti M sys proof m0 mid) (starkSpongeDigCap B)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))) l₀ (some (sc, t)) l')
    (hl' : l' <+: l'')
    (hver : Outcome (mapHashToSponge ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
      (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShape sys M.extData.d proof.active proof.logDegrees))
      (tensorCoordMulti sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)))
      (modelProofMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees) proof.openingProof)
      (fun j => viewMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (messagesMulti sys.fri
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          ((openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j))
      (tensorChalOfAns (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
        (maxOpeningsPerHeight sys.fri.logBlowup
          (starkShape sys M.extData.d proof.active proof.logDegrees)) (tAnsAt (chalsOf t) 4))
      (fun i => if i < (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds then tFieldAt (chalsOf t) (5 + i) else 0)
      (fun k => (tAnsAt (chalsOf t) (5 + (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (modelParamsMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).n))) l'' b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensorMulti M sys proof m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = proof.active) (hstage1 : hdr.stage1Commit = proof.stage1Commit)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (hdig : proof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensorMulti M sys proof m0 mid j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) s 2
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensorMultiArity
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys proof s β γ acc = true) :
    ¬ ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (¬ Balanced (allItems M sys θ (M.baseRows (readMsg B m0 (spongeCommittedRow l)).2) pre) →
        ((balPoly (allItems M sys θ (M.baseRows (readMsg B m0 (spongeCommittedRow l)).2) pre)).eval
          (C (M.ext.toModel β))).eval (M.ext.toModel γ) ≠ 0) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hstage1 hlogs hacc
  subst hactive hstage1 hlogs
  set fFS := spongeToFS s₀ f
  set next := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width) M sys proof m0 mid
  set ms := fun j => next j (fsTranscriptA fFS next j)
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  set rMax := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  have hl'₁ : l' <+: l₁ := hl'.trans hver.prefix
  have hl'_l : l' <+: l := hl'₁.trans hl₁
  have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
    hf x y (dlookup_of_prefix hxy hl'_l)
  obtain ⟨hsup, hsc_le, htl_eq, _, hcol_sc⟩ :=
    outcome_deriveSpongeA (l_fin := l) (r := rMax) f hder hfl' hr_le
  have hdl := doomedL_of_goodLogSponge hgood (sdoomedTensorMultiL_nil M sys hcap V θ B)
    (hsc_le.trans hr_le) (hsup.of_prefix hl'_l)
  rw [hcol_sc] at hdl
  dsimp only at hdl
  set msgs : List (IMsg F EF D K) := t.msgs.map fun m =>
    (m, fun root => if root ∈ digestsIn m then spongeCommittedRow l root else fun _ _ _ => none)
  have hlen : msgs.length = 4 + (P.rounds + 2) := by
    simp only [msgs, List.length_map, Transcript.length_msgs]; rfl
  have hraw : ∀ j < msgs.length, rawAt msgs j = ms j := fun j hj => by
    have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
    simp only [rawAt, msgs, List.getElem?_map]
    rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
    rfl
  have hcom : ∀ j < msgs.length, comAt msgs j =
      (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root else fun _ _ _ => none) :=
    fun j hj => by
      have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
      simp only [comAt, msgs, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
      rfl
  have hans : ∀ j < msgs.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
    rw [htl_eq]
    exact tAnsAt_chalsOf_fsTranscriptA_S fFS next (hlen ▸ hj)
  have hfield : ∀ j < msgs.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hlast := tLastField_fsTranscriptA_S fFS next
  have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
    fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
  have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l := committedRow_projHashLog l
  have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
    committedRow_projHashLog l₁
  have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
  have hres := shard_goodTensorMulti_of_doomedL M sys hcap V θ B hfixed hheightOk hθ
    (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
    (hasherOf_spongeToFS s₀ f).symm proof m0 mid hmid hdec hpre hhdr rfl htwo rfl hlen hraw
    hans hdl
    (fun root hroot => by
      rw [hcom 0 (by omega), hcom_proj]
      have hmem : root ∈ digestsIn (ms 0) := hroot.elim (fun h => h ▸ hdig) (hdigFixed root)
      exact ite_eq_left hmem)
    (by
      rw [hcom 2 (by omega), hcom_proj]
      have h2eq : ms 2 = .ext γ :: (mid ++ secondMessage proof) := by
        show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
          (mid ++ secondMessage proof) = _
        rw [hlast 1, hγ]; rfl
      have hnil := digestsIn_base_nil hmid
      simp only [digestsIn] at hnil
      have hmem : proof.stage2Commit ∈ digestsIn (ms 2) := by
        simp [h2eq, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map, hnil]
      exact ite_eq_left hmem)
    (by
      rw [hcom 3 (by omega), hcom_proj]
      have hmem : proof.quotientCommit ∈ digestsIn (ms 3) := by
        show proof.quotientCommit ∈ digestsIn [.digest proof.quotientCommit]
        simp [digestsIn]
      exact ite_eq_left hmem)
    (fun k hk => by
      have hkP : k < P.rounds := hk
      have hj : 4 + (k + 1) < msgs.length := by omega
      have hms : ms (4 + (k + 1)) =
          messagesMulti sys.fri arities #[] #[] #[] proof.openingProof (k + 1) := by
        rw [show 4 + (k + 1) = 5 + k by omega, Nat.add_comm 5 k]; rfl
      have hlt : k < arities.length := hk
      have hmem_dig : proof.openingProof.commitPhaseCommits.getD k default ∈ digestsIn (ms (4 + (k + 1))) := by
        rw [hms, messagesMulti, ite_eq_right (Nat.succ_ne_zero k), ite_eq_left (Nat.succ_le_of_lt hlt),
          Nat.add_sub_cancel]
        simp [digestsIn]
      have hmem_msg : ms (4 + (k + 1)) ∈ t.msgs := by
        rw [htl_eq]
        exact List.mem_of_getElem? (getElem?_msgs_fsTranscriptA_S fFS next (hlen ▸ hj))
      have hp₁ : SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) rMax l₁
          (proof.openingProof.commitPhaseCommits.getD k default) :=
        (hpres _ hmem_msg _ hmem_dig).mono hl'₁.subset
      rw [hcom _ hj, hcom_proj₁]
      dsimp only
      rw [ite_eq_left hmem_dig]
      exact spongeCommittedRow_eq_of_prefix hl₁ hgood.2 hp₁)
    hshape β γ acc s hβ hγ (congrArg (rep M) (hfield 3 (by omega))) rfl
    (by
      show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
        (mid ++ secondMessage proof) = _
      rw [hlast 1, hγ]; rfl)
    rfl
    (by
      show List.map Observation.ext (claimValues (openingClaims sys proof
        (rep M (tLastField (fsTranscriptA fFS next 4))))).toList = _
      rw [hlast 3, hfield 3 (by omega)])
    (fun j => by rw [Nat.add_comm 5 j]; rfl)
    hs hacc hcheck
    (congrArg (tensorChalOfAns _ _) (hans 4 (by omega)))
    (fun i => ite_congr rfl (fun hi => have hiP : i < P.rounds := hi; hfield (5 + i) (by omega)) fun _ => rfl)
    (fun k => congrArg (fun u : UTensorAns K fslots slots width => u.bits _ _)
      (hans (5 + P.rounds) (by omega)))
    (outcome_projHashLog hver)
  have hcom0_eq : comAt msgs 0 = (readMsg B m0 (spongeCommittedRow l)).2 := by
    rw [hcom 0 (by omega)]
    funext root
    show (if root ∈ digestsIn m0 then spongeCommittedRow l root else fun _ _ _ => none) =
      if root ∈ digestsOf B m0 then spongeCommittedRow l root else fun _ _ _ => none
    rw [digestsOf_eq_digestsIn B hm0]
  rw [hcom_proj, hcom0_eq] at hres
  exact hres

/-- Hash-only version of `restoreShardPathsMultiM` for lifting via `mapHashToSponge`. -/
noncomputable def restoreShardPathsMultiHashM
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))) :
    OracleComp (HashOnlyAnswer K D) (Option (Array (Array (List D)) × Array (Array (List D)))) :=
  let shape := starkShape sys M.extData.d pproof.active pproof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri _ htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  let W := maxWidth shape
  let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
  let p0 := pproof.withPaths #[] #[]
  let pf0 := modelProofMulti M.toFieldModel sys.fri shape p0.openingProof
  let ζ := rep M (tFieldAt (chalsOf t) 3)
  let msg0 := viewMulti M.toFieldModel sys.fri shape arities
    (messagesMulti sys.fri arities
      ((openingClaims sys pproof ζ).map (·.commitment))
      (claimPoints (openingClaims sys pproof ζ))
      (claimValues (openingClaims sys pproof ζ))
      pproof.openingProof 0)
  let rT := tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 4)
  let βM := fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0
  let idxM : Fin P.queries → ℕ := fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
    (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n
  (mapM_oc (fun b : Fin P.batches =>
      let pruned := match pproof.openingProof.inputOpenings[b.val]? with
        | some o => o.openingProof
        | none => ⟨#[]⟩
      restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
        (P.dims b)
        (Array.ofFn fun k : Fin P.queries =>
          idxM k >>> (P.n - Merkle.maxLogHeight (P.dims b).toList))
        (Array.ofFn (pf0.inputRows b))
        pruned)
    (List.finRange P.batches)).bind fun inOpts =>
    (mapM_oc (fun i : ℕ =>
        let pruned := match pproof.openingProof.commitPhaseOpenings[i]? with
          | some o => o.openingProof
          | none => ⟨#[]⟩
        restorePathsM (Msg := Empty) (Chal := fun _ => PUnit)
          (P.commitDims i)
          (Array.ofFn fun k : Fin P.queries => idxM k >>> P.cum (i + 1))
          (Array.ofFn fun k : Fin P.queries =>
            #[P.encRow (P.commitRowTensor W Mopen (tensorCoordMulti sys.fri shape arities)
                pf0 msg0 rT βM (idxM k) k i)])
          pruned)
      (List.range P.rounds)).bind fun comOpts =>
      match inOpts.mapM id, comOpts.mapM id with
      | some inL, some comL => .pure (some (inL.toArray, comL.toArray))
      | _, _ => .pure none

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem run_restoreShardPathsMultiHashM
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))) :
    (mapHashToSponge (restoreShardPathsMultiHashM M sys hcap pproof htwo t)).run f =
      (restoreShardPathsMultiM M sys hcap pproof htwo t).run (spongeToFS s₀ f) := by
  rw [run_mapHashToSponge]
  unfold restoreShardPathsMultiHashM restoreShardPathsMultiM
  simp only [run_bind, run_mapM_oc, run_restorePathsM, hasherOf_spongeToFS]
  generalize List.mapM (m := Option) id (List.map _ (List.finRange _)) = x
  generalize List.mapM (m := Option) id (List.map _ (List.range _)) = y
  cases x <;> cases y <;> rfl

omit [DecidableEq K] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_restoreShardPathsMultiHashM
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D))
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F))
    (t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))) :
    (restoreShardPathsMultiHashM M sys hcap pproof htwo t).QueryBound
      (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d pproof.active pproof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d pproof.active pproof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).verifierQueries := by
  unfold restoreShardPathsMultiHashM
  dsimp only
  set P := modelParamsMulti M.toFieldModel sys.fri
    (starkShape sys M.extData.d pproof.active pproof.logDegrees)
    (scheduleOfShape sys.fri (starkShape sys M.extData.d pproof.active pproof.logDegrees))
    (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  refine (QueryBound.bind
    (n := P.batches * (P.queries * (3 * P.n + 1)))
    (m := P.rounds * (P.queries * (3 * P.n + 1)) + 0)
    ?_ fun _ =>
      QueryBound.bind (n := P.rounds * (P.queries * (3 * P.n + 1))) (m := 0)
        ?_ fun _ => ?_).mono ?_
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1)) (fun b => by
      refine (queryBound_restorePathsM _ _ _ _).mono ?_
      rw [Array.size_ofFn]
      have hle := P.height_le b
      dsimp only [P] at hle ⊢
      exact Nat.mul_le_mul_left _ (by omega)) (List.finRange _)).mono ?_
    rw [List.length_finRange]
  · refine (queryBound_mapM_oc (q := P.queries * (3 * P.n + 1)) (fun i => by
      refine (queryBound_restorePathsM _ _ _ _).mono ?_
      rw [Array.size_ofFn]
      have hdim : Merkle.maxLogHeight (P.commitDims i).toList ≤ P.n := by
        simp only [Compiled.MultiParams.commitDims, List.toList_toArray, Merkle.maxLogHeight]
        omega
      dsimp only [P] at hdim ⊢
      exact Nat.mul_le_mul_left _ (by omega)) (List.range _)).mono ?_
    rw [List.length_range]
  · split <;> exact queryBound_pure _ 0
  · dsimp only [P]; simp only [Compiled.MultiParams.verifierQueries]; ring_nf; omega

/-- Oracle queries of verifying one pruned multi-arity tensor STARK shard on a sponge oracle. -/
noncomputable def shardCompTensorMultiPrunedSponge
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) Bool :=
  if h : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) then
    let shape := starkShape sys M.extData.d pproof.active pproof.logDegrees
    let arities := scheduleOfShape sys.fri shape
    let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri _ h)
      (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    let W := maxWidth shape
    let Mopen := maxOpeningsPerHeight sys.fri.logBlowup shape
    (deriveSpongeA s₀ (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid)
      (starkSpongeDigCap B) (4 + (P.rounds + 2))).bind fun
      | none => .pure false
      | some (_, t) =>
        (mapHashToSponge (restoreShardPathsMultiHashM M sys hcap pproof h t)).bind fun
          | none => .pure false
          | some (inPaths, comPaths) =>
            let proof := pproof.withPaths inPaths comPaths
            mapHashToSponge
              (P.verifyWithTensor (M' := Empty) (C := fun _ => PUnit) W Mopen
                (tensorCoordMulti sys.fri shape arities)
                (modelProofMulti M.toFieldModel sys.fri shape proof.openingProof)
                (fun j => viewMulti M.toFieldModel sys.fri shape arities
                  (messagesMulti sys.fri arities
                    ((openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
                    (claimPoints (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
                    (claimValues (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
                    proof.openingProof j))
                (tensorChalOfAns W Mopen (tAnsAt (chalsOf t) 4))
                (fun i => if i < P.rounds then tFieldAt (chalsOf t) (5 + i) else 0)
                (fun k => (tAnsAt (chalsOf t) (5 + P.rounds)).bits
                  (k.val + if sys.fri.queryPowBits = 0 then 0 else 1) P.n))
  else .pure false

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_shardCompTensorMultiPrunedSponge
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D) :
    (shardCompTensorMultiPrunedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys hcap B pproof m0 mid).QueryBound
      (shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  unfold shardCompTensorMultiPrunedSponge
  split
  · next h =>
    dsimp only
    let P := modelParamsMulti M.toFieldModel sys.fri
      (starkShape sys M.extData.d pproof.active pproof.logDegrees)
      (scheduleOfShape sys.fri (starkShape sys M.extData.d pproof.active pproof.logDegrees))
      (M.wellFormed sys.fri _ h) (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
    have hrounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans h
    have hbatches : P.batches ≤ 4 :=
      length_starkShape_leS sys M.extData.d pproof.active pproof.logDegrees
    have hsteps : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤
        starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F)) :=
      deriveSpongeQueries_mono _ (by omega)
    have hvq : P.verifierQueries ≤
        (4 + TwoAdicOps.twoAdicity (F := F)) *
          (sys.fri.numQueries * (3 * TwoAdicOps.twoAdicity (F := F) + 1)) := by
      unfold Compiled.MultiParams.verifierQueries
      exact Nat.mul_le_mul (Nat.add_le_add hbatches hrounds)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1))
    refine QueryBound.mono
      ((queryBound_deriveSpongeA s₀ _ _ _).bind (m := P.verifierQueries + P.verifierQueries)
        fun optD => ?_) ?_
    · rcases optD with _ | ⟨_, t⟩
      · exact queryBound_pure _ _
      · refine (queryBound_mapHashToSponge (queryBound_restoreShardPathsMultiHashM M sys hcap pproof h t)).bind
          (m := P.verifierQueries) fun optR => ?_
        rcases optR with _ | ⟨inPaths, comPaths⟩
        · exact queryBound_pure _ P.verifierQueries
        · apply queryBound_mapHashToSponge
          exact Compiled.MultiParams.queryBound_verifyWithTensor _ _ _ _ _ _ _ _ _
    · exact Nat.add_le_add hsteps (by omega)
  · exact queryBound_pure _ _

/-- Deterministic pruned-MMCS multi-arity sponge shard soundness. -/
theorem shard_goodTensorMultiPrunedSponge (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiL M sys hcap V θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B pproof m0 mid) l₀ b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys pproof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) s 2 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensorMultiArity
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc = true) :
    ¬ ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      (¬ Balanced (allItems M sys θ (M.baseRows (readMsg B m0 (spongeCommittedRow l)).2) pre) →
        ((balPoly (allItems M sys θ (M.baseRows (readMsg B m0 (spongeCommittedRow l)).2) pre)).eval
          (C (M.ext.toModel β))).eval (M.ext.toModel γ) ≠ 0) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    unprune_of_checkAfterChallengesTensorMultiArity_pruned M sys hcap (spongeToFS s₀ f) pproof m0
      mid hshape β γ acc s hγ hs hcheck
  have hnextEq : nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths inPaths comPaths) m0 mid =
      nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid := by
    funext j t
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => rfl
            | succ _ => rfl
  unfold shardCompTensorMultiPrunedSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgTensorMulti_le M sys B _ m0 mid hm0 hmid j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hl'l : l' <+: l := (hrestOut.prefix.trans (hver.prefix.trans hl₁))
    have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'l)
    have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy (hver.prefix.trans hl₁))
    obtain ⟨_, _, htl_eq, _, _⟩ :=
      outcome_deriveSpongeA (l_fin := l)
        (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) f hder hfl'
        (deriveSpongeQueries_mono _ (by
          have := (modelParamsMulti M.toFieldModel sys.fri
            (starkShape sys M.extData.d pproof.active pproof.logDegrees)
            (scheduleOfShape sys.fri (starkShape sys M.extData.d pproof.active pproof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).rounds_le.trans htwo
          omega))
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl''
      rw [run_restoreShardPathsMultiHashM s₀ M sys hcap f pproof htwo t, htl_eq] at h1
      exact h1.symm.trans hrestRun
    subst hoptEq
    have hshapeU : Stark.shapeOk sys (pproof.withPaths inPaths comPaths) = true := hshape
    rw [← hnextEq] at hder hhdr hβ hγ hs
    exact shard_goodTensorMultiSponge_of_derive_verify s₀ M sys hcap θ B V hfixed hheightOk hθ
      hgood hf (pproof.withPaths inPaths comPaths) m0 mid hm0 hmid htwo hder hrestOut.prefix hver
      hl₁ hdec hpre hhdr hactive hstage1 hlogs hdig hdigFixed hshapeU β γ acc s hβ hγ hs hacc
      hcheckUnp

/-- **`Stark.verifyBatchTensorMultiArity` with `prunedMmcs` against an incremental sponge `f`.** -/
noncomputable def batchTensorMultiArityPrunedSpongeAccepts
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPruned F EF D) : Bool :=
  batchTensorMultiArityPrunedAccepts M sys (spongeToFS s₀ f) a

/-- `batchTensorMultiArityPrunedSpongeAccepts` with the shape check `shapeOkWith qlog`. -/
noncomputable def batchTensorMultiArityPrunedSpongeAcceptsWith (qlog : Stark.Circuit F → ℕ)
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPruned F EF D) : Bool :=
  batchTensorMultiArityPrunedAcceptsWith (qlog := qlog) M sys (spongeToFS s₀ f) a

/-- **`Stark.verifyTensorMultiArity` with `prunedMmcs` against an incremental sponge `f`.** -/
noncomputable def verifyTensorMultiArityPrunedSpongeAccepts
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPruned F EF D) : Bool :=
  verifyTensorMultiArityPrunedAccepts M sys (spongeToFS s₀ f) a

/-- `verifyTensorMultiArityPrunedSpongeAccepts` with the shape check `shapeOkWith qlog`. -/
noncomputable def verifyTensorMultiArityPrunedSpongeAcceptsWith (qlog : Stark.Circuit F → ℕ)
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPruned F EF D) : Bool :=
  verifyTensorMultiArityPrunedAcceptsWith (qlog := qlog) M sys (spongeToFS s₀ f) a

noncomputable def experimentTensorMultiStarkPrunedSponge {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → SAttemptPruned F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (shardCompTensorMultiPrunedSponge s₀ M sys hcap B (attempt a).proof
      (firstMessage sys (attempt a).proof (attempt a).claims) []).bind fun b => .pure (a, b)

noncomputable def shardsCompTensorMultiPrunedSponge (m0 : RawMsg F EF D) :
    List (Proof F EF D (PrunedPaths D) (PrunedPaths D)) → ℕ →
      OracleComp (STAnsSponge F EF D K fslots slots width) Bool
  | [], _ => .pure true
  | pproof :: rest, i =>
    (shardCompTensorMultiPrunedSponge s₀ M sys hcap B pproof m0 [observeNat i]).bind fun b =>
      (shardsCompTensorMultiPrunedSponge m0 rest (i + 1)).bind fun b' => .pure (b && b')

noncomputable def batchExperimentTensorMultiStarkPrunedSponge {A : Type}
    (adv : OracleComp (STAnsSponge F EF D K fslots slots width) A)
    (attempt : A → BAttemptPruned F EF D) :
    OracleComp (STAnsSponge F EF D K fslots slots width) (A × Bool) :=
  adv.bind fun a =>
    (shardsCompTensorMultiPrunedSponge s₀ M sys hcap B (batchFirstMessage sys (attempt a).preamble)
      ((attempt a).proofs.toList.take B.shards) 0).bind fun b => .pure (a, b)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_experimentTensorMultiStarkPrunedSponge {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned F EF D) :
    (experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt).QueryBound
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    (queryBound_shardCompTensorMultiPrunedSponge s₀ M sys hcap B _ _ _).bind fun _ =>
      queryBound_pure _ 0

omit [DecidableEq F] [DecidableEq EF] in
private theorem queryBound_shardsCompTensorMultiPrunedSponge (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i : ℕ) :
    (shardsCompTensorMultiPrunedSponge (fslots := fslots) (slots := slots) (width := width)
      s₀ M sys hcap B m0 proofs i).QueryBound
      (proofs.length * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) := by
  induction proofs generalizing i with
  | nil => exact queryBound_pure _ _
  | cons pproof rest ih =>
    have h : (shardsCompTensorMultiPrunedSponge (fslots := fslots) (slots := slots) (width := width)
        s₀ M sys hcap B m0 (pproof :: rest) i).QueryBound
        (shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) +
          (rest.length * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) + 0)) :=
      (queryBound_shardCompTensorMultiPrunedSponge s₀ M sys hcap B pproof m0 _).bind fun _ =>
        (ih (i + 1)).bind fun _ => queryBound_pure _ _
    exact h.mono (by rw [List.length_cons, Nat.succ_mul]; omega)

omit [DecidableEq F] [DecidableEq EF] in
theorem queryBound_batchExperimentTensorMultiStarkPrunedSponge {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt).QueryBound
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F))) :=
  hadv.bind fun _ =>
    ((queryBound_shardsCompTensorMultiPrunedSponge s₀ M sys hcap B _ _ 0).mono
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))).bind fun _ => queryBound_pure _ 0

theorem outcome_shardsCompTensorMultiPrunedSponge (m0 : RawMsg F EF D)
    (proofs : List (Proof F EF D (PrunedPaths D) (PrunedPaths D))) (i₀ : ℕ)
    {l l' : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (h : Outcome (shardsCompTensorMultiPrunedSponge s₀ M sys hcap B m0 proofs i₀) l b l') (k : ℕ)
    {pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)} (hk : proofs[k]? = some pproof) :
    ∃ (l₀ : Log (STAnsSponge F EF D K fslots slots width)) (b' : Bool)
      (l₁ : Log (STAnsSponge F EF D K fslots slots width)),
      Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B pproof m0 [observeNat (i₀ + k)])
        l₀ b' l₁ ∧ l₁ <+: l' := by
  induction proofs generalizing i₀ l b k with
  | nil => exact absurd hk (by simp)
  | cons p rest ih =>
    rw [shardsCompTensorMultiPrunedSponge] at h
    obtain ⟨b₁, l₁, h₁, h⟩ := outcome_bind.mp h
    obtain ⟨b₂, l₂, h₂, h₃⟩ := outcome_bind.mp h
    obtain ⟨-, rfl⟩ := h₃
    cases k with
    | zero =>
      obtain rfl : p = pproof := by simpa using hk
      exact ⟨l, b₁, l₁, h₁, h₂.prefix⟩
    | succ k =>
      obtain ⟨l₀, b', l₁', h', hp⟩ := ih (i₀ + 1) h₂ k (by simpa using hk)
      have e : i₀ + 1 + k = i₀ + (k + 1) := by omega
      rw [e] at h'
      exact ⟨l₀, b', l₁', h', hp⟩

/-- Deterministic pruned multi-arity single-shard sponge soundness. -/
theorem verifyTensorMultiArityPrunedSponge_good (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiL M sys hcap (singleVariant sys B) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : CoveredPruned B a) :
    ¬ ViolatesTensorPrunedSponge s₀ M sys θ l f a ∧
      (¬ LookupsBalancedTensorPrunedSponge M sys θ B l a →
        ((balPoly (allItems M sys θ
          (M.baseRows (readMsg B (firstMessage sys a.proof a.claims) (spongeCommittedRow l)).2)
          a.preamble)).eval
            (C (M.ext.toModel (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1))).eval
          (M.ext.toModel (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2) ≠ 0) := by
  simp only [verifyTensorMultiArityPrunedSpongeAccepts, verifyTensorMultiArityPrunedAccepts,
    Stark.verifyTensorMultiArity, Bool.and_eq_true] at hacc
  obtain ⟨⟨hshape, -⟩, -, hcheck⟩ := hacc
  have hhdr := headerOk_of_shapeOkS sys B hshape hcov.claims hcov.claim_len
  have hdec : (singleVariant (EF := EF) sys B).dec0 (firstMessage sys a.proof a.claims) =
      some a.preamble := by
    rw [firstMessage_eq]
    exact singleVariant_dec0 M.base hN hcast hhdr
  have hpre : PreOk sys B a.preamble :=
    ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
  have hm0 := digestsIn_firstMessage_le (EF := EF) sys B hshards a.proof a.claims
  have a0 : UAtTensor (fun j => nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
        (firstMessage sys a.proof a.claims) [] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
            (firstMessage sys a.proof a.claims) []) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims)) 0 (firstMessage sys a.proof a.claims) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (firstMessage sys a.proof a.claims)
    (ms := fun j => nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
      (firstMessage sys a.proof a.claims) [] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
          (firstMessage sys a.proof a.claims) []) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  exact shard_goodTensorMultiPrunedSponge s₀ M sys hcap θ B (singleVariant sys B) hfixed hheightOk
    hθ hgood hf a.proof (firstMessage sys a.proof a.claims) [] hm0
    (fun o ho => absurd ho List.not_mem_nil) hout (List.prefix_refl l) hdec hpre
    (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩) rfl rfl rfl rfl
    (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs rfl hcheck

/-- Deterministic pruned multi-arity batch sponge soundness. -/
theorem verifyBatchTensorMultiArityPrunedSponge_good (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiL M sys hcap (batchVariant sys B N) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorMultiPrunedSponge s₀ M sys hcap B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a)
    {i : ℕ} {hdr : ShardHeader F D} {proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)}
    (hhdr : a.preamble.headers[i]? = some hdr) (hproof : a.proofs[i]? = some proof) :
    ¬ ConstraintFail M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
        (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      (¬ BatchLookupsBalancedTensorPrunedSponge M sys θ B l a →
        ((balPoly (allItems M sys θ
          (M.baseRows (readMsg B (batchFirstMessage sys a.preamble : RawMsg F EF D)
            (spongeCommittedRow l)).2) a.preamble)).eval
            (C (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1))).eval
          (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2) ≠ 0) := by
  obtain ⟨hsz, hall⟩ := shardOkTensorMultiArity_of_batchPrunedAccepts M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall i hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have hi : i < B.shards :=
    lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hhdr).1 hcov.shards
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.shards
  have hk : (a.proofs.toList.take B.shards)[i]? = some proof := by
    rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hproof
  obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
    outcome_shardsCompTensorMultiPrunedSponge s₀ M sys hcap B _ _ 0 hout i hk
  rw [Nat.zero_add] at hcomp
  have a0 : UAtTensor (fun j => nextMsgTensorMulti M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat i] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat i]) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys a.preamble)) 0 (batchFirstMessage sys a.preamble) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (batchFirstMessage sys a.preamble)
    (ms := fun j => nextMsgTensorMulti M sys (proof.withPaths #[] #[])
      (batchFirstMessage sys a.preamble) [observeNat i] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
          (batchFirstMessage sys a.preamble) [observeNat i]) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hs' := hs.observe (spongeToFS s₀ f) M.toFieldModel (observeNat i)
  have hshard : (batchVariant (EF := EF) sys B N).shard
      (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat i] 2
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat i]) 2)) = i :=
    batchVariant_shard M.base sys B hcast _ (hi.le.trans hN.shards) _
  exact shard_goodTensorMultiPrunedSponge s₀ M sys hcap θ B (batchVariant sys B N) hfixed hheightOk
    hθ hgood hf proof (batchFirstMessage sys a.preamble) [observeNat i] hm0
    (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre (hdr := hdr)
    (by rw [hshard]; exact hhdr) hactive hstage1 hlogs
    (by
      rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs' rfl hcheck

/-- **Incremental-sponge (`c = 3 / 2`) soundness of pruned `Stark.verifyTensorMultiArity`**
under any multi-arity tensor-PCS `RbrSound` bound `εpcs`. -/
theorem soundness_verifyTensorMultiArityPrunedSponge [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs) (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : Supported M sys θ v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          CoveredPruned B (attempt out.1) ∧
          ViolatesTensorPrunedSponge s₀ M sys θ l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSponge_le M sys hcap (singleVariant sys B) θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs htwo hfslots hslots hcommit
      hquery hwidth hpcs hε h0
      (queryBound_experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyTensorMultiArityPrunedSponge_good s₀ M sys hcap θ B hfixed hheightOk hshards hN hcast
    hθ hgood hf (attempt a) hcomp hacc hcov).1 hviol

/-- **Incremental-sponge (`c = 3 / 2`) soundness of pruned `Stark.verifyBatchTensorMultiArity`**
under any multi-arity tensor-PCS `RbrSound` bound `εpcs`. Collision term `3 * N ^ 2 / (2 * |D|)`
is completely independent of `B.shards` and `maxRounds`! -/
theorem soundness_verifyBatchTensorMultiArityPrunedSponge [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs) (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : Supported M sys θ v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesTensorPrunedSponge s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSponge_le M sys hcap (batchVariant sys B N) θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs htwo hfslots hslots hcommit
      hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, i, hdr, proof, hhdr, hproof, hfail⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyBatchTensorMultiArityPrunedSponge_good s₀ M sys hcap θ B hfixed hheightOk hN hcast
    hθ hgood hf (attempt a) hcomp hacc hcov hhdr hproof).1 hfail

/-- **Incremental-sponge (`c = 3 / 2`) lookup balance for pruned
`Stark.verifyBatchTensorMultiArity`.** -/
theorem soundness_verifyBatchTensorMultiArityPrunedSponge_lookups [Fintype K] [Fintype D]
    [Nonempty D] (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hθ : 1 + (1 / 2 : ℝ) ^ sys.fri.logBlowup < 2 * θ) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs) (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : Supported M sys θ v),
      RbrSound ((hs.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.paramsMulti hcap).ldt (hs.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs hcap) θ (hs.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          ¬ BatchLookupsBalancedTensorPrunedSponge M sys θ B l (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSponge_le M sys hcap (batchVariant sys B N) θ B s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs htwo hfslots hslots hcommit
      hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hnb⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨hsz, hall⟩ := shardOkTensorMultiArity_of_batchPrunedAccepts M sys hacc
  have hsums : (attempt a).preamble.headers.size ≠ 0 ∧
      (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1
        (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2
        ((attempt a).preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true ∧
      (∀ (i : ℕ) (hdr : ShardHeader F D)
        (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
        (attempt a).preamble.headers[i]? = some hdr → (attempt a).proofs[i]? = some proof →
        (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2 hdr.claims).1 = true) ∧
      ((attempt a).proofs.foldl (fun total proof => total + Stark.residual proof)
        (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2
          ((attempt a).preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 == 0) =
        true := by
    have hacc' := hacc
    simp only [batchTensorMultiArityPrunedSpongeAccepts, batchTensorMultiArityPrunedAccepts,
      Stark.verifyBatchTensorMultiArity, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
      ne_eq] at hacc'
    obtain ⟨⟨hne, -⟩, ⟨hmsgs, hall'⟩, hzero⟩ := hacc'
    refine ⟨hne, hmsgs, fun i hdr proof hhdr hproof => ?_, hzero⟩
    have hmem : ((hdr, proof), i) ∈
        ((attempt a).preamble.headers.toList.zip (attempt a).proofs.toList).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some, Array.getElem?_toList,
        Array.getElem?_toList]
      exact ⟨hhdr, hproof⟩
    have h := hall' _ hmem
    simp only [Stark.shardOkTensorMultiArity, Bool.and_eq_true] at h
    exact h.2.1
  obtain ⟨hne0, hmsgs, hclaims, hzero⟩ := hsums
  have hshardGood := fun {i : ℕ} {hdr : ShardHeader F D}
      {proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)}
      (hhdr : (attempt a).preamble.headers[i]? = some hdr)
      (hproof : (attempt a).proofs[i]? = some proof) =>
    verifyBatchTensorMultiArityPrunedSponge_good s₀ M sys hcap θ B hfixed hheightOk hN hcast hθ
      hgood hf (attempt a) hcomp hacc hcov hhdr hproof
  have h0' : 0 < (attempt a).preamble.headers.size := Nat.pos_of_ne_zero hne0
  obtain ⟨hne, hsum⟩ := of_eval_balPoly_ne_zero
    ((hshardGood (Array.getElem?_eq_getElem h0') (Array.getElem?_eq_getElem (hsz ▸ h0'))).2 hnb)
  have hdigs := digestsOf_batchFirstMessage (EF := EF) sys B hcov.shards
  have hshard : ∀ (i : ℕ) (hdr : ShardHeader F D)
      (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
      (attempt a).preamble.headers.toList[i]? = some hdr →
      (attempt a).proofs.toList[i]? = some proof →
      M.ext.toModel (Stark.residual proof) =
        lookupSum (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1)
          (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2)
          (headerItems M sys θ
            (M.baseRows (readMsg B (batchFirstMessage sys (attempt a).preamble : RawMsg F EF D)
              (spongeCommittedRow l)).2) hdr) := by
    intro i hdr proof hhdr hproof
    rw [Array.getElem?_toList] at hhdr hproof
    obtain ⟨hshape, hactive, hstage1, hlogs, -⟩ := hall i hdr proof hhdr hproof
    have hmem : hdr ∈ (attempt a).preamble.headers := Array.mem_of_getElem? hhdr
    refine toModel_residualT M sys θ (com := M.baseRows (spongeCommittedRow l)) hplain h2 hshape
      hactive hstage1 hlogs (baseRows_readMsgT M B _ ?_) (fun root hroot => baseRows_readMsgT M B _ ?_)
      htwo (hclaims i hdr proof hhdr hproof) (hshardGood hhdr hproof).1 fun it hit => hne it ?_
    · rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩)
    · rw [hdigs, hroot]
      exact List.mem_append_left _ List.mem_cons_self
    · rw [allItems]
      exact List.mem_append_left _
        (List.mem_flatMap.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, hit⟩)
  have hm : M.ext.toModel (messagesAccumulator
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2
      ((attempt a).preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2 =
      lookupSum (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2)
        ((attempt a).preamble.messages.toList.map fun m =>
          (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) :=
    (messagesAccumulator_model M _ _ _ hmsgs).2.trans (congrArg _ List.map_map)
  have hfold := toModel_foldl_residualT M _ _ (headerItems M sys θ _)
    (attempt a).preamble.headers.toList (attempt a).proofs.toList
    (by rw [Array.length_toList, Array.length_toList, hsz]) hshard
    (messagesAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).1
      (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) (attempt a)).2
      ((attempt a).preamble.messages.toList.map fun m => (m.args, m.multiplicity))).2
  refine hsum ?_
  rw [allItems, lookupSum_append, add_comm, ← hm, ← hfold, Array.foldl_toList]
  exact ((M.ext.beq_iff _ _).mp hzero).trans M.ext.map_zero

/-- Unconditional UD sponge (`c = 3 / 2`) soundness of pruned `Stark.verifyTensorMultiArity`. -/
theorem soundness_verifyTensorMultiArityPrunedSponge_ud [Fintype K] [Fintype D] [Nonempty D]
    {δ : ℝ} (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          CoveredPruned B (attempt out.1) ∧
          ViolatesTensorPrunedSponge s₀ M sys (1 - δ) l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrTensor M sys B δ +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyTensorMultiArityPrunedSponge s₀ M sys hcap (1 - δ) B hfixed hheightOk hshards hN
    hcast (by linarith) (pcsErrTensor_nonneg (K := K) sys M.extData.d hδ) htwo hfslots hslots
    hcommit hquery hwidth (fun v hs => rbrSound_pcsTensorMulti_ud M sys hcap hδ hrate.le v hs.active hs)
    (roundErr_le_starkErrTensor M sys B δ) (starkErrTensor_nonneg M sys B hδ) hadv attempt

/-- Unconditional UD sponge (`c = 3 / 2`) soundness of pruned `Stark.verifyBatchTensorMultiArity`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSponge_ud [Fintype K] [Fintype D] [Nonempty D]
    {δ : ℝ} (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesTensorPrunedSponge s₀ M sys (1 - δ) l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrTensor M sys B δ +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorMultiArityPrunedSponge s₀ M sys hcap (1 - δ) B hfixed hheightOk hN
    hcast (by linarith) (pcsErrTensor_nonneg (K := K) sys M.extData.d hδ) htwo hfslots hslots
    hcommit hquery hwidth (fun v hs => rbrSound_pcsTensorMulti_ud M sys hcap hδ hrate.le v hs.active hs)
    (roundErr_le_starkErrTensor M sys B δ) (starkErrTensor_nonneg M sys B hδ) hadv attempt

/-- Unconditional UD sponge (`c = 3 / 2`) lookup balance of pruned
`Stark.verifyBatchTensorMultiArity`. -/
theorem soundness_verifyBatchTensorMultiArityPrunedSponge_lookups_ud [Fintype K] [Fintype D]
    [Nonempty D] {δ : ℝ} (hδ : 0 ≤ δ) (hrate : 2 * δ + (1 / 2) ^ sys.fri.logBlowup < 1)
    (hplain : ∀ c ∈ sys.circuits, c.LookupsPlain) (h2 : (2 : K) ≠ 0) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          ¬ BatchLookupsBalancedTensorPrunedSponge M sys (1 - δ) B l (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) *
          starkErrTensor M sys B δ +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) :=
  soundness_verifyBatchTensorMultiArityPrunedSponge_lookups s₀ M sys hcap (1 - δ) B hplain h2 hfixed
    hheightOk hN hcast (by linarith) (pcsErrTensor_nonneg (K := K) sys M.extData.d hδ) htwo hfslots
    hslots hcommit hquery hwidth
    (fun v hs => rbrSound_pcsTensorMulti_ud M sys hcap hδ hrate.le v hs.active hs)
    (roundErr_le_starkErrTensor M sys B δ) (starkErrTensor_nonneg M sys B hδ) hadv attempt

end MultiAritySponge


/-! ## The logical transcript of a shard -/

section ShardTranscript

/-- **The logical transcript of a shard, in state `P`.** Some pair `(msgs, chals)` in
state `P` has at least two rounds, its first message is `m0` read with the committed rows of
the log `l` under the digests of `m0`, and its first two challenges are `β` and `γ`. The
shard theorems of the Johnson regime are stated for any state function `P` that implies the
Johnson state function, and return this transcript, so that a state function with more
rounds (`sdoomedTensorJBL`, `sdoomedTensorMultiJBL`) can be read at the lookup challenges. -/
def ShardTranscript (P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop)
    (m0 : RawMsg F EF D) (l : Log (STAnsSponge F EF D K fslots slots width)) (β γ : K) : Prop :=
  ∃ (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)),
    P msgs chals ∧ 2 ≤ msgs.length ∧ rawAt msgs 0 = m0 ∧
      comAt msgs 0 = (fun root => if root ∈ digestsIn m0 then spongeCommittedRow l root
        else fun _ _ _ => none) ∧
      tFieldAt chals 0 = β ∧ tFieldAt chals 1 = γ

end ShardTranscript

/-! ## Johnson-regime (`2 ^ (-lb) < θ ^ 2`) sponge soundness, binary arity

Counterparts of the unique-decoding sponge theorems for the Johnson state function
`sdoomedTensorJL`: no `StrictMargin` hypothesis (only `lb ≥ 1`, `0 < θ ≤ 1` and the Johnson gap
`2 ^ (-lb) < θ ^ 2`), constraint soundness through the per-circuit Johnson balls
(`ConstraintFailJ`), and round errors `roundErrJ` with the Johnson list bound `L` — independent of
the number of shards. No lookup-balance claim is made in the Johnson regime. -/

section JohnsonSponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds)

/-- **Concrete `c = 3 / 2` bound for binary-arity tensor STARKs in the Johnson regime
(`sdoomedTensorJL`).** -/
theorem prob_not_goodLogTensorSpongeJ_le [Fintype K] [Fintype D] [Nonempty D]
    (V : Variant F EF D) (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorJL M sys V θ B) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorJL hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth hpcs
        hlen m hd).mono_right (hε msgs.length))
    hc

/-- **Johnson-regime deterministic sponge shard soundness (binary arity):** given
`GoodLogSponge` for a state function `P` that implies the Johnson state function, a
`deriveSpongeA` outcome, and a subsequent `mapHashToSponge (P.verifyWithTensor ...)` outcome,
every active circuit of an accepted shard has a tuple of its Johnson ball satisfying all of its
constraints, and the logical transcript of the shard is in state `P` (`ShardTranscript`). -/
theorem shard_goodTensorSpongeJ_of_derive_verify (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → sdoomedTensorJL M sys V θ B msgs chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    {l₀ l' l'' l₁ : Log (STAnsSponge F EF D K fslots slots width)}
    {sc : SpongeChain F EF D K fslots slots width}
    {t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))}
    {b : Bool}
    (hder : Outcome (deriveSpongeA s₀ (nextMsgTensor M sys proof m0 mid) (starkSpongeDigCap B)
      (4 + ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds + 2))) l₀ (some (sc, t)) l')
    (hl' : l' <+: l'')
    (hver : Outcome (mapHashToSponge ((modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
      (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShape sys M.extData.d proof.active proof.logDegrees))
      (tensorCoord sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
      (modelProof M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees) proof.openingProof)
      (fun j => view M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (messages sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
          ((openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j))
      (tensorChalOfAns (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
        (maxOpeningsPerHeight sys.fri.logBlowup
          (starkShape sys M.extData.d proof.active proof.logDegrees)) (tAnsAt (chalsOf t) 4))
      (fun i => if i < (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds then tFieldAt (chalsOf t) (5 + i) else 0)
      (fun k => (tAnsAt (chalsOf t) (5 + (modelParams M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (M.wellFormed sys.fri _ htwo)).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (modelParams M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (M.wellFormed sys.fri _ htwo)).n))) l'' b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensor M sys proof m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = proof.active) (hstage1 : hdr.stage1Commit = proof.stage1Commit)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (hdig : proof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensor M sys proof m0 mid j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensor M sys proof m0 mid) j)) s 2
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensor
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys proof s β γ acc = true) :
    ¬ ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      ShardTranscript P m0 l (M.ext.toModel β) (M.ext.toModel γ) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hstage1 hlogs hacc
  subst hactive hstage1 hlogs
  set fFS := spongeToFS s₀ f
  set next := nextMsgTensor (fslots := fslots) (slots := slots) (width := width) M sys proof m0 mid
  set ms := fun j => next j (fsTranscriptA fFS next j)
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let P := modelParams M.toFieldModel sys.fri shape (M.wellFormed sys.fri shape htwo)
  set rMax := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  have hl'₁ : l' <+: l₁ := hl'.trans hver.prefix
  have hl'_l : l' <+: l := hl'₁.trans hl₁
  have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
    hf x y (dlookup_of_prefix hxy hl'_l)
  obtain ⟨hsup, hsc_le, htl_eq, _, hcol_sc⟩ :=
    outcome_deriveSpongeA (l_fin := l) (r := rMax) f hder hfl' hr_le
  have hdl := doomedL_of_goodLogSponge hgood hnil
    (hsc_le.trans hr_le) (hsup.of_prefix hl'_l)
  rw [hcol_sc] at hdl
  dsimp only at hdl
  set msgs : List (IMsg F EF D K) := t.msgs.map fun m =>
    (m, fun root => if root ∈ digestsIn m then spongeCommittedRow l root else fun _ _ _ => none)
  have hlen : msgs.length = 4 + (P.rounds + 2) := by
    simp only [msgs, List.length_map, Transcript.length_msgs]; rfl
  have hraw : ∀ j < msgs.length, rawAt msgs j = ms j := fun j hj => by
    have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
    simp only [rawAt, msgs, List.getElem?_map]
    rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
    rfl
  have hcom : ∀ j < msgs.length, comAt msgs j =
      (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root else fun _ _ _ => none) :=
    fun j hj => by
      have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
      simp only [comAt, msgs, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
      rfl
  have hans : ∀ j < msgs.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
    rw [htl_eq]
    exact tAnsAt_chalsOf_fsTranscriptA_S fFS next (hlen ▸ hj)
  have hfield : ∀ j < msgs.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hlast := tLastField_fsTranscriptA_S fFS next
  have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
    fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
  have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l := committedRow_projHashLog l
  have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
    committedRow_projHashLog l₁
  have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
  have hres := shard_goodTensorJ_of_doomedL M sys V θ B hfixed hheightOk hlb hθρ hθ1
    (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
    (hasherOf_spongeToFS s₀ f).symm proof m0 mid hmid hdec hpre hhdr rfl htwo rfl hlen hraw
    hans (hP _ _ hdl)
    (fun root hroot => by
      rw [hcom 0 (by omega), hcom_proj]
      have hmem : root ∈ digestsIn (ms 0) := hroot.elim (fun h => h ▸ hdig) (hdigFixed root)
      exact ite_eq_left hmem)
    (by
      rw [hcom 2 (by omega), hcom_proj]
      have h2eq : ms 2 = .ext γ :: (mid ++ secondMessage proof) := by
        show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
          (mid ++ secondMessage proof) = _
        rw [hlast 1, hγ]; rfl
      have hnil := digestsIn_base_nil hmid
      simp only [digestsIn] at hnil
      have hmem : proof.stage2Commit ∈ digestsIn (ms 2) := by
        simp [h2eq, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map, hnil]
      exact ite_eq_left hmem)
    (by
      rw [hcom 3 (by omega), hcom_proj]
      have hmem : proof.quotientCommit ∈ digestsIn (ms 3) := by
        show proof.quotientCommit ∈ digestsIn [.digest proof.quotientCommit]
        simp [digestsIn]
      exact ite_eq_left hmem)
    (fun k hk => by
      have hkP : k < P.rounds := hk
      have hj : 4 + (k + 1) < msgs.length := by omega
      have hms : ms (4 + (k + 1)) = messages sys.fri shape #[] #[] #[] proof.openingProof (k + 1) := by
        rw [show 4 + (k + 1) = 5 + k by omega, Nat.add_comm 5 k]; rfl
      have hlt : k < numRounds sys.fri shape := hk
      have hmem_dig : proof.openingProof.commitPhaseCommits.getD k default ∈ digestsIn (ms (4 + (k + 1))) := by
        rw [hms, messages, ite_eq_right (Nat.succ_ne_zero k), ite_eq_left (Nat.succ_le_of_lt hlt),
          Nat.add_sub_cancel]
        simp [digestsIn]
      have hmem_msg : ms (4 + (k + 1)) ∈ t.msgs := by
        rw [htl_eq]
        exact List.mem_of_getElem? (getElem?_msgs_fsTranscriptA_S fFS next (hlen ▸ hj))
      have hp₁ : SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) rMax l₁
          (proof.openingProof.commitPhaseCommits.getD k default) :=
        (hpres _ hmem_msg _ hmem_dig).mono hl'₁.subset
      rw [hcom _ hj, hcom_proj₁]
      dsimp only
      rw [ite_eq_left hmem_dig]
      exact spongeCommittedRow_eq_of_prefix hl₁ hgood.2 hp₁)
    hshape β γ acc s hβ hγ (congrArg (rep M) (hfield 3 (by omega))) rfl
    (by
      show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
        (mid ++ secondMessage proof) = _
      rw [hlast 1, hγ]; rfl)
    rfl
    (by
      show List.map Observation.ext (claimValues (openingClaims sys proof
        (rep M (tLastField (fsTranscriptA fFS next 4))))).toList = _
      rw [hlast 3, hfield 3 (by omega)])
    (fun j => by rw [Nat.add_comm 5 j]; rfl)
    hs hacc hcheck
    (congrArg (tensorChalOfAns _ _) (hans 4 (by omega)))
    (fun i => ite_congr rfl (fun hi => have hiP : i < P.rounds := hi; hfield (5 + i) (by omega)) fun _ => rfl)
    (fun k => congrArg (fun u : UTensorAns K fslots slots width => u.bits _ _)
      (hans (5 + P.rounds) (by omega)))
    (outcome_projHashLog hver)
  rw [hcom_proj] at hres
  refine ⟨hres, msgs, chalsOf t, hdl, by omega, hraw 0 (by omega), hcom 0 (by omega), ?_, ?_⟩
  · rw [hfield 0 (by omega), hβ]
    exact (Function.surjInv_eq M.surj _).symm
  · rw [hfield 1 (by omega), hγ]
    exact (Function.surjInv_eq M.surj _).symm

/-- Johnson-regime deterministic pruned-MMCS sponge shard soundness (binary arity): the
conclusion of `shard_goodTensorSpongeJ_of_derive_verify`, and the trace domains of the shard
exist in the field. -/
theorem shard_goodTensorPrunedSpongeJ (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → sdoomedTensorJL M sys V θ B msgs chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorPrunedSponge s₀ M sys B pproof m0 mid) l₀ b l₁) (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys pproof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid) j)) s 2 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensor
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc = true) :
    ¬ ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      ShardTranscript P m0 l (M.ext.toModel β) (M.ext.toModel γ) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    unprune_of_checkAfterChallengesTensor_pruned M sys (spongeToFS s₀ f) pproof m0 mid hshape β γ
      acc s hγ hs hcheck
  have hnextEq : nextMsgTensor (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths inPaths comPaths) m0 mid =
      nextMsgTensor M sys (pproof.withPaths #[] #[]) m0 mid := by
    funext j t
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => rfl
            | succ _ => rfl
  unfold shardCompTensorPrunedSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgTensor_le M sys B _ m0 mid hm0 hmid j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hl'l : l' <+: l := (hrestOut.prefix.trans (hver.prefix.trans hl₁))
    have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'l)
    have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy (hver.prefix.trans hl₁))
    obtain ⟨_, _, htl_eq, _, _⟩ :=
      outcome_deriveSpongeA (l_fin := l)
        (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) f hder hfl'
        (deriveSpongeQueries_mono _ (by
          have := (modelParams M.toFieldModel sys.fri
            (starkShape sys M.extData.d pproof.active pproof.logDegrees)
            (M.wellFormed sys.fri _ htwo)).rounds_le.trans htwo
          omega))
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl''
      rw [run_restoreShardPathsHashM s₀ M sys f pproof htwo t, htl_eq] at h1
      exact h1.symm.trans hrestRun
    subst hoptEq
    have hshapeU : Stark.shapeOk sys (pproof.withPaths inPaths comPaths) = true := hshape
    rw [← hnextEq] at hder hhdr hβ hγ hs
    obtain ⟨hres, ht⟩ := shard_goodTensorSpongeJ_of_derive_verify s₀ M sys θ B V hfixed hheightOk hlb
      hθρ hθ1
      hP hnil hgood hf (pproof.withPaths inPaths comPaths) m0 mid hmid htwo hder hrestOut.prefix hver hl₁ hdec
      hpre hhdr hactive hstage1 hlogs hdig hdigFixed hshapeU β γ acc s hβ hγ hs hacc hcheckUnp
    exact ⟨hres, htwo, ht⟩

/-- Johnson-regime constraint violation predicate (pruned, single shard): some active circuit
fails some constraint for every tuple of its Johnson ball in `spongeCommittedRow l`. -/
def ViolatesTensorPrunedSpongeJ (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : SAttemptPruned F EF D) : Prop :=
  ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) a.proof.active a.proof.logDegrees
    a.proof.stage1Commit a.proof.stage2Commit a.proof.quotientCommit
    (M.ext.toModel (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
    (M.ext.toModel (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
    (M.ext.toModel (claimsAccumulator (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
      (lookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 a.claims).2)
    (a.proof.intermediateAccumulators.map M.ext.toModel)

/-- Johnson-regime constraint violation predicate (pruned batch): some shard of the batch has an
active circuit failing some constraint for every tuple of its Johnson ball. -/
def BatchViolatesTensorPrunedSpongeJ (l : Log (STAnsSponge F EF D K fslots slots width))
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) (a : BAttemptPruned F EF D) : Prop :=
  ∃ (i : ℕ) (hdr : ShardHeader F D) (proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)),
    a.preamble.headers[i]? = some hdr ∧ a.proofs[i]? = some proof ∧
    ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
      proof.stage1Commit proof.stage2Commit proof.quotientCommit
      (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
      (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
      (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
        (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
      (proof.intermediateAccumulators.map M.ext.toModel)

/-- Johnson-regime deterministic pruned single-shard sponge soundness. -/
theorem verifyTensorPrunedSpongeJ_good (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorJL M sys (singleVariant sys B) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorPrunedSponge s₀ M sys B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorPrunedSpongeAccepts s₀ M sys f a = true) (hcov : CoveredPruned B a) :
    ¬ ViolatesTensorPrunedSpongeJ s₀ M sys θ l f a := by
  simp only [verifyTensorPrunedSpongeAccepts, verifyTensorPrunedAccepts, Stark.verifyTensor,
    Bool.and_eq_true] at hacc
  obtain ⟨⟨hshape, -⟩, -, hcheck⟩ := hacc
  have hhdr := headerOk_of_shapeOkS sys B hshape hcov.claims hcov.claim_len
  have hdec : (singleVariant (EF := EF) sys B).dec0 (firstMessage sys a.proof a.claims) =
      some a.preamble := by
    rw [firstMessage_eq]
    exact singleVariant_dec0 M.base hN hcast hhdr
  have hpre : PreOk sys B a.preamble :=
    ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
  have hm0 := digestsIn_firstMessage_le (EF := EF) sys B hshards a.proof a.claims
  have a0 : UAtTensor (fun j => nextMsgTensor M sys (a.proof.withPaths #[] #[])
        (firstMessage sys a.proof a.claims) [] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (a.proof.withPaths #[] #[])
            (firstMessage sys a.proof a.claims) []) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims)) 0 (firstMessage sys a.proof a.claims) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (firstMessage sys a.proof a.claims)
    (ms := fun j => nextMsgTensor M sys (a.proof.withPaths #[] #[])
      (firstMessage sys a.proof a.claims) [] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (a.proof.withPaths #[] #[])
          (firstMessage sys a.proof a.claims) []) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  exact (shard_goodTensorPrunedSpongeJ s₀ M sys θ B (singleVariant sys B) hfixed hheightOk hlb hθρ
    hθ1 (fun _ _ h => h) sdoomedTensorJL_nil hgood hf a.proof (firstMessage sys a.proof a.claims) []
    hm0 (fun o ho => absurd ho List.not_mem_nil)
    hout (List.prefix_refl l) hdec hpre
    (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩) rfl rfl rfl rfl
    (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs rfl hcheck).1

/-- Johnson-regime deterministic pruned batch sponge soundness: every proof of an accepted batch
(any number of shards) has, for every active circuit, a tuple of its Johnson ball satisfying all of
its constraints. The trace domains of the proof exist in the field and its logical transcript
is in state `P`, at the lookup challenges of the batch. -/
theorem verifyBatchTensorPrunedSpongeJ_good (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → sdoomedTensorJL M sys (batchVariant sys B N) θ B msgs chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorPrunedSponge s₀ M sys B (batchFirstMessage sys a.preamble)
      (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorPrunedSpongeAccepts s₀ M sys f a = true) (hcov : BatchCoveredPruned B a)
    {i : ℕ} {hdr : ShardHeader F D} {proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)}
    (hhdr : a.preamble.headers[i]? = some hdr) (hproof : a.proofs[i]? = some proof) :
    ¬ ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
        (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      ShardTranscript P (batchFirstMessage sys a.preamble) l
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2) := by
  obtain ⟨hsz, hall⟩ := shardOkTensor_of_batchTensorPrunedAccepts M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall i hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have hi : i < B.shards :=
    lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hhdr).1 hcov.shards
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.shards
  have hk : (a.proofs.toList.take B.shards)[i]? = some proof := by
    rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hproof
  obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
    outcome_shardsCompTensorPrunedSponge s₀ M sys B _ _ 0 hout i hk
  rw [Nat.zero_add] at hcomp
  have a0 : UAtTensor (fun j => nextMsgTensor M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat i] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat i]) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys a.preamble)) 0 (batchFirstMessage sys a.preamble) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (batchFirstMessage sys a.preamble)
    (ms := fun j => nextMsgTensor M sys (proof.withPaths #[] #[])
      (batchFirstMessage sys a.preamble) [observeNat i] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensor M sys (proof.withPaths #[] #[])
          (batchFirstMessage sys a.preamble) [observeNat i]) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hs' := hs.observe (spongeToFS s₀ f) M.toFieldModel (observeNat i)
  have hshard : (batchVariant (EF := EF) sys B N).shard
      (nextMsgTensor M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat i] 2
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensor M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat i]) 2)) = i :=
    batchVariant_shard M.base sys B hcast _ (hi.le.trans hN.shards) _
  exact shard_goodTensorPrunedSpongeJ s₀ M sys θ B (batchVariant sys B N) hfixed hheightOk hlb
    hθρ hθ1 hP hnil hgood hf proof (batchFirstMessage sys a.preamble) [observeNat i] hm0
    (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre (hdr := hdr)
    (by rw [hshard]; exact hhdr) hactive hstage1 hlogs
    (by
      rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs' rfl hcheck

/-- **Johnson-regime incremental-sponge (`c = 3 / 2`) soundness of pruned `Stark.verifyTensor`**
beyond the unique-decoding radius (`2 ^ (-lb) < θ ^ 2`), under any tensor-PCS `RbrSound` bound
`εpcs` over Johnson-supported shards, with the Johnson list bound `L` on the constraint and
out-of-domain rounds. -/
theorem soundness_verifyTensorPrunedSpongeJ [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          CoveredPruned B (attempt out.1) ∧
          ViolatesTensorPrunedSpongeJ s₀ M sys θ l f (attempt out.1))
      (experimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSpongeJ_le s₀ M sys θ B (singleVariant sys B)
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs hθ0 hθ1 hgap hL hfslots hslots
      hcommit hquery hwidth hpcs hε h0 (queryBound_experimentTensorStarkPrunedSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyTensorPrunedSpongeJ_good s₀ M sys θ B hfixed hheightOk hshards hN hcast hlb hθρ hθ1
    hgood hf (attempt a) hcomp hacc hcov) hviol

/-- **Johnson-regime incremental-sponge (`c = 3 / 2`) soundness of pruned `Stark.verifyBatchTensor`**
for any number of shards: the per-round error `roundErrJ` carries the Johnson factor `L`
independently of the number of shards, circuits and heights. -/
theorem soundness_verifyBatchTensorPrunedSpongeJ [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound (hs.sup.params.rounds + 2)
        (grindDoomed (powBits sys.fri (v.shape M sys))
          (PcsRbr.doomedTensor hs.sup.params.ldt hs.sup.params.shift
            (starkTensorCoord M sys hs.sup) θ hs.sup.params.queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesTensorPrunedSpongeJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorStarkPrunedSponge s₀ M sys B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorSpongeJ_le s₀ M sys θ B (batchVariant sys B N)
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs hθ0 hθ1 hgap hL hfslots hslots
      hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorStarkPrunedSponge s₀ M sys B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, i, hdr, proof, hhdr, hproof, hfail⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyBatchTensorPrunedSpongeJ_good s₀ M sys θ B hfixed hheightOk hN hcast hlb hθρ hθ1
    (fun _ _ h => h) sdoomedTensorJL_nil hgood hf (attempt a) hcomp hacc hcov hhdr
    hproof).1 hfail

end JohnsonSponge


/-! ## Johnson-regime (`2 ^ (-lb) < θ ^ 2`) sponge soundness, multi-arity -/

section JohnsonMultiSponge

variable (s₀ : D) (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
  (θ : ℝ) (B : Bounds)

/-- **Concrete `c = 3 / 2` bound for multi-arity tensor STARKs in the Johnson regime
(`sdoomedTensorMultiJL`).** -/
theorem prob_not_goodLogTensorMultiSpongeJ_le [Fintype K] [Fintype D] [Nonempty D]
    (V : Variant F EF D) (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiJL M sys hcap V θ B) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorMultiJL hεpcs hθ0 hθ1 hgap hL hfslots hslots hcommit hquery hwidth
        hpcs hlen m hd).mono_right (hε msgs.length))
    hc

/-- **Johnson-regime deterministic multi-arity sponge shard soundness:** given `GoodLogSponge`
for a state function `P` that implies `sdoomedTensorMultiJL`, a `deriveSpongeA` outcome, and a
subsequent `mapHashToSponge (P.verifyWithTensor ...)` outcome, every active circuit of an
accepted shard has a tuple of its Johnson ball satisfying all of its constraints, and the logical
transcript of the shard is in state `P` (`ShardTranscript`). -/
theorem shard_goodTensorMultiSpongeJ_of_derive_verify (V : Variant F EF D)
    (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → sdoomedTensorMultiJL M sys hcap V θ B msgs chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (proof : Proof F EF D (Array (List D)) (Array (List D))) (m0 mid : RawMsg F EF D)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    (htwo : logMaxHeight sys.fri.logBlowup
      (starkShape sys M.extData.d proof.active proof.logDegrees) ≤ TwoAdicOps.twoAdicity (F := F))
    {l₀ l' l'' l₁ : Log (STAnsSponge F EF D K fslots slots width)}
    {sc : SpongeChain F EF D K fslots slots width}
    {t : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))}
    {b : Bool}
    (hder : Outcome (deriveSpongeA s₀ (nextMsgTensorMulti M sys proof m0 mid) (starkSpongeDigCap B)
      (4 + ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds + 2))) l₀ (some (sc, t)) l')
    (hl' : l' <+: l'')
    (hver : Outcome (mapHashToSponge ((modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).verifyWithTensor (M' := Empty) (C := fun _ => PUnit)
      (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
      (maxOpeningsPerHeight sys.fri.logBlowup
        (starkShape sys M.extData.d proof.active proof.logDegrees))
      (tensorCoordMulti sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees)))
      (modelProofMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees) proof.openingProof)
      (fun j => viewMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (messagesMulti sys.fri
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          ((openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))).map (·.commitment))
          (claimPoints (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          (claimValues (openingClaims sys proof (rep M (tFieldAt (chalsOf t) 3))))
          proof.openingProof j))
      (tensorChalOfAns (maxWidth (starkShape sys M.extData.d proof.active proof.logDegrees))
        (maxOpeningsPerHeight sys.fri.logBlowup
          (starkShape sys M.extData.d proof.active proof.logDegrees)) (tAnsAt (chalsOf t) 4))
      (fun i => if i < (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds then tFieldAt (chalsOf t) (5 + i) else 0)
      (fun k => (tAnsAt (chalsOf t) (5 + (modelParamsMulti M.toFieldModel sys.fri
        (starkShape sys M.extData.d proof.active proof.logDegrees)
        (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
        (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
        (scheduleOfShape_sum_le hcap)).rounds)).bits
        (k.val + if sys.fri.queryPowBits = 0 then 0 else 1)
        (modelParamsMulti M.toFieldModel sys.fri
          (starkShape sys M.extData.d proof.active proof.logDegrees)
          (scheduleOfShape sys.fri (starkShape sys M.extData.d proof.active proof.logDegrees))
          (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
          (scheduleOfShape_sum_le hcap)).n))) l'' b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensorMulti M sys proof m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = proof.active) (hstage1 : hdr.stage1Commit = proof.stage1Commit)
    (hlogs : hdr.logDegrees = proof.logDegrees)
    (hdig : proof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys proof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys proof m0 mid j
        (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensorMulti M sys proof m0 mid j
      (fsTranscriptA (spongeToFS s₀ f) (nextMsgTensorMulti M sys proof m0 mid) j)) s 2
      (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensorMultiArity
      (merkleMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (merkleMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys proof s β γ acc = true) :
    ¬ ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      ShardTranscript P m0 l (M.ext.toModel β) (M.ext.toModel γ) := by
  obtain ⟨act, stage1, logs, claims⟩ := hdr
  dsimp only at hactive hstage1 hlogs hacc
  subst hactive hstage1 hlogs
  set fFS := spongeToFS s₀ f
  set next := nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width) M sys proof m0 mid
  set ms := fun j => next j (fsTranscriptA fFS next j)
  let shape := starkShape sys M.extData.d proof.active proof.logDegrees
  let arities := scheduleOfShape sys.fri shape
  let P := modelParamsMulti M.toFieldModel sys.fri shape arities (M.wellFormed sys.fri shape htwo)
    (scheduleOfShape_pos hcap) (scheduleOfShape_sum_le hcap)
  set rMax := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))
  have hP_rounds : P.rounds ≤ TwoAdicOps.twoAdicity (F := F) := P.rounds_le.trans htwo
  have hr_le : deriveSpongeQueries (starkSpongeDigCap B) (4 + (P.rounds + 2)) ≤ rMax :=
    deriveSpongeQueries_mono _ (by omega)
  have hl'₁ : l' <+: l₁ := hl'.trans hver.prefix
  have hl'_l : l' <+: l := hl'₁.trans hl₁
  have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
    hf x y (dlookup_of_prefix hxy hl'_l)
  obtain ⟨hsup, hsc_le, htl_eq, _, hcol_sc⟩ :=
    outcome_deriveSpongeA (l_fin := l) (r := rMax) f hder hfl' hr_le
  have hdl := doomedL_of_goodLogSponge hgood hnil
    (hsc_le.trans hr_le) (hsup.of_prefix hl'_l)
  rw [hcol_sc] at hdl
  dsimp only at hdl
  set msgs : List (IMsg F EF D K) := t.msgs.map fun m =>
    (m, fun root => if root ∈ digestsIn m then spongeCommittedRow l root else fun _ _ _ => none)
  have hlen : msgs.length = 4 + (P.rounds + 2) := by
    simp only [msgs, List.length_map, Transcript.length_msgs]; rfl
  have hraw : ∀ j < msgs.length, rawAt msgs j = ms j := fun j hj => by
    have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
    simp only [rawAt, msgs, List.getElem?_map]
    rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
    rfl
  have hcom : ∀ j < msgs.length, comAt msgs j =
      (fun root => if root ∈ digestsIn (ms j) then spongeCommittedRow l root else fun _ _ _ => none) :=
    fun j hj => by
      have hj' : j < 4 + (P.rounds + 2) := hlen ▸ hj
      simp only [comAt, msgs, List.getElem?_map]
      rw [htl_eq, getElem?_msgs_fsTranscriptA_S fFS next hj']
      rfl
  have hans : ∀ j < msgs.length, tAnsAt (chalsOf t) j = answer fFS ms j := fun j hj => by
    rw [htl_eq]
    exact tAnsAt_chalsOf_fsTranscriptA_S fFS next (hlen ▸ hj)
  have hfield : ∀ j < msgs.length, tFieldAt (chalsOf t) j = (answer fFS ms j).field := fun j hj =>
    congrArg UTensorAns.field (hans j hj)
  have hlast := tLastField_fsTranscriptA_S fFS next
  have hcol_h : ¬ LogCollision hashObs (projHashLog l) :=
    fun hc => not_logCollision_sponge_of_not_jointHit hgood.2 (logCollision_projHashLog_iff.mp hc)
  have hcom_proj : committedRow (projHashLog l) = spongeCommittedRow l := committedRow_projHashLog l
  have hcom_proj₁ : committedRow (projHashLog l₁) = spongeCommittedRow l₁ :=
    committedRow_projHashLog l₁
  have hpres := outcome_deriveSpongeA_merklePresent hder hr_le
  have hres := shard_goodTensorMultiJ_of_doomedL M sys hcap V θ B hfixed hheightOk hlb hθρ hθ1
    (projHashLog_prefix hl₁) hcol_h (projHashFun_of_dlookup hl₁ hf)
    (hasherOf_spongeToFS s₀ f).symm proof m0 mid hmid hdec hpre hhdr rfl htwo rfl hlen hraw
    hans (hP _ _ hdl)
    (fun root hroot => by
      rw [hcom 0 (by omega), hcom_proj]
      have hmem : root ∈ digestsIn (ms 0) := hroot.elim (fun h => h ▸ hdig) (hdigFixed root)
      exact ite_eq_left hmem)
    (by
      rw [hcom 2 (by omega), hcom_proj]
      have h2eq : ms 2 = .ext γ :: (mid ++ secondMessage proof) := by
        show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
          (mid ++ secondMessage proof) = _
        rw [hlast 1, hγ]; rfl
      have hnil := digestsIn_base_nil hmid
      simp only [digestsIn] at hnil
      have hmem : proof.stage2Commit ∈ digestsIn (ms 2) := by
        simp [h2eq, secondMessage, digestsIn, List.filterMap_append, List.filterMap_map, hnil]
      exact ite_eq_left hmem)
    (by
      rw [hcom 3 (by omega), hcom_proj]
      have hmem : proof.quotientCommit ∈ digestsIn (ms 3) := by
        show proof.quotientCommit ∈ digestsIn [.digest proof.quotientCommit]
        simp [digestsIn]
      exact ite_eq_left hmem)
    (fun k hk => by
      have hkP : k < P.rounds := hk
      have hj : 4 + (k + 1) < msgs.length := by omega
      have hms : ms (4 + (k + 1)) =
          messagesMulti sys.fri arities #[] #[] #[] proof.openingProof (k + 1) := by
        rw [show 4 + (k + 1) = 5 + k by omega, Nat.add_comm 5 k]; rfl
      have hlt : k < arities.length := hk
      have hmem_dig : proof.openingProof.commitPhaseCommits.getD k default ∈ digestsIn (ms (4 + (k + 1))) := by
        rw [hms, messagesMulti, ite_eq_right (Nat.succ_ne_zero k), ite_eq_left (Nat.succ_le_of_lt hlt),
          Nat.add_sub_cancel]
        simp [digestsIn]
      have hmem_msg : ms (4 + (k + 1)) ∈ t.msgs := by
        rw [htl_eq]
        exact List.mem_of_getElem? (getElem?_msgs_fsTranscriptA_S fFS next (hlen ▸ hj))
      have hp₁ : SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) rMax l₁
          (proof.openingProof.commitPhaseCommits.getD k default) :=
        (hpres _ hmem_msg _ hmem_dig).mono hl'₁.subset
      rw [hcom _ hj, hcom_proj₁]
      dsimp only
      rw [ite_eq_left hmem_dig]
      exact spongeCommittedRow_eq_of_prefix hl₁ hgood.2 hp₁)
    hshape β γ acc s hβ hγ (congrArg (rep M) (hfield 3 (by omega))) rfl
    (by
      show Observation.ext (rep M (tLastField (fsTranscriptA fFS next 2))) ::
        (mid ++ secondMessage proof) = _
      rw [hlast 1, hγ]; rfl)
    rfl
    (by
      show List.map Observation.ext (claimValues (openingClaims sys proof
        (rep M (tLastField (fsTranscriptA fFS next 4))))).toList = _
      rw [hlast 3, hfield 3 (by omega)])
    (fun j => by rw [Nat.add_comm 5 j]; rfl)
    hs hacc hcheck
    (congrArg (tensorChalOfAns _ _) (hans 4 (by omega)))
    (fun i => ite_congr rfl (fun hi => have hiP : i < P.rounds := hi; hfield (5 + i) (by omega)) fun _ => rfl)
    (fun k => congrArg (fun u : UTensorAns K fslots slots width => u.bits _ _)
      (hans (5 + P.rounds) (by omega)))
    (outcome_projHashLog hver)
  rw [hcom_proj] at hres
  refine ⟨hres, msgs, chalsOf t, hdl, by omega, hraw 0 (by omega), hcom 0 (by omega), ?_, ?_⟩
  · rw [hfield 0 (by omega), hβ]
    exact (Function.surjInv_eq M.surj _).symm
  · rw [hfield 1 (by omega), hγ]
    exact (Function.surjInv_eq M.surj _).symm

/-- Johnson-regime deterministic pruned-MMCS multi-arity sponge shard soundness: the conclusion
of `shard_goodTensorMultiSpongeJ_of_derive_verify`, and the trace domains of the shard exist in
the field. -/
theorem shard_goodTensorMultiPrunedSpongeJ (V : Variant F EF D) (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → sdoomedTensorMultiJL M sys hcap V θ B msgs chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (pproof : Proof F EF D (PrunedPaths D) (PrunedPaths D)) (m0 mid : RawMsg F EF D)
    (hm0 : (digestsIn m0).length ≤ B.shards + 1)
    (hmid : ∀ o ∈ mid, ∃ a : F, o = .base a)
    {l₀ l₁ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B pproof m0 mid) l₀ b l₁)
    (hl₁ : l₁ <+: l)
    {pre : BatchPreamble F D} (hdec : V.dec0 m0 = some pre) (hpre : PreOk sys B pre)
    {hdr : ShardHeader F D}
    (hhdr : pre.headers[V.shard (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid 2
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) 2))]? = some hdr)
    (hactive : hdr.active = pproof.active) (hstage1 : hdr.stage1Commit = pproof.stage1Commit)
    (hlogs : hdr.logDegrees = pproof.logDegrees)
    (hdig : pproof.stage1Commit ∈ digestsIn m0)
    (hdigFixed : ∀ c, sys.preprocessedCommit = some c → c ∈ digestsIn m0)
    (hshape : Stark.shapeOk sys pproof = true) (β γ acc : EF) (s : UStateTensor F EF D)
    (hβ : β = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) 0).field)
    (hγ : γ = Function.surjInv M.surj
      (answer (spongeToFS s₀ f) (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) 1).field)
    (hs : UAtTensor (fun j => nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid) j)) s 2 (.ext γ :: mid) false 0 0)
    (hacc : acc = (claimsAccumulator β γ hdr.claims).2)
    (hcheck : checkAfterChallengesTensorMultiArity
      (prunedMmcs (inputHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (prunedMmcs (friHasher M.toFieldModel (hasherOf (spongeToFS s₀ f))))
      (uChallengerTensor (spongeToFS s₀ f) M.toFieldModel) sys pproof s β γ acc = true) :
    ¬ ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) pproof.active pproof.logDegrees
        pproof.stage1Commit pproof.stage2Commit pproof.quotientCommit (M.ext.toModel β)
        (M.ext.toModel γ) (M.ext.toModel acc)
        (pproof.intermediateAccumulators.map M.ext.toModel) ∧
      logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d pproof.active pproof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      ShardTranscript P m0 l (M.ext.toModel β) (M.ext.toModel γ) := by
  obtain ⟨htwo, inPaths, comPaths, hrestRun, hcheckUnp⟩ :=
    unprune_of_checkAfterChallengesTensorMultiArity_pruned M sys hcap (spongeToFS s₀ f) pproof m0
      mid hshape β γ acc s hγ hs hcheck
  have hnextEq : nextMsgTensorMulti (fslots := fslots) (slots := slots) (width := width)
      M sys (pproof.withPaths inPaths comPaths) m0 mid =
      nextMsgTensorMulti M sys (pproof.withPaths #[] #[]) m0 mid := by
    funext j t
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => rfl
            | succ _ => rfl
  unfold shardCompTensorMultiPrunedSponge at hout
  rw [dite_eq_left htwo, outcome_bind] at hout
  obtain ⟨optD, l', hder, hrest1⟩ := hout
  cases optD with
  | none =>
    obtain ⟨_, rfl⟩ := outcome_pure.mp hrest1
    exact absurd (outcome_deriveSpongeA_ne_none f hder
      (fun x y hxy => hf x y (dlookup_of_prefix hxy hl₁))
      (fun j _ => digestsIn_nextMsgTensorMulti_le M sys B _ m0 mid hm0 hmid j _)) False.elim
  | some p =>
    rcases p with ⟨sc, t⟩
    rw [outcome_bind] at hrest1
    obtain ⟨optR, l'', hrestOut, hver⟩ := hrest1
    have hl'l : l' <+: l := (hrestOut.prefix.trans (hver.prefix.trans hl₁))
    have hfl' : ∀ x y, l'.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy hl'l)
    have hfl'' : ∀ x y, l''.dlookup x = some y → f x = y := fun x y hxy =>
      hf x y (dlookup_of_prefix hxy (hver.prefix.trans hl₁))
    obtain ⟨_, _, htl_eq, _, _⟩ :=
      outcome_deriveSpongeA (l_fin := l)
        (r := starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) f hder hfl'
        (deriveSpongeQueries_mono _ (by
          have := (modelParamsMulti M.toFieldModel sys.fri
            (starkShape sys M.extData.d pproof.active pproof.logDegrees)
            (scheduleOfShape sys.fri (starkShape sys M.extData.d pproof.active pproof.logDegrees))
            (M.wellFormed sys.fri _ htwo) (scheduleOfShape_pos hcap)
            (scheduleOfShape_sum_le hcap)).rounds_le.trans htwo
          omega))
    have hoptEq : optR = some (inPaths, comPaths) := by
      have h1 := hrestOut.run_eq hfl''
      rw [run_restoreShardPathsMultiHashM s₀ M sys hcap f pproof htwo t, htl_eq] at h1
      exact h1.symm.trans hrestRun
    subst hoptEq
    have hshapeU : Stark.shapeOk sys (pproof.withPaths inPaths comPaths) = true := hshape
    rw [← hnextEq] at hder hhdr hβ hγ hs
    obtain ⟨hres, ht⟩ := shard_goodTensorMultiSpongeJ_of_derive_verify s₀ M sys hcap θ B V hfixed hheightOk hlb
      hθρ
      hθ1 hP hnil hgood hf (pproof.withPaths inPaths comPaths) m0 mid hmid htwo hder hrestOut.prefix hver
      hl₁ hdec hpre hhdr hactive hstage1 hlogs hdig hdigFixed hshapeU β γ acc s hβ hγ hs hacc
      hcheckUnp
    exact ⟨hres, htwo, ht⟩

/-- Johnson-regime deterministic pruned multi-arity single-shard sponge soundness. -/
theorem verifyTensorMultiArityPrunedSpongeJ_good (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk)
    (hshards : 1 ≤ B.shards) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (sdoomedTensorMultiJL M sys hcap (singleVariant sys B) θ B) s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : SAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardCompTensorMultiPrunedSponge s₀ M sys hcap B a.proof
      (firstMessage sys a.proof a.claims) []) l₀ b l)
    (hacc : verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : CoveredPruned B a) :
    ¬ ViolatesTensorPrunedSpongeJ s₀ M sys θ l f a := by
  simp only [verifyTensorMultiArityPrunedSpongeAccepts, verifyTensorMultiArityPrunedAccepts,
    Stark.verifyTensorMultiArity, Bool.and_eq_true] at hacc
  obtain ⟨⟨hshape, -⟩, -, hcheck⟩ := hacc
  have hhdr := headerOk_of_shapeOkS sys B hshape hcov.claims hcov.claim_len
  have hdec : (singleVariant (EF := EF) sys B).dec0 (firstMessage sys a.proof a.claims) =
      some a.preamble := by
    rw [firstMessage_eq]
    exact singleVariant_dec0 M.base hN hcast hhdr
  have hpre : PreOk sys B a.preamble :=
    ⟨hshards, fun h hh => by rwa [List.mem_singleton.mp (Array.mem_toList_iff.mpr hh)],
      Nat.zero_le _, fun m hm => absurd hm (Array.not_mem_empty m)⟩
  have hdigs := digestsIn_firstMessage_eq (EF := EF) sys a.proof a.claims
  have hm0 := digestsIn_firstMessage_le (EF := EF) sys B hshards a.proof a.claims
  have a0 : UAtTensor (fun j => nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
        (firstMessage sys a.proof a.claims) [] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
            (firstMessage sys a.proof a.claims) []) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (firstMessage sys a.proof a.claims)) 0 (firstMessage sys a.proof a.claims) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (firstMessage sys a.proof a.claims)
    (ms := fun j => nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
      (firstMessage sys a.proof a.claims) [] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (a.proof.withPaths #[] #[])
          (firstMessage sys a.proof a.claims) []) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  exact (shard_goodTensorMultiPrunedSpongeJ s₀ M sys hcap θ B (singleVariant sys B) hfixed
    hheightOk hlb hθρ hθ1 (fun _ _ h => h) sdoomedTensorMultiJL_nil hgood hf a.proof (firstMessage sys a.proof a.claims) [] hm0
    (fun o ho => absurd ho List.not_mem_nil) hout (List.prefix_refl l) hdec hpre
    (hdr := ⟨a.proof.active, a.proof.stage1Commit, a.proof.logDegrees, a.claims⟩) rfl rfl rfl rfl
    (by rw [hdigs]; exact List.mem_append_right _ List.mem_cons_self)
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs rfl hcheck).1

/-- Johnson-regime deterministic pruned multi-arity batch sponge soundness, for any number of
shards. The trace domains of the proof exist in the field and its logical transcript is in
state `P`, at the lookup challenges of the batch. -/
theorem verifyBatchTensorMultiArityPrunedSpongeJ_good (hfixed : sys.FixedOk)
    (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    {P : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    (hP : ∀ msgs chals, P msgs chals → sdoomedTensorMultiJL M sys hcap (batchVariant sys B N) θ B msgs chals)
    (hnil : P [] [])
    (hgood : GoodLogSponge P s₀
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) l)
    {f : ∀ x, STAnsSponge F EF D K fslots slots width x}
    (hf : ∀ x y, l.dlookup x = some y → f x = y)
    (a : BAttemptPruned F EF D) {l₀ : Log (STAnsSponge F EF D K fslots slots width)} {b : Bool}
    (hout : Outcome (shardsCompTensorMultiPrunedSponge s₀ M sys hcap B
      (batchFirstMessage sys a.preamble) (a.proofs.toList.take B.shards) 0) l₀ b l)
    (hacc : batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f a = true)
    (hcov : BatchCoveredPruned B a)
    {i : ℕ} {hdr : ShardHeader F D} {proof : Proof F EF D (PrunedPaths D) (PrunedPaths D)}
    (hhdr : a.preamble.headers[i]? = some hdr) (hproof : a.proofs[i]? = some proof) :
    ¬ ConstraintFailJ M sys θ (M.baseRows (spongeCommittedRow l)) proof.active proof.logDegrees
        proof.stage1Commit proof.stage2Commit proof.quotientCommit
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2)
        (M.ext.toModel (claimsAccumulator (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1
          (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2 hdr.claims).2)
        (proof.intermediateAccumulators.map M.ext.toModel) ∧
      logMaxHeight sys.fri.logBlowup (starkShape sys M.extData.d proof.active proof.logDegrees) ≤
        TwoAdicOps.twoAdicity (F := F) ∧
      ShardTranscript P (batchFirstMessage sys a.preamble) l
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).1)
        (M.ext.toModel (batchLookupOfTensorPruned M sys (spongeToFS s₀ f) a).2) := by
  obtain ⟨hsz, hall⟩ := shardOkTensorMultiArity_of_batchPrunedAccepts M sys hacc
  obtain ⟨hshape, hactive, hstage1, hlogs, hcheck⟩ := hall i hdr proof hhdr hproof
  have hmem : hdr ∈ a.preamble.headers := Array.mem_of_getElem? hhdr
  have hi : i < B.shards :=
    lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp hhdr).1 hcov.shards
  have hpre : PreOk sys B a.preamble := by
    refine ⟨hcov.shards, fun h hh => ?_, hcov.messages, hcov.message_len⟩
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hh
    have hklt : k < a.proofs.size := hsz ▸ (Array.getElem?_eq_some_iff.mp hk).1
    obtain ⟨hshape', hactive', -, hlogs', -⟩ :=
      hall k h a.proofs[k] hk (Array.getElem?_eq_getElem hklt)
    exact headerOk_of_shardOkS sys B hshape' hactive' hlogs' (hcov.claims h hh).1
      (hcov.claims h hh).2
  have hdec := batchVariant_dec0 (EF := EF) M.base hN hcast hpre
  have hdigs := digestsIn_batchFirstMessageS (EF := EF) sys a.preamble
  have hm0 := digestsIn_batchFirstMessage_le (EF := EF) sys B hcov.shards
  have hk : (a.proofs.toList.take B.shards)[i]? = some proof := by
    rw [List.getElem?_take_of_lt hi, Array.getElem?_toList]; exact hproof
  obtain ⟨l₀', b', l₁, hcomp, hl₁⟩ :=
    outcome_shardsCompTensorMultiPrunedSponge s₀ M sys hcap B _ _ 0 hout i hk
  rw [Nat.zero_add] at hcomp
  have a0 : UAtTensor (fun j => nextMsgTensorMulti M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat i] j
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat i]) j))
      ((uChallengerTensor (spongeToFS s₀ f) M.toFieldModel).observeAll UStateTensor.init
        (batchFirstMessage sys a.preamble)) 0 (batchFirstMessage sys a.preamble) false 0 0 :=
    UAtTensor.init.observeAll (spongeToFS s₀ f) M.toFieldModel _
  have hβ0 := (UAtTensor.sampleExt_zero (spongeToFS s₀ f) M.toFieldModel a0).1
  obtain ⟨hβ, hγ, hs⟩ := lookupChallenges_ufreeTensor M (spongeToFS s₀ f)
    (batchFirstMessage sys a.preamble)
    (ms := fun j => nextMsgTensorMulti M sys (proof.withPaths #[] #[])
      (batchFirstMessage sys a.preamble) [observeNat i] j
      (fsTranscriptA (spongeToFS s₀ f)
        (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
          (batchFirstMessage sys a.preamble) [observeNat i]) j)) rfl
    (congrArg (fun x => [Observation.ext x]) hβ0.symm)
  have hs' := hs.observe (spongeToFS s₀ f) M.toFieldModel (observeNat i)
  have hshard : (batchVariant (EF := EF) sys B N).shard
      (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
        (batchFirstMessage sys a.preamble) [observeNat i] 2
        (fsTranscriptA (spongeToFS s₀ f)
          (nextMsgTensorMulti M sys (proof.withPaths #[] #[])
            (batchFirstMessage sys a.preamble) [observeNat i]) 2)) = i :=
    batchVariant_shard M.base sys B hcast _ (hi.le.trans hN.shards) _
  exact shard_goodTensorMultiPrunedSpongeJ s₀ M sys hcap θ B (batchVariant sys B N) hfixed
    hheightOk hlb hθρ hθ1 hP hnil hgood hf proof (batchFirstMessage sys a.preamble) [observeNat i] hm0
    (fun o ho => ⟨_, List.mem_singleton.mp ho⟩) hcomp hl₁ hdec hpre (hdr := hdr)
    (by rw [hshard]; exact hhdr) hactive hstage1 hlogs
    (by
      rw [hdigs, ← hstage1]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨hdr, Array.mem_toList_iff.mpr hmem, rfl⟩))
    (fun c hc => by rw [hdigs, hc]; exact List.mem_append_left _ List.mem_cons_self)
    hshape _ _ _ _ hβ hγ hs' rfl hcheck

/-- **Johnson-regime incremental-sponge (`c = 3 / 2`) soundness of pruned
`Stark.verifyTensorMultiArity`** (beyond the unique-decoding radius, `2 ^ (-lb) < θ ^ 2`)
under any multi-arity tensor-PCS `RbrSound` bound `εpcs`. -/
theorem soundness_verifyTensorMultiArityPrunedSpongeJ [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) (hshards : 1 ≤ B.shards) {N : ℕ}
    (hN : BoundsLE sys B N) (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → SAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          verifyTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          CoveredPruned B (attempt out.1) ∧
          ViolatesTensorPrunedSpongeJ s₀ M sys θ l f (attempt out.1))
      (experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJ_le s₀ M sys hcap θ B (singleVariant sys B)
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs hθ0 hθ1 hgap hL hfslots hslots
      hcommit hquery hwidth hpcs hε h0
      (queryBound_experimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, hviol⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact verifyTensorMultiArityPrunedSpongeJ_good s₀ M sys hcap θ B hfixed hheightOk hshards hN hcast
    hlb hθρ hθ1 hgood hf (attempt a) hcomp hacc hcov hviol

/-- **Johnson-regime incremental-sponge (`c = 3 / 2`) soundness of pruned
`Stark.verifyBatchTensorMultiArity`** (beyond the unique-decoding radius, `2 ^ (-lb) < θ ^ 2`)
under any multi-arity tensor-PCS `RbrSound` bound `εpcs`. Collision term `3 * N ^ 2 / (2 * |D|)`
is completely independent of `B.shards` and `maxRounds`! -/
theorem soundness_verifyBatchTensorMultiArityPrunedSpongeJ [Fintype K] [Fintype D] [Nonempty D]
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ} (hN : BoundsLE sys B N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : K) = (b : K) → a = b)
    (hlb : 1 ≤ sys.fri.logBlowup) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ ^ 2) {L : ℕ}
    (hL : (θ - (1 / 2 : ℝ) ^ sys.fri.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ sys.fri.logBlowup) <
      L + 1) {εpcs εmax : ℝ}
    (hεpcs : 0 ≤ εpcs)
    (hfslots : fslotsBound sys M.extData.d ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (hcommit : sys.fri.commitPowBits ≤ width)
    (hquery : sys.fri.queryPowBits ≤ width)
    (hwidth : TwoAdicOps.twoAdicity (F := F) ≤ width)
    (hpcs : ∀ (v : ShardView F EF D K) (hs : SupportedJ M sys v),
      RbrSound ((hs.sup.paramsMulti hcap).rounds + 2)
        (grindDoomed (powBitsMulti sys.fri (scheduleOfShape sys.fri (v.shape M sys)))
          (PcsRbr.doomedTensorMulti (hs.sup.paramsMulti hcap).ldt (hs.sup.paramsMulti hcap).shift
            (starkTensorCoordMulti M sys hs.sup hcap) θ (hs.sup.paramsMulti hcap).queries))
        fun _ => εpcs)
    (hε : ∀ i, roundErrJ M sys L εpcs i ≤ εmax) (h0 : 0 ≤ εmax) {A : Type}
    {adv : OracleComp (STAnsSponge F EF D K fslots slots width) A} {Q : ℕ} (hadv : adv.QueryBound Q)
    (attempt : A → BAttemptPruned F EF D) :
    prob (fun out l => ∃ f : ∀ x, STAnsSponge F EF D K fslots slots width x,
        (∀ x y, l.dlookup x = some y → f x = y) ∧
          batchTensorMultiArityPrunedSpongeAccepts s₀ M sys f (attempt out.1) = true ∧
          BatchCoveredPruned B (attempt out.1) ∧
          BatchViolatesTensorPrunedSpongeJ s₀ M sys θ l f (attempt out.1))
      (batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B adv attempt) [] ≤
      (Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) * εmax +
        3 * ((Q + B.shards * shardQueriesPrunedSponge sys B (TwoAdicOps.twoAdicity (F := F)) : ℕ) : ℝ) ^ 2 /
          (2 * Fintype.card D) := by
  have hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ :=
    hgap.trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
  refine (prob_mono_of_outcome ?_).trans
    (prob_not_goodLogTensorMultiSpongeJ_le s₀ M sys hcap θ B (batchVariant sys B N)
      (starkSpongeMaxSteps B (TwoAdicOps.twoAdicity (F := F))) hεpcs hθ0 hθ1 hgap hL hfslots hslots
      hcommit hquery hwidth hpcs hε h0
      (queryBound_batchExperimentTensorMultiStarkPrunedSponge s₀ M sys hcap B hadv attempt))
  rintro out l hout ⟨f, hf, hacc, hcov, i, hdr, proof, hhdr, hproof, hfail⟩ hgood
  obtain ⟨a, l₀, -, hout⟩ := outcome_bind.mp hout
  obtain ⟨b, l₁, hcomp, hpure⟩ := outcome_bind.mp hout
  obtain ⟨rfl, rfl⟩ := hpure
  exact (verifyBatchTensorMultiArityPrunedSpongeJ_good s₀ M sys hcap θ B hfixed hheightOk hN hcast
    hlb hθρ hθ1 (fun _ _ h => h) sdoomedTensorMultiJL_nil hgood hf (attempt a)
    hcomp hacc hcov hhdr hproof).1 hfail

end JohnsonMultiSponge

end Cryptix.CertiFRI.Exec.Stark
