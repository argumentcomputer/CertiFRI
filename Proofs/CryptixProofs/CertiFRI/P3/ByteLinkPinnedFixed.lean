import CryptixProofs.CertiFRI.P3.PinnedWalkFamily
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedSq
import CryptixProofs.CertiFRI.P3.MerkleRootBytes
import CryptixProofs.CertiFRI.Exec.Stark.SoundnessPinnedFixed

/-!
# The pinned byte-level verifier for a key generated from fixed traces

A key generated from fixed traces `T` commits to them by the Merkle root `d` of their low-degree
extensions (`fixedMatsF`), computed with the oracle. A key template `k₀` with the commitment `d`
is `keyWith k₀ d`; its pinned system is `sys.withFixedCommit d`. This file links the byte-level
check of such keys to the field-level verifier `pinnedFixedAccepts`
(`Exec/Stark/SoundnessPinnedFixed.lean`).

## Main results

* `run_merkleRootComp`: the oracle computation of a root, run against a total oracle, is the root
  under the hasher of that oracle.
* `fixedCheckOf P k₀ sys T`: the byte-level check of an attempt `(d, pb)`: `d` is the root of the
  fixed traces under the byte-level hasher, and the pinned byte-level check of `pb` for the key
  `keyWith k₀ d` and the system `sys.withFixedCommit d` accepts.
* `exists_fixedFaithful`: a computation of `fixedCheckOf` with at most
  `fixedRootQueries + pinnedBatchQueries` queries whose accepting runs from a log without new
  queries satisfy `FixedAccepts` (the root is the root of every oracle agreeing with the log, and
  the pinned check accepts with the log-strict challenger).
* `pinnedFixedTranscriptSimulationSq`: the transcript simulator of `P3/TranscriptSim.lean` for the
  family grammar (`P3/PinnedWalkFamily.lean`) is sound for `FixedAccepts` and
  `pinnedFixedAccepts`, with at most `S + 11` coordinate queries, at most `5` of them squeeze
  coordinates, per byte-level query. The root equality is a rewrite by `hashers_mergedOracle`;
  the pinned verifier is the walk of the family grammar at the member `d`.
* `keygenRoot`, `keyedAdversary`: the key generation, by oracle queries, then the adversary on the
  bytes of the generated key; `root_of_keyedExperiment`: after the experiment every oracle that
  agrees with the final log hashes the fixed traces to the generated root.
* `fixedCheckOf_of_verifyBytesPinnedOf`: acceptance by the executable byte-level verifier on the
  bytes of a generated key, against an oracle with that root, is acceptance by `fixedCheckOf`.
-/

namespace Cryptix.CertiFRI.P3.ByteLinkPinnedFixed

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Merkle
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkPinned IdealCoords TranscriptSim
  ByteFaithful ChainCoupling Cryptix.CertiFRI.P3.Wire GoldilocksExt3 PinnedWalkFamily

/-! ## The root computation against a total oracle -/

section Run

universe u

variable {X : Type u} {Y : X → Type} {A D : Type}

theorem run_nodeFromComp (I : HashIface X Y A D) (ms : List (Merkle.Matrix A)) (f : ∀ x, Y x) :
    ∀ dist h j, (nodeFromComp I ms dist h j).run f = Tree.nodeFrom (funHasher I f) ms dist h j
  | 0, _, _ => rfl
  | dist + 1, h, j => by
    rw [nodeFromComp, Tree.nodeFrom]
    simp only [run_bind, run_nodeFromComp I ms f dist, Tree.injectAt]
    split_ifs <;> rfl

/-- **The root computed by queries against a total oracle is the root under its hasher.** -/
theorem run_merkleRootComp (I : HashIface X Y A D) (ms : List (Merkle.Matrix A))
    (f : ∀ x, Y x) : (merkleRootComp I ms).run f = Merkle.root (funHasher I f) ms :=
  run_nodeFromComp I ms f _ 0 0

end Run

theorem dimsOf_fixedMatsF (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    dimsOf (fixedMatsF starkModel sys T) = dimsOf (fixedMats starkModel sys T) := by
  unfold fixedMatsF dimsOf
  rw [List.map_map]
  rfl

theorem queryBound_keygenRootComp (sep : DomainSep) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) :
    (merkleRootComp (byteIface sep) (fixedMatsF starkModel sys T)).QueryBound
      (fixedRootQueries starkModel sys T) := by
  have h := queryBound_merkleRootComp (byteIface sep) (fixedMatsF starkModel sys T)
  rwa [dimsOf_fixedMatsF] at h

/-! ## The byte-level check of a generated key -/

/-- The key template `k₀` with the commitment `d` to its fixed traces. -/
def keyWith (k₀ : Key) (d : Digest) : Key :=
  { k₀ with preprocessedCommit := some #[d] }

theorem v6BatchInit_keyWith (k₀ : Key) (d : Digest) : v6BatchInit (keyWith k₀ d) = v6BatchInit k₀ :=
  rfl

variable (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)

/-- `fixedCheckOf`, with the shape check `shapeOkWith qlog`. -/
noncomputable def fixedCheckOfWith (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ) (P : Profile)
    (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (G : DomainSep.KeyedInput → Digest) (a : Digest × PinnedBatch) : Bool :=
  (Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) == a.1) &&
    P.pinnedBatchCheckOfWith qlog (keyWith k₀ a.1) (sys.withFixedCommit a.1) G a.2

/-- `FixedAccepts`, with the shape check `shapeOkWith qlog`. -/
def FixedAcceptsWith (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ) (P : Profile) (k₀ : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (l : Log ByteAns)
    (a : Digest × PinnedBatch) : Prop :=
  (∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = a.1) ∧
    StrictAcceptsWith qlog P (keyWith k₀ a.1) (sys.withFixedCommit a.1) l a.2

/-- **The byte-level check of an attempt `(d, pb)` for a key generated from `T`**: `d` is the root
of the fixed traces under the byte-level hasher of `G`, and the pinned byte-level check of the
profile accepts `pb` for the key `keyWith k₀ d` and its system `sys.withFixedCommit d`. -/
noncomputable def fixedCheckOf (G : DomainSep.KeyedInput → Digest) (a : Digest × PinnedBatch) :
    Bool :=
  (Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) == a.1) &&
    P.pinnedBatchCheckOf (keyWith k₀ a.1) (sys.withFixedCommit a.1) G a.2

/-- `fixedCheckOf` is `fixedCheckOfWith quotientLog`. -/
theorem fixedCheckOf_eq_with (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) :
    fixedCheckOf P k₀ sys T = fixedCheckOfWith Cryptix.CertiFRI.Stark.quotientLog P k₀ sys T :=
  rfl

/-- What an accepting run of the check from the log `l`, with no new query, gives: the root of the
fixed traces under every oracle agreeing with `l` is `d`, and the pinned check accepts with the
log-strict challenger. -/
def FixedAccepts (l : Log ByteAns) (a : Digest × PinnedBatch) : Prop :=
  (∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = a.1) ∧
    StrictAccepts P (keyWith k₀ a.1) (sys.withFixedCommit a.1) l a.2

theorem eq_of_prefix_of_prefix {α : Type} {l l' : List α} (h : l <+: l') (h' : l' <+: l) :
    l = l' :=
  h.eq_of_length (le_antisymm h.length_le h'.length_le)

/-- `exists_fixedFaithful`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem exists_fixedFaithfulWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    :
    ∃ verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool,
      ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ a l, Outcome (verifyM a) l true l → FixedAcceptsWith qlog P k₀ sys T l a := by
  choose vM hv hf using fun d => (exists_faithfulWith (qlog := qlog)) P (keyWith k₀ d) (sys.withFixedCommit d)
  refine ⟨fun a => (merkleRootComp (byteIface .v6Batch) (fixedMatsF starkModel sys T)).bind
    fun r => if r = a.1 then vM a.1 a.2 else .pure false, ⟨fun a G => ?_, fun a => ?_⟩,
    fun a l h => ?_⟩
  · rw [run_bind, run_merkleRootComp, funHasher_byteIface]
    unfold fixedCheckOfWith
    by_cases hr : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = a.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), (hv a.1).run_eq, hr, beq_self_eq_true,
        Bool.true_and]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), run_pure, beq_eq_false_iff_ne.mpr hr,
        Bool.false_and]
  · refine (queryBound_keygenRootComp .v6Batch sys T).bind fun r => ?_
    split
    · exact (hv a.1).queryBound a.2
    · trivial
  · obtain ⟨r, l₁, h₁, h₂⟩ := outcome_bind.mp h
    obtain rfl : l = l₁ := eq_of_prefix_of_prefix h₁.prefix h₂.prefix
    by_cases hr : r = a.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h₂
      refine ⟨fun G hG => ?_, hf a.1 a.2 l h₂⟩
      rw [← hr]
      exact (outcome_byteMerkleRoot h₁).1 G hG
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at h₂
      exact absurd (outcome_pure.mp h₂).1 (by decide)

/-- **A computation of the byte-level check of a generated key**, with at most
`fixedRootQueries + pinnedBatchQueries q S` queries, whose accepting runs from a log without new
queries satisfy `FixedAccepts`. -/
theorem exists_fixedFaithful :
    ∃ verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool,
      ComputesByteVerifier (fixedCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      ∀ a l, Outcome (verifyM a) l true l → FixedAccepts P k₀ sys T l a :=
  exists_fixedFaithfulWith (qlog := Stark.quotientLog) ..

/-! ## The transcript simulator -/

section Simulation

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

/-- `fixedSound`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem fixedSoundWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a, Reach DigestWords.digestWords .v6Batch (pinnedGrammarFam P k₀ sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes) l → ¬ SpongeBad s₀ L →
      FixedAcceptsWith qlog P k₀ sys T l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        pinnedFixedAcceptsWith qlog s₀ starkModel sys T P.multiArity f a = true := by
  intro l st l' L a hr hco hb hb' hacc f hf
  obtain ⟨hroot, hs⟩ := hacc
  obtain ⟨h₁, h₂⟩ := hashers_mergedOracle (s₀ := s₀) DigestWords.digestWords hr hco hf
  have hR := hroot (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁] at hR
  have hs' := hs (mergedOracle (sep := .v6Batch) l f) (mergedOracle_agrees l f)
  rw [h₁, h₂, hma, Bool.and_eq_true] at hs'
  obtain ⟨p₁, p₂, p₃⟩ := pinnedGrammarFam_props P k₀ sys
  have hc := PinnedSim.coupling_of (s₀ := s₀) (fslots := fslots) (slots := slots) p₁ p₂ p₃
    l st l' L f hr hco hb hb' hf
  unfold pinnedFixedAcceptsWith
  rw [hR, beq_self_eq_true, Bool.true_and]
  unfold batchPinnedPrunedSpongeAcceptsWith
  rw [hma]
  exact pinnedGrammarFam_walkWith (qlog := qlog) k₀ (key' := keyWith k₀ a.1) rfl hadm hpinOk hmainOk hfslots hslots
    s₀ a.1 l f hc a.2 hs'.1 _ _ hs'.2

/-- **The transcript simulator of the family grammar is sound for a generated key.** -/
theorem fixedSound (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∀ l st l' L a, Reach DigestWords.digestWords .v6Batch (pinnedGrammarFam P k₀ sys) s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ HybridBad (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes) l → ¬ SpongeBad s₀ L →
      FixedAccepts P k₀ sys T l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a = true :=
  fixedSoundWith (qlog := Stark.quotientLog) (k₀ := k₀) (T := T) (hma := hma) (hadm := hadm) (hpinOk := hpinOk)
    (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀)

/-- `pinnedFixedTranscriptSimulationSq`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem pinnedFixedTranscriptSimulationSqWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (hma : P.multiArity = false)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × PinnedBatch → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => pinnedFixedAcceptsWith qlog s₀ starkModel sys T P.multiArity f a) Accepts
        (P.bounds.shards + 11),
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 := by
  obtain ⟨verifyM, hv, hfaith⟩ := exists_fixedFaithfulWith (qlog := qlog) P k₀ sys T
  exact ⟨verifyM, FixedAcceptsWith qlog P k₀ sys T, prefixDigest
    (pinnedGrammarFam P k₀ sys).initBytes, hv,
    hfaith, simulator DigestWords.digestWords .v6Batch (pinnedGrammarFam P k₀ sys) s₀ _ _ _
      (fixedSoundWith (qlog := qlog) P k₀ sys T hma hadm hpinOk hmainOk hfslots hslots s₀),
    fun s _ x => queryBoundOn_simStep DigestWords.digestWords .v6Batch _ s₀ s x⟩

/-- **The transcript simulator of the byte-level check of a generated key**: a computation of
`fixedCheckOf` with at most `fixedRootQueries + pinnedBatchQueries q S` queries, and a simulator
for `pinnedFixedAccepts` with at most `S + 11` coordinate queries, at most `5` of them coordinates
of squeeze queries, per byte-level query. -/
theorem pinnedFixedTranscriptSimulationSq (hma : P.multiArity = false)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hfslots : 32 ≤ fslots)
    (hslots : sys.fri.numQueries + 1 ≤ slots) (s₀ : Digest) :
    ∃ (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (Accepts : Log ByteAns → Digest × PinnedBatch → Prop) (z₀ : Digest),
      ComputesByteVerifier (fixedCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) verifyM ∧
      (∀ a l, Outcome (verifyM a) l true l → Accepts l a) ∧
      ∃ S : IdealSimulator fslots slots 64 s₀ z₀
        (fun f a => pinnedFixedAccepts s₀ starkModel sys T P.multiArity f a) Accepts
        (P.bounds.shards + 11),
        ∀ s l x, (S.step s l x).QueryBoundOn (fun p => IsSqueezeQ p.1) 5 :=
  pinnedFixedTranscriptSimulationSqWith (qlog := Stark.quotientLog) (hma := hma) (hadm := hadm)
    (hpinOk := hpinOk) (hmainOk := hmainOk) (hfslots := hfslots) (hslots := hslots) (s₀ := s₀) ..

end Simulation

/-! ## Key generation -/

/-- **Key generation**: the root of the fixed traces `T`, computed by byte-level queries. -/
noncomputable def keygenRoot : OracleComp ByteAns Digest :=
  merkleRootComp (byteIface .v6Batch) (fixedMatsF starkModel sys T)

/-- The bytes of the key generated from the template `k₀` and the fixed traces `T`. -/
noncomputable def keygenBytes : OracleComp ByteAns ByteArray :=
  (keygenRoot sys T).bind fun d => .pure (encodeKey (keyWith k₀ d))

/-- **Key generation, then the adversary on the bytes of the generated key**, returning the
generated root with the adversary's output. -/
noncomputable def keyedAdversary {A : Type} (adv : ByteArray → OracleComp ByteAns A) :
    OracleComp ByteAns (Digest × A) :=
  (keygenRoot sys T).bind fun d => (adv (encodeKey (keyWith k₀ d))).bind fun a => .pure (d, a)

theorem queryBound_keyedAdversary {A : Type} {adv : ByteArray → OracleComp ByteAns A} {Q : ℕ}
    (hadv : ∀ vk, (adv vk).QueryBound Q) :
    (keyedAdversary k₀ sys T adv).QueryBound (fixedRootQueries starkModel sys T + Q) :=
  ((queryBound_keygenRootComp .v6Batch sys T).bind fun d =>
    ((hadv _).bind fun _ => queryBound_pure _ 0).mono (by omega))

/-- **After the experiment, every oracle that agrees with the final log hashes the fixed traces to
the generated root.** -/
theorem root_of_keyedExperiment {A Att : Type} {verifyM : Att → OracleComp ByteAns Bool}
    {adv : ByteArray → OracleComp ByteAns A} {attempt : Digest × A → Att}
    {out : (Digest × A) × Bool} {l : Log ByteAns}
    (h : Outcome (byteExperiment verifyM (keyedAdversary k₀ sys T adv) attempt) [] out l)
    (G : DomainSep.KeyedInput → Digest) (hG : ∀ x y, l.dlookup x = some y → G x = y) :
    Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = out.1.1 := by
  unfold byteExperiment at h
  obtain ⟨a, l₁, ha, h₂⟩ := outcome_bind.mp h
  obtain ⟨b, l₂, -, h₃⟩ := outcome_bind.mp h₂
  obtain ⟨rfl, -⟩ := outcome_pure.mp h₃
  unfold keyedAdversary at ha
  obtain ⟨d, l₀, hd, h₄⟩ := outcome_bind.mp ha
  obtain ⟨a', l₃, -, h₅⟩ := outcome_bind.mp h₄
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₅
  have hpre : l₀ <+: l := (h₄.prefix.trans h₂.prefix)
  exact (outcome_byteMerkleRoot hd).1 G fun x y hxy => hG x y (dlookup_of_prefix hxy hpre)

/-! ## The executable verifier on a generated key -/

/-- `fixedCheckOf_of_verifyBytesPinnedOf`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem fixedCheckOf_of_verifyBytesPinnedOfWith {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → ℕ}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    (hroot : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = d)
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOfWith qlog G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    fixedCheckOfWith qlog P k₀ sys T G (d, pinnedBatchOf proofBytes) = true ∧
      sys.fri = P.fri ∧ ∃ expected msgs,
        decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs ∧
        batchClaims (pinnedBatchOf proofBytes).batch = expected ∧
        (pinnedBatchOf proofBytes).batch.preamble.messages = msgs ∧
        P.statementAdmitted (sys.withFixedCommit d) expected msgs = true := by
  obtain ⟨-, -, key, sys', expected, msgs, pb, hk, hs, hf, hc, hm, hb, -, hchk, hcl, hml, hadm⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  rw [hdec] at hk
  cases hk
  rw [hsys] at hs
  cases hs
  have hbo : pinnedBatchOf proofBytes = pb := by simp [pinnedBatchOf, hb]
  rw [hbo]
  refine ⟨?_, hf, expected, msgs, hc, hm, hcl, hml, hadm⟩
  unfold fixedCheckOfWith
  rw [hroot, beq_self_eq_true, Bool.true_and]
  exact hchk

/-- **Acceptance by the executable byte-level verifier on the bytes of a generated key** is
acceptance by `fixedCheckOf` against an oracle that hashes the fixed traces to its root, with
the decoded statement, for a template whose keys read back and describe the members of the
family. -/
theorem fixedCheckOf_of_verifyBytesPinnedOf
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {G : DomainSep.KeyedInput → Digest} {d : Digest}
    (hroot : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = d)
    {claimsBytes messagesBytes proofBytes : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    fixedCheckOf P k₀ sys T G (d, pinnedBatchOf proofBytes) = true ∧
      sys.fri = P.fri ∧ ∃ expected msgs,
        decodeClaims claimsBytes = some expected ∧ decodeMessages messagesBytes = some msgs ∧
        batchClaims (pinnedBatchOf proofBytes).batch = expected ∧
        (pinnedBatchOf proofBytes).batch.preamble.messages = msgs ∧
        P.statementAdmitted (sys.withFixedCommit d) expected msgs = true :=
  fixedCheckOf_of_verifyBytesPinnedOfWith (qlog := Stark.quotientLog) (hdec := hdec) (hsys := hsys)
    (hroot := hroot) (hacc := hacc) ..

end Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
