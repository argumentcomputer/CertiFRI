import CryptixProofs.CertiFRI.P3.OracleSplit
import CryptixProofs.CertiFRI.P3.CompactOracle

/-!
# Renaming oracle queries, and the transcript key swap of the `v6` single domain

The `v6` single-proof domain `DomainSep.v6Single` and the batch domain `DomainSep.v6Batch`
share their Merkle leaf and node keys and differ only in the transcript key. So the single
verifier against an oracle `G` is the batch-domain verifier against `G ∘ keySwap`, where
`keySwap` exchanges the two transcript keys and fixes everything else.

* `OracleComp.rename σ c`: the computation `c` with every query `x` replaced by `σ x`.
  `run_rename`: against a function `G` it gives what `c` gives against `G ∘ σ`;
  `QueryBound.rename`: it meets the query bounds of `c`; `expect_rename`, `prob_rename`: for
  injective `σ`, a lazily sampled run of `rename σ c` is a run of `c` with the log renamed by
  `σ`, so an event that ignores the log has the same probability (`prob_rename_of_log`).
* `keySwap`: involutive, fixes every leaf and node input of the batch domain
  (`keySwap_leaf`, `keySwap_node`) and maps the batch transcript input of `b` to the single
  one (`keySwap_tq`).
* `transcriptOf_v6Single`, `challengerOf_v6Single`, `baseHasherOf_comp_keySwap`,
  `ext3HasherOf_comp_keySwap`, `Profile.verifySingleOf_eq_batch`: the single verifier against
  `G` is the batch-domain tensor verifier against `G ∘ keySwap`.
* `mixS GM GT`: the oracle answering single-domain transcript inputs (`tqS b`) with `GT` and
  every other input with `GM`, the single-domain counterpart of `OracleSplit.mix`.
  `mixS_comp_keySwap`: `mixS GM GT ∘ keySwap = mix (GM ∘ keySwap) (GT ∘ keySwap)`. With
  `Profile.verifySingleOf_mixS`, the single verifier against `mixS GM GT` hashes Merkle data
  with `GM` and draws its challenges from the batch-domain challenger of `GT ∘ keySwap`. So an
  honest batch-shaped run `c` whose transcript queries are the batch inputs `tq b` becomes the
  single run `rename keySwap c`, which queries `tqS b`, and
  `(rename keySwap c).run (mixS GM GT) = c.run (mix (GM ∘ keySwap) (GT ∘ keySwap))`.
-/

namespace Cryptix.CertiFRI.Oracle.OracleComp

universe u v w w'

variable {X : Type u} {D : Type v} {α : Type w} {β : Type w'}

/-- The computation `c` with every query `x` replaced by `σ x`; the answers are unchanged. -/
def rename (σ : X → X) : OracleComp (fun _ : X => D) α → OracleComp (fun _ : X => D) α
  | .pure a => .pure a
  | .queryBind x k => .queryBind (σ x) fun y => rename σ (k y)

@[simp] theorem rename_pure (σ : X → X) (a : α) :
    rename σ (.pure a : OracleComp (fun _ : X => D) α) = .pure a := rfl

@[simp] theorem rename_queryBind (σ : X → X) (x : X) (k : D → OracleComp (fun _ : X => D) α) :
    rename σ (.queryBind x k) = .queryBind (σ x) fun y => rename σ (k y) := rfl

theorem rename_bind (σ : X → X) (c : OracleComp (fun _ : X => D) α)
    (g : α → OracleComp (fun _ : X => D) β) :
    rename σ (c.bind g) = (rename σ c).bind fun a => rename σ (g a) := by
  induction c with
  | pure a => rfl
  | queryBind x k ih => simp only [queryBind_bind, rename_queryBind, ih]

/-- Against `G`, the renamed computation gives what `c` gives against `G ∘ σ`. -/
theorem run_rename (σ : X → X) (G : X → D) (c : OracleComp (fun _ : X => D) α) :
    (rename σ c).run G = c.run (G ∘ σ) := by
  induction c with
  | pure a => rfl
  | queryBind x k ih => exact ih (G (σ x))

theorem QueryBound.rename (σ : X → X) {c : OracleComp (fun _ : X => D) α} {n : ℕ}
    (h : c.QueryBound n) : (OracleComp.rename σ c).QueryBound n := by
  induction c generalizing n with
  | pure a => trivial
  | queryBind x k ih =>
    cases n with
    | zero => exact (h : False).elim
    | succ n => exact fun y => ih y (h y)

/-- A log entry with its query renamed by `σ`. -/
def renameEntry (σ : X → X) (e : Σ _ : X, D) : Σ _ : X, D := ⟨σ e.1, e.2⟩

/-- The log `l` with its queries renamed by `σ`. -/
def renameLog (σ : X → X) (l : Log (fun _ : X => D)) : Log (fun _ : X => D) :=
  l.map (renameEntry σ)

section Lookup

variable [DecidableEq X]

/-- An injective renaming of a log commutes with lookup. -/
theorem dlookup_renameLog {σ : X → X} (hσ : Function.Injective σ) (x : X) :
    ∀ l : Log (fun _ : X => D), (renameLog σ l).dlookup (σ x) = l.dlookup x
  | [] => rfl
  | ⟨x', y⟩ :: l => by
    by_cases hx : x = x'
    · subst hx
      show List.dlookup (σ x) (⟨σ x, y⟩ :: renameLog σ l) = _
      rw [List.dlookup_cons_eq, List.dlookup_cons_eq]
    · show List.dlookup (σ x) (⟨σ x', y⟩ :: renameLog σ l) = _
      rw [List.dlookup_cons_ne _ _ (fun h => hx (hσ h)), List.dlookup_cons_ne _ _ hx]
      exact dlookup_renameLog hσ x l

end Lookup

section Prob

variable [DecidableEq X] [Fintype D]

/-- **A lazily sampled run of the renamed computation is a run of `c` with the log renamed.**
For injective `σ`, the query `σ x` is fresh in the renamed log exactly when `x` is fresh in the
log, and otherwise has the same logged answer. -/
theorem expect_rename {σ : X → X} (hσ : Function.Injective σ)
    (f : α → Log (fun _ : X => D) → ℝ) (c : OracleComp (fun _ : X => D) α)
    (l : Log (fun _ : X => D)) :
    expect f (rename σ c) (renameLog σ l) = expect (fun a l' => f a (renameLog σ l')) c l := by
  induction c generalizing l with
  | pure a => rfl
  | queryBind x k ih =>
    rw [rename_queryBind]
    cases h : l.dlookup x with
    | some y =>
      have h' : (renameLog σ l).dlookup (σ x) = some y := by rw [dlookup_renameLog hσ]; exact h
      rw [expect_queryBind_of_lookup h', expect_queryBind_of_lookup h, ih]
    | none =>
      have h' : (renameLog σ l).dlookup (σ x) = none := by rw [dlookup_renameLog hσ]; exact h
      rw [expect_queryBind_of_fresh h', expect_queryBind_of_fresh h]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      have hl : renameLog σ l ++ [⟨σ x, y⟩] = renameLog σ (l ++ [⟨x, y⟩]) := by
        simp only [renameLog, List.map_append, List.map_cons, List.map_nil]
        rfl
      rw [hl]
      exact ih y _

theorem prob_rename {σ : X → X} (hσ : Function.Injective σ)
    (E : α → Log (fun _ : X => D) → Prop) (c : OracleComp (fun _ : X => D) α) :
    prob E (rename σ c) [] = prob (fun a l' => E a (renameLog σ l')) c [] :=
  expect_rename hσ _ c []

/-- For injective `σ`, an event that ignores the log has the same probability for the renamed
computation as for `c`. -/
theorem prob_rename_of_log {σ : X → X} (hσ : Function.Injective σ) (E : α → Prop)
    (c : OracleComp (fun _ : X => D) α) :
    prob (fun a _ => E a) (rename σ c) [] = prob (fun a _ => E a) c [] :=
  prob_rename hσ (fun a _ => E a) c

end Prob

end Cryptix.CertiFRI.Oracle.OracleComp

namespace Cryptix.CertiFRI.P3.OracleRename

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Encoding ByteOracle HonestRunOracle OracleSplit

/-- The two `v6` transcript keys differ. -/
theorem v6Batch_transcriptKey_ne_v6Single :
    DomainSep.v6Batch.transcriptKey ≠ DomainSep.v6Single.transcriptKey := by decide

/-- The swap of the batch and single `v6` transcript keys on keys. -/
def keySwapKey (k : Digest) : Digest :=
  if k = DomainSep.v6Batch.transcriptKey then DomainSep.v6Single.transcriptKey
  else if k = DomainSep.v6Single.transcriptKey then DomainSep.v6Batch.transcriptKey
  else k

/-- The swap of the batch and single `v6` transcript keys on keyed inputs; flags and payload
are kept. -/
def keySwap (x : DomainSep.KeyedInput) : DomainSep.KeyedInput :=
  ⟨keySwapKey x.contextKey, x.domainFlags, x.payload⟩

theorem keySwapKey_batch :
    keySwapKey DomainSep.v6Batch.transcriptKey = DomainSep.v6Single.transcriptKey := by
  simp only [keySwapKey, ↓reduceIte]

theorem keySwapKey_single :
    keySwapKey DomainSep.v6Single.transcriptKey = DomainSep.v6Batch.transcriptKey := by
  simp only [keySwapKey, Ne.symm v6Batch_transcriptKey_ne_v6Single, ↓reduceIte]

theorem keySwapKey_of_ne {k : Digest} (h₁ : k ≠ DomainSep.v6Batch.transcriptKey)
    (h₂ : k ≠ DomainSep.v6Single.transcriptKey) : keySwapKey k = k := by
  simp only [keySwapKey, h₁, h₂, ↓reduceIte]

theorem keySwapKey_keySwapKey (k : Digest) : keySwapKey (keySwapKey k) = k := by
  by_cases h₁ : k = DomainSep.v6Batch.transcriptKey
  · rw [h₁, keySwapKey_batch, keySwapKey_single]
  · by_cases h₂ : k = DomainSep.v6Single.transcriptKey
    · rw [h₂, keySwapKey_single, keySwapKey_batch]
    · rw [keySwapKey_of_ne h₁ h₂, keySwapKey_of_ne h₁ h₂]

theorem keySwap_keySwap (x : DomainSep.KeyedInput) : keySwap (keySwap x) = x := by
  obtain ⟨k, f, p⟩ := x
  simp only [keySwap, keySwapKey_keySwapKey]

theorem keySwap_involutive : Function.Involutive keySwap := keySwap_keySwap

theorem keySwap_injective : Function.Injective keySwap := keySwap_involutive.injective

/-- `keySwap` fixes every input keyed by neither transcript key. -/
theorem keySwap_of_ne {x : DomainSep.KeyedInput}
    (h₁ : x.contextKey ≠ DomainSep.v6Batch.transcriptKey)
    (h₂ : x.contextKey ≠ DomainSep.v6Single.transcriptKey) : keySwap x = x := by
  obtain ⟨k, f, p⟩ := x
  simp only [keySwap, keySwapKey_of_ne h₁ h₂]

theorem keySwap_leaf (row : Array Goldilocks) :
    keySwap ((HashCall.leaf row).input .v6Batch) = (HashCall.leaf row).input .v6Batch :=
  keySwap_of_ne DomainSep.v6Batch.leafKey_ne_transcriptKey
    DomainSep.v6Single.leafKey_ne_transcriptKey

theorem keySwap_node (a c : Digest) :
    keySwap ((HashCall.node a c).input .v6Batch) = (HashCall.node a c).input .v6Batch :=
  keySwap_of_ne DomainSep.v6Batch.compressKey_ne_transcriptKey
    DomainSep.v6Single.compressKey_ne_transcriptKey

/-- The single-domain keyed input of the transcript hash of `b`. -/
def tqS (b : ByteArray) : DomainSep.KeyedInput :=
  (HashCall.transcript b).input .v6Single

theorem keySwap_tq (b : ByteArray) : keySwap (tq b) = tqS b := by
  show (⟨keySwapKey DomainSep.v6Batch.transcriptKey, _, _⟩ : DomainSep.KeyedInput) = _
  rw [keySwapKey_batch]
  rfl

theorem keySwap_tqS (b : ByteArray) : keySwap (tqS b) = tq b := by
  rw [← keySwap_tq, keySwap_keySwap]

/-! ## The single verifier is the batch-domain verifier against `G ∘ keySwap` -/

theorem transcriptOf_v6Single (G : DomainSep.KeyedInput → Digest) :
    transcriptOf .v6Single G = transcriptOf .v6Batch (G ∘ keySwap) := by
  funext b
  show (G (tqS b)).toBytes = (G (keySwap (tq b))).toBytes
  rw [keySwap_tq]

theorem challengerOf_v6Single (G : DomainSep.KeyedInput → Digest) :
    challengerOf .v6Single G = challengerOf .v6Batch (G ∘ keySwap) := by
  unfold challengerOf
  rw [transcriptOf_v6Single]

theorem baseHasherOf_comp_keySwap (G : DomainSep.KeyedInput → Digest) :
    baseHasherOf .v6Batch (G ∘ keySwap) = baseHasherOf .v6Batch G := by
  unfold baseHasherOf
  simp only [Function.comp_apply, keySwap_leaf, keySwap_node]

theorem ext3HasherOf_comp_keySwap (G : DomainSep.KeyedInput → Digest) :
    ext3HasherOf .v6Batch (G ∘ keySwap) = ext3HasherOf .v6Batch G := by
  unfold ext3HasherOf
  simp only [Function.comp_apply, keySwap_leaf, keySwap_node]

theorem baseHasherOf_v6Single_comp_keySwap (G : DomainSep.KeyedInput → Digest) :
    baseHasherOf .v6Single G = baseHasherOf .v6Batch (G ∘ keySwap) :=
  (baseHasherOf_comp_keySwap G).symm

theorem ext3HasherOf_v6Single_comp_keySwap (G : DomainSep.KeyedInput → Digest) :
    ext3HasherOf .v6Single G = ext3HasherOf .v6Batch (G ∘ keySwap) :=
  (ext3HasherOf_comp_keySwap G).symm

/-- **The single verifier against `G` is the batch-domain tensor verifier against
`G ∘ keySwap`.** -/
theorem _root_.Cryptix.CertiFRI.Stark.Profile.verifySingleOf_eq_batch (P : Stark.Profile)
    (G : DomainSep.KeyedInput → Digest) (init : ChallengerState)
    (sys : Stark.System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (p : Wire.ShardProof) :
    P.verifySingleOf G init sys claims p =
      if P.multiArity then
        Stark.verifyTensorMultiArity (prunedMmcs (baseHasherOf .v6Batch (G ∘ keySwap)))
          (prunedMmcs (ext3HasherOf .v6Batch (G ∘ keySwap)))
          (challengerOf .v6Batch (G ∘ keySwap)) init sys claims p
      else
        Stark.verifyTensor (prunedMmcs (baseHasherOf .v6Batch (G ∘ keySwap)))
          (prunedMmcs (ext3HasherOf .v6Batch (G ∘ keySwap)))
          (challengerOf .v6Batch (G ∘ keySwap)) init sys claims p := by
  unfold Stark.Profile.verifySingleOf
  rw [challengerOf_v6Single, baseHasherOf_comp_keySwap, ext3HasherOf_comp_keySwap,
    Stark.baseHasherOf_v6Single, Stark.ext3HasherOf_v6Single]

/-! ## Splitting the single-domain oracle -/

/-- The keyed input `x` is the single-domain input of a transcript hash. -/
def IsTqS (x : DomainSep.KeyedInput) : Prop := ∃ b : ByteArray, x = tqS b

open Classical in
/-- The oracle answering single-domain transcript inputs with `GT` and every other input with
`GM`. Composed with `keySwap` it is the batch-domain split `mix` of the swapped oracles
(`mixS_comp_keySwap`), so the single verifier against `mixS GM GT` hashes Merkle data with `GM`
and draws its challenges from `GT ∘ keySwap` in the batch domain
(`Profile.verifySingleOf_mixS`). -/
noncomputable def mixS (GM GT : DomainSep.KeyedInput → Digest) (x : DomainSep.KeyedInput) :
    Digest :=
  if IsTqS x then GT x else GM x

theorem isTqS_keySwap (x : DomainSep.KeyedInput) : IsTqS (keySwap x) ↔ IsTq x := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [← keySwap_keySwap x, hb, keySwap_tqS]
  · rintro ⟨b, rfl⟩
    exact ⟨b, keySwap_tq b⟩

theorem mixS_comp_keySwap (GM GT : DomainSep.KeyedInput → Digest) :
    mixS GM GT ∘ keySwap = mix (GM ∘ keySwap) (GT ∘ keySwap) := by
  funext x
  simp only [Function.comp_apply, mixS, mix]
  by_cases h : IsTq x
  · simp only [h, (isTqS_keySwap x).mpr h, ↓reduceIte]
  · have h' : ¬ IsTqS (keySwap x) := fun h' => h ((isTqS_keySwap x).mp h')
    simp only [h, h', ↓reduceIte]

theorem mixS_tqS (GM GT : DomainSep.KeyedInput → Digest) (b : ByteArray) :
    mixS GM GT (tqS b) = GT (tqS b) := by
  have h : IsTqS (tqS b) := ⟨b, rfl⟩
  simp only [mixS, h, ↓reduceIte]

theorem transcriptOf_v6Single_mixS (GM GT : DomainSep.KeyedInput → Digest) :
    transcriptOf .v6Single (mixS GM GT) = transcriptOf .v6Single GT := by
  funext b
  show (mixS GM GT (tqS b)).toBytes = (GT (tqS b)).toBytes
  rw [mixS_tqS]

theorem baseHasherOf_mixS (GM GT : DomainSep.KeyedInput → Digest) :
    baseHasherOf .v6Batch (mixS GM GT) = baseHasherOf .v6Batch GM := by
  rw [← baseHasherOf_comp_keySwap (mixS GM GT), mixS_comp_keySwap, baseHasherOf_mix,
    baseHasherOf_comp_keySwap]

theorem ext3HasherOf_mixS (GM GT : DomainSep.KeyedInput → Digest) :
    ext3HasherOf .v6Batch (mixS GM GT) = ext3HasherOf .v6Batch GM := by
  rw [← ext3HasherOf_comp_keySwap (mixS GM GT), mixS_comp_keySwap, ext3HasherOf_mix,
    ext3HasherOf_comp_keySwap]

theorem challengerOf_v6Single_mixS (GM GT : DomainSep.KeyedInput → Digest) :
    challengerOf .v6Single (mixS GM GT) = challengerOf .v6Batch (GT ∘ keySwap) := by
  rw [challengerOf_v6Single, mixS_comp_keySwap, challengerOf_mix]

/-- **The single verifier against `mixS GM GT`**: Merkle hashing by `GM`, challenges from the
batch-domain challenger of `GT ∘ keySwap`. -/
theorem _root_.Cryptix.CertiFRI.Stark.Profile.verifySingleOf_mixS (P : Stark.Profile)
    (GM GT : DomainSep.KeyedInput → Digest) (init : ChallengerState)
    (sys : Stark.System Goldilocks Digest) (claims : Array (Array Goldilocks))
    (p : Wire.ShardProof) :
    P.verifySingleOf (mixS GM GT) init sys claims p =
      if P.multiArity then
        Stark.verifyTensorMultiArity (prunedMmcs (baseHasherOf .v6Batch GM))
          (prunedMmcs (ext3HasherOf .v6Batch GM))
          (challengerOf .v6Batch (GT ∘ keySwap)) init sys claims p
      else
        Stark.verifyTensor (prunedMmcs (baseHasherOf .v6Batch GM))
          (prunedMmcs (ext3HasherOf .v6Batch GM))
          (challengerOf .v6Batch (GT ∘ keySwap)) init sys claims p := by
  unfold Stark.Profile.verifySingleOf
  rw [challengerOf_v6Single_mixS, Stark.baseHasherOf_v6Single, Stark.ext3HasherOf_v6Single,
    baseHasherOf_mixS, ext3HasherOf_mixS]

/-! ## Renaming byte-level computations by `keySwap` -/

/-- A batch-shaped computation renamed by `keySwap`, run against the single-domain split
oracle, is the computation run against the batch-domain split of the swapped oracles. -/
theorem run_rename_keySwap_mixS {α : Type} (GM GT : DomainSep.KeyedInput → Digest)
    (c : OracleComp ByteAns α) :
    (rename keySwap c).run (mixS GM GT) = c.run (mix (GM ∘ keySwap) (GT ∘ keySwap)) := by
  rw [run_rename, mixS_comp_keySwap]

/-- Renaming by `keySwap` preserves the probability of an event that ignores the log. -/
theorem prob_rename_keySwap {α : Type} (E : α → Prop) (c : OracleComp ByteAns α) :
    prob (fun a _ => E a) (rename keySwap c) [] = prob (fun a _ => E a) c [] :=
  prob_rename_of_log keySwap_injective E c

end Cryptix.CertiFRI.P3.OracleRename
