import CryptixProofs.CertiFRI.P3.TranscriptSim

/-!
# The transcript simulator answers Merkle hashes as the field-level oracle does

The simulator (`P3/TranscriptSim.lean`) answers a byte-level Merkle hash of a row or of a pair of
digests with the coordinate of the field-level Merkle query of the same row (read in the field
model) or pair, which it asks only there and only once. So in every state it reaches, each
Merkle answer of the byte-level log is the answer of the coordinate log to that query
(`Reach.merkle`), and an oracle that agrees with a field-level log carrying the coordinate log
gives the same answers (`merkle_agree`). The byte-level oracle that answers from the byte-level
log, and every other Merkle hash from the field-level oracle (`mergedOracle`), therefore has the
hashers of the ideal model (`baseHasherOf_mergedOracle`, `ext3HasherOf_mergedOracle`).
-/

namespace Cryptix.CertiFRI.P3.TranscriptSim

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle IdealCoords

variable {fslots slots : ℕ}

theorem base_toModel_injective :
    Function.Injective GoldilocksExt3.starkModel.toFieldModel.base.toModel := fun a b h =>
  beq_iff_eq.mp ((GoldilocksExt3.starkModel.toFieldModel.base.beq_iff a b).mpr h)

theorem merkleQ_eq_some {sep : DomainSep} {x : DomainSep.KeyedInput}
    {q : HashQuery Fp3Model Digest} (h : merkleQ sep x = some q) :
    (∃ r, x = (HashCall.leaf r).input sep ∧
      q = .rows (r.map GoldilocksExt3.starkModel.toFieldModel.base.toModel)) ∨
    (∃ a b, x = (HashCall.node a b).input sep ∧ q = .node a b) := by
  unfold merkleQ at h
  by_cases h₁ : ∃ r : Array Goldilocks, x = (HashCall.leaf r).input sep
  · rw [dite_eq_left_of_eq_true (eq_true h₁)] at h
    cases h
    exact .inl ⟨_, Classical.choose_spec h₁, rfl⟩
  · rw [dite_eq_right_of_eq_false (eq_false h₁)] at h
    by_cases h₂ : ∃ p : Digest × Digest, x = (HashCall.node p.1 p.2).input sep
    · rw [dite_eq_left_of_eq_true (eq_true h₂)] at h
      cases h
      exact .inr ⟨_, _, Classical.choose_spec h₂, rfl⟩
    · rw [dite_eq_right_of_eq_false (eq_false h₂)] at h
      cases h

theorem merkleQ_leaf (sep : DomainSep) (r : Array Goldilocks) :
    merkleQ sep ((HashCall.leaf r).input sep) =
      some (.rows (r.map GoldilocksExt3.starkModel.toFieldModel.base.toModel)) := by
  have h : ∃ r' : Array Goldilocks, (HashCall.leaf r).input sep = (HashCall.leaf r').input sep :=
    ⟨r, rfl⟩
  have hc : ∀ hp : ∃ r' : Array Goldilocks,
      (HashCall.leaf r).input sep = (HashCall.leaf r').input sep, Classical.choose hp = r :=
    fun hp => by
      have := HashCall.input_injective sep (Classical.choose_spec hp)
      simp only [HashCall.leaf.injEq] at this
      exact this.symm
  unfold merkleQ
  rw [dite_eq_left_of_eq_true (eq_true h), hc]

theorem merkleQ_node (sep : DomainSep) (a b : Digest) :
    merkleQ sep ((HashCall.node a b).input sep) = some (.node a b) := by
  have hl : ¬ ∃ r : Array Goldilocks,
      (HashCall.node a b).input sep = (HashCall.leaf r).input sep := by
    rintro ⟨r, hr⟩
    cases HashCall.input_injective sep hr
  have h : ∃ p : Digest × Digest,
      (HashCall.node a b).input sep = (HashCall.node p.1 p.2).input sep := ⟨(a, b), rfl⟩
  have hc : ∀ hp : ∃ p : Digest × Digest,
      (HashCall.node a b).input sep = (HashCall.node p.1 p.2).input sep,
      Classical.choose hp = (a, b) := fun hp => by
    have := HashCall.input_injective sep (Classical.choose_spec hp)
    simp only [HashCall.node.injEq] at this
    exact Prod.ext this.1.symm this.2.symm
  unfold merkleQ
  rw [dite_eq_right_of_eq_false (eq_false hl), dite_eq_left_of_eq_true (eq_true h), hc]

theorem rows_map_injective :
    Function.Injective fun r : Array Goldilocks =>
      r.map GoldilocksExt3.starkModel.toFieldModel.base.toModel := by
  intro r₁ r₂ h
  apply Array.ext_getElem?
  intro i
  have := congrArg (fun r : Array Fp3Model => r[i]?) h
  simp only [Array.getElem?_map] at this
  cases h₁ : r₁[i]? <;> cases h₂ : r₂[i]? <;> simp only [h₁, h₂, Option.map_some, Option.map_none,
    Option.some.injEq, reduceCtorEq] at this ⊢
  exact base_toModel_injective this

/-- **Distinct byte-level Merkle hashes have distinct field-level Merkle queries.** -/
theorem merkleQ_injective (sep : DomainSep) {x x' : DomainSep.KeyedInput}
    {q : HashQuery Fp3Model Digest} (h : merkleQ sep x = some q) (h' : merkleQ sep x' = some q) :
    x = x' := by
  rcases merkleQ_eq_some h with ⟨r, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ <;>
    rcases merkleQ_eq_some h' with ⟨r', rfl, h₂⟩ | ⟨a', b', rfl, h₂⟩
  · simp only [HashQuery.rows.injEq] at h₂
    rw [rows_map_injective h₂]
  · cases h₂
  · cases h₂
  · simp only [HashQuery.node.injEq] at h₂
    rw [h₂.1, h₂.2]

/-! ## Coordinate queries of Merkle queries are only asked by Merkle hashes -/

/-- A computation that does not add an answer to a coordinate of a Merkle query. -/
def NoOther {β : Type} (c : OracleComp (CA fslots slots) β) : Prop :=
  ∀ l p l', Outcome c l p l' → ∀ q, l'.dlookup (otherQ q) = l.dlookup (otherQ q)

theorem noOther_pure {β : Type} (b : β) : NoOther (fslots := fslots) (slots := slots) (.pure b) :=
  fun _ _ _ h _ => by rw [(outcome_pure.mp h).2]

theorem noOther_bind {β γ : Type} {c : OracleComp (CA fslots slots) β}
    {k : β → OracleComp (CA fslots slots) γ} (hc : NoOther c) (hk : ∀ b, NoOther (k b)) :
    NoOther (c.bind k) := fun l p l' h q => by
  obtain ⟨b, l₁, h₁, h₂⟩ := outcome_bind.mp h
  rw [hk b l₁ p l' h₂ q, hc l b l₁ h₁ q]

theorem coordQ_ne_otherQ (r : Sq) (j : ChalIdx fslots slots) (q : HashQuery Fp3Model Digest) :
    otherQ q ≠ coordQ r j := by
  intro h
  have := congrArg Sigma.fst h
  simp [otherQ, otherCoord, coordQ, chalCoord] at this

theorem noOther_qryC (cl : CLog fslots slots) (r : Sq) (j : ChalIdx fslots slots) :
    NoOther (qryC cl r j) := by
  intro l p l' h q
  unfold qryC at h
  obtain ⟨a, l₁, h₁, h₂⟩ := outcome_bind.mp h
  obtain ⟨-, rfl⟩ := outcome_pure.mp h₂
  rcases outcome_query.mp h₁ with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · exact dlookup_append_single_ne _ (coordQ_ne_otherQ r j q)

variable [NeZero fslots] [NeZero slots] (W : Digest ≃ (Fin 4 → UInt64))

omit [NeZero fslots] in
theorem noOther_spareWord (cl : CLog fslots slots) : NoOther (spareWord cl) :=
  noOther_bind (noOther_qryC _ _ _) fun _ => noOther_pure _

theorem noOther_wordStep (rr : RoundRec) (st : St fslots slots) : NoOther (wordStep rr st) := by
  unfold wordStep
  split
  · refine noOther_bind (noOther_spareWord _) fun p => ?_
    split_ifs
    · refine noOther_bind ?_ fun _ => noOther_pure _
      unfold fieldCoord
      split_ifs
      · exact noOther_qryC _ _ _
      · exact noOther_qryC _ _ _
      · exact noOther_qryC _ _ _
    · exact noOther_pure _
  · refine noOther_bind ?_ fun _ => noOther_pure _
    unfold bitsCoord
    split_ifs
    · exact noOther_bind (noOther_qryC _ _ _) fun _ => noOther_pure _
    · exact noOther_spareWord _
    · exact noOther_spareWord _
  · exact noOther_bind (noOther_spareWord _) fun _ => noOther_pure _

theorem noOther_genWords (rr : RoundRec) :
    ∀ (n : ℕ) (st : St fslots slots), NoOther (genWords rr n st)
  | 0, _ => noOther_pure _
  | n + 1, st => noOther_bind (noOther_wordStep rr st) fun p =>
      noOther_bind (noOther_genWords rr n p.2) fun _ => noOther_pure _

theorem noOther_genDigest (rr : RoundRec) (st : St fslots slots) :
    NoOther (genDigest W rr st) :=
  noOther_bind (noOther_genWords rr 4 st) fun _ => noOther_pure _

omit [NeZero fslots] [NeZero slots] in
theorem noOther_junk (st : St fslots slots) : NoOther (junkDigest st) :=
  noOther_bind (noOther_qryC _ _ _) fun _ => noOther_pure _

omit [NeZero fslots] [NeZero slots] in
theorem noOther_absorbSteps :
    ∀ (i : ℕ) (s : Digest) (cs : List SMsg) (st : St fslots slots),
      NoOther (absorbSteps i s cs st)
  | _, _, [], _ => noOther_pure _
  | _, _, [_], _ => noOther_pure _
  | i, _, _ :: c' :: r, _ => noOther_bind (noOther_qryC _ _ _) fun p =>
      noOther_absorbSteps (i + 1) p.1 (c' :: r) _

theorem noOther_roundStep (G : Grammar) (hist : List RawMsg) (i : ℕ) (s : Digest) (m : RawMsg)
    (st : St fslots slots) : NoOther (roundStep W G hist i s m st) := by
  unfold roundStep
  split_ifs
  · refine noOther_bind (noOther_absorbSteps _ _ _ _) fun p => ?_
    split_ifs
    · exact noOther_bind (noOther_qryC _ _ _) fun _ => noOther_genDigest W _ _
    · exact noOther_junk _
  · exact noOther_junk _

theorem noOther_transcriptStep (G : Grammar) (s₀ : Digest) (P : ByteArray)
    (st : St fslots slots) : NoOther (transcriptStep W G s₀ P st) := by
  unfold transcriptStep
  split
  · split
    · exact noOther_roundStep W G _ _ _ _ st
    · exact noOther_junk st
  · split
    · split
      · exact noOther_junk st
      · split
        · split
          · exact noOther_junk st
          · exact noOther_genDigest W _ st
        · split
          · split
            · exact noOther_roundStep W G _ _ _ _ st
            · exact noOther_junk st
          · exact noOther_junk st
    · exact noOther_junk st

/-! ## Merkle answers in the states the simulator reaches -/

variable (sep : DomainSep) (G : Grammar) (s₀ : Digest)

/-- **Merkle answers of the byte-level log are coordinate answers**, and every coordinate of a
Merkle query in the coordinate log comes from a Merkle hash of the byte-level log. -/
theorem Reach.merkle {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    (h : Reach W sep G s₀ l st l') :
    (∀ x q d, merkleQ sep x = some q → l.dlookup x = some d → l'.dlookup (otherQ q) = some d) ∧
    (∀ q, l'.dlookup (otherQ q) ≠ none → ∃ x, merkleQ sep x = some q ∧ l.dlookup x ≠ none) := by
  induction h with
  | init => exact ⟨fun _ _ _ _ h => by simp at h, fun _ h => by simp at h⟩
  | @step l st l₂ x p l₃ hr hx hp ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    have hcl := hr.clog
    have hold : ∀ y d, l.dlookup y = some d → (l ++ [(⟨x, p.1⟩ : Sigma ByteAns)]).dlookup y = some d :=
      fun y d hy => by rw [List.dlookup_append, hy, Option.some_or]
    have hnew : ∀ y, (l ++ [(⟨x, p.1⟩ : Sigma ByteAns)]).dlookup y ≠ none → l.dlookup y ≠ none ∨ y = x :=
      fun y hy => by
        by_cases hyx : y = x
        · exact .inr hyx
        · left
          rwa [dlookup_append_single_ne _ hyx] at hy
    unfold simStep at hp
    cases hq : merkleQ sep x with
    | some q =>
      simp only [hq] at hp
      have hfresh : st.clog.dlookup (otherQ q) = none := by
        rw [hcl]
        by_contra hne
        obtain ⟨y, hy, hyl⟩ := ih₂ q hne
        rw [merkleQ_injective sep hy hq] at hyl
        exact hyl hx
      unfold merkleDigest at hp
      simp only [hfresh, ↓reduceIte] at hp
      obtain ⟨a, l₄, h₁, h₂⟩ := outcome_bind.mp hp
      obtain ⟨rfl, rfl⟩ := outcome_pure.mp h₂
      rw [hcl] at hfresh
      rcases outcome_query.mp h₁ with ⟨hx', -⟩ | ⟨-, rfl⟩
      · rw [hfresh] at hx'
        cases hx'
      refine ⟨fun y q' d hy hyd => ?_, fun q' hq' => ?_⟩
      · by_cases hyx : y = x
        · subst hyx
          rw [hq] at hy
          cases hy
          rw [dlookup_append_single _ hx] at hyd
          cases hyd
          exact dlookup_append_single _ hfresh
        · rw [dlookup_append_single_ne _ hyx] at hyd
          rw [List.dlookup_append, ih₁ y q' d hy hyd]; rfl
      · by_cases hqq : q' = q
        · subst hqq
          exact ⟨x, hq, by rw [dlookup_append_single _ hx]; simp⟩
        · have hne : otherQ (fslots := fslots) (slots := slots) q' ≠ otherQ q := fun he => hqq (by
            have := congrArg Sigma.fst he
            simpa [otherQ, otherCoord] using this)
          rw [dlookup_append_single_ne _ hne] at hq'
          obtain ⟨y, hy, hyl⟩ := ih₂ q' hq'
          exact ⟨y, hy, fun h0 => hyl (by
            by_cases hyx : y = x
            · subst hyx; exact hx
            · rwa [dlookup_append_single_ne _ hyx] at h0)⟩
    | none =>
      simp only [hq] at hp
      have hno : NoOther (fslots := fslots) (slots := slots) (match transcriptP sep x with
          | some P => transcriptStep W G s₀ P st
          | none => junkDigest st) := by
        split
        · exact noOther_transcriptStep W G s₀ _ st
        · exact noOther_junk st
      have hkeep := hno l₂ p l₃ hp
      refine ⟨fun y q' d hy hyd => ?_, fun q' hq' => ?_⟩
      · by_cases hyx : y = x
        · subst hyx
          rw [hq] at hy
          cases hy
        · rw [dlookup_append_single_ne _ hyx] at hyd
          rw [hkeep]
          exact ih₁ y q' d hy hyd
      · rw [hkeep] at hq'
        obtain ⟨y, hy, hyl⟩ := ih₂ q' hq'
        exact ⟨y, hy, fun h0 => hyl (by
          by_cases hyx : y = x
          · subst hyx; exact absurd h0 (by rw [dlookup_append_single _ hx]; simp)
          · rwa [dlookup_append_single_ne _ hyx] at h0)⟩

/-! ## The byte-level oracle of the log and of the field-level oracle -/

variable {sep G s₀}

/-- The byte-level oracle that answers as the log `l`, and every other Merkle hash as the
field-level oracle `f` answers its Merkle query. -/
noncomputable def mergedOracle (l : Log ByteAns) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x)
    (x : DomainSep.KeyedInput) : Digest :=
  match l.dlookup x with
  | some d => d
  | none =>
    match merkleQ sep x with
    | some q => f (.other q)
    | none => default

omit [NeZero fslots] [NeZero slots] in
theorem mergedOracle_agrees (l : Log ByteAns) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) :
    ∀ x y, l.dlookup x = some y → mergedOracle (sep := sep) l f x = y := fun x y h => by
  simp only [mergedOracle, h]

/-- **Merkle hashes of the merged oracle are the field-level answers.** -/
theorem mergedOracle_merkle {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x} (hr : Reach W sep G s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hf : ∀ x y, L.dlookup x = some y → f x = y) {x : DomainSep.KeyedInput}
    {q : HashQuery Fp3Model Digest} (hq : merkleQ sep x = some q) :
    mergedOracle (sep := sep) l f x = f (.other q) := by
  unfold mergedOracle
  cases hx : l.dlookup x with
  | some d =>
    have h₁ := (hr.merkle).1 x q d hq hx
    obtain ⟨y, hy, hyd⟩ := hco (.other q) ⟨0, Nat.one_pos⟩ d h₁
    rw [hf _ _ hy]
    exact hyd.symm
  | none =>
    simp only [hq]
    rfl

/-- **The merged oracle has the hashers of the ideal model.** -/
theorem hashers_mergedOracle {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x} (hr : Reach W sep G s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hf : ∀ x y, L.dlookup x = some y → f x = y) :
    baseHasherOf sep (mergedOracle (sep := sep) l f) =
        inputHasher GoldilocksExt3.starkModel.toFieldModel (hasherOf (spongeToFS s₀ f)) ∧
      ext3HasherOf sep (mergedOracle (sep := sep) l f) =
        friHasher GoldilocksExt3.starkModel.toFieldModel (hasherOf (spongeToFS s₀ f)) := by
  constructor
  · refine merkleHasher_ext ?_ ?_
    · funext row
      exact mergedOracle_merkle W hr hco hf (merkleQ_leaf sep row)
    · funext a b
      exact mergedOracle_merkle W hr hco hf (merkleQ_node sep a b)
  · refine merkleHasher_ext ?_ ?_
    · funext row
      exact mergedOracle_merkle W hr hco hf (merkleQ_leaf sep (flatten3 row))
    · funext a b
      exact mergedOracle_merkle W hr hco hf (merkleQ_node sep a b)

end Cryptix.CertiFRI.P3.TranscriptSim
