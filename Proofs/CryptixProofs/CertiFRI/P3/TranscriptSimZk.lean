import Cryptix.CertiFRI.P3.VerifyBytesZk
import CryptixProofs.CertiFRI.P3.SimMerkle
import CryptixProofs.CertiFRI.P3.SimCoupling
import CryptixProofs.CertiFRI.P3.TranscriptSimSq
import CryptixProofs.CertiFRI.P3.HidingMmcsCongr
import CryptixProofs.CertiFRI.Exec.Stark.HidingSponge

/-!
# The transcript simulator of the hiding byte-level oracle

The transcript simulator of `P3/TranscriptSim.lean` answers a Merkle hash with the coordinate of
the field-level Merkle query of the same row. The hiding verifier hashes salted leaves: the rows
of a height group followed by one salt (`DomainSep.saltedRowBytes`, for the folding rounds
the rows flattened to base coordinates). In the ideal model a salted leaf is the row of its values
in `Fp3Model` followed by the salt read as `DomainSep.saltLen` values of `Fp3Model`
(`HidingSponge.inputHasherZk`,
`friHasherZk`). This file fixes that injection and gives the simulator of the hiding verifier:

* `saltEmbed`: a salt as `DomainSep.saltLen` values of `Fp3Model`, a byte to the base-field
  element of its value; it is injective (`saltEmbed_injective`), since `256 < p`, for every salt
  length;
* `merkleQZ`: the field-level Merkle query of a byte-level salted leaf
  `sep.leafInput (saltedRowBytes row salt)` is `.rows (row ++ (saltEmbed salt).toArray)`, of a node the
  node; distinct byte-level Merkle hashes have distinct queries (`merkleQZ_injective`);
* `simStepZ`, `ReachZ`, `simulatorZ`: the simulator with `merkleQZ` in place of `merkleQ`; the
  transcript hashes are answered as before (`simStepZ_tInput`), so the coupling of the rounds of
  the transcript (`SimCoupling.couplingFacts_of_reach`) holds for it as well
  (`couplingFacts_of_reachZ`);
* `mergedOracleZ`: the byte-level oracle that answers as the log, and every other salted leaf or
  node as the field-level oracle; it gives the salted commitment schemes of the ideal model
  (`zkInputMmcsOf_mergedOracleZ`, `zkFriMmcsOf_mergedOracleZ`), through
  `HidingMmcsCongr.hidingMmcs_prunedMmcs_congr`: the two hashers agree on salted leaves, which are
  the only leaves the salted scheme hashes.
-/

namespace Cryptix.CertiFRI.P3.TranscriptSimZk

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Encoding ByteOracle IdealCoords TranscriptSim ByteTranscript ChainCoupling Cryptix.CertiFRI.P3.Wire

/-! ## The salt in the field model -/

/-- A salt as `DomainSep.saltLen` values of `Fp3Model`: byte `i` as the base-field element of its
value, in order. -/
def saltEmbed (s : DomainSep.Salt) : Vector Fp3Model DomainSep.saltLen :=
  s.bytes.map fun b => ⟨((b.toNat : ℕ) : GoldilocksField), 0, 0⟩

theorem natCast_inj_of_lt {a b : ℕ} (ha : a < 2 ^ 48) (hb : b < 2 ^ 48)
    (h : (a : GoldilocksField) = (b : GoldilocksField)) : a = b := by
  have hp : 2 ^ 48 < Goldilocks.order := by unfold Goldilocks.order; norm_num
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt (ha.trans hp), Nat.mod_eq_of_lt (hb.trans hp)] at h

/-- **The salt embedding is injective**: distinct bytes are distinct elements, as `256 < p`. -/
theorem saltEmbed_injective : Function.Injective saltEmbed := by
  have hb : Function.Injective fun b : UInt8 =>
      (⟨((b.toNat : ℕ) : GoldilocksField), 0, 0⟩ : Fp3Model) := by
    intro a b h
    simp only [Fp3Model.mk.injEq, and_true] at h
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    exact UInt8.toNat_inj.mp (natCast_inj_of_lt (by omega) (by omega) h)
  rintro ⟨a⟩ ⟨b⟩ h
  have hl := congrArg Vector.toList h
  simp only [saltEmbed, Vector.toList_map] at hl
  simp only [DomainSep.Salt.mk.injEq]
  exact Vector.toList_inj.mp ((List.map_injective_iff.mpr hb) hl)

/-! ## The bytes of salted leaves -/

theorem saltedEntriesBytes_salted (xs : List Goldilocks) (s : DomainSep.Salt) :
    saltedEntriesBytes (xs.map Sum.inl ++ [Sum.inr s]).toArray =
      DomainSep.saltedRowBytes xs.toArray s := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  unfold saltedEntriesBytes DomainSep.saltedRowBytes
  rw [← Array.foldl_toList, List.toList_toArray, List.foldl_append, List.foldl_map]
  simp only [List.foldl_cons, List.foldl_nil, ByteArray.data_append, Array.toList_append,
    rowBytes_toList]
  congr 1
  have : ∀ (acc : ByteArray) (ys : List Goldilocks),
      (ys.foldl (fun b a => Goldilocks.pushBytes b a) acc).data.toList =
        acc.data.toList ++ ys.flatMap elemBytes := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons y ys ih => simp [ih, pushBytes_toList]
  rw [this]
  simp

theorem saltedExt3EntriesBytes_salted (xs : List GoldilocksExt3) (s : DomainSep.Salt) :
    saltedExt3EntriesBytes (xs.map Sum.inl ++ [Sum.inr s]).toArray =
      DomainSep.saltedRowBytes (flatten3 xs.toArray) s := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  unfold saltedExt3EntriesBytes DomainSep.saltedRowBytes
  rw [← Array.foldl_toList, List.toList_toArray, List.foldl_append, List.foldl_map]
  simp only [List.foldl_cons, List.foldl_nil, ByteArray.data_append, Array.toList_append,
    rowBytes_toList, flatten3_toList]
  congr 1
  rw [foldl_ext3PushBytes_toList]
  simp

/-! ## The field-level Merkle query of a byte-level Merkle hash -/

/-- The field-level row of a salted leaf. -/
def saltedRow (r : Array Goldilocks) (s : DomainSep.Salt) : Array Fp3Model :=
  r.map GoldilocksExt3.starkModel.toFieldModel.base.toModel ++ (saltEmbed s).toArray

theorem saltedRow_injective {r r' : Array Goldilocks} {s s' : DomainSep.Salt}
    (h : saltedRow r s = saltedRow r' s') : r = r' ∧ s = s' := by
  have hl := congrArg Array.toList h
  simp only [saltedRow, Array.toList_append, Array.toList_map] at hl
  obtain ⟨h₁, h₂⟩ := List.append_inj' hl (by simp)
  refine ⟨?_, saltEmbed_injective (by simpa using h₂)⟩
  have := List.map_injective_iff.mpr base_toModel_injective h₁
  exact Array.toList_inj.mp this

open Classical in
/-- The field-level Merkle query of a byte-level salted leaf or node, if `x` is one. -/
noncomputable def merkleQZ (sep : DomainSep) (x : DomainSep.KeyedInput) :
    Option (HashQuery Fp3Model Digest) :=
  if h : ∃ p : Array Goldilocks × DomainSep.Salt,
      x = sep.leafInput (DomainSep.saltedRowBytes p.1 p.2) then
    some (.rows (saltedRow (Classical.choose h).1 (Classical.choose h).2))
  else if h : ∃ p : Digest × Digest, x = (HashCall.node p.1 p.2).input sep then
    some (.node (Classical.choose h).1 (Classical.choose h).2)
  else none

theorem merkleQZ_eq_some {sep : DomainSep} {x : DomainSep.KeyedInput}
    {q : HashQuery Fp3Model Digest} (h : merkleQZ sep x = some q) :
    (∃ r s, x = sep.leafInput (DomainSep.saltedRowBytes r s) ∧ q = .rows (saltedRow r s)) ∨
    (∃ a b, x = (HashCall.node a b).input sep ∧ q = .node a b) := by
  unfold merkleQZ at h
  by_cases h₁ : ∃ p : Array Goldilocks × DomainSep.Salt,
      x = sep.leafInput (DomainSep.saltedRowBytes p.1 p.2)
  · rw [dite_eq_left_of_eq_true (eq_true h₁)] at h
    cases h
    exact .inl ⟨_, _, Classical.choose_spec h₁, rfl⟩
  · rw [dite_eq_right_of_eq_false (eq_false h₁)] at h
    by_cases h₂ : ∃ p : Digest × Digest, x = (HashCall.node p.1 p.2).input sep
    · rw [dite_eq_left_of_eq_true (eq_true h₂)] at h
      cases h
      exact .inr ⟨_, _, Classical.choose_spec h₂, rfl⟩
    · rw [dite_eq_right_of_eq_false (eq_false h₂)] at h
      cases h

theorem merkleQZ_salted (sep : DomainSep) (r : Array Goldilocks) (s : DomainSep.Salt) :
    merkleQZ sep (sep.leafInput (DomainSep.saltedRowBytes r s)) =
      some (.rows (saltedRow r s)) := by
  have h : ∃ p : Array Goldilocks × DomainSep.Salt,
      sep.leafInput (DomainSep.saltedRowBytes r s) =
        sep.leafInput (DomainSep.saltedRowBytes p.1 p.2) := ⟨(r, s), rfl⟩
  have hc : ∀ hp : ∃ p : Array Goldilocks × DomainSep.Salt,
      sep.leafInput (DomainSep.saltedRowBytes r s) =
        sep.leafInput (DomainSep.saltedRowBytes p.1 p.2), Classical.choose hp = (r, s) :=
    fun hp => by
      obtain ⟨h₁, h₂⟩ := sep.saltedLeafInput_injective (Classical.choose_spec hp)
      exact Prod.ext h₁.symm h₂.symm
  unfold merkleQZ
  rw [dite_eq_left_of_eq_true (eq_true h), hc]

theorem merkleQZ_node (sep : DomainSep) (a b : Digest) :
    merkleQZ sep ((HashCall.node a b).input sep) = some (.node a b) := by
  have hl : ¬ ∃ p : Array Goldilocks × DomainSep.Salt,
      (HashCall.node a b).input sep = sep.leafInput (DomainSep.saltedRowBytes p.1 p.2) := by
    rintro ⟨p, hp⟩
    exact sep.leafInput_ne_nodeInput _ a b hp.symm
  have h : ∃ p : Digest × Digest,
      (HashCall.node a b).input sep = (HashCall.node p.1 p.2).input sep := ⟨(a, b), rfl⟩
  have hc : ∀ hp : ∃ p : Digest × Digest,
      (HashCall.node a b).input sep = (HashCall.node p.1 p.2).input sep,
      Classical.choose hp = (a, b) := fun hp => by
    have := HashCall.input_injective sep (Classical.choose_spec hp)
    simp only [HashCall.node.injEq] at this
    exact Prod.ext this.1.symm this.2.symm
  unfold merkleQZ
  rw [dite_eq_right_of_eq_false (eq_false hl), dite_eq_left_of_eq_true (eq_true h), hc]

theorem merkleQZ_tInput (sep : DomainSep) (P : ByteArray) : merkleQZ sep (tInput sep P) = none := by
  cases h : merkleQZ sep (tInput sep P) with
  | none => rfl
  | some q =>
    rcases merkleQZ_eq_some h with ⟨r, s, hr, -⟩ | ⟨a, b, hr, -⟩
    · exact absurd hr.symm (sep.leafInput_ne_transcriptInput _ P)
    · cases HashCall.input_injective sep hr

/-- **Distinct byte-level Merkle hashes have distinct field-level Merkle queries.** -/
theorem merkleQZ_injective (sep : DomainSep) {x x' : DomainSep.KeyedInput}
    {q : HashQuery Fp3Model Digest} (h : merkleQZ sep x = some q)
    (h' : merkleQZ sep x' = some q) : x = x' := by
  rcases merkleQZ_eq_some h with ⟨r, s, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ <;>
    rcases merkleQZ_eq_some h' with ⟨r', s', rfl, h₂⟩ | ⟨a', b', rfl, h₂⟩
  · simp only [HashQuery.rows.injEq] at h₂
    obtain ⟨rfl, rfl⟩ := saltedRow_injective h₂
    rfl
  · cases h₂
  · cases h₂
  · simp only [HashQuery.node.injEq] at h₂
    rw [h₂.1, h₂.2]

/-! ## The simulator -/

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots] (W : Digest ≃ (Fin 4 → UInt64))

/-- **The step of the hiding simulator** on a fresh byte-level query: as `simStep`, with the
salted leaves of `merkleQZ`. -/
noncomputable def simStepZ (sep : DomainSep) (G : Grammar) (s₀ : Digest) (st : St fslots slots)
    (x : DomainSep.KeyedInput) : OracleComp (CA fslots slots) (Digest × St fslots slots) :=
  match merkleQZ sep x with
  | some q => merkleDigest q st
  | none =>
    match transcriptP sep x with
    | some P => transcriptStep W G s₀ P st
    | none => junkDigest st

/-- A transcript hash is answered by the hiding simulator as by the simulator. -/
theorem simStepZ_tInput (sep : DomainSep) (G : Grammar) (s₀ : Digest) (st : St fslots slots)
    (P : ByteArray) : simStepZ W sep G s₀ st (tInput sep P) = simStep W sep G s₀ st (tInput sep P) := by
  simp only [simStepZ, simStep, merkleQZ_tInput, SimCoupling.merkleQ_tInput,
    SimCoupling.transcriptP_tInput]

theorem unifFrom_simStepZ (sep : DomainSep) (G : Grammar) (s₀ : Digest) (st : St fslots slots)
    (x : DomainSep.KeyedInput) : UnifFrom (simStepZ W sep G s₀ st x) st.clog := by
  unfold simStepZ
  split
  · exact unifFrom_merkle _ st
  · split
    · exact unifFrom_transcriptStep W G s₀ _ st
    · exact unifFrom_junk st

theorem syncFrom_simStepZ (sep : DomainSep) (G : Grammar) (s₀ : Digest) (st : St fslots slots)
    (x : DomainSep.KeyedInput) :
    SyncFrom (fun p : Digest × St fslots slots => p.2.clog) (simStepZ W sep G s₀ st x)
      st.clog := by
  unfold simStepZ
  split
  · exact syncFrom_merkle _ st
  · split
    · exact syncFrom_transcriptStep W G s₀ _ st
    · exact syncFrom_junk st

theorem queryBound_simStepZ (sep : DomainSep) (G : Grammar) (s₀ : Digest) (st : St fslots slots)
    (x : DomainSep.KeyedInput) : (simStepZ W sep G s₀ st x).QueryBound (G.maxDigests + 10) := by
  unfold simStepZ
  split
  · exact (queryBound_merkle _ st).mono (by omega)
  · split
    · exact queryBound_transcriptStep W G s₀ _ st
    · exact (queryBound_junk st).mono (by omega)

/-- The hiding simulator makes at most five coordinate queries of squeeze queries per byte-level
query. -/
theorem queryBoundOn_simStepZ (sep : DomainSep) (G : Grammar) (s₀ : Digest)
    (st : St fslots slots) (x : DomainSep.KeyedInput) :
    (simStepZ W sep G s₀ st x).QueryBoundOn SqCoord 5 := by
  unfold simStepZ
  split
  · exact (queryBoundOn_merkle _ st).mono (by omega)
  · split
    · exact queryBoundOn_transcriptStep W G s₀ _ st
    · exact (queryBoundOn_junk st).mono (by omega)

variable (sep : DomainSep) (G : Grammar) (s₀ : Digest)

/-- **The states the hiding simulator reaches.** -/
inductive ReachZ : Log ByteAns → St fslots slots → CLog fslots slots → Prop
  | init : ReachZ [] St.init []
  | step {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
      {x : DomainSep.KeyedInput} {p : Digest × St fslots slots} {l'' : CLog fslots slots} :
      ReachZ l st l' → l.dlookup x = none → Outcome (simStepZ W sep G s₀ st x) l' p l'' →
      ReachZ (l ++ [⟨x, p.1⟩]) p.2 l''

theorem ReachZ.clog {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    (h : ReachZ W sep G s₀ l st l') : st.clog = l' := by
  induction h with
  | init => rfl
  | step _ _ hp ih => exact syncFrom_simStepZ W sep G s₀ _ _ _ _ (ih ▸ hp)

/-- **The hiding transcript simulator from its soundness.** -/
noncomputable def simulatorZ {Att : Type} (z₀ : Digest)
    (accepts : (∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) → Att → Bool)
    (Accepts : Log ByteAns → Att → Prop)
    (hsound : ∀ l st l' L a, ReachZ W sep G s₀ l st l' →
      CoordsOf (idealCoords fslots slots 64) L l' →
      ¬ ByteLinkHybrid.HybridBad z₀ l → ¬ ByteLinkHybrid.SpongeBad s₀ L → Accepts l a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) → accepts f a = true) :
    ByteLinkHybrid.IdealSimulator fslots slots 64 s₀ z₀ accepts Accepts (G.maxDigests + 10) where
  σ := St fslots slots
  init := St.init
  step st _ x := simStepZ W sep G s₀ st x
  Inv := ReachZ W sep G s₀
  inv_init := .init
  queryBound st _ x := queryBound_simStepZ W sep G s₀ st x
  fresh _ _ _ _ hinv hx _ _ hq := .step hinv hx hq
  uniform l st l' x hinv _ h := by
    rw [← hinv.clog]
    exact unifFrom_simStepZ W sep G s₀ st x h
  sound l st l' L a hinv hco hb hb' hacc f hf := hsound l st l' L a hinv hco hb hb' hacc f hf

/-! ## The coupling of the rounds -/

section Coupling

open SimCoupling

variable {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x} {sep G s₀}

theorem inv_stepZ {σ : Digest → ℕ} {l : Log ByteAns} {st st' : St fslots slots}
    (hI : Inv f sep G s₀ σ l st) (hinit : 32 ≤ G.initBytes.size)
    (hne : ∀ hist, hist ≠ [] → G.parse hist ByteArray.empty = none)
    (hinj : ∀ hist b b' m, G.parse hist b = some m → G.parse hist b' = some m → b = b')
    {x : DomainSep.KeyedInput} {y : Digest} (hx : l.dlookup x = none)
    (hb : ¬ ByteLinkHybrid.HybridBad (prefixDigest G.initBytes) (l ++ [(⟨x, y⟩ : Sigma ByteAns)]))
    {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)} {cl' clF : CLog fslots slots}
    (hco : CoordsOf (idealCoords fslots slots 64) L clF)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) (hbad : ¬ ByteLinkHybrid.SpongeBad s₀ L)
    (h : Outcome (simStepZ DigestWords.digestWords sep G s₀ st x) st.clog (y, st') cl')
    (hpre : cl' <+: clF) :
    ∃ σ', Inv f sep G s₀ σ' (l ++ [(⟨x, y⟩ : Sigma ByteAns)]) st' := by
  by_cases ht : ∃ P, x = tInput sep P
  · obtain ⟨P, rfl⟩ := ht
    rw [simStepZ_tInput] at h
    exact hI.step hinit hne hinj hx hb hco hf hbad h hpre
  · have hp : Plain st (y, st') cl' := by
      unfold simStepZ at h
      split at h
      · exact plain_merkle h
      · split at h
        · next P hP => exact absurd ⟨P, eq_of_transcriptP hP⟩ ht
        · exact plain_junk h
    refine ⟨σ, inv_plain hI hp h.prefix ?_ ?_⟩
    · rintro ⟨hist, b, m, rfl, -⟩
      exact ht ⟨_, rfl⟩
    · rintro ⟨d, info, -, -, rfl⟩
      exact ht ⟨_, rfl⟩

theorem inv_of_reachZ (hinit : 32 ≤ G.initBytes.size)
    (hne : ∀ hist, hist ≠ [] → G.parse hist ByteArray.empty = none)
    (hinj : ∀ hist b b' m, G.parse hist b = some m → G.parse hist b' = some m → b = b')
    {lF : Log ByteAns} {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {clF : CLog fslots slots} (hco : CoordsOf (idealCoords fslots slots 64) L clF)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) (hbad : ¬ ByteLinkHybrid.SpongeBad s₀ L)
    (hbF : ¬ ByteLinkHybrid.HybridBad (prefixDigest G.initBytes) lF)
    {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    (hr : ReachZ DigestWords.digestWords sep G s₀ l st l') :
    l <+: lF → l' <+: clF → ∃ σ, Inv f sep G s₀ σ l st := by
  induction hr with
  | init => exact fun _ _ => ⟨_, inv_init⟩
  | @step l st l' x p l'' hr hx hp ih =>
    intro hl hl'
    obtain ⟨σ, hI⟩ := ih ((List.prefix_append _ _).trans hl) (hp.prefix.trans hl')
    rw [← hr.clog] at hp
    exact inv_stepZ hI hinit hne hinj hx (hybridBad_mono hl hbF) hco hf hbad hp hl'

/-- **The rounds of the byte-level log carry the challenges of the field-level oracle** in every
state the hiding simulator reaches, when neither log has a bad entry. -/
theorem couplingFacts_of_reachZ (sep : DomainSep) (G : Grammar) (s₀ : Digest)
    (hinit : 32 ≤ G.initBytes.size)
    (hinj : ∀ hist b b' m, G.parse hist b = some m → G.parse hist b' = some m → b = b')
    (hne : ∀ hist, hist ≠ [] → G.parse hist ByteArray.empty = none)
    {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x}
    (hr : ReachZ DigestWords.digestWords sep G s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hb : ¬ ByteLinkHybrid.HybridBad (prefixDigest G.initBytes) l)
    (hb' : ¬ ByteLinkHybrid.SpongeBad s₀ L)
    (hf : ∀ x y, L.dlookup x = some y → f x = y) :
    CouplingFacts sep l G s₀ f := by
  obtain ⟨σ, hI⟩ := inv_of_reachZ (f := f) hinit hne hinj hco hf hb' hb hr
    (List.prefix_refl _) (List.prefix_refl _)
  intro hist m b hbase hpok n ws s' hrun i r w hri hwi
  have hB : Base G st hist b :=
    base_of_baseAfter hI hist [] G.initBytes b (.inl ⟨rfl, rfl⟩)
      (parseOK_prefix (hs' := [m]) hpok) hbase
  obtain ⟨hm, hdg, -⟩ := parseOK_at (ms := []) hpok
  obtain ⟨hmatch, -⟩ := read_reqs hI hB hm hdg n 0 (.inl ⟨rfl, rfl⟩)
    (by simpa [roundReqs, rrOf] using hrun)
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hwi
  rw [idealAnswer_eq]
  exact hmatch i hi r (by simpa [roundReqs, rrOf] using hri)

end Coupling

/-! ## Merkle answers in the states the hiding simulator reaches -/

section Merkle

variable {sep G s₀}

/-- **Merkle answers of the byte-level log are coordinate answers**, and every coordinate of a
Merkle query in the coordinate log comes from a Merkle hash of the byte-level log. -/
theorem ReachZ.merkle {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    (h : ReachZ W sep G s₀ l st l') :
    (∀ x q d, merkleQZ sep x = some q → l.dlookup x = some d → l'.dlookup (otherQ q) = some d) ∧
    (∀ q, l'.dlookup (otherQ q) ≠ none → ∃ x, merkleQZ sep x = some q ∧ l.dlookup x ≠ none) := by
  induction h with
  | init => exact ⟨fun _ _ _ _ h => by simp at h, fun _ h => by simp at h⟩
  | @step l st l₂ x p l₃ hr hx hp ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    have hcl := hr.clog
    unfold simStepZ at hp
    cases hq : merkleQZ sep x with
    | some q =>
      simp only [hq] at hp
      have hfresh : st.clog.dlookup (otherQ q) = none := by
        rw [hcl]
        by_contra hne
        obtain ⟨y, hy, hyl⟩ := ih₂ q hne
        rw [merkleQZ_injective sep hy hq] at hyl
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

/-- The byte-level oracle that answers as the log `l`, and every other salted leaf or node as the
field-level oracle `f` answers its Merkle query. -/
noncomputable def mergedOracleZ (sep : DomainSep) (l : Log ByteAns)
    (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) (x : DomainSep.KeyedInput) : Digest :=
  match l.dlookup x with
  | some d => d
  | none =>
    match merkleQZ sep x with
    | some q => f (.other q)
    | none => default

omit [NeZero fslots] [NeZero slots] in
theorem mergedOracleZ_agrees (l : Log ByteAns) (f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x) :
    ∀ x y, l.dlookup x = some y → mergedOracleZ sep l f x = y := fun x y h => by
  simp only [mergedOracleZ, h]

/-- **Merkle hashes of the merged oracle are the field-level answers.** -/
theorem mergedOracleZ_merkle {l : Log ByteAns} {st : St fslots slots} {l' : CLog fslots slots}
    {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x} (hr : ReachZ W sep G s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hf : ∀ x y, L.dlookup x = some y → f x = y) {x : DomainSep.KeyedInput}
    {q : HashQuery Fp3Model Digest} (hq : merkleQZ sep x = some q) :
    mergedOracleZ sep l f x = f (.other q) := by
  unfold mergedOracleZ
  cases hx : l.dlookup x with
  | some d =>
    have h₁ := (hr.merkle W).1 x q d hq hx
    obtain ⟨y, hy, hyd⟩ := hco (.other q) ⟨0, Nat.one_pos⟩ d h₁
    rw [hf _ _ hy]
    exact hyd.symm
  | none =>
    simp only [hq]
    rfl

omit [NeZero fslots] [NeZero slots] in
theorem saltedRow_eq_map (xs : List Goldilocks) (s : DomainSep.Salt) :
    saltedRow xs.toArray s = (xs.map Sum.inl ++ [Sum.inr s]).toArray.flatMap
      (Sum.elim (fun a => #[GoldilocksExt3.starkModel.toFieldModel.base.toModel a])
        fun s => (saltEmbed s).toArray) := by
  apply Array.toList_inj.mp
  have key : ∀ (f : Goldilocks → Fp3Model) (l : List Goldilocks),
      l.map f = l.flatMap fun a => [f a] := fun f l => by
    induction l <;> simp_all
  simp only [saltedRow, Array.toList_append, Array.toList_map, Array.toList_flatMap,
    List.flatMap_append, List.flatMap_map]
  simp
  exact key _ _

omit [NeZero fslots] [NeZero slots] in
theorem saltedRow_eq_flatMap (xs : List GoldilocksExt3) (s : DomainSep.Salt) :
    saltedRow (flatten3 xs.toArray) s = (xs.map Sum.inl ++ [Sum.inr s]).toArray.flatMap
      (Sum.elim (fun e => (ExtensionOps.toBasis (F := Goldilocks) e).map
        GoldilocksExt3.starkModel.toFieldModel.base.toModel) fun s => (saltEmbed s).toArray) := by
  apply Array.toList_inj.mp
  simp only [saltedRow, Array.toList_append, Array.toList_map, flatten3_toList,
    Array.toList_flatMap, List.flatMap_append, List.flatMap_map]
  simp [ExtensionOps.toBasis, GoldilocksExt3.toBasis, List.map_flatMap]

/-- **The merged oracle gives the salted input commitment scheme of the ideal model.** -/
theorem zkInputMmcsOf_mergedOracleZ {l : Log ByteAns} {st : St fslots slots}
    {l' : CLog fslots slots} {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x} (hr : ReachZ W sep G s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hf : ∀ x y, L.dlookup x = some y → f x = y) (s₁ : Digest) :
    zkInputMmcsOf sep (mergedOracleZ sep l f) =
      hidingMmcs (prunedMmcs (inputHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₁ f)))) := by
  refine HidingMmcsCongr.hidingMmcs_prunedMmcs_congr ?_ fun xs s => ?_
  · funext a b
    exact mergedOracleZ_merkle W hr hco hf (merkleQZ_node sep a b)
  · show mergedOracleZ sep l f (sep.leafInput (saltedEntriesBytes _)) = _
    rw [saltedEntriesBytes_salted, mergedOracleZ_merkle W hr hco hf (merkleQZ_salted sep _ s),
      saltedRow_eq_map]
    rfl

/-- **The merged oracle gives the salted commitment scheme of the folding rounds of the ideal
model.** -/
theorem zkFriMmcsOf_mergedOracleZ {l : Log ByteAns} {st : St fslots slots}
    {l' : CLog fslots slots} {L : Log (ByteLinkHybrid.IdealAns fslots slots 64)}
    {f : ∀ x, ByteLinkHybrid.IdealAns fslots slots 64 x} (hr : ReachZ W sep G s₀ l st l')
    (hco : CoordsOf (idealCoords fslots slots 64) L l')
    (hf : ∀ x y, L.dlookup x = some y → f x = y) (s₁ : Digest) :
    zkFriMmcsOf sep (mergedOracleZ sep l f) =
      hidingMmcs (prunedMmcs (friHasherZk GoldilocksExt3.starkModel.toFieldModel saltEmbed
        (hasherOf (spongeToFS s₁ f)))) := by
  refine HidingMmcsCongr.hidingMmcs_prunedMmcs_congr ?_ fun xs s => ?_
  · funext a b
    exact mergedOracleZ_merkle W hr hco hf (merkleQZ_node sep a b)
  · show mergedOracleZ sep l f (sep.leafInput (saltedExt3EntriesBytes _)) = _
    rw [saltedExt3EntriesBytes_salted, mergedOracleZ_merkle W hr hco hf (merkleQZ_salted sep _ s),
      saltedRow_eq_flatMap]
    rfl

end Merkle

end Cryptix.CertiFRI.P3.TranscriptSimZk
