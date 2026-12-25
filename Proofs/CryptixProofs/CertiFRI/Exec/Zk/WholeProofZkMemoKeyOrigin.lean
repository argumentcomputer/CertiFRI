import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoKeys
import CryptixProofs.CertiFRI.Exec.Zk.WholeProofFreshPhases
import CryptixProofs.CertiFRI.P3.ByteZkStreamFresh

/-!
# Where the keys of the memoized prover come from

Every transcript input of the memoized prover starts with a digest answered earlier in the log,
or carries the stage-1 root, an answer, at the fixed offset `oOf pk` of the first transcript
input (`firstMsg_bytes`). Every node input starts with its left child, an answer. Every salted
leaf input ends with a salt of the table.

* `Lead o l s`: the input of `s` starts with an answer of `l`, or carries one at offset `o`.
* `Wset o x`: the at most two digests that start the payload of `x` or appear in it at offset
  `o` (`card_Wset_le`).
* `QOKP Q c l Post`: `QOK Q c l`, and every outcome satisfies `Post`.
* The challenger keeps `Lead` and queries keys whose `Wset` holds an answer
  (`qokp_sampleByteO` … `qokp_powCheckMO`, `qokp_sampleIndicesO`).
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.Program Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## Bytes of the transcript inputs -/

section Bytes

theorem obs3_append (s : ChallengerState) (a b : List (Observation Goldilocks Ext Digest)) :
    obs3 s (a ++ b) = obs3 (obs3 s a) b := by
  unfold obs3
  exact List.foldl_append

theorem bl_obs3_prefix : ∀ (os : List (Observation Goldilocks Ext Digest)) (s : ChallengerState),
    bl s.input <+: bl (obs3 s os).input
  | [], _ => List.prefix_refl _
  | o :: os, s => (bl_observe3 s o).trans (bl_obs3_prefix os (s.observe3 o))

/-- A digest observed after `A` lies at offset `|A|` of every later input. -/
theorem drop_prefix_obs3 (s : ChallengerState) (A B : List (Observation Goldilocks Ext Digest))
    (d : Digest) :
    bl d.toBytes <+:
      (bl (obs3 s (A ++ [.digest d] ++ B)).input).drop (bl (obs3 s A).input).length := by
  rw [obs3_append, obs3_append]
  obtain ⟨R, hR⟩ := bl_obs3_prefix B (obs3 (obs3 s A) [.digest d])
  rw [← hR]
  have e : bl (obs3 (obs3 s A) [.digest d]).input = bl (obs3 s A).input ++ bl d.toBytes :=
    bl_append (obs3 s A).input d.toBytes
  rw [e, List.append_assoc, List.drop_left]
  exact List.prefix_append _ _

/-- The offset of the stage-1 root in the first transcript input. -/
def oOf (pk : ProvingKey) : ℕ :=
  (bl (obs3 (v6ZkSingleInit pk.pub.key) (shapeMessage pk.pub.sys ++ activeMessage pk.pub.active ++
    fixedMessage pk.pub.sys)).input).length

/-- **The stage-1 root lies at offset `oOf pk` of the first transcript input.** -/
theorem firstMsg_bytes (pk : ProvingKey) (c1 : Digest) (cl : Claims) :
    bl c1.toBytes <+:
      (bl (obs3 (v6ZkSingleInit pk.pub.key) (firstMsg pk.pub c1 cl)).input).drop (oOf pk) := by
  have e : firstMsg pk.pub c1 cl = (shapeMessage pk.pub.sys ++ activeMessage pk.pub.active ++
      fixedMessage pk.pub.sys) ++ [.digest c1] ++
        (pk.pub.logDegrees.toList.map observeNat ++ claimsMessage cl) := by
    unfold firstMsg
    simp only [List.append_assoc]
  rw [e]
  exact drop_prefix_obs3 _ _ _ c1

end Bytes

/-! ## Leading answers -/

section Lead

/-- The input of `s` starts with an answer of `l`, or carries one at offset `o`. -/
def Lead (o : ℕ) (l : Log ByteAns) (s : ChallengerState) : Prop :=
  ∃ e ∈ l, bl (Digest.toBytes e.2) <+: bl s.input ∨
    bl (Digest.toBytes e.2) <+: (bl s.input).drop o

variable {o : ℕ}

theorem Lead.mono {l l' : Log ByteAns} {s : ChallengerState} (h : Lead o l s) (hl : l <+: l') :
    Lead o l' s :=
  let ⟨e, he, hp⟩ := h
  ⟨e, hl.subset he, hp⟩

theorem Lead.extend {l : Log ByteAns} {s s' : ChallengerState} (h : Lead o l s)
    (hs : bl s.input <+: bl s'.input) : Lead o l s' := by
  obtain ⟨e, he, hp | hp⟩ := h
  · exact ⟨e, he, Or.inl (hp.trans hs)⟩
  · exact ⟨e, he, Or.inr (hp.trans (hs.drop o))⟩

theorem Lead.observe3 {l : Log ByteAns} {s : ChallengerState} (h : Lead o l s)
    (ob : Observation Goldilocks GoldilocksExt3 Digest) : Lead o l (s.observe3 ob) :=
  h.extend (bl_observe3 s ob)

theorem Lead.obs3 {l : Log ByteAns} {s : ChallengerState} (h : Lead o l s)
    (os : List (Observation Goldilocks Ext Digest)) : Lead o l (obs3 s os) :=
  h.extend (bl_obs3_prefix os s)

theorem lead_of_mem {l : Log ByteAns} {s : ChallengerState} {e : Sigma ByteAns} (he : e ∈ l)
    (h : bl (Digest.toBytes e.2) <+: bl s.input) : Lead o l s :=
  ⟨e, he, Or.inl h⟩

open Classical in
/-- The digest whose bytes start `L`, if any. -/
noncomputable def digestAt (L : List UInt8) : Digest :=
  if h : ∃ d : Digest, bl d.toBytes <+: L then h.choose else default

theorem digestAt_eq {L : List UInt8} {d : Digest} (h : bl d.toBytes <+: L) :
    digestAt L = d := by
  unfold digestAt
  split
  · rename_i hex
    exact digest_eq_of_prefix' hex.choose_spec h
  · rename_i hn
    exact absurd ⟨d, h⟩ hn

/-- The digests that start the payload of `x` or appear in it at offset `o`. -/
noncomputable def Wset (o : ℕ) (x : DomainSep.KeyedInput) : Finset Digest :=
  {digestAt (bl x.payload), digestAt ((bl x.payload).drop o)}

theorem mem_Wset {x : DomainSep.KeyedInput} {d : Digest}
    (h : bl d.toBytes <+: bl x.payload ∨ bl d.toBytes <+: (bl x.payload).drop o) :
    d ∈ Wset o x := by
  unfold Wset
  rcases h with h | h
  · rw [digestAt_eq h]
    exact Finset.mem_insert_self _ _
  · rw [digestAt_eq h]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- **At most two digests** start the payload or appear at offset `o`. -/
theorem card_Wset_le (o : ℕ) (x : DomainSep.KeyedInput) : (Wset o x).card ≤ 2 :=
  Finset.card_le_two

/-- **A transcript query from a led state** has an answer of the log in its `Wset`. -/
theorem Lead.ansOr {l : Log ByteAns} {s : ChallengerState} (h : Lead o l s) (sep : DomainSep)
    (S : DomainSep.KeyedInput → Prop) :
    AnsOr (Wset o) S l (sep.transcriptInput s.input) := by
  obtain ⟨e, he, hp⟩ := h
  exact Or.inl ⟨e, he, mem_Wset (d := e.2) hp⟩

end Lead

/-! ## Queries with a postcondition -/

section QOKP

/-- `QOK Q c l`, and every outcome of `c` from `l` satisfies `Post`. -/
def QOKP (Q : Log ByteAns → DomainSep.KeyedInput → Prop) {α : Type}
    (c : OracleComp ByteAns α) (l : Log ByteAns) (Post : α → Log ByteAns → Prop) : Prop :=
  QOK Q c l ∧ ∀ a l', Outcome c l a l' → Post a l'

variable {Q : Log ByteAns → DomainSep.KeyedInput → Prop}

theorem QOKP.bind {α β : Type} {c : OracleComp ByteAns α} {g : α → OracleComp ByteAns β}
    {l : Log ByteAns} {P : α → Log ByteAns → Prop} {R : β → Log ByteAns → Prop}
    (hc : QOKP Q c l P) (hg : ∀ a l', l <+: l' → P a l' → QOKP Q (g a) l' R) :
    QOKP Q (c.bind g) l R := by
  refine ⟨hc.1.bind fun a l' ho => (hg a l' ho.prefix (hc.2 a l' ho)).1, fun b l'' ho => ?_⟩
  obtain ⟨a, l', h1, h2⟩ := outcome_bind.mp ho
  exact (hg a l' h1.prefix (hc.2 a l' h1)).2 b l'' h2

theorem QOKP.pure {α : Type} {a : α} {l : Log ByteAns} {P : α → Log ByteAns → Prop}
    (h : P a l) : QOKP Q (OracleComp.pure a) l P := by
  refine ⟨trivial, fun a' l' ho => ?_⟩
  obtain ⟨rfl, rfl⟩ := ho
  exact h

theorem QOKP.mono {α : Type} {c : OracleComp ByteAns α} {l : Log ByteAns}
    {P P' : α → Log ByteAns → Prop} (h : QOKP Q c l P) (hP : ∀ a l', P a l' → P' a l') :
    QOKP Q c l P' :=
  ⟨h.1, fun a l' ho => hP a l' (h.2 a l' ho)⟩

/-- A query that satisfies `Q`, then a continuation from every log that holds its answer. -/
theorem QOKP.query {α : Type} {x : DomainSep.KeyedInput} {k : Digest → OracleComp ByteAns α}
    {l : Log ByteAns} {P : α → Log ByteAns → Prop} (hx : Q l x)
    (hk : ∀ y l₁, l <+: l₁ → (⟨x, y⟩ : Sigma ByteAns) ∈ l₁ → QOKP Q (k y) l₁ P) :
    QOKP Q (.queryBind x k) l P := by
  have hs : ∀ y, l.dlookup x = some y → QOKP Q (k y) l P := fun y hy =>
    hk y l (List.prefix_refl l) (List.of_mem_dlookup (Option.mem_def.mpr hy))
  have hf : ∀ y, QOKP Q (k y) (l ++ [⟨x, y⟩]) P := fun y =>
    hk y _ (List.prefix_append _ _) (List.mem_append_right _ (List.mem_singleton_self _))
  refine ⟨⟨hx, fun y => ⟨fun hy => (hs y hy).1, fun _ => (hf y).1⟩⟩, fun a l' ho => ?_⟩
  cases hy : l.dlookup x with
  | some y => exact (hs y hy).2 a l' ((outcome_queryBind_of_lookup hy k a l').mp ho)
  | none =>
    obtain ⟨y, hy'⟩ := (outcome_queryBind_of_fresh hy k a l').mp ho
    exact (hf y).2 a l' hy'

/-- A computation without queries satisfies every condition and keeps the log. -/
theorem qokp_of_queryBound_zero {α : Type} {c : OracleComp ByteAns α} (hc : c.QueryBound 0)
    (l : Log ByteAns) : QOKP Q c l fun _ l' => l' = l := by
  cases c with
  | pure a => exact QOKP.pure rfl
  | queryBind x k => exact absurd hc (queryBound_queryBind_zero x k)

theorem QOK_of_queryBound_zero {α : Type} {c : OracleComp ByteAns α} (hc : c.QueryBound 0)
    (l : Log ByteAns) : QOK Q c l :=
  (qokp_of_queryBound_zero hc l).1

end QOKP

/-! ## The challenger -/

section Challenger

variable {o : ℕ} {S : DomainSep.KeyedInput → Prop} (sep : DomainSep)

theorem qokp_sampleByteO {s : ChallengerState} {l : Log ByteAns} (h : Lead o l s) :
    QOKP (AnsOr (Wset o) S) (sampleByteO sep s) l fun p l' => Lead o l' p.2 := by
  obtain ⟨input, output, ex⟩ := s
  cases output with
  | cons b out => exact QOKP.pure h
  | nil =>
    refine QOKP.query (h.ansOr sep S) fun y l₁ _ hy => QOKP.pure (lead_of_mem hy ?_)
    rw [sampleByte_input_of_nil (fun _ => y.toBytes) rfl]

theorem qokp_sampleBytesO : ∀ (count : ℕ) (shift acc : UInt64) (s : ChallengerState)
    (l : Log ByteAns), Lead o l s →
      QOKP (AnsOr (Wset o) S) (sampleBytesO sep count shift acc s) l fun p l' => Lead o l' p.2
  | 0, _, _, _, _, h => QOKP.pure h
  | count + 1, _, _, _, _, h =>
    (qokp_sampleByteO sep h).bind fun p l₁ _ hp => qokp_sampleBytesO count _ _ p.2 l₁ hp

theorem qokp_sampleBitsO (bits : ℕ) {s : ChallengerState} {l : Log ByteAns} (h : Lead o l s) :
    QOKP (AnsOr (Wset o) S) (sampleBitsO sep s bits) l fun p l' => Lead o l' p.2 :=
  (qokp_sampleBytesO sep 8 0 0 s l h).bind fun _ _ _ hp => QOKP.pure hp

theorem qokp_sampleBaseWithO : ∀ (n : ℕ) (s : ChallengerState) (l : Log ByteAns), Lead o l s →
    QOKP (AnsOr (Wset o) S) (sampleBaseWithO sep n s) l
      fun r l' => ∀ a s', r = some (a, s') → Lead o l' s'
  | 0, _, _, _ => QOKP.pure fun _ _ h => by cases h
  | n + 1, s, l, h => by
    cases hex : s.exhausted
    · have e : sampleBaseWithO sep (n + 1) s = (sampleBytesO sep 8 0 0 s).bind fun p =>
          match Goldilocks.ofCanonical? p.1 with
          | some a => .pure (some (a, p.2))
          | none => sampleBaseWithO sep n p.2 := by
        simp only [sampleBaseWithO, hex, Bool.false_eq_true, ↓reduceIte]
        try rfl
      rw [e]
      refine (qokp_sampleBytesO sep 8 0 0 s l h).bind fun p l₁ _ hp => ?_
      split
      · exact QOKP.pure fun a' s' he => by cases he; exact hp
      · exact qokp_sampleBaseWithO n p.2 l₁ hp
    · have e : sampleBaseWithO sep (n + 1) s = .pure none := by
        simp only [sampleBaseWithO, hex, ↓reduceIte]
      rw [e]
      exact QOKP.pure fun _ _ h => by cases h

theorem qokp_sampleExt3O {s : ChallengerState} {l : Log ByteAns} (h : Lead o l s) :
    QOKP (AnsOr (Wset o) S) (sampleExt3O sep s) l fun p l' => Lead o l' p.2 := by
  unfold sampleExt3O
  refine (qokp_sampleBaseWithO sep _ s l h).bind fun r₀ l₀ hl₀ h₀ => ?_
  rcases r₀ with _ | ⟨c0, s₁⟩
  · exact QOKP.pure (h.mono hl₀)
  · refine (qokp_sampleBaseWithO sep _ s₁ l₀ (h₀ c0 s₁ rfl)).bind fun r₁ l₁ hl₁ h₁ => ?_
    rcases r₁ with _ | ⟨c1, s₂⟩
    · exact QOKP.pure (h.mono (hl₀.trans hl₁))
    · refine (qokp_sampleBaseWithO sep _ s₂ l₁ (h₁ c1 s₂ rfl)).bind fun r₂ l₂ hl₂ h₂ => ?_
      rcases r₂ with _ | ⟨c2, s₃⟩
      · exact QOKP.pure (h.mono ((hl₀.trans hl₁).trans hl₂))
      · exact QOKP.pure (h₂ c2 s₃ rfl)

theorem qokp_sampleExtManyO : ∀ (k : ℕ) (s : ChallengerState) (l : Log ByteAns), Lead o l s →
    QOKP (AnsOr (Wset o) S) (sampleExtManyO sep k s) l fun p l' => Lead o l' p.2
  | 0, _, _, h => QOKP.pure h
  | k + 1, _, _, h => (qokp_sampleExt3O sep h).bind fun p l₁ _ hp =>
      (qokp_sampleExtManyO k p.2 l₁ hp).bind fun _ _ _ hq => QOKP.pure hq

theorem qokp_scheduleO {s : ChallengerState} {l : Log ByteAns} (mw mo : ℕ) (h : Lead o l s) :
    QOKP (AnsOr (Wset o) S) (scheduleO sep s mw mo) l fun p l' => Lead o l' p.2 :=
  (qokp_sampleExtManyO sep _ s l h).bind fun p l₁ _ hp =>
    (qokp_sampleExtManyO sep _ p.2 l₁ hp).bind fun _ _ _ hq => QOKP.pure hq

theorem qokp_lookupChallengesO {s : ChallengerState} {l : Log ByteAns} (h : Lead o l s) :
    QOKP (AnsOr (Wset o) S) (lookupChallengesO sep s) l fun p l' => Lead o l' p.2.2 :=
  (qokp_sampleExt3O sep h).bind fun _ _ _ hb => (qokp_sampleExt3O sep (hb.observe3 _)).bind
    fun _ _ _ hg => QOKP.pure (hg.observe3 _)

theorem qokp_sampleIndicesO (bits : ℕ) : ∀ (count : ℕ) (s : ChallengerState) (l : Log ByteAns),
    Lead o l s → QOKP (AnsOr (Wset o) S) (sampleIndicesO sep bits count s) l fun _ _ => True
  | 0, _, _, _ => QOKP.pure trivial
  | count + 1, _, _, h => (qokp_sampleBitsO sep bits h).bind fun p l₁ _ hp =>
      (qokp_sampleIndicesO bits count p.2 l₁ hp).bind fun _ _ _ _ => QOKP.pure trivial

theorem qokp_grindCheckMO (bits : ℕ) {s : ChallengerState} :
    ∀ (fuel w : ℕ) (first : Option (ℕ × ChallengerState)) (l : Log ByteAns), Lead o l s →
      (∀ q, first = some q → Lead o l q.2) →
      QOKP (AnsOr (Wset o) S) (grindCheckMO sep bits fuel w first s) l
        fun r l' => Lead o l' r.2.2
  | 0, w, none, l, h, _ => by
    show QOKP _ ((sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat 0))) bits).bind fun p =>
      .pure (Goldilocks.ofNat 0, !p.2.exhausted && (p.1 == 0), p.2)) l _
    exact (qokp_sampleBitsO sep bits (h.observe3 _)).bind fun _ _ _ hp => QOKP.pure hp
  | 0, _, some q, _, _, hf => QOKP.pure (hf q rfl)
  | fuel + 1, w, first, l, h, hf => by
    show QOKP _ ((sampleBitsO sep (s.observe3 (.base (Goldilocks.ofNat w))) bits).bind fun p =>
      if p.1 = 0 then .pure (Goldilocks.ofNat w, !p.2.exhausted && (p.1 == 0), p.2)
      else grindCheckMO sep bits fuel (w + 1) (first.or (some p)) s) l _
    refine (qokp_sampleBitsO sep bits (h.observe3 _)).bind fun p l₁ hl₁ hp => ?_
    split_ifs
    · exact QOKP.pure hp
    · refine qokp_grindCheckMO bits fuel (w + 1) _ l₁ (h.mono hl₁) fun q hq => ?_
      cases first with
      | none =>
        obtain rfl := Option.some.inj hq
        exact hp
      | some q0 =>
        obtain rfl := Option.some.inj hq
        exact (hf q0 rfl).mono hl₁

theorem qokp_powCheckMO (bits fuel : ℕ) {s : ChallengerState} {l : Log ByteAns}
    (h : Lead o l s) :
    QOKP (AnsOr (Wset o) S) (powCheckMO sep bits fuel s) l fun r l' => Lead o l' r.2.2 := by
  unfold powCheckMO
  split_ifs
  · exact QOKP.pure h
  · exact QOKP.pure h
  · exact qokp_grindCheckMO sep bits fuel 0 none l h fun q hq => by cases hq

end Challenger

end Cryptix.CertiFRI.Zk.WholeProof
