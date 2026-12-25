import CryptixProofs.CertiFRI.Exec.Zk.WholeProofZkMemoResidSkel
import CryptixProofs.CertiFRI.Exec.Zk.HidingProverMemo

/-!
# Skeletons of the challenger

The challenger queries the oracle only to hash its input buffer, when its output buffer is empty.
Two challenger states with the same output buffer and the same exhausted flag (`ChalRel`), whose
input buffers may differ, therefore query at the same steps: both hash at the same moments, with
transcript inputs of the same domain as keys (`ChalKeyRel`), and every hash replaces the input
buffer by the digest, after which the two states agree. Every sampled value is a function of the
output buffer, the flag and the answers, so the two runs sample equal values and end in related
states.

* `skel_sampleByteO`, `skel_sampleBytesO`, `skel_sampleBitsO`, `skel_sampleBaseWithO`.
* `skel_sampleExt3O`, `skel_sampleExtManyO`, `skel_scheduleO`, `skel_lookupChallengesO`.
* `skel_grindCheckMO`, `skel_powCheckMO`, `skel_sampleIndicesO`.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteZk
open Cryptix.CertiFRI.Zk.HidingProver

/-! ## Relations -/

/-- Equal keys, two leaf inputs of the domain `sep`, or two transcript inputs of `sep`. -/
def ChalKeyRel (sep : DomainSep) (x x' : DomainSep.KeyedInput) : Prop :=
  x = x' ∨ (∃ p p', x = sep.leafInput p ∧ x' = sep.leafInput p') ∨
    ∃ p p', x = sep.transcriptInput p ∧ x' = sep.transcriptInput p'

theorem chalKeyRel_refl (sep : DomainSep) (x : DomainSep.KeyedInput) : ChalKeyRel sep x x :=
  Or.inl rfl

theorem chalKeyRel_of_leafRel {sep : DomainSep} {x x' : DomainSep.KeyedInput}
    (h : LeafRel sep x x') : ChalKeyRel sep x x' :=
  h.imp_right Or.inl

theorem chalKeyRel_transcript (sep : DomainSep) (p p' : ByteArray) :
    ChalKeyRel sep (sep.transcriptInput p) (sep.transcriptInput p') :=
  Or.inr (Or.inr ⟨p, p', rfl, rfl⟩)

/-- Two challenger states with the same output buffer and the same exhausted flag. -/
def ChalRel (s s' : ChallengerState) : Prop :=
  s.output = s'.output ∧ s.exhausted = s'.exhausted

theorem chalRel_refl (s : ChallengerState) : ChalRel s s := ⟨rfl, rfl⟩

/-- Equal sampled values and related end states. -/
def ChalSame {α : Type} (p p' : α × ChallengerState) : Prop :=
  p.1 = p'.1 ∧ ChalRel p.2 p'.2

/-- Two equal sampled values and related end states. -/
def ChalSame2 {α β : Type} (p p' : α × β × ChallengerState) : Prop :=
  p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ ChalRel p.2.2 p'.2.2

/-- Observing a value empties the output buffer and keeps the flag. -/
theorem ChalRel.observe3 {s s' : ChallengerState} (h : ChalRel s s')
    (o : Observation Goldilocks GoldilocksExt3 Digest) :
    ChalRel (s.observe3 o) (s'.observe3 o) := by
  cases o <;> exact ⟨rfl, h.2⟩

variable (sep : DomainSep)

/-! ## Bytes and words -/

theorem skel_sampleByteO {s s' : ChallengerState} (h : ChalRel s s') :
    Skel (ChalKeyRel sep) ChalSame (sampleByteO sep s) (sampleByteO sep s') := by
  obtain ⟨i, o, e⟩ := s
  obtain ⟨i', o', e'⟩ := s'
  obtain ⟨rfl, rfl⟩ : o = o' ∧ e = e' := h
  cases o with
  | cons b o => exact ⟨rfl, rfl, rfl⟩
  | nil =>
    refine ⟨chalKeyRel_transcript sep _ _, fun d => ?_⟩
    show ChalSame (ChallengerState.sampleByte _ _) (ChallengerState.sampleByte _ _)
    simp only [ChallengerState.sampleByte]
    split <;> exact ⟨rfl, rfl, rfl⟩

theorem skel_sampleBytesO : ∀ (count : ℕ) (shift acc : UInt64) {s s' : ChallengerState},
    ChalRel s s' →
      Skel (ChalKeyRel sep) ChalSame (sampleBytesO sep count shift acc s)
        (sampleBytesO sep count shift acc s')
  | 0, _, _, _, _, h => ⟨rfl, h⟩
  | count + 1, shift, acc, _, _, h => (skel_sampleByteO sep h).bind fun p p' hp => by
      obtain ⟨b, t⟩ := p
      obtain ⟨b', t'⟩ := p'
      obtain ⟨rfl, ht⟩ := hp
      exact skel_sampleBytesO count _ _ ht

theorem skel_sampleBitsO {s s' : ChallengerState} (h : ChalRel s s') (bits : ℕ) :
    Skel (ChalKeyRel sep) ChalSame (sampleBitsO sep s bits) (sampleBitsO sep s' bits) :=
  (skel_sampleBytesO sep 8 0 0 h).bind fun p p' hp => by
    obtain ⟨w, t⟩ := p
    obtain ⟨w', t'⟩ := p'
    obtain ⟨rfl, ht⟩ := hp
    exact ⟨rfl, ht⟩

/-! ## Base and extension elements -/

theorem skel_sampleBaseWithO : ∀ (fuel : ℕ) {s s' : ChallengerState}, ChalRel s s' →
    Skel (ChalKeyRel sep) (Option.Rel ChalSame) (sampleBaseWithO sep fuel s)
      (sampleBaseWithO sep fuel s')
  | 0, _, _, _ => Option.Rel.none
  | fuel + 1, s, s', h => by
    unfold sampleBaseWithO
    rw [← h.2]
    split
    · exact Option.Rel.none
    · refine (skel_sampleBytesO sep 8 0 0 h).bind fun p p' hp => ?_
      obtain ⟨w, t⟩ := p
      obtain ⟨w', t'⟩ := p'
      obtain ⟨rfl, ht⟩ := hp
      dsimp only
      cases Goldilocks.ofCanonical? w with
      | some a => exact Option.Rel.some ⟨rfl, ht⟩
      | none => exact skel_sampleBaseWithO fuel ht

theorem skel_sampleExt3O {s s' : ChallengerState} (h : ChalRel s s') :
    Skel (ChalKeyRel sep) ChalSame (sampleExt3O sep s) (sampleExt3O sep s') := by
  have hex : ChalSame ((0 : GoldilocksExt3), { s with output := [], exhausted := true })
      (0, { s' with output := [], exhausted := true }) := ⟨rfl, rfl, rfl⟩
  refine (skel_sampleBaseWithO sep _ h).bind fun r₀ r₀' h₀ => ?_
  cases h₀ with
  | none => exact hex
  | some h₀ =>
    rename_i p₀ p₀'
    obtain ⟨c0, s₁⟩ := p₀
    obtain ⟨c0', s₁'⟩ := p₀'
    obtain ⟨rfl, h₁⟩ := h₀
    refine (skel_sampleBaseWithO sep _ h₁).bind fun r₁ r₁' h₁ => ?_
    cases h₁ with
    | none => exact hex
    | some h₁ =>
      rename_i p₁ p₁'
      obtain ⟨c1, s₂⟩ := p₁
      obtain ⟨c1', s₂'⟩ := p₁'
      obtain ⟨rfl, h₂⟩ := h₁
      refine (skel_sampleBaseWithO sep _ h₂).bind fun r₂ r₂' h₂ => ?_
      cases h₂ with
      | none => exact hex
      | some h₂ =>
        rename_i p₂ p₂'
        obtain ⟨c2, s₃⟩ := p₂
        obtain ⟨c2', s₃'⟩ := p₂'
        obtain ⟨rfl, h₃⟩ := h₂
        exact ⟨rfl, h₃⟩

theorem skel_sampleExtManyO : ∀ (n : ℕ) {s s' : ChallengerState}, ChalRel s s' →
    Skel (ChalKeyRel sep) ChalSame (sampleExtManyO sep n s) (sampleExtManyO sep n s')
  | 0, _, _, h => ⟨rfl, h⟩
  | n + 1, _, _, h => (skel_sampleExt3O sep h).bind fun p p' hp =>
      (skel_sampleExtManyO n hp.2).bind fun q q' hq => ⟨by rw [hp.1, hq.1], hq.2⟩

theorem skel_scheduleO {s s' : ChallengerState} (h : ChalRel s s') (maxWidth maxOpenings : ℕ) :
    Skel (ChalKeyRel sep) ChalSame (scheduleO sep s maxWidth maxOpenings)
      (scheduleO sep s' maxWidth maxOpenings) :=
  (skel_sampleExtManyO sep _ h).bind fun p p' hp =>
    (skel_sampleExtManyO sep _ hp.2).bind fun q q' hq => ⟨by rw [hp.1, hq.1], hq.2⟩

theorem skel_lookupChallengesO {s s' : ChallengerState} (h : ChalRel s s') :
    Skel (ChalKeyRel sep) ChalSame2 (lookupChallengesO sep s) (lookupChallengesO sep s') :=
  (skel_sampleExt3O sep h).bind fun b b' hb => by
    obtain ⟨β, t⟩ := b
    obtain ⟨β', t'⟩ := b'
    obtain ⟨rfl, ht⟩ := hb
    exact (skel_sampleExt3O sep (ht.observe3 _)).bind fun g g' hg =>
      ⟨rfl, hg.1, by rw [hg.1]; exact hg.2.observe3 _⟩

/-! ## Proof of work and query indices -/

theorem skel_grindCheckMO (bits : ℕ) {s s' : ChallengerState} (h : ChalRel s s') :
    ∀ (fuel w : ℕ) {first first' : Option (ℕ × ChallengerState)},
      Option.Rel ChalSame first first' →
        Skel (ChalKeyRel sep) ChalSame2 (grindCheckMO sep bits fuel w first s)
          (grindCheckMO sep bits fuel w first' s')
  | 0, w, _, _, .none => (skel_sampleBitsO sep (h.observe3 _) bits).bind fun p p' hp => by
      obtain ⟨a, t⟩ := p
      obtain ⟨a', t'⟩ := p'
      obtain ⟨rfl, ht⟩ := hp
      exact ⟨rfl, by rw [show t.exhausted = t'.exhausted from ht.2], ht⟩
  | 0, w, _, _, .some (a := q) (b := q') hq => by
      obtain ⟨a, t⟩ := q
      obtain ⟨a', t'⟩ := q'
      obtain ⟨rfl, ht⟩ := hq
      exact ⟨rfl, by rw [show t.exhausted = t'.exhausted from ht.2], ht⟩
  | fuel + 1, w, first, first', hf =>
    (skel_sampleBitsO sep (h.observe3 _) bits).bind fun p p' hp => by
      obtain ⟨a, t⟩ := p
      obtain ⟨a', t'⟩ := p'
      obtain ⟨rfl, ht⟩ := hp
      dsimp only
      split
      · exact ⟨rfl, by rw [show t.exhausted = t'.exhausted from ht.2], ht⟩
      · refine skel_grindCheckMO bits h fuel (w + 1) ?_
        cases hf with
        | none => exact Option.Rel.some ⟨rfl, ht⟩
        | some hq => exact Option.Rel.some hq

theorem skel_powCheckMO (bits fuel : ℕ) {s s' : ChallengerState} (h : ChalRel s s') :
    Skel (ChalKeyRel sep) ChalSame2 (powCheckMO sep bits fuel s) (powCheckMO sep bits fuel s') := by
  unfold powCheckMO
  rw [← h.2]
  split
  · exact ⟨rfl, rfl, h⟩
  · split
    · exact ⟨rfl, rfl, h⟩
    · exact skel_grindCheckMO sep bits h fuel 0 Option.Rel.none

theorem skel_sampleIndicesO (bits : ℕ) : ∀ (count : ℕ) {s s' : ChallengerState}, ChalRel s s' →
    Skel (ChalKeyRel sep) (· = ·) (sampleIndicesO sep bits count s)
      (sampleIndicesO sep bits count s')
  | 0, _, _, _ => rfl
  | count + 1, _, _, h => (skel_sampleBitsO sep h bits).bind fun p p' hp =>
      (skel_sampleIndicesO bits count hp.2).bind fun l l' hl => by
        show _ = _
        rw [hp.1, hl]

/-! ## Equal states

From equal states each challenger computation is compared with itself: its keys are equal, in
particular leaf-related, and its results are equal. -/

theorem skel_self {α : Type} (c : OracleComp ByteAns α) : Skel (LeafRel sep) (· = ·) c c :=
  skel_refl (leafRel_refl sep) c

theorem skel_sampleExt3O_eq (s : ChallengerState) :
    Skel (LeafRel sep) (· = ·) (sampleExt3O sep s) (sampleExt3O sep s) :=
  skel_self sep _

theorem skel_sampleExtManyO_eq (n : ℕ) (s : ChallengerState) :
    Skel (LeafRel sep) (· = ·) (sampleExtManyO sep n s) (sampleExtManyO sep n s) :=
  skel_self sep _

theorem skel_scheduleO_eq (s : ChallengerState) (maxWidth maxOpenings : ℕ) :
    Skel (LeafRel sep) (· = ·) (scheduleO sep s maxWidth maxOpenings)
      (scheduleO sep s maxWidth maxOpenings) :=
  skel_self sep _

theorem skel_lookupChallengesO_eq (s : ChallengerState) :
    Skel (LeafRel sep) (· = ·) (lookupChallengesO sep s) (lookupChallengesO sep s) :=
  skel_self sep _

theorem skel_powCheckMO_eq (bits fuel : ℕ) (s : ChallengerState) :
    Skel (LeafRel sep) (· = ·) (powCheckMO sep bits fuel s) (powCheckMO sep bits fuel s) :=
  skel_self sep _

theorem skel_sampleIndicesO_eq (bits count : ℕ) (s : ChallengerState) :
    Skel (LeafRel sep) (· = ·) (sampleIndicesO sep bits count s)
      (sampleIndicesO sep bits count s) :=
  skel_self sep _

end Cryptix.CertiFRI.Zk.WholeProof
