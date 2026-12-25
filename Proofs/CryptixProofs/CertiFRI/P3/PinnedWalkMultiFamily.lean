import CryptixProofs.CertiFRI.P3.PinnedWalkMulti
import CryptixProofs.CertiFRI.P3.PinnedWalkFamily

/-!
# The grammar of the variable-arity pinned verifier for a family of fixed-trace commitments

`pinnedGrammarFamM P key sys` is one grammar for all the systems `sys.withFixedCommit d`, for the
variable-arity pinned verifier: round `0` admits the first message of a batch under any
commitment (`PinnedWalkFamily.Valid0`, the same first messages as for the binary verifier), and
every later round is read as `pinnedGrammarM P key (sys.withFixedCommit d)` reads it, for the
commitment `d` that the first round carries (`PinnedWalkFamily.sysOf`).

## Main results

* `pinnedGrammarFamM_agrees`: the family grammar agrees (`PinnedWalkFamily.Agrees`) with
  `pinnedGrammarM P key' (sys.withFixedCommit d)` for every `d`.
* `pinnedGrammarFamM_walk`: the walk statement (`WalkM`) for the family grammar and every member.
* `pinnedGrammarFamM_props`: the three properties the coupling reads (`PinnedSim.coupling_of`).
-/

namespace Cryptix.CertiFRI.P3.PinnedWalkMulti

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri
open Encoding ByteOracle IdealCoords TranscriptSim ByteFaithful ChainCoupling ByteTranscript
open PinnedWalk PinnedWalkFamily

section Family

variable (P : Profile) (key : Wire.Key) (sys : System Goldilocks Digest)

open Classical in
/-- **The grammar of the variable-arity pinned verifier for the family `sys.withFixedCommit d`**:
round `0` is the first message of a batch of any member; the later rounds are read by the grammar
of the member whose commitment the first round carries. -/
noncomputable def pinnedGrammarFamM : Grammar where
  initBytes := (v6BatchInit key).input
  parse hist bytes :=
    if hist = [] then
      if h : ∃ m, Valid0 P sys m ∧ obs3ListBytes m = bytes then some (Classical.choose h)
      else none
    else (pinnedGrammarM P key (sysOf sys hist)).parse hist bytes
  sched L := (pinnedGrammarM P key (sysOf sys L)).sched L
  maxDigests := P.bounds.shards + 1

variable {P sys}

theorem pinnedGrammarFamM_parse_cons (hist : List RawMsg) (hne : hist ≠ []) (b : ByteArray) :
    (pinnedGrammarFamM P key sys).parse hist b =
      (pinnedGrammarM P key (sysOf sys hist)).parse hist b := by
  show (if hist = [] then _ else _) = _
  simp only [hne, ↓reduceIte]

theorem pinnedGrammarFamM_sched (L : List RawMsg) :
    (pinnedGrammarFamM P key sys).sched L = (pinnedGrammarM P key (sysOf sys L)).sched L :=
  rfl

open Classical in
/-- At round `0` the family grammar reads as the family grammar of the binary verifier. -/
theorem pinnedGrammarFamM_parse_nil_eq (b : ByteArray) :
    (pinnedGrammarFamM P key sys).parse [] b = (pinnedGrammarFam P key sys).parse [] b := by
  rw [pinnedGrammarFam_parse_nil_eq]
  show (if ([] : List RawMsg) = [] then (if h : ∃ m, Valid0 P sys m ∧ obs3ListBytes m = b then
    some (Classical.choose h) else none) else (pinnedGrammarM P key (sysOf sys [])).parse [] b) = _
  simp only [↓reduceIte]

theorem validM_nil_iff {sys' : System Goldilocks Digest} {m : RawMsg} :
    ValidM P sys' [] m ↔
      ∃ pre, PreOk sys' P.bounds.toBounds pre ∧ m = batchFirstMessage sys' pre := by
  unfold ValidM
  simp only [List.length_nil, ↓reduceIte]

/-- **The family grammar agrees with the grammar of every member** whose initial buffer is that
of the family. -/
theorem pinnedGrammarFamM_agrees {N : ℕ} (hN : BoundsLE sys P.bounds.toBounds N)
    (hNp : N < Goldilocks.order) {key' : Wire.Key}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input) (d : Digest) :
    Agrees (pinnedGrammarFamM P key sys) (pinnedGrammarM P key' (sys.withFixedCommit d)) := by
  refine ⟨hkey.symm, fun hs hp => ?_⟩
  cases hs with
  | nil =>
    refine ⟨fun j hj => absurd hj (by simp), fun k hk hk' => ?_⟩
    simp only [List.length_nil] at hk'
    omega
  | cons m0 rest =>
    obtain ⟨h0, -, -⟩ := hp 0 (by simp)
    simp only [List.take_zero, List.getElem_cons_zero] at h0
    obtain ⟨hv, -⟩ := pinnedGrammarM_parse_spec key' h0
    obtain ⟨pre, hpre, hm0⟩ := validM_nil_iff.mp hv
    have hsys : ∀ k, 0 < k → sysOf sys ((m0 :: rest).take k) = sys.withFixedCommit d := by
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      unfold sysOf
      rw [commitOf_of_head (pre := pre) (by rw [List.take_succ_cons]; exact hm0)]
    have hsch : ∀ k, 0 < k → (pinnedGrammarFamM P key sys).sched ((m0 :: rest).take k) =
        (pinnedGrammarM P key' (sys.withFixedCommit d)).sched ((m0 :: rest).take k) := by
      intro k hk
      rw [pinnedGrammarFamM_sched, hsys k hk]
      rfl
    refine ⟨fun j hj => ?_, fun k hk _ => hsch k hk⟩
    obtain ⟨h₁, h₂, h₃⟩ := hp j hj
    refine ⟨?_, h₂, by rw [hsch (j + 1) (Nat.succ_pos j)]; exact h₃⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [List.take_zero, List.getElem_cons_zero]
      rw [pinnedGrammarFamM_parse_nil_eq]
      exact pinnedGrammarFam_parse_nil key hN hNp ⟨d, valid_nil_iff.mpr ⟨pre, hpre, hm0⟩⟩
    · have hne : (m0 :: rest).take j ≠ [] := by
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [List.take_succ_cons]
        exact List.cons_ne_nil _ _
      rw [pinnedGrammarFamM_parse_cons key _ hne, hsys j hj0]
      exact h₁

/-- **The walk for the family grammar and every member of the family.** -/
theorem pinnedGrammarFamM_walk {key' : Wire.Key}
    (hkey : (v6BatchInit key').input = (v6BatchInit key).input) {L : ℕ}
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    {fslots slots : ℕ} (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (s₀ d : Digest) :
    WalkM P key' (sys.withFixedCommit d) (pinnedGrammarFamM P key sys) s₀ fslots slots := by
  obtain ⟨-, -, -, -, -, hN, hNp⟩ := Admissible.pinningOk_sound hpinOk
  intro l f hc pb hpre H₁ H₂ hstrict
  exact pinned_walkM (sys := sys.withFixedCommit d) hadm hpinOk hmainOk hfslots hslots s₀
    (couplingFacts_of_agrees .v6Batch l (pinnedGrammarFamM_agrees key hN hNp hkey d) hc)
    pb hpre H₁ H₂ hstrict

variable (P sys)

/-- The properties of the family grammar that the coupling of the transcript simulator reads. -/
theorem pinnedGrammarFamM_props :
    32 ≤ (pinnedGrammarFamM P key sys).initBytes.size ∧
      (∀ hist b b' m, (pinnedGrammarFamM P key sys).parse hist b = some m →
        (pinnedGrammarFamM P key sys).parse hist b' = some m → b = b') ∧
      ∀ hist, hist ≠ [] → (pinnedGrammarFamM P key sys).parse hist ByteArray.empty = none := by
  refine ⟨pinnedGrammar_initBytes_size P key sys, fun hist b b' m h h' => ?_, fun hist hne => ?_⟩
  · by_cases hnil : hist = []
    · subst hnil
      rw [pinnedGrammarFamM_parse_nil_eq] at h h'
      exact (pinnedGrammarFam_parse_nil_spec key h).2.symm.trans
        (pinnedGrammarFam_parse_nil_spec key h').2
    · rw [pinnedGrammarFamM_parse_cons key _ hnil] at h h'
      exact pinnedGrammarM_parse_inj key hist b b' m h h'
  · rw [pinnedGrammarFamM_parse_cons key _ hne]
    exact pinnedGrammarM_parse_empty key hist hne

theorem pinnedGrammarFamM_maxDigests :
    (pinnedGrammarFamM P key sys).maxDigests = P.bounds.shards + 1 :=
  rfl

end Family

end Cryptix.CertiFRI.P3.PinnedWalkMulti
