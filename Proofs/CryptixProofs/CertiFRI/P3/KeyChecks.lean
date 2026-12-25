import Cryptix.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedFixed
import CryptixProofs.CertiFRI.Exec.Stark.OneShardStatement

/-!
# What the key checkers give

The checkers of `Cryptix/CertiFRI/P3/KeyChecks.lean` bundle the hypotheses that the byte-level theorems
take on a key, its fixed traces and a profile. This file proves that each checker, when it returns
`true`, gives those hypotheses, in the form the theorems state them:

* the definitions the checkers read are those of this package: `KeyChecks.keyWith`,
  `KeyChecks.fixedTraceOk` and `KeyChecks.oneShardBounds` are `ByteLinkPinnedFixed.keyWith`,
  `Exec.Stark.fixedTraceOk` and `Exec.Stark.oneShardBounds` (`keyWith_eq`, `fixedTraceOk_eq`,
  `oneShardBounds_eq`, all `rfl`);
* `Preset.friOk_binary`, `Preset.friOk_balanced`, `Preset.friOk_ultraZk`, `Preset.friOk_fast`: the
  profile conditions of the theorems at each preset;
* `pinnedSysOk_spec`, `oneShardSysOk_spec`: the checks on the system and the profile;
* `keyChecksPinned_spec`, `keyChecksPinnedImported_spec`, `keyChecksPinnedNoFixed_spec`,
  `keyChecksOneShard_spec`, `keyChecksOneShardImported_spec`, `keyChecksOneShardNoFixed_spec`: the
  checks on the key, with the system it describes.

`P3/KeyChecksPinned.lean`, `P3/KeyChecksOneShard.lean` and `P3/KeyChecksImported.lean` restate the
theorems over the checkers.
-/

namespace Cryptix.CertiFRI.P3.KeyChecked

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteLinkPinnedFixed

/-! ## The definitions the checkers read -/

theorem keyWith_eq (k₀ : Key) (d : Digest) : KeyChecks.keyWith k₀ d = keyWith k₀ d := rfl

theorem fixedTraceOk_eq {D : Type} (sys : System Goldilocks D) (T : FixedTrace Goldilocks) :
    KeyChecks.fixedTraceOk sys T = fixedTraceOk sys T := rfl

theorem oneShardBounds_eq {D : Type} (sys : System Goldilocks D) (B : BatchBounds) :
    KeyChecks.oneShardBounds sys B = oneShardBounds sys B := rfl

theorem oneShardBalanceKeyOk_eq {D : Type} (sys : System Goldilocks D) (B : BatchBounds) :
    Model.balanceKeyOk Goldilocks.order (KeyChecks.oneShardBounds sys B) sys =
      oneShardBalanceKeyOk Goldilocks.order B sys := rfl

/-! ## Presets -/

/-- The profile conditions of the binary theorems. -/
theorem _root_.Cryptix.CertiFRI.Stark.Preset.friOk_binary {P : Profile}
    (h : Preset.binary.friOk P = true) :
    P.multiArity = false ∧ P.fri.logBlowup = 2 ∧ 128 ≤ P.fri.numQueries ∧
      P.fri.queryPowBits = 20 ∧ P.fri.commitPowBits ≤ 64 := by
  simp only [Preset.friOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem _root_.Cryptix.CertiFRI.Stark.Preset.friOk_balanced {P : Profile}
    (h : Preset.balanced.friOk P = true) :
    P.fri = FriParams.compact400KBBalanced :=
  of_decide_eq_true h

theorem _root_.Cryptix.CertiFRI.Stark.Preset.friOk_ultraZk {P : Profile}
    (h : Preset.ultraZk.friOk P = true) :
    P.fri = FriParams.ultraCompact400KBZk :=
  of_decide_eq_true h

theorem _root_.Cryptix.CertiFRI.Stark.Preset.friOk_fast {P : Profile}
    (h : Preset.fast.friOk P = true) :
    P.fri = FriParams.compact400KBFast :=
  of_decide_eq_true h

theorem _root_.Cryptix.CertiFRI.Stark.Preset.friOk_balancedLb5 {P : Profile}
    (h : Preset.balancedLb5.friOk P = true) :
    P.fri = FriParams.compact400KBBalancedLb5 :=
  of_decide_eq_true h

theorem _root_.Cryptix.CertiFRI.Stark.Preset.friOk_ultraZkLb5 {P : Profile}
    (h : Preset.ultraZkLb5.friOk P = true) :
    P.fri = FriParams.ultraCompact400KBZkLb5 :=
  of_decide_eq_true h

theorem _root_.Cryptix.CertiFRI.Stark.Preset.friOk_fastLb5 {P : Profile}
    (h : Preset.fastLb5.friOk P = true) :
    P.fri = FriParams.compact400KBFastLb5 :=
  of_decide_eq_true h

/-- The agreement parameter `θ` of the extractors at each preset: the Johnson radius whose balls
the extracted tuples are taken in. -/
noncomputable def _root_.Cryptix.CertiFRI.Stark.Preset.theta : Preset → ℝ
  | .binary => 569 / 1024
  | .balanced => 77 / 256
  | .ultraZk => 37 / 128
  | .fast => 79 / 256
  | .balancedLb5 => 109 / 512
  | .ultraZkLb5 => 27 / 128
  | .fastLb5 => 109 / 512

/-! ## The checks on the system and the profile -/

/-- What `KeyChecks.pinnedSysOk` says. -/
theorem pinnedSysOk_spec {P : Profile} {pre : Preset} {sys : System Goldilocks Digest}
    {balance plain : Bool} (h : KeyChecks.pinnedSysOk P pre sys balance plain = true) :
    pre.pinned = true ∧ pre.friOk P = true ∧ sys.admissible = true ∧
      Admissible.pinningOk Goldilocks.order 3 pre.listBound P.bounds sys = true ∧
      Admissible.mainWidthOk sys = true ∧
      (balance = true →
        Model.balanceKeyOk Goldilocks.order P.bounds sys = true ∧ P.statementChecks = true) ∧
      (plain = true → Admissible.constraintsPlainOk sys = true) := by
  simp only [KeyChecks.pinnedSysOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hf⟩, ha⟩, hpin⟩, hm⟩, hb⟩, hpl⟩ := h
  refine ⟨hp, hf, ha, hpin, hm, fun hbal => ?_, fun hpl' => ?_⟩
  · rcases hb with hb | hb
    · rw [hbal] at hb; exact absurd hb (by decide)
    · exact hb
  · rcases hpl with h' | h'
    · rw [hpl'] at h'; exact absurd h' (by decide)
    · exact h'

/-- What `KeyChecks.oneShardSysOk` says. -/
theorem oneShardSysOk_spec {P : Profile} {pre : Preset} {sys : System Goldilocks Digest}
    {balance plain : Bool} (h : KeyChecks.oneShardSysOk P pre sys balance plain = true) :
    pre.friOk P = true ∧ P.bounds.shards = 1 ∧ sys.admissible = true ∧
      Admissible.numericOk Goldilocks.order 3 pre.listBound P.bounds sys = true ∧
      (balance = true →
        oneShardBalanceKeyOk Goldilocks.order P.bounds sys = true ∧ P.statementChecks = true) ∧
      (plain = true → Admissible.constraintsPlainOk sys = true) := by
  simp only [KeyChecks.oneShardSysOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hf, hs⟩, ha⟩, hnum⟩, hb⟩, hpl⟩ := h
  refine ⟨hf, hs, ha, hnum, fun hbal => ?_, fun hpl' => ?_⟩
  · rcases hb with hb | hb
    · rw [hbal] at hb; exact absurd hb (by decide)
    · exact hb
  · rcases hpl with h' | h'
    · rw [hpl'] at h'; exact absurd h' (by decide)
    · exact h'

/-! ## The checks on the key -/

/-- What `Profile.keyChecksPinned` says. -/
theorem keyChecksPinned_spec {P : Profile} {pre : Preset} {k₀ : Key} {T : FixedTrace Goldilocks}
    {balance plain : Bool} (h : P.keyChecksPinned pre k₀ T balance plain = true) :
    ∃ sys, (keyWith k₀ default).toPinnedSystem = some sys ∧ k₀.wireOk = true ∧
      (keyWith k₀ default).check = true ∧ fixedTraceOk sys T = true ∧
      KeyChecks.pinnedSysOk P pre sys balance plain = true := by
  unfold Profile.keyChecksPinned at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i sys hsys
    simp only [Bool.and_eq_true] at h
    exact ⟨sys, hsys, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- What `Profile.keyChecksPinnedImported` says. -/
theorem keyChecksPinnedImported_spec {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksPinnedImported pre vkBytes T balance plain = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toPinnedSystem = some sys ∧ k.wireOk = true ∧
      k.check = true ∧ fixedTraceOk sys T = true ∧
      k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      KeyChecks.pinnedSysOk P pre sys balance plain = true := by
  unfold Profile.keyChecksPinnedImported at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i k hk
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i sys hsys
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k, sys, hk, hsys, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- What `Profile.keyChecksPinnedNoFixed` says. -/
theorem keyChecksPinnedNoFixed_spec {P : Profile} {pre : Preset} {k : Key} {balance plain : Bool}
    (h : P.keyChecksPinnedNoFixed pre k balance plain = true) :
    ∃ sys, k.toPinnedSystem = some sys ∧ k.wireOk = true ∧ k.check = true ∧
      sys.preprocessedIndices.all Option.isNone = true ∧
      KeyChecks.pinnedSysOk P pre sys balance plain = true := by
  unfold Profile.keyChecksPinnedNoFixed at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i sys hsys
    simp only [Bool.and_eq_true] at h
    exact ⟨sys, hsys, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- What `Profile.keyChecksOneShard` says. -/
theorem keyChecksOneShard_spec {P : Profile} {pre : Preset} {k₀ : Key}
    {T : FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksOneShard pre k₀ T balance plain = true) :
    ∃ sys, (keyWith k₀ default).toSystem = some sys ∧ k₀.wireOk = true ∧
      (keyWith k₀ default).check = true ∧ fixedTraceOk sys T = true ∧
      KeyChecks.oneShardSysOk P pre sys balance plain = true := by
  unfold Profile.keyChecksOneShard at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i sys hsys
    simp only [Bool.and_eq_true] at h
    exact ⟨sys, hsys, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- What `Profile.keyChecksOneShardImported` says. -/
theorem keyChecksOneShardImported_spec {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {T : FixedTrace Goldilocks} {balance plain : Bool}
    (h : P.keyChecksOneShardImported pre vkBytes T balance plain = true) :
    ∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧ k.wireOk = true ∧
      k.check = true ∧ fixedTraceOk sys T = true ∧
      k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      KeyChecks.oneShardSysOk P pre sys balance plain = true := by
  unfold Profile.keyChecksOneShardImported at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i k hk
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i sys hsys
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k, sys, hk, hsys, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- What `Profile.keyChecksOneShardNoFixed` says. -/
theorem keyChecksOneShardNoFixed_spec {P : Profile} {pre : Preset} {k : Key} {plain : Bool}
    (h : P.keyChecksOneShardNoFixed pre k plain = true) :
    ∃ sys, k.toSystem = some sys ∧ k.wireOk = true ∧ k.check = true ∧
      sys.preprocessedIndices.all Option.isNone = true ∧
      KeyChecks.oneShardSysOk P pre sys false plain = true := by
  unfold Profile.keyChecksOneShardNoFixed at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i sys hsys
    simp only [Bool.and_eq_true] at h
    exact ⟨sys, hsys, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩

end Cryptix.CertiFRI.P3.KeyChecked
