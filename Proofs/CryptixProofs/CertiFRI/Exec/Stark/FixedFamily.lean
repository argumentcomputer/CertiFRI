import CryptixProofs.CertiFRI.Exec.Stark.StatePinned

/-!
# State functions of a family of systems keyed by the first message

The state function of the pinned verifier (`sdoomedPinnedL`, `Exec/Stark/StatePinned.lean`) is
defined for one system. A family of systems that differ only in the commitment to their fixed
traces shares everything but that digest, and the digest is absorbed in the first message of
the transcript (`fixedMessage`, the first observation after `shapeMessage`). This file bounds the
bad-log probability of all members of such a family at once, with the error of one member.

## Keyed families

A family of state predicates `doomedL k` is *keyed* by `keyOf` (`KeyedFamily`) when every
member is vacuously true on a transcript whose first message does not carry its key, and the
empty message carries no key. Then

* `doomedAll doomedL`, the conjunction of the family, has the round error of its members
  (`hstep_doomedAll`): once the first message is fixed, only the member it names can change;
* a log that is good for the conjunction is good for every member
  (`goodLogSponge_of_doomedAll`): a flip of a member is a flip of the conjunction, since every
  other member is vacuous on the transcript.

## The pinned family

`System.withFixedCommit sys d` is `sys` with fixed-trace commitment `d`. The pinned state
functions of these systems are keyed by the observation at position `(shapeMessage sys).length`
of the first message (`fixedKeyOf`): a first message decoded under `sys.withFixedCommit d`
is `batchFirstMessage (sys.withFixedCommit d) pre`, whose observation there is the digest `d`
(`keyedFamily_sdoomedPinnedL`).
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr
  OracleComp

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-! ## Keyed families -/

section Family

variable {κ : Type}

/-- The conjunction of a family of state predicates. -/
def doomedAll
    (doomedL : κ → List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  ∀ k, doomedL k msgs chals

/-- **A family keyed by the first message**: the empty message carries no key, and a member is
vacuously true on every transcript whose first message does not carry its key. -/
structure KeyedFamily
    (doomedL : κ → List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop)
    (keyOf : RawMsg F EF D → Option κ) : Prop where
  /-- The empty message carries no key. -/
  nil : keyOf [] = none
  /-- A member is vacuous off its key. -/
  vacuous : ∀ k msgs chals, keyOf (rawAt msgs 0) ≠ some k → doomedL k msgs chals

variable {doomedL : κ → List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
  {keyOf : RawMsg F EF D → Option κ}

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- A member that fails names its key in the first message. -/
theorem KeyedFamily.key_of_not (h : KeyedFamily doomedL keyOf) {k : κ}
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hn : ¬ doomedL k msgs chals) : keyOf (rawAt msgs 0) = some k := by
  by_contra hk
  exact hn (h.vacuous k msgs chals hk)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- Appending a message keeps the first message of a nonempty list. -/
theorem rawAt_append_zero {msgs : List (IMsg F EF D K)} (hne : msgs ≠ [])
    (ms : List (IMsg F EF D K)) : rawAt (msgs ++ ms) 0 = rawAt msgs 0 := by
  obtain ⟨m, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  rfl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The conjunction holds on a transcript where one member holds and every other member is
vacuous: the first message is empty, or carries the key of that member. -/
theorem KeyedFamily.doomedAll_of (h : KeyedFamily doomedL keyOf) {k : κ}
    {msgs : List (IMsg F EF D K)} {chals : List (UTensorAns K fslots slots width)}
    (hk : doomedL k msgs chals) (hkey : rawAt msgs 0 = [] ∨ keyOf (rawAt msgs 0) = some k) :
    doomedAll doomedL msgs chals := by
  intro k'
  by_cases hkk : k' = k
  · exact hkk ▸ hk
  · refine h.vacuous k' msgs chals fun h' => ?_
    rcases hkey with h0 | h1
    · rw [h0, h.nil] at h'
      exact absurd h' (by simp)
    · rw [h1] at h'
      exact hkk (Option.some.inj h').symm

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- **The conjunction of a keyed family has the round error of its members.** -/
theorem hstep_doomedAll [Fintype K] (h : KeyedFamily doomedL keyOf) {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstep : ∀ k msgs chals, chals.length = msgs.length → doomedL k msgs chals →
      ∀ m : IMsg F EF D K,
        FractionLE (fun u : UTensorAns K fslots slots width =>
          ¬ doomedL k (msgs ++ [m]) (chals ++ [u])) εmax)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width))
    (hlen : chals.length = msgs.length) (hd : doomedAll doomedL msgs chals)
    (m : IMsg F EF D K) :
    FractionLE (fun u : UTensorAns K fslots slots width =>
      ¬ doomedAll doomedL (msgs ++ [m]) (chals ++ [u])) εmax := by
  cases hko : keyOf (rawAt (msgs ++ [m]) 0) with
  | none =>
    refine (FractionLE.false.mono_right h0).mono_left fun u hu => hu fun k => ?_
    exact h.vacuous k _ _ (by rw [hko]; simp)
  | some k =>
    refine (hstep k msgs chals hlen (hd k) m).mono_left fun u hu hk => hu fun k' => ?_
    by_cases hkk : k' = k
    · exact hkk ▸ hk
    · exact h.vacuous k' _ _ (by rw [hko]; exact fun e => hkk (Option.some.inj e).symm)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq F] [DecidableEq EF] in
/-- One more step of a sponge transcript keeps the logical messages collapsed so far as a
prefix. -/
theorem collapseSponge_snoc_msgs {i : ℕ}
    (t : Transcript (SpongeStarkIMsg F EF D K) (UTensorChal K fslots slots width) i)
    (im : SpongeStarkIMsg F EF D K) (u : UTensorChal K fslots slots width i) :
    ∃ ms, (collapseSponge (t.snoc im u)).msgs = (collapseSponge t).msgs ++ ms := by
  show ∃ ms, (collapseSpongeStep (collapseSponge t) im u).msgs = _
  cases im with
  | absorb m => exact ⟨[], by simp [collapseSpongeStep]⟩
  | squeeze m => exact ⟨_, rfl⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
/-- **A log good for the conjunction of a keyed family is good for every member.** A flip of a
member at an entry is a flip of the conjunction: the member that fails after the entry names
the key of the first message, and every other member is vacuous before and after. -/
theorem goodLogSponge_of_doomedAll (h : KeyedFamily doomedL keyOf) {s₀ : D} {r : ℕ}
    {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge (doomedAll doomedL) s₀ r l) (k : κ) :
    GoodLogSponge (doomedL k) s₀ r l := by
  refine ⟨fun hb => hgood.1 (HasBadFrom.imp hb fun l' x y hx => ?_), hgood.2⟩
  cases x with
  | other _ => exact hx.elim
  | chal i prev m =>
    obtain ⟨hi, t, hsup, huniq, hd, hnd⟩ := hx
    refine ⟨hi, t, hsup, huniq, ?_, fun hall => hnd (hall k)⟩
    have hkey := h.key_of_not hnd
    obtain ⟨ms, hms⟩ := collapseSponge_snoc_msgs (t.mapIdx (interpTensorSponge r l'))
      (interpTensorSponge r l' i m) y.2
    refine h.doomedAll_of hd ?_
    by_cases hne : (collapseSponge (t.mapIdx (interpTensorSponge r l'))).msgs = []
    · left
      rw [hne]
      rfl
    · right
      rw [← rawAt_append_zero hne ms, ← hms]
      exact hkey

end Family

/-! ## The family of fixed-trace commitments -/

section Pinned

/-- `sys` with the commitment `d` to its fixed traces. -/
def _root_.Cryptix.CertiFRI.Stark.System.withFixedCommit (sys : System F D) (d : D) : System F D :=
  { sys with preprocessedCommit := some d }

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
@[simp]
theorem shapeMessage_withFixedCommit (sys : System F D) (d : D) :
    shapeMessage (EF := EF) (sys.withFixedCommit d) = shapeMessage sys := rfl

/-- The key of a first message: the observation after the sizes of the system, if it is a
digest. -/
def fixedKeyOf (sys : System F D) (m : RawMsg F EF D) : Option D :=
  match m[(shapeMessage (EF := EF) sys).length]? with
  | some (.digest d) => some d
  | _ => none

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The first message of a batch carries the fixed-trace commitment of its system at the
position after the sizes of the system. -/
theorem fixedKeyOf_batchFirstMessage (sys : System F D) (d : D) (pre : BatchPreamble F D) :
    fixedKeyOf sys (batchFirstMessage (EF := EF) (sys.withFixedCommit d) pre) = some d := by
  unfold fixedKeyOf batchFirstMessage
  rw [shapeMessage_withFixedCommit]
  simp [fixedMessage, System.withFixedCommit]

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K] [Inhabited D]
  [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
/-- The empty message carries no key. -/
theorem fixedKeyOf_nil (sys : System F D) : fixedKeyOf (EF := EF) sys [] = none := by
  simp [fixedKeyOf]

variable (M : StarkModel F EF K) (sys : System F D) (θ : ℝ) (B : Bounds) (N : ℕ)

omit [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K] [Inhabited D] [DecidableEq D]
  [DecidableEq F] [DecidableEq EF] in
/-- A first message decoded under `sys.withFixedCommit d` carries the key `d`. -/
theorem fixedKeyOf_of_dec0 {d : D} {m : RawMsg F EF D} {pre : BatchPreamble F D}
    (h : (batchVariant (EF := EF) (sys.withFixedCommit d) B N).dec0 m = some pre) :
    fixedKeyOf sys m = some d := by
  obtain ⟨-, he⟩ := decodeBy_eq_some h
  rw [← he]
  exact fixedKeyOf_batchFirstMessage sys d pre

/-- **The pinned state functions of the systems `sys.withFixedCommit d`**, for the states
`Pd d` of the opening protocol. -/
def sdoomedPinnedFam (Pd : ∀ d, PinPcsState M (sys.withFixedCommit d) fslots slots width) (d : D)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedPinnedL M (sys.withFixedCommit d) (batchVariant (sys.withFixedCommit d) B N) θ B (Pd d)
    msgs chals

/-- `sdoomedPinnedFam`, with the shard checks of the shape check `shapeOkWith qlog`. -/
def sdoomedPinnedFamWith (qlog : Circuit F → ℕ) (M : StarkModel F EF K) (sys : System F D)
    (θ : ℝ) (B : Bounds) (N : ℕ)
    (Pd : ∀ d, PinPcsState M (sys.withFixedCommit d) fslots slots width) (d : D)
    (msgs : List (IMsg F EF D K)) (chals : List (UTensorAns K fslots slots width)) : Prop :=
  sdoomedPinnedLWith qlog M (sys.withFixedCommit d) (batchVariant (sys.withFixedCommit d) B N) θ
    B (Pd d) msgs chals

omit [DecidableEq F] [DecidableEq EF] in
/-- `keyedFamily_sdoomedPinnedL`, for the shape check with any quotient-domain bound
`qlog` (`Stark.shapeOkWith`). -/
theorem keyedFamily_sdoomedPinnedLWith {qlog : Circuit F → ℕ}
    (Pd : ∀ d, PinPcsState M (sys.withFixedCommit d) fslots slots width) :
    KeyedFamily (sdoomedPinnedFamWith qlog M sys θ B N Pd) (fixedKeyOf (EF := EF) sys) where
  nil := fixedKeyOf_nil sys
  vacuous d msgs chals hk := by
    refine ⟨fun pre hdec _ _ _ => absurd (fixedKeyOf_of_dec0 sys B N hdec) hk,
      fun pre hdec _ => ?_⟩
    refine absurd (fixedKeyOf_of_dec0 sys B N hdec) ?_
    unfold rawAt
    rw [getElem?_shiftP_zero]
    exact hk

omit [DecidableEq F] [DecidableEq EF] in
/-- **The pinned state functions of a family of fixed-trace commitments are keyed by
`fixedKeyOf`.** -/
theorem keyedFamily_sdoomedPinnedL
    (Pd : ∀ d, PinPcsState M (sys.withFixedCommit d) fslots slots width) :
    KeyedFamily (sdoomedPinnedFam M sys θ B N Pd) (fixedKeyOf (EF := EF) sys) :=
  keyedFamily_sdoomedPinnedLWith (qlog := Stark.quotientLog) (θ := θ) (B := B) (N := N) (Pd := Pd)

end Pinned

end Cryptix.CertiFRI.Exec.Stark
