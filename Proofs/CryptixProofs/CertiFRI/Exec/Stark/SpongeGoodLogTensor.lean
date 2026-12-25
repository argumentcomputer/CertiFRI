import CryptixProofs.CertiFRI.Exec.Stark.StateTensor
import CryptixProofs.CertiFRI.Exec.Stark.ChainTensor
import CryptixProofs.CertiFRI.Exec.MultiArity.StarkState
import CryptixProofs.CertiFRI.Exec.SoundnessSponge

/-!
# Incremental Sponge Chaining (`c = 3 / 2`) for Tensor-Batched STARKs

Ports the STARK random-oracle layer (`Exec/Stark/GoodLogTensor.lean`) from
full-transcript Fiat–Shamir (`Hit`, collision prefactor `c = ((B.shards + 1) * maxRounds + 3) / 2`)
to incremental sponge chaining (`Theory/Oracle/SpongeCommitted.lean`, `entryCap = 1`,
collision prefactor **`c = 3 / 2`** completely independent of `B.shards` and `maxRounds`!).

## Architecture

1. **`SpongeStarkMsg F EF D`**: 2-constructor sponge message (`.absorb chunk` / `.squeeze chunk`),
   with `spongeStepDigests _ m := (digestsIn m.chunk).take 1` (`length ≤ 1 ≤ 3` ALWAYS!).
2. **`collapseSponge` & generic `RbrSound` / `GoodLogSponge` (`c = 3 / 2`)**:
   Collapses any sponge transcript into its logical `(msgs, chals)` list, lifting **any**
   logical STARK state predicate `doomedL : List (IMsg ...) → List (UTensorAns ...) → Prop`
   (binary-arity UD `sdoomedTensorL`, multi-arity UD `sdoomedTensorMultiL`, or Johnson-regime
   `sdoomedTensorJohnsonL`) to an incremental sponge `RbrSound` predicate with **zero** extra
   error on `.absorb` steps and the exact logical round error on `.squeeze` steps.
   `prob_not_goodLogSponge_le` proves:
   ```
   prob (fun _ l => ¬ GoodLogSponge doomedL s₀ r l) c []
     ≤ N * εmax + 3 * N ^ 2 / (2 * Fintype.card D)
   ```
3. **`splitToSponge` & `spongeToFS`**:
   Splits every raw STARK message `m : RawMsg F EF D` into digest-bounded chunks (each carrying
   `≤ 1` Merkle digest), with `.absorb` on non-final chunks and `.squeeze` on the final chunk.
   `spongeToFS s₀ f` induces the exact full-transcript oracle corresponding to running the
   incremental sponge `f` from `s₀` along `splitToSponge`, so `uChallengerTensor (spongeToFS s₀ f)`
   runs the **unmodified executable verifiers** (`Stark.verifyTensor`, `Stark.verifyBatchTensor`,
   `Stark.verifyTensorMultiArity`, `Stark.verifyBatchTensorMultiArity`, both unpruned and
   `Cryptix.CertiFRI.P3.prunedMmcs`) against the incremental sponge oracle `f` with zero refinement
   duplication!
-/

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.PcsRbr OracleComp

/-! ## 1. Single-Digest Sponge Messages and Oracle Type (`entryCap = 1`) -/

/-- A single incremental-sponge STARK step: either absorbs a digest-bounded chunk
without advancing the logical STARK round, or finishes absorbing a logical STARK round
and squeezes its multi-slot challenge. -/
inductive SpongeStarkMsg (F EF D : Type) where
  | absorb (chunk : RawMsg F EF D)
  | squeeze (chunk : RawMsg F EF D)
  deriving DecidableEq

/-- The raw observation chunk carried by a sponge step. -/
def SpongeStarkMsg.chunk {F EF D : Type} : SpongeStarkMsg F EF D → RawMsg F EF D
  | .absorb c => c
  | .squeeze c => c

/-- The answer family of the incremental-sponge STARK oracle (`SpongeMerkleAnswer`). -/
abbrev STAnsSponge (F EF D K : Type) (fslots slots width : ℕ) :=
  SpongeMerkleAnswer (SpongeStarkMsg F EF D) (UTensorChal K fslots slots width) K D

/-- At most ONE Merkle digest enters play per sponge step (`entryCap = 1 ≤ 3`). -/
def spongeStepDigests {F EF D : Type} (_ : ℕ) (m : SpongeStarkMsg F EF D) : List D :=
  (digestsIn m.chunk).take 1

theorem length_spongeStepDigests_le_one {F EF D : Type} (i : ℕ) (m : SpongeStarkMsg F EF D) :
    (spongeStepDigests i m).length ≤ 1 :=
  List.length_take_le 1 _

/-- Interpreted sponge step carrying the committed Merkle rows for its (at most 1) digest. -/
inductive SpongeStarkIMsg (F EF D K : Type) where
  | absorb (im : IMsg F EF D K)
  | squeeze (im : IMsg F EF D K)

section SpongeCore

variable {F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF]
  {fslots slots width : ℕ}

/-- Read a sponge step against a committed-row map, retaining only its first digest. -/
noncomputable def readSpongeStep (m : SpongeStarkMsg F EF D) (com : Compiled.Committed K D) :
    SpongeStarkIMsg F EF D K :=
  let im : IMsg F EF D K :=
    (m.chunk, fun root =>
      if root ∈ (digestsIn m.chunk).take 1 then com root else fun _ _ _ => none)
  match m with
  | .absorb _ => .absorb im
  | .squeeze _ => .squeeze im

/-- Interpret sponge step `j` against log `l` (reading `spongeCommittedRow l` when `j < r`). -/
noncomputable def interpTensorSponge (r : ℕ)
    (l : Log (STAnsSponge F EF D K fslots slots width)) (j : ℕ)
    (m : SpongeStarkMsg F EF D) : SpongeStarkIMsg F EF D K :=
  readSpongeStep m (if j < r then spongeCommittedRow l else fun _ _ _ _ => none)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
/-- `interpTensorSponge` settles on committed Merkle rows up to a `SpongeMerkleHit`. -/
theorem spongeSettles_interpTensorSponge (r : ℕ) :
    SpongeSettles
      (fun (l : Log (STAnsSponge F EF D K fslots slots width)) j m => interpTensorSponge r l j m)
      (SpongeMerkleHit (spongeStepDigests (F := F) (EF := EF)) r) := by
  refine spongeSettles_of_committedRow (spongeStepDigests (F := F) (EF := EF)) r
    (fun j m c => readSpongeStep m (if j < r then c else fun _ _ _ _ => none)) ?_ ?_
  · intro j m c c' hj hc
    simp only [hj, ↓reduceIte, readSpongeStep]
    have him :
        (m.chunk, fun root =>
          if root ∈ (digestsIn m.chunk).take 1 then c root else fun _ _ _ => none) =
        (m.chunk, fun root =>
          if root ∈ (digestsIn m.chunk).take 1 then c' root else fun _ _ _ => none) := by
      refine congrArg (Prod.mk m.chunk) (funext fun root => ?_)
      by_cases hroot : root ∈ (digestsIn m.chunk).take 1
      · simp only [hroot, ↓reduceIte, hc root hroot]
      · simp only [hroot, ↓reduceIte]
    cases m <;> exact congrArg _ him
  · intro j m c c' hj
    simp only [Nat.not_lt.mpr hj, ↓reduceIte]

/-! ## 2. Collapsing Sponge Transcripts to Logical STARK Transcripts -/

/-- Accumulator collapsing an incremental sponge transcript into logical `(msgs, chals)`. -/
structure CollapseAcc (F EF D K : Type) (fslots slots width : ℕ) where
  msgs : List (IMsg F EF D K)
  chals : List (UTensorAns K fslots slots width)
  pendingRaw : RawMsg F EF D
  pendingCom : Compiled.Committed K D

/-- Merge the committed-row map of a single sponge step into the pending round accumulator. -/
noncomputable def mergeStepCom (c₁ : Compiled.Committed K D) (im : IMsg F EF D K) :
    Compiled.Committed K D :=
  fun root => if root ∈ (digestsIn im.1).take 1 then im.2 root else c₁ root

/-- Advance a collapse accumulator by one interpreted sponge step and its challenge answer. -/
noncomputable def collapseSpongeStep (acc : CollapseAcc F EF D K fslots slots width)
    (im : SpongeStarkIMsg F EF D K) (u : UTensorAns K fslots slots width) :
    CollapseAcc F EF D K fslots slots width :=
  match im with
  | .absorb m =>
    { acc with
      pendingRaw := acc.pendingRaw ++ m.1
      pendingCom := mergeStepCom acc.pendingCom m }
  | .squeeze m =>
    { msgs := acc.msgs ++ [(acc.pendingRaw ++ m.1, mergeStepCom acc.pendingCom m)]
      chals := acc.chals ++ [u]
      pendingRaw := []
      pendingCom := fun _ _ _ _ => none }

/-- Collapse an `n`-step interpreted sponge transcript into its logical STARK `(msgs, chals)`. -/
noncomputable def collapseSponge :
    {n : ℕ} → Transcript (SpongeStarkIMsg F EF D K) (UTensorChal K fslots slots width) n →
      CollapseAcc F EF D K fslots slots width
  | 0, .nil => ⟨[], [], [], fun _ _ _ _ => none⟩
  | _ + 1, .snoc t im u => collapseSpongeStep (collapseSponge t) im u

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq F] [DecidableEq EF] in
theorem length_collapseSponge_chals :
    ∀ {n : ℕ} (t : Transcript (SpongeStarkIMsg F EF D K) (UTensorChal K fslots slots width) n),
      (collapseSponge t).chals.length = (collapseSponge t).msgs.length
  | 0, .nil => rfl
  | _ + 1, .snoc t im u => by
    cases im with
    | absorb m => exact length_collapseSponge_chals t
    | squeeze m =>
      simp only [collapseSponge, collapseSpongeStep, List.length_append, List.length_singleton]
      rw [length_collapseSponge_chals t]

/-- Lift any logical STARK list-state predicate `doomedL` to incremental sponge transcripts. -/
def collapseDoomed
    (doomedL : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop)
    (i : ℕ) (t : Transcript (SpongeStarkIMsg F EF D K) (UTensorChal K fslots slots width) i) :
    Prop :=
  doomedL (collapseSponge t).msgs (collapseSponge t).chals

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq F] [DecidableEq EF] in
/-- **Generic `RbrSound` lift from logical STARK rounds to incremental sponge steps:**
`.absorb` steps have error `0`, and `.squeeze` steps inherit the exact logical round error `≤ εmax`. -/
theorem rbrSound_collapseDoomed [Fintype K]
    {doomedL : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstep : ∀ msgs chals, chals.length = msgs.length → doomedL msgs chals →
      ∀ m : IMsg F EF D K,
        FractionLE (fun u : UTensorAns K fslots slots width =>
          ¬ doomedL (msgs ++ [m]) (chals ++ [u])) εmax)
    (r : ℕ) :
    RbrSound r (collapseDoomed (F := F) (EF := EF) (D := D) (K := K)
      (fslots := fslots) (slots := slots) (width := width) doomedL) (fun _ => εmax) := by
  intro i _ t im hd
  cases im with
  | absorb m =>
    refine (FractionLE.false.mono_right h0).mono_left fun u hu => hu ?_
    exact hd
  | squeeze m =>
    have hlen := length_collapseSponge_chals t
    exact hstep (collapseSponge t).msgs (collapseSponge t).chals hlen hd
      ((collapseSponge t).pendingRaw ++ m.1, mergeStepCom (collapseSponge t).pendingCom m)

/-! ## 3. Good Sponge Logs and the Master `c = 3 / 2` Bound -/

/-- A log without luck for an incremental-sponge STARK (`entryCap = 1`, `c = 3 / 2`):
no sponge challenge entry flips `collapseDoomed doomedL`, and no entry triggers `JointHit`. -/
def GoodLogSponge
    (doomedL : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop)
    (s₀ : D) (r : ℕ) (l : Log (STAnsSponge F EF D K fslots slots width)) : Prop :=
  ¬ HasBad (SpongeInterpFlips s₀ r (collapseDoomed doomedL) (interpTensorSponge r)) l ∧
    ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF)) r) l

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
/-- In a good sponge log, every sponge-supported transcript of `≤ r` steps collapses to a
doomed logical `(msgs, chals)` pair. -/
theorem doomedL_of_goodLogSponge
    {doomedL : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    {s₀ : D} {r : ℕ} {l : Log (STAnsSponge F EF D K fslots slots width)}
    (hgood : GoodLogSponge doomedL s₀ r l) (hnil : doomedL [] [])
    {i : ℕ} {t : Transcript (SpongeStarkMsg F EF D) (UTensorChal K fslots slots width) i}
    {s : D} (hi : i ≤ r) (hs : SpongeSupports s₀ l t s) :
    doomedL (collapseSponge (t.mapIdx (interpTensorSponge r l))).msgs
      (collapseSponge (t.mapIdx (interpTensorSponge r l))).chals := by
  have hsponge : ¬ HasBad (SpongeHit s₀) l := fun h =>
    hgood.2 (h.imp fun _ _ _ => jointHit_of_spongeHit)
  have hmerkle : ¬ HasBad (SpongeMerkleHit (spongeStepDigests (F := F) (EF := EF)) r) l := fun h =>
    hgood.2 (h.imp fun _ _ _ => jointHit_of_spongeMerkleHit)
  exact doomed_mapIdx_of_spongeSupports (spongeSettles_interpTensorSponge r)
    hgood.1 hsponge hmerkle hnil hi hs

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] in
/-- **Master `c = 3 / 2` bad-log probability bound for incremental-sponge STARKs:**
for ANY logical STARK predicate `doomedL` with step error `≤ εmax`, the probability of
failing `GoodLogSponge` in an `N`-query computation is at most
`N * εmax + 3 * N ^ 2 / (2 * Fintype.card D)` — **completely independent of `B.shards` and `r`!** -/
theorem prob_not_goodLogSponge_le [Fintype K] [Fintype D] [Nonempty D]
    {doomedL : List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop}
    {s₀ : D} {r : ℕ} {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstep : ∀ msgs chals, chals.length = msgs.length → doomedL msgs chals →
      ∀ m : IMsg F EF D K,
        FractionLE (fun u : UTensorAns K fslots slots width =>
          ¬ doomedL (msgs ++ [m]) (chals ++ [u])) εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge doomedL s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have hflip := prob_hasBad_spongeInterpFlips_le (s₀ := s₀) (r := r)
    (interp := interpTensorSponge r) (rbrSound_collapseDoomed h0 hstep r)
    (fun _ _ => le_rfl) h0 hc
  have hhit := prob_hasBad_jointHit_le (s₀ := s₀)
    (stepDigestsOf := spongeStepDigests (F := F) (EF := EF)) (r := r) (M := 1)
    (by decide : 1 ≤ 3) (fun i _ m => length_spongeStepDigests_le_one i m) hc
  refine le_trans (prob_le_add_of_outcome fun _ l _ hbad => ?_) (add_le_add hflip hhit)
  by_contra hno
  exact hbad ⟨fun h => hno (.inl h), fun h => hno (.inr h)⟩

/-- **Concrete `c = 3 / 2` bound for binary-arity tensor STARKs (`sdoomedTensorL`).** -/
theorem prob_not_goodLogTensorSponge_le [Fintype K] [Fintype D] [Nonempty D]
    (M : StarkModel F EF K) (sys : System F D) (V : Variant F EF D) (θ : ℝ) (B : Bounds)
    (s₀ : D) (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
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
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorL M sys V θ B) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorL hεpcs htwo hfslots hslots hcommit hquery hwidth hpcs hlen m
        hd).mono_right (hε msgs.length))
    hc

/-- **Concrete `c = 3 / 2` bound for multi-arity tensor STARKs (`sdoomedTensorMultiL`).** -/
theorem prob_not_goodLogTensorMultiSponge_le [Fintype K] [Fintype D] [Nonempty D]
    (M : StarkModel F EF K) (sys : System F D) (hcap : 0 < sys.fri.maxLogArity)
    (V : Variant F EF D) (θ : ℝ) (B : Bounds)
    (s₀ : D) (r : ℕ) {εpcs εmax : ℝ} (hεpcs : 0 ≤ εpcs)
    (htwo : sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := F))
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
    (hε : ∀ i, roundErr M sys B εpcs i ≤ εmax) (h0 : 0 ≤ εmax)
    {α : Type} {c : OracleComp (STAnsSponge F EF D K fslots slots width) α} {N : ℕ}
    (hc : c.QueryBound N) :
    prob (fun _ l => ¬ GoodLogSponge (sdoomedTensorMultiL M sys hcap V θ B) s₀ r l) c []
      ≤ N * εmax + 3 * (N : ℝ) ^ 2 / (2 * Fintype.card D) :=
  prob_not_goodLogSponge_le h0
    (fun msgs _ hlen hd m =>
      (fractionLE_sdoomedTensorMultiL hεpcs htwo hfslots hslots hcommit hquery hwidth hpcs hlen m
        hd).mono_right (hε msgs.length))
    hc

/-! ## 4. Splitting Raw Messages into Single-Digest Sponge Steps (`splitToSponge`) -/

/-- Split a raw observation list into maximal chunks each carrying at most ONE Merkle digest. -/
def splitRawByDigest : RawMsg F EF D → List (RawMsg F EF D)
  | [] => [[]]
  | o :: rest =>
    match o with
    | .digest d =>
      match splitRawByDigest rest with
      | [] => [[.digest d]]
      | hd :: tl =>
        if (digestsIn hd).isEmpty then (.digest d :: hd) :: tl
        else [.digest d] :: hd :: tl
    | _ =>
      match splitRawByDigest rest with
      | [] => [[o]]
      | hd :: tl => (o :: hd) :: tl

/-- Tag non-final chunks with `.absorb` and the final chunk with `.squeeze`. -/
def tagSpongeChunks : List (RawMsg F EF D) → List (SpongeStarkMsg F EF D)
  | [] => []
  | [c] => [.squeeze c]
  | c :: c' :: rest => .absorb c :: tagSpongeChunks (c' :: rest)

/-- Split any raw STARK message `m` into `≥ 1` single-digest sponge steps ending in `.squeeze`. -/
def splitToSponge (m : RawMsg F EF D) : List (SpongeStarkMsg F EF D) :=
  tagSpongeChunks (splitRawByDigest m)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem digestsIn_append (a b : RawMsg F EF D) :
    digestsIn (a ++ b) = digestsIn a ++ digestsIn b := by
  simp [digestsIn, List.filterMap_append]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem splitRawByDigest_ne_nil (m : RawMsg F EF D) : splitRawByDigest m ≠ [] := by
  cases m with
  | nil => simp [splitRawByDigest]
  | cons o rest =>
    cases o <;> simp only [splitRawByDigest]
    · cases splitRawByDigest rest <;> simp
    · cases splitRawByDigest rest <;> simp
    · cases splitRawByDigest rest with
      | nil => simp
      | cons hd tl => dsimp only; split_ifs <;> simp

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem flatten_splitRawByDigest (m : RawMsg F EF D) :
    (splitRawByDigest m).flatten = m := by
  induction m with
  | nil => rfl
  | cons o rest ih =>
    cases o with
    | base a =>
      simp only [splitRawByDigest]
      cases hs : splitRawByDigest rest with
      | nil => exact absurd hs (splitRawByDigest_ne_nil rest)
      | cons hd tl =>
        rw [hs] at ih
        simpa [List.flatten_cons] using congrArg (Observation.base a :: ·) ih
    | ext e =>
      simp only [splitRawByDigest]
      cases hs : splitRawByDigest rest with
      | nil => exact absurd hs (splitRawByDigest_ne_nil rest)
      | cons hd tl =>
        rw [hs] at ih
        simpa [List.flatten_cons] using congrArg (Observation.ext e :: ·) ih
    | digest d =>
      simp only [splitRawByDigest]
      cases hs : splitRawByDigest rest with
      | nil => exact absurd hs (splitRawByDigest_ne_nil rest)
      | cons hd tl =>
        rw [hs] at ih
        dsimp only
        split_ifs
        · simpa [List.flatten_cons] using congrArg (Observation.digest d :: ·) ih
        · simpa [List.flatten_cons] using congrArg (Observation.digest d :: ·) ih

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem digestsIn_mem_splitRawByDigest_le_one (m : RawMsg F EF D) :
    ∀ c ∈ splitRawByDigest m, (digestsIn c).length ≤ 1 := by
  induction m with
  | nil =>
    intro c hc
    simp only [splitRawByDigest, List.mem_singleton] at hc
    subst hc; simp [digestsIn]
  | cons o rest ih =>
    cases o with
    | base a =>
      simp only [splitRawByDigest]
      cases hs : splitRawByDigest rest with
      | nil => exact absurd hs (splitRawByDigest_ne_nil rest)
      | cons hd tl =>
        intro c hc
        rw [hs] at ih
        rcases List.mem_cons.mp hc with rfl | htl
        · simpa [digestsIn] using ih hd List.mem_cons_self
        · exact ih c (List.mem_cons_of_mem hd htl)
    | ext e =>
      simp only [splitRawByDigest]
      cases hs : splitRawByDigest rest with
      | nil => exact absurd hs (splitRawByDigest_ne_nil rest)
      | cons hd tl =>
        intro c hc
        rw [hs] at ih
        rcases List.mem_cons.mp hc with rfl | htl
        · simpa [digestsIn] using ih hd List.mem_cons_self
        · exact ih c (List.mem_cons_of_mem hd htl)
    | digest d =>
      simp only [splitRawByDigest]
      cases hs : splitRawByDigest rest with
      | nil => exact absurd hs (splitRawByDigest_ne_nil rest)
      | cons hd tl =>
        rw [hs] at ih
        dsimp only
        split_ifs with hemp
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | htl
          · have hnil : digestsIn hd = [] := List.isEmpty_iff.mp hemp
            have hd' : digestsIn (Observation.digest d :: hd) = d :: digestsIn hd := rfl
            rw [hd', hnil]
            exact le_rfl
          · exact ih c (List.mem_cons_of_mem hd htl)
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hrest
          · simp [digestsIn]
          · exact ih c hrest

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem length_splitRawByDigest_le (m : RawMsg F EF D) :
    (splitRawByDigest m).length ≤ (digestsIn m).length + 1 := by
  induction m with
  | nil => simp [splitRawByDigest, digestsIn]
  | cons o rest ih =>
    cases o with
    | base a =>
      have hd : digestsIn (Observation.base a :: rest) = digestsIn rest := rfl
      rw [hd]
      simp only [splitRawByDigest]
      cases hs : splitRawByDigest rest with
      | nil => exact absurd hs (splitRawByDigest_ne_nil rest)
      | cons hd' tl => rw [hs] at ih; exact ih
    | ext e =>
      have hd : digestsIn (Observation.ext e :: rest) = digestsIn rest := rfl
      rw [hd]
      simp only [splitRawByDigest]
      cases hs : splitRawByDigest rest with
      | nil => exact absurd hs (splitRawByDigest_ne_nil rest)
      | cons hd' tl => rw [hs] at ih; exact ih
    | digest d =>
      have hd : digestsIn (Observation.digest d :: rest) = d :: digestsIn rest := rfl
      rw [hd]
      simp only [splitRawByDigest]
      cases hs : splitRawByDigest rest with
      | nil => exact absurd hs (splitRawByDigest_ne_nil rest)
      | cons hd' tl =>
        rw [hs] at ih
        dsimp only
        split_ifs
        · simp only [List.length_cons] at ih ⊢; omega
        · simp only [List.length_cons] at ih ⊢; omega

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem length_tagSpongeChunks (cs : List (RawMsg F EF D)) :
    (tagSpongeChunks cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => rfl
    | cons c' tl => simp [tagSpongeChunks, ih]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem length_splitToSponge_le (m : RawMsg F EF D) :
    (splitToSponge m).length ≤ (digestsIn m).length + 1 := by
  rw [splitToSponge, length_tagSpongeChunks]
  exact length_splitRawByDigest_le m

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem splitToSponge_ne_nil (m : RawMsg F EF D) : splitToSponge m ≠ [] := by
  intro h0
  have := congrArg List.length h0
  rw [splitToSponge, length_tagSpongeChunks] at this
  exact splitRawByDigest_ne_nil m (List.eq_nil_of_length_eq_zero this)

/-! ## 5. Sponge-Induced Full-Transcript Oracle (`spongeToFS`) and Adaptive Sponge Derivation -/

/-- Default multi-slot answer used only for vacuous empty step lists. -/
def defaultUTensorAns : UTensorAns K fslots slots width :=
  (fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩)

/-- Run a list of sponge steps against oracle `f` starting at `(step, st)`,
returning `(nextStep, nextState, lastAns)`. -/
def spongeRunSteps (f : ∀ x, STAnsSponge F EF D K fslots slots width x) :
    ℕ → D → List (SpongeStarkMsg F EF D) → ℕ × D × UTensorAns K fslots slots width
  | step, st, [] => (step, st, defaultUTensorAns)
  | step, st, [s] =>
    let y := f (.chal step st s)
    (step + 1, y.1, y.2)
  | step, st, s :: s' :: rest =>
    let y := f (.chal step st s)
    spongeRunSteps f (step + 1) y.1 (s' :: rest)

/-- Run one logical STARK message `m` through `splitToSponge` against sponge oracle `f`. -/
def spongeRunMsg (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (step : ℕ) (st : D) (m : RawMsg F EF D) : ℕ × D × UTensorAns K fslots slots width :=
  spongeRunSteps f step st (splitToSponge m)

/-- Advance `(step, st)` from `(0, s₀)` across a list of logical STARK messages. -/
def spongeRunMsgs (f : ∀ x, STAnsSponge F EF D K fslots slots width x)
    (s₀ : D) (ms : List (RawMsg F EF D)) : ℕ × D :=
  ms.foldl (fun p m => let r := spongeRunMsg f p.1 p.2 m; (r.1, r.2.1)) (0, s₀)

/-- **Full-transcript oracle induced by running incremental sponge `f` from `s₀`:**
Merkle hash queries pass straight through (`hasherOf (spongeToFS s₀ f) = spongeHasherOf f`),
and logical challenge queries advance `f` incrementally through `splitToSponge` (at most 1
digest per sponge query). Consequently, `uChallengerTensor (spongeToFS s₀ f)` is the exact
incremental-sponge STARK challenger, letting all executable verifier refinement theorems
(`RunTensor`, `PrunedTensor`, `MultiArity.StarkSoundness`) apply verbatim! -/
def spongeToFS (s₀ : D) (f : ∀ x, STAnsSponge F EF D K fslots slots width x) :
    ∀ x : FSQuery (RawMsg F EF D) (UTensorChal K fslots slots width) (HashQuery K D),
      STAns F EF D K fslots slots width x
  | .other q => f (.other q)
  | .chal t m =>
    let p := spongeRunMsgs f s₀ t.msgs
    (spongeRunMsg f p.1 p.2 m).2.2

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem hasherOf_spongeToFS (s₀ : D) (f : ∀ x, STAnsSponge F EF D K fslots slots width x) :
    hasherOf (spongeToFS s₀ f) = hasherOf (Cryptix.CertiFRI.Sponge.projHashFun f) := rfl

/-- Dynamic-length sponge transcript paired with its current chaining state and last answer. -/
structure SpongeChain (F EF D K : Type) (fslots slots width : ℕ) where
  len : ℕ
  tr : Transcript (SpongeStarkMsg F EF D) (UTensorChal K fslots slots width) len
  state : D
  lastAns : UTensorAns K fslots slots width

/-- Empty sponge chain starting at `s₀`. -/
def SpongeChain.init (s₀ : D) : SpongeChain F EF D K fslots slots width :=
  ⟨0, .nil, s₀, defaultUTensorAns⟩

/-- Execute a list of sponge steps against the sponge oracle, extending `sc`. -/
def deriveSpongeSteps (sc : SpongeChain F EF D K fslots slots width) :
    List (SpongeStarkMsg F EF D) →
      OracleComp (STAnsSponge F EF D K fslots slots width)
        (SpongeChain F EF D K fslots slots width)
  | [] => .pure sc
  | s :: rest =>
    .queryBind (.chal sc.len sc.state s) fun y =>
      deriveSpongeSteps ⟨sc.len + 1, sc.tr.snoc s y.2, y.1, y.2⟩ rest

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem queryBound_deriveSpongeSteps :
    ∀ (sc : SpongeChain F EF D K fslots slots width) (steps : List (SpongeStarkMsg F EF D)),
      (deriveSpongeSteps sc steps).QueryBound steps.length
  | _, [] => trivial
  | sc, s :: rest => fun y =>
    queryBound_deriveSpongeSteps ⟨sc.len + 1, sc.tr.snoc s y.2, y.1, y.2⟩ rest

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
theorem outcome_deriveSpongeSteps {s₀ : D} :
    ∀ (steps : List (SpongeStarkMsg F EF D))
      {sc sc' : SpongeChain F EF D K fslots slots width}
      {l l' : Log (STAnsSponge F EF D K fslots slots width)},
      SpongeSupports s₀ l sc.tr sc.state →
      Outcome (deriveSpongeSteps sc steps) l sc' l' →
      SpongeSupports s₀ l' sc'.tr sc'.state ∧ sc'.len = sc.len + steps.length
  | [], sc, sc', l, l', hsup, hout => by
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hout
    exact ⟨hsup, by simp⟩
  | s :: rest, sc, sc', l, l', hsup, hout => by
    obtain ⟨y, l₁, hq, hrest⟩ := outcome_queryBind.mp hout
    have hsup₁ : SpongeSupports s₀ l₁ (sc.tr.snoc s y.2) y.1 :=
      .snoc (hsup.of_prefix hq.prefix) (List.of_mem_dlookup hq.dlookup_query)
    obtain ⟨hsup', hlen'⟩ := outcome_deriveSpongeSteps rest hsup₁ hrest
    dsimp only at hlen'
    exact ⟨hsup', by simp only [List.length_cons]; omega⟩

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] in
/-- Running `deriveSpongeSteps` in a log agreeing with `f` produces the exact `(step, state, ans)`
of `spongeRunSteps f` (for non-empty step lists). -/
theorem outcome_deriveSpongeSteps_eq_run
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) :
    ∀ (steps : List (SpongeStarkMsg F EF D)), steps ≠ [] →
      ∀ {sc sc' : SpongeChain F EF D K fslots slots width}
        {l l' : Log (STAnsSponge F EF D K fslots slots width)},
        Outcome (deriveSpongeSteps sc steps) l sc' l' →
        (∀ x y, l'.dlookup x = some y → f x = y) →
        (sc'.len, sc'.state, sc'.lastAns) = spongeRunSteps f sc.len sc.state steps
  | [], hne, _, _, _, _, _, _ => absurd rfl hne
  | [s], _, sc, sc', l, l', hout, hf => by
    obtain ⟨y, l₁, hq, hrest⟩ := outcome_queryBind.mp hout
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hrest
    have hfy : f (.chal sc.len sc.state s) = y := hf _ _ hq.dlookup_query
    simp [spongeRunSteps, hfy]
  | s :: s' :: rest, _, sc, sc', l, l', hout, hf => by
    obtain ⟨y, l₁, hq, hrest⟩ := outcome_queryBind.mp hout
    have hfy : f (.chal sc.len sc.state s) = y :=
      hf _ _ (dlookup_of_prefix hq.dlookup_query hrest.prefix)
    have ih := outcome_deriveSpongeSteps_eq_run f (s' :: rest) (List.cons_ne_nil _ _) hrest hf
    simpa [spongeRunSteps, hfy] using ih

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
/-- Helper: collapsing `deriveSpongeSteps` along `tagSpongeChunks cs` (where every `c ∈ cs` has
`≤ 1` digest) appends the full message `(pref ++ cs.flatten, com)` and final challenge `sc'.lastAns`! -/
private theorem collapse_deriveSpongeSteps_tagChunks {r : ℕ}
    (l_fin : Log (STAnsSponge F EF D K fslots slots width)) :
    ∀ (cs : List (RawMsg F EF D)), cs ≠ [] →
      (∀ c ∈ cs, (digestsIn c).length ≤ 1) →
      ∀ {sc sc' : SpongeChain F EF D K fslots slots width}
        {l l' : Log (STAnsSponge F EF D K fslots slots width)}
        (pref : RawMsg F EF D),
        sc.len + cs.length ≤ r →
        (collapseSponge (sc.tr.mapIdx (interpTensorSponge r l_fin))).pendingRaw = pref →
        (collapseSponge (sc.tr.mapIdx (interpTensorSponge r l_fin))).pendingCom =
          (fun root => if root ∈ digestsIn pref then spongeCommittedRow l_fin root else fun _ _ _ => none) →
        Outcome (deriveSpongeSteps sc (tagSpongeChunks cs)) l sc' l' →
        collapseSponge (sc'.tr.mapIdx (interpTensorSponge r l_fin)) =
          ⟨(collapseSponge (sc.tr.mapIdx (interpTensorSponge r l_fin))).msgs ++
              [(pref ++ cs.flatten,
                fun root => if root ∈ digestsIn (pref ++ cs.flatten)
                  then spongeCommittedRow l_fin root else fun _ _ _ => none)],
            (collapseSponge (sc.tr.mapIdx (interpTensorSponge r l_fin))).chals ++ [sc'.lastAns],
            [],
            fun _ _ _ _ => none⟩
  | [], hne, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | [c], _, hdig, sc, sc', l, l', pref, hle, hraw, hcom, hout => by
    simp only [tagSpongeChunks] at hout
    obtain ⟨y, l₁, hq, hrest⟩ := outcome_queryBind.mp hout
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hrest
    have hlt : sc.len < r := by simp at hle; omega
    have htake : (digestsIn c).take 1 = digestsIn c :=
      List.take_of_length_le (hdig c List.mem_cons_self)
    have hstep : interpTensorSponge r l_fin sc.len (.squeeze c) =
        .squeeze (c, fun root => if root ∈ digestsIn c then spongeCommittedRow l_fin root else fun _ _ _ => none) := by
      simp [interpTensorSponge, readSpongeStep, SpongeStarkMsg.chunk, hlt, htake]
    rw [Transcript.mapIdx_snoc, collapseSponge, hstep]
    simp only [collapseSpongeStep, hraw, List.flatten_singleton]
    congr 1
    · congr 1
      congr 1
      refine congrArg (Prod.mk (pref ++ c)) (funext fun root => ?_)
      simp only [mergeStepCom, htake, hcom, digestsIn_append, List.mem_append]
      by_cases hc : root ∈ digestsIn c
      · simp [hc]
      · by_cases hp : root ∈ digestsIn pref <;> simp [hc, hp]
  | c :: c' :: rest, _, hdig, sc, sc', l, l', pref, hle, hraw, hcom, hout => by
    simp only [tagSpongeChunks] at hout
    obtain ⟨y, l₁, hq, hrest⟩ := outcome_queryBind.mp hout
    have hlt : sc.len < r := by simp at hle; omega
    have htake : (digestsIn c).take 1 = digestsIn c :=
      List.take_of_length_le (hdig c List.mem_cons_self)
    have hstep : interpTensorSponge r l_fin sc.len (.absorb c) =
        .absorb (c, fun root => if root ∈ digestsIn c then spongeCommittedRow l_fin root else fun _ _ _ => none) := by
      simp [interpTensorSponge, readSpongeStep, SpongeStarkMsg.chunk, hlt, htake]
    let sc₁ : SpongeChain F EF D K fslots slots width := ⟨sc.len + 1, sc.tr.snoc (.absorb c) y.2, y.1, y.2⟩
    have hcol₁ : collapseSponge (sc₁.tr.mapIdx (interpTensorSponge r l_fin)) =
        ⟨(collapseSponge (sc.tr.mapIdx (interpTensorSponge r l_fin))).msgs,
          (collapseSponge (sc.tr.mapIdx (interpTensorSponge r l_fin))).chals,
          pref ++ c,
          fun root => if root ∈ digestsIn (pref ++ c)
            then spongeCommittedRow l_fin root else fun _ _ _ => none⟩ := by
      dsimp only [sc₁]
      rw [Transcript.mapIdx_snoc, collapseSponge, hstep]
      simp only [collapseSpongeStep, hraw]
      congr 1
      funext root
      simp only [mergeStepCom, htake, hcom, digestsIn_append, List.mem_append]
      by_cases hc : root ∈ digestsIn c
      · simp [hc]
      · by_cases hp : root ∈ digestsIn pref <;> simp [hc, hp]
    have hrec := collapse_deriveSpongeSteps_tagChunks l_fin (c' :: rest) (List.cons_ne_nil _ _)
      (fun x hx => hdig x (List.mem_cons_of_mem c hx)) (sc := sc₁) (pref := pref ++ c)
      (by
        show sc.len + 1 + (c' :: rest).length ≤ r
        simp only [List.length_cons] at hle ⊢
        omega)
      (by rw [hcol₁]) (by rw [hcol₁]) hrest
    rw [hcol₁] at hrec
    simpa [List.flatten_cons, List.append_assoc] using hrec

/-- Adaptive sponge derivation: derives `k` logical rounds of `next`, splitting each round's
raw message into single-digest sponge steps (`splitToSponge`) while capping each round's
digest count by `digCap j` (returning `.pure none` if a message exceeds `digCap j`). -/
def deriveSpongeA (s₀ : D)
    (next : ∀ i, Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) i → RawMsg F EF D)
    (digCap : ℕ → ℕ) :
    (k : ℕ) → OracleComp (STAnsSponge F EF D K fslots slots width)
      (Option (SpongeChain F EF D K fslots slots width ×
        Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) k))
  | 0 => .pure (some (SpongeChain.init s₀, .nil))
  | k + 1 =>
    (deriveSpongeA s₀ next digCap k).bind fun
      | none => .pure none
      | some (sc, tl) =>
        let m := next k tl
        if (digestsIn m).length ≤ digCap k then
          (deriveSpongeSteps sc (splitToSponge m)).bind fun sc' =>
            .pure (some (sc', tl.snoc m sc'.lastAns))
        else
          .pure none

/-- Total sponge queries made by `deriveSpongeA` over `k` logical rounds. -/
def deriveSpongeQueries (digCap : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => deriveSpongeQueries digCap k + (digCap k + 1)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [DecidableEq K]
  [Inhabited D] [DecidableEq D] [DecidableEq F] [DecidableEq EF] in
theorem queryBound_deriveSpongeA (s₀ : D)
    (next : ∀ i, Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) i → RawMsg F EF D)
    (digCap : ℕ → ℕ) :
    ∀ k, (deriveSpongeA s₀ next digCap k).QueryBound (deriveSpongeQueries digCap k)
  | 0 => trivial
  | k + 1 => by
    rw [deriveSpongeA, deriveSpongeQueries]
    refine (queryBound_deriveSpongeA s₀ next digCap k).bind fun
      | none => QueryBound.mono (queryBound_pure _ _) (Nat.zero_le _)
      | some (sc, tl) => ?_
    dsimp only
    split_ifs with hcap
    · refine QueryBound.mono ((queryBound_deriveSpongeSteps sc (splitToSponge (next k tl))).bind
        (m := 0) fun _ => trivial) ?_
      have hlen := length_splitToSponge_le (next k tl)
      omega
    · exact QueryBound.mono (queryBound_pure _ _) (Nat.zero_le _)

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] in
/-- Full summary of an `Outcome` of `deriveSpongeA` producing `some (sc, tl)`:
1. `SpongeSupports s₀ l' sc.tr sc.state` and `sc.len ≤ deriveSpongeQueries digCap k`;
2. `tl = fsTranscriptA (spongeToFS s₀ f) next k` and `(sc.len, sc.state) = spongeRunMsgs f s₀ tl.msgs`;
3. For any enclosing log `l_fin` and `r ≥ deriveSpongeQueries digCap k`, collapsing
   `sc.tr.mapIdx (interpTensorSponge r l_fin)` gives the exact logical messages with
   `spongeCommittedRow l_fin` on all digests of each message, and exact challenges `chalsOf tl`! -/
theorem outcome_deriveSpongeA {s₀ : D}
    {next : ∀ i, Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) i → RawMsg F EF D}
    {digCap : ℕ → ℕ}
    (f : ∀ x, STAnsSponge F EF D K fslots slots width x) :
    ∀ {k : ℕ} {sc : SpongeChain F EF D K fslots slots width}
      {tl : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) k}
      {l l' l_fin : Log (STAnsSponge F EF D K fslots slots width)} {r : ℕ},
      Outcome (deriveSpongeA s₀ next digCap k) l (some (sc, tl)) l' →
      (∀ x y, l'.dlookup x = some y → f x = y) →
      deriveSpongeQueries digCap k ≤ r →
      SpongeSupports s₀ l' sc.tr sc.state ∧
        sc.len ≤ deriveSpongeQueries digCap k ∧
        tl = fsTranscriptA (spongeToFS s₀ f) next k ∧
        (sc.len, sc.state) = spongeRunMsgs f s₀ tl.msgs ∧
        collapseSponge (sc.tr.mapIdx (interpTensorSponge r l_fin)) =
          ⟨tl.msgs.map (fun m =>
              (m, fun root => if root ∈ digestsIn m
                then spongeCommittedRow l_fin root else fun _ _ _ => none)),
            chalsOf tl, [], fun _ _ _ _ => none⟩
  | 0, sc, tl, l, l', l_fin, r, hout, _, _ => by
    obtain ⟨heq, rfl⟩ := outcome_pure.mp hout
    injection heq with heq
    cases heq
    refine ⟨.nil, le_rfl, rfl, rfl, rfl⟩
  | k + 1, sc', tl', l, l', l_fin, r, hout, hf, hr => by
    rw [deriveSpongeA, outcome_bind] at hout
    obtain ⟨opt, l₁, h₁, h₂⟩ := hout
    cases opt with
    | none =>
      obtain ⟨hno, _⟩ := outcome_pure.mp h₂
      cases hno
    | some p =>
      rcases p with ⟨sc, tl⟩
      dsimp only at h₂
      split_ifs at h₂ with hcap
      · rw [outcome_bind] at h₂
        obtain ⟨sc₁, l₂, hsteps, hpure⟩ := h₂
        obtain ⟨heq, rfl⟩ := outcome_pure.mp hpure
        injection heq with hpair
        obtain ⟨hsc, htl⟩ := Prod.mk.inj hpair
        subst hsc; subst htl
        have hr_k : deriveSpongeQueries digCap k ≤ r := by
          rw [deriveSpongeQueries] at hr; omega
        have hf₁ : ∀ x y, l₁.dlookup x = some y → f x = y := fun x y hxy =>
          hf x y (dlookup_of_prefix hxy hsteps.prefix)
        obtain ⟨hsup, hlen, htl_eq, hrun, hcol⟩ :=
          outcome_deriveSpongeA (l_fin := l_fin) (r := r) f h₁ hf₁ hr_k
        obtain ⟨hsup', hlen'⟩ := outcome_deriveSpongeSteps (splitToSponge (next k tl)) hsup hsteps
        have hsplit_le := length_splitToSponge_le (next k tl)
        have hlen_bound : sc'.len ≤ deriveSpongeQueries digCap (k + 1) := by
          rw [deriveSpongeQueries]; omega
        have hrun_step := outcome_deriveSpongeSteps_eq_run f (splitToSponge (next k tl))
          (splitToSponge_ne_nil _) hsteps hf
        have hfst : sc'.len = (spongeRunMsg f sc.len sc.state (next k tl)).1 :=
          congrArg Prod.fst hrun_step
        have hsnd1 : sc'.state = (spongeRunMsg f sc.len sc.state (next k tl)).2.1 :=
          congrArg (fun p => p.2.1) hrun_step
        have hsnd2 : sc'.lastAns = (spongeRunMsg f sc.len sc.state (next k tl)).2.2 :=
          congrArg (fun p => p.2.2) hrun_step
        have htl_snoc : tl.snoc (next k tl) sc'.lastAns =
            fsTranscriptA (spongeToFS s₀ f) next (k + 1) := by
          rw [htl_eq, fsTranscriptA]
          congr 1
          rw [hsnd2, spongeToFS, ← htl_eq, ← hrun]
        have hrun_snoc : (sc'.len, sc'.state) =
            spongeRunMsgs f s₀ (tl.snoc (next k tl) sc'.lastAns).msgs := by
          rw [Transcript.msgs_snoc, spongeRunMsgs, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (sc'.len, sc'.state) =
            let r := spongeRunMsg f (spongeRunMsgs f s₀ tl.msgs).1 (spongeRunMsgs f s₀ tl.msgs).2
              (next k tl)
            (r.1, r.2.1)
          rw [← hrun]
          exact Prod.ext hfst hsnd1
        have hlen_cs : sc.len + (splitRawByDigest (next k tl)).length ≤ r := by
          have : (splitToSponge (next k tl)).length = (splitRawByDigest (next k tl)).length :=
            length_tagSpongeChunks _
          omega
        have hcol_snoc := collapse_deriveSpongeSteps_tagChunks (r := r) l_fin
          (splitRawByDigest (next k tl)) (splitRawByDigest_ne_nil _)
          (digestsIn_mem_splitRawByDigest_le_one _) [] hlen_cs
          (by rw [hcol]) (by rw [hcol]; funext root; simp [digestsIn]) hsteps
        rw [hcol, List.nil_append, flatten_splitRawByDigest] at hcol_snoc
        refine ⟨hsup', hlen_bound, htl_snoc, hrun_snoc, ?_⟩
        rw [hcol_snoc, Transcript.msgs_snoc, List.map_append, List.map_singleton, chalsOf]
      · obtain ⟨hno, _⟩ := outcome_pure.mp h₂
        cases hno

/-! ## 6. Prefix Stability of Sponge Committed Rows for Derived Transcripts -/

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
/-- If `root` is present in prefix `l₁ <+: l` and `l` has no `JointHit`, then `spongeCommittedRow`
at `root` is identical in `l` and `l₁`. -/
theorem spongeCommittedRow_eq_of_prefix {s₀ : D} {r : ℕ}
    {l₁ l : Log (STAnsSponge F EF D K fslots slots width)} (hl₁ : l₁ <+: l)
    (hno : ¬ HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF)) r) l)
    {root : D} (hpres : SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) r l₁ root) :
    spongeCommittedRow l root = spongeCommittedRow l₁ root := by
  obtain ⟨t, rfl⟩ := hl₁
  have hno_from : ¬ HasBadFrom (SpongeMerkleHit (spongeStepDigests (F := F) (EF := EF)) r)
      l₁.length (l₁ ++ t) := fun h =>
    hno (h.hasBad.imp fun _ _ _ => jointHit_of_spongeMerkleHit)
  funext dims m i
  have hopens : SpongeOpens (l₁ ++ t) root dims = SpongeOpens l₁ root dims :=
    funext fun index => funext fun rows =>
      propext (spongeOpens_append_iff_of_not_merkleHit hpres hno_from)
  unfold spongeCommittedRow SpongeShowsRow
  rw [hopens]

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Field K] [Inhabited D] in
/-- Every digest occurring in a chunk list `cs` (with `≤ 1` digest per chunk) becomes
`SpongeMerklePresent` in the post-log of `deriveSpongeSteps sc (tagSpongeChunks cs)`. -/
private theorem merklePresent_of_deriveSpongeSteps_tagChunks {r : ℕ} :
    ∀ (cs : List (RawMsg F EF D)),
      (∀ c ∈ cs, (digestsIn c).length ≤ 1) →
      ∀ {sc sc' : SpongeChain F EF D K fslots slots width}
        {l l' : Log (STAnsSponge F EF D K fslots slots width)},
        sc.len + cs.length ≤ r →
        Outcome (deriveSpongeSteps sc (tagSpongeChunks cs)) l sc' l' →
        ∀ root ∈ digestsIn cs.flatten,
          SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) r l' root
  | [], _, _, _, _, _, _, _, root, hroot => by simp [digestsIn] at hroot
  | [c], hdig, sc, sc', l, l', hle, hout, root, hroot => by
    simp only [tagSpongeChunks] at hout
    obtain ⟨y, l₁, hq, hrest⟩ := outcome_queryBind.mp hout
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hrest
    have hlt : sc.len < r := by simp at hle; omega
    have htake : (digestsIn c).take 1 = digestsIn c :=
      List.take_of_length_le (hdig c List.mem_cons_self)
    rw [List.flatten_singleton] at hroot
    refine ⟨⟨.chal sc.len sc.state (.squeeze c), y⟩, List.of_mem_dlookup hq.dlookup_query, ?_⟩
    exact List.mem_append_left _ (by simp [spongeChalDigests, spongeStepDigests, SpongeStarkMsg.chunk, hlt, htake, hroot])
  | c :: c' :: rest, hdig, sc, sc', l, l', hle, hout, root, hroot => by
    simp only [tagSpongeChunks] at hout
    obtain ⟨y, l₁, hq, hrest⟩ := outcome_queryBind.mp hout
    have hlt : sc.len < r := by simp at hle; omega
    rw [List.flatten_cons, digestsIn_append, List.mem_append] at hroot
    rcases hroot with hc | htl
    · have htake : (digestsIn c).take 1 = digestsIn c :=
        List.take_of_length_le (hdig c List.mem_cons_self)
      have hmem : (⟨.chal sc.len sc.state (.absorb c), y⟩ : Sigma (STAnsSponge F EF D K fslots slots width)) ∈ l' :=
        List.of_mem_dlookup (dlookup_of_prefix hq.dlookup_query hrest.prefix)
      refine ⟨⟨.chal sc.len sc.state (.absorb c), y⟩, hmem, ?_⟩
      exact List.mem_append_left _ (by simp [spongeChalDigests, spongeStepDigests, SpongeStarkMsg.chunk, hlt, htake, hc])
    · exact merklePresent_of_deriveSpongeSteps_tagChunks (c' :: rest)
        (fun x hx => hdig x (List.mem_cons_of_mem c hx))
        (by simp only [List.length_cons] at hle ⊢; omega) hrest root htl

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] in
/-- Any `Outcome` of `deriveSpongeA` producing `some (sc, tl)` has `sc.len ≤ deriveSpongeQueries`. -/
theorem sc_len_le_of_outcome_deriveSpongeA {s₀ : D}
    {next : ∀ i, Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) i → RawMsg F EF D}
    {digCap : ℕ → ℕ} :
    ∀ {k : ℕ} {sc : SpongeChain F EF D K fslots slots width}
      {tl : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) k}
      {l l' : Log (STAnsSponge F EF D K fslots slots width)},
      Outcome (deriveSpongeA s₀ next digCap k) l (some (sc, tl)) l' →
      sc.len ≤ deriveSpongeQueries digCap k
  | 0, _, _, _, _, hout => by
    obtain ⟨heq, rfl⟩ := outcome_pure.mp hout
    injection heq with hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact le_rfl
  | k + 1, sc', tl', l, l', hout => by
    rw [deriveSpongeA, outcome_bind] at hout
    obtain ⟨opt, l₁, h₁, h₂⟩ := hout
    cases opt with
    | none => obtain ⟨hno, _⟩ := outcome_pure.mp h₂; cases hno
    | some p =>
      rcases p with ⟨sc, tl⟩
      dsimp only at h₂
      split_ifs at h₂ with hcap
      · rw [outcome_bind] at h₂
        obtain ⟨sc₁, l₂, hsteps, hpure⟩ := h₂
        obtain ⟨heq, rfl⟩ := outcome_pure.mp hpure
        injection heq with hpair
        obtain ⟨hsc, htl⟩ := Prod.mk.inj hpair
        subst hsc; subst htl
        have hlen_sc := sc_len_le_of_outcome_deriveSpongeA h₁
        have hlen_steps : ∀ (steps : List (SpongeStarkMsg F EF D))
            {sc0 sc1 : SpongeChain F EF D K fslots slots width}
            {la lb : Log (STAnsSponge F EF D K fslots slots width)},
            Outcome (deriveSpongeSteps sc0 steps) la sc1 lb → sc1.len = sc0.len + steps.length := by
          intro steps
          induction steps with
          | nil =>
            intro _ _ _ _ ho
            obtain ⟨rfl, rfl⟩ := outcome_pure.mp ho; simp
          | cons s rest ih =>
            intro sc0 sc1 la lb ho
            obtain ⟨y, _, _, hrest⟩ := outcome_queryBind.mp ho
            have h := ih hrest
            dsimp only at h
            simp only [List.length_cons]; omega
        have hlen' := hlen_steps _ hsteps
        have hsplit := length_splitToSponge_le (next k tl)
        rw [deriveSpongeQueries]; omega
      · obtain ⟨hno, _⟩ := outcome_pure.mp h₂; cases hno

omit [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF] [Inhabited D] in
/-- Every digest appearing in any logical message of a `deriveSpongeA` transcript is
`SpongeMerklePresent` in the post-log `l'`. -/
theorem outcome_deriveSpongeA_merklePresent {s₀ : D}
    {next : ∀ i, Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) i → RawMsg F EF D}
    {digCap : ℕ → ℕ} :
    ∀ {k : ℕ} {sc : SpongeChain F EF D K fslots slots width}
      {tl : Transcript (RawMsg F EF D) (UTensorChal K fslots slots width) k}
      {l l' : Log (STAnsSponge F EF D K fslots slots width)} {r : ℕ},
      Outcome (deriveSpongeA s₀ next digCap k) l (some (sc, tl)) l' →
      deriveSpongeQueries digCap k ≤ r →
      ∀ m ∈ tl.msgs, ∀ root ∈ digestsIn m,
        SpongeMerklePresent (spongeStepDigests (F := F) (EF := EF)) r l' root
  | 0, _, _, _, _, _, hout, _ => by
    obtain ⟨heq, rfl⟩ := outcome_pure.mp hout
    injection heq with hpair
    obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
    intro m hm
    cases hm
  | k + 1, sc', tl', l, l', r, hout, hr => by
    rw [deriveSpongeA, outcome_bind] at hout
    obtain ⟨opt, l₁, h₁, h₂⟩ := hout
    cases opt with
    | none =>
      obtain ⟨hno, _⟩ := outcome_pure.mp h₂; cases hno
    | some p =>
      rcases p with ⟨sc, tl⟩
      dsimp only at h₂
      split_ifs at h₂ with hcap
      · rw [outcome_bind] at h₂
        obtain ⟨sc₁, l₂, hsteps, hpure⟩ := h₂
        obtain ⟨heq, rfl⟩ := outcome_pure.mp hpure
        injection heq with hpair
        obtain ⟨hsc, htl⟩ := Prod.mk.inj hpair
        subst hsc; subst htl
        have hr_k : deriveSpongeQueries digCap k ≤ r := by
          rw [deriveSpongeQueries] at hr; omega
        have hlen_sc : sc.len ≤ deriveSpongeQueries digCap k :=
          sc_len_le_of_outcome_deriveSpongeA h₁
        intro m hm root hroot
        rw [Transcript.msgs_snoc, List.mem_append, List.mem_singleton] at hm
        rcases hm with hprev | rfl
        · exact (outcome_deriveSpongeA_merklePresent h₁ hr_k m hprev root hroot).mono
            hsteps.prefix.subset
        · have hlen_cs : sc.len + (splitRawByDigest (next k tl)).length ≤ r := by
            have h1 := length_splitRawByDigest_le (next k tl)
            rw [deriveSpongeQueries] at hr
            omega
          have hroot' : root ∈ digestsIn (splitRawByDigest (next k tl)).flatten := by
            rwa [flatten_splitRawByDigest]
          exact merklePresent_of_deriveSpongeSteps_tagChunks (splitRawByDigest (next k tl))
            (digestsIn_mem_splitRawByDigest_le_one _) hlen_cs hsteps root hroot'
      · obtain ⟨hno, _⟩ := outcome_pure.mp h₂; cases hno

end SpongeCore

end Cryptix.CertiFRI.Exec.Stark
