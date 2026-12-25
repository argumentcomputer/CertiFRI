import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfClaims
import CryptixProofs.CertiFRI.Exec.Zk.HidingAlgOfShape

/-!
# The layout of the algebraic part

The heights of the committed matrices are fixed by the public data: an input matrix sits at the
log degree of its claim plus the blowup, and the codeword of folding round `i` at the height of
the first domain less the log arity folded through round `i`. `algOf` builds the algebraic part
from these heights, the widths `AlgWidths` and the algebraic content `AlgValues` (the rows of the
LDEs, the accumulators, the opened values and the final polynomial), which stay parameters.

* `logMaxHeight_claimsOfRun`, `scheduleOfShape_claimsOfRun`: the first domain and the folding
  schedule of the claims of any run are `pubLogMaxHeight`, `pubSchedule`.
* `inputHeightsOk_algOf`, `roundHeightsOk_algOf`: the height conditions of the opening phases.
* `starkTreesOk_algOf`, `friTreesOk_algOf`: the tree conditions of the commitments.
* `hshape_algOf`: the number of rounds and the tensor-schedule size, when the opened values have
  fixed sizes.
-/

namespace Cryptix.CertiFRI.Zk.WholeProof

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.ByteZk Cryptix.CertiFRI.Zk.HidingProver
open Cryptix.CertiFRI.Merkle (Matrix dimsOf)

/-! ## What the public data fixes -/

section Pub

/-- A STARK run, to read off what the claims fix whatever the run. -/
def refRun : StarkRun :=
  { stage1Commit := default, stage2Commit := default, quotientCommit := default, accs := #[],
    ch := ⟨GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero, GoldilocksExt3.zero⟩,
    lookupState := default, state := default }

/-- Opened values, to read off what the claims fix whatever the values. -/
def refOpened : Opened := ⟨#[], #[], #[], #[]⟩

/-- The log degrees of the opening claims, batch by batch. -/
def pubLogDegrees (pub : SinglePublic) : List (List ℕ) :=
  claimLogDegrees (claimsOfRun pub refRun refOpened)

/-- The log height of the first domain. -/
def pubLogMaxHeight (pub : SinglePublic) : ℕ :=
  ((pubLogDegrees pub).flatten.map (· + pub.sys.fri.logBlowup)).foldr max 0

/-- The folding schedule. -/
def pubSchedule (pub : SinglePublic) : List ℕ :=
  foldSchedule
    (((pubLogDegrees pub).flatten.map (· + pub.sys.fri.logBlowup)).foldr insertDesc [])
    pub.sys.fri.logFinalHeight pub.sys.fri.maxLogArity

theorem claimLogDegrees_claimsOfRun (pub : SinglePublic) (sr : StarkRun) (op : Opened) :
    claimLogDegrees (claimsOfRun pub sr op) = pubLogDegrees pub :=
  claimLogDegrees_openingClaimsZk pub.sys _ _ _ _ rfl rfl

/-- **The first domain does not depend on the run or the opened values.** -/
theorem logMaxHeight_claimsOfRun (pub : SinglePublic) (sr : StarkRun) (op : Opened) :
    logMaxHeight pub.sys.fri.logBlowup (claimShape (claimsOfRun pub sr op)) =
      pubLogMaxHeight pub := by
  rw [logMaxHeight_claimShape, claimLogDegrees_claimsOfRun]
  rfl

/-- **The folding schedule does not depend on the run or the opened values.** -/
theorem scheduleOfShape_claimsOfRun (pub : SinglePublic) (sr : StarkRun) (op : Opened) :
    scheduleOfShape pub.sys.fri (claimShape (claimsOfRun pub sr op)) = pubSchedule pub := by
  unfold scheduleOfShape
  rw [distinctLogHeights_claimShape, claimLogDegrees_claimsOfRun]
  rfl

end Pub

/-! ## The algebraic part on the layout -/

section Layout

/-- The widths of the committed matrices: matrix `j` of each input batch, and round `i`. -/
structure AlgWidths where
  stage1 : ℕ → ℕ
  stage2 : ℕ → ℕ
  quotient : ℕ → ℕ
  round : ℕ → ℕ

/-- The algebraic content: row `r` of matrix `j` of each input batch, the accumulators, the
opened values, row `r` of the codeword of round `i`, and the final polynomial. -/
structure AlgValues where
  stage1 : ℕ → ℕ → Array Goldilocks
  stage2 : Ext → Ext → ℕ → ℕ → Array Goldilocks
  accs : Ext → Ext → Array Ext
  quotient : Ext → Ext → Ext → ℕ → ℕ → Array Goldilocks
  opened : StarkChal → Opened
  friRound : StarkChal → TensorSchedule Ext → Array Ext → ℕ → ℕ → Array Ext
  finalPoly : StarkChal → TensorSchedule Ext → Array Ext → Array Ext

/-- The matrices of input batch `b`: matrix `j` at the log degree of its claim plus the
blowup. -/
def layBatch {T : Type} (pub : SinglePublic) (b : ℕ) (w : ℕ → ℕ) (rows : ℕ → ℕ → Array T) :
    List (Matrix T) :=
  (List.range ((pubLogDegrees pub).getD b []).length).map fun j =>
    ⟨((pubLogDegrees pub).getD b []).getD j 0 + pub.sys.fri.logBlowup, w j, rows j⟩

/-- The log height of the codeword of folding round `i`. -/
def roundLogHeight (pub : SinglePublic) (i : ℕ) : ℕ :=
  pubLogMaxHeight pub - cumLogArity (pubSchedule pub) (i + 1)

/-- **The algebraic part on the layout.** -/
def algOf (pub : SinglePublic) (W : AlgWidths) (V : AlgValues) : HidingAlg where
  stage1 := layBatch pub 0 W.stage1 V.stage1
  stage2 β γ := layBatch pub 1 W.stage2 (V.stage2 β γ)
  accs := V.accs
  quotient β γ α := layBatch pub 2 W.quotient (V.quotient β γ α)
  opened := V.opened
  friRound ch sched betas i := ⟨roundLogHeight pub i, W.round i, V.friRound ch sched betas i⟩
  finalPoly := V.finalPoly

end Layout

/-! ## The heights -/

section Heights

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem maxLogHeight_le {T : Type} {ms : List (Matrix T)} {M : ℕ}
    (h : ∀ m ∈ ms, m.logHeight ≤ M) : Merkle.maxLogHeight (dimsOf ms).toList ≤ M := by
  induction ms with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    show max m.logHeight (Merkle.maxLogHeight (dimsOf ms).toList) ≤ M
    exact max_le (h m List.mem_cons_self) (ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))

theorem maxLogHeight_singleton {T : Type} (m : Matrix T) :
    Merkle.maxLogHeight (dimsOf [m]).toList = m.logHeight :=
  max_eq_left (Nat.zero_le _)

theorem mem_flatten_of_mem_getD {L : List (List ℕ)} {b k : ℕ} (h : k ∈ L.getD b []) :
    k ∈ L.flatten := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hb : L[b]? with
  | none => simp [hb] at h
  | some l =>
    rw [hb, Option.getD_some] at h
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlt, h⟩

/-- An input matrix is no taller than the first domain. -/
theorem logHeight_le_of_mem_layBatch {T : Type} {pub : SinglePublic} {b : ℕ} {w : ℕ → ℕ}
    {rows : ℕ → ℕ → Array T} {m : Matrix T} (hm : m ∈ layBatch pub b w rows) :
    m.logHeight ≤ pubLogMaxHeight pub := by
  unfold layBatch at hm
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  have hj' : j < ((pubLogDegrees pub).getD b []).length := List.mem_range.mp hj
  have hk : ((pubLogDegrees pub).getD b []).getD j 0 ∈ (pubLogDegrees pub).getD b [] := by
    generalize (pubLogDegrees pub).getD b [] = l at hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    exact List.getElem_mem hj'
  exact le_foldr_max (List.mem_map_of_mem (mem_flatten_of_mem_getD hk))

theorem layBatch_ne_nil {T : Type} {pub : SinglePublic} {b : ℕ} {w : ℕ → ℕ}
    {rows : ℕ → ℕ → Array T} (h : (pubLogDegrees pub).getD b [] ≠ []) :
    layBatch pub b w rows ≠ [] := by
  intro he
  apply h
  simpa [layBatch] using he

theorem maxLogHeight_layBatch_le {T : Type} (pub : SinglePublic) (b : ℕ) (w : ℕ → ℕ)
    (rows : ℕ → ℕ → Array T) :
    Merkle.maxLogHeight (dimsOf (layBatch pub b w rows)).toList ≤ pubLogMaxHeight pub :=
  maxLogHeight_le fun _ hm => logHeight_le_of_mem_layBatch hm

/-- **The input matrices fit the first domain**, when the fixed traces do. -/
theorem inputHeightsOk_algOf (pk : ProvingKey) (W : AlgWidths) (V : AlgValues)
    (hfixed : Merkle.maxLogHeight (dimsOf pk.fixed).toList ≤ pubLogMaxHeight pk.pub) :
    InputHeightsOk pk (algOf pk.pub W V) := by
  intro sr
  rw [logMaxHeight_claimsOfRun]
  exact ⟨maxLogHeight_layBatch_le _ _ _ _, maxLogHeight_layBatch_le _ _ _ _,
    maxLogHeight_layBatch_le _ _ _ _, hfixed⟩

/-- **The round codewords are tall enough for the query indices.** -/
theorem roundHeightsOk_algOf (pk : ProvingKey) (W : AlgWidths) (V : AlgValues) :
    RoundHeightsOk pk (algOf pk.pub W V) := by
  intro sr ch sched betas i _
  rw [logMaxHeight_claimsOfRun, scheduleOfShape_claimsOfRun, maxLogHeight_singleton]
  show pubLogMaxHeight pk.pub ≤ roundLogHeight pk.pub i + cumLogArity (pubSchedule pk.pub) (i + 1)
  unfold roundLogHeight
  omega

/-- **The tree conditions of the STARK part**, when every input batch has a matrix. -/
theorem starkTreesOk_algOf (pk : ProvingKey) (W : AlgWidths) (V : AlgValues)
    (h0 : (pubLogDegrees pk.pub).getD 0 [] ≠ []) (h1 : (pubLogDegrees pk.pub).getD 1 [] ≠ [])
    (h2 : (pubLogDegrees pk.pub).getD 2 [] ≠ []) :
    StarkTreesOk (algOf pk.pub W V) (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)
      (pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) :=
  starkTreesOk_of_heights ⟨layBatch_ne_nil h0, maxLogHeight_layBatch_le _ _ _ _⟩
    (fun _ _ => ⟨layBatch_ne_nil h1, maxLogHeight_layBatch_le _ _ _ _⟩)
    (fun _ _ _ => ⟨layBatch_ne_nil h2, maxLogHeight_layBatch_le _ _ _ _⟩)

/-- **The tree conditions of the folding rounds.** -/
theorem friTreesOk_algOf (pk : ProvingKey) (W : AlgWidths) (V : AlgValues) :
    FriTreesOk (algOf pk.pub W V) (pubLogMaxHeight pk.pub + 1) (2 ^ pubLogMaxHeight pk.pub)
      (pubLogMaxHeight pk.pub) (2 * 2 ^ pubLogMaxHeight pk.pub)
      (2 * 2 ^ pubLogMaxHeight pk.pub) :=
  friTreesOk_of_heights fun _ _ _ i => by
    rw [maxLogHeight_singleton]
    exact Nat.sub_le _ _

end Heights

/-! ## The number of rounds and the tensor schedule -/

section Shape

/-- The sizes of the opened values: the number of rows of every group, and of entries of every
row. -/
def openedSizes (op : Opened) :
    Array (Array ℕ) × Array (Array ℕ) × Array (Array ℕ) × Array (Array ℕ) :=
  (op.quotient.map (·.map Array.size), op.preprocessed.map (·.map Array.size),
    op.stage1.map (·.map Array.size), op.stage2.map (·.map Array.size))

theorem friRounds_algOf (pk : ProvingKey) (W : AlgWidths) (V : AlgValues) (st : StarkRun) :
    friRounds pk (algOf pk.pub W V) st = (pubSchedule pk.pub).length := by
  unfold friRounds friClaims
  rw [scheduleOfShape_claimsOfRun]

/-- The claim shape is the same at every run, when the opened values have fixed sizes. -/
theorem claimShape_friClaims_algOf (pk : ProvingKey) (W : AlgWidths) (V : AlgValues)
    (hop : ∀ ch ch', openedSizes (V.opened ch) = openedSizes (V.opened ch')) (st : StarkRun) :
    claimShape (friClaims pk (algOf pk.pub W V) st) =
      claimShape (friClaims pk (algOf pk.pub W V) refRun) := by
  have h := hop st.ch refRun.ch
  exact claimShape_openingClaimsZk pk.pub.sys _ _ _ _ rfl rfl (congrArg (·.2.2.1) h)
    (congrArg (·.2.2.2) h) (congrArg (·.1) h) (congrArg (·.2.1) h)

/-- The size of the tensor schedule of the claims at the reference run. -/
def tensorSizeOf (pk : ProvingKey) (W : AlgWidths) (V : AlgValues) : ℕ :=
  tensorNumChallenges (maxWidth (claimShape (friClaims pk (algOf pk.pub W V) refRun))) +
    tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
      (claimShape (friClaims pk (algOf pk.pub W V) refRun)))

/-- **The number of rounds and the size of the tensor schedule are fixed**, when the opened values
have fixed sizes: the condition `hshape` of `friPhaseFresh_of'`. -/
theorem hshape_algOf (pk : ProvingKey) (W : AlgWidths) (V : AlgValues)
    (hop : ∀ ch ch', openedSizes (V.opened ch) = openedSizes (V.opened ch')) :
    ∀ st : StarkRun, friRounds pk (algOf pk.pub W V) st ≤ (pubSchedule pk.pub).length ∧
      tensorNumChallenges (maxWidth (claimShape (friClaims pk (algOf pk.pub W V) st))) +
        tensorNumChallenges (maxOpeningsPerHeight pk.pub.sys.fri.logBlowup
          (claimShape (friClaims pk (algOf pk.pub W V) st))) ≤ tensorSizeOf pk W V := by
  intro st
  refine ⟨(friRounds_algOf pk W V st).le, le_of_eq ?_⟩
  rw [claimShape_friClaims_algOf pk W V hop st]
  rfl

end Shape

end Cryptix.CertiFRI.Zk.WholeProof
