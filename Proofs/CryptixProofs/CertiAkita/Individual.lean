import CryptixProofs.CertiAkita.Assemble
import CryptixProofs.CertiAkita.TapeBound

/-!
# Quantum extraction with individual transcript queries

Each call receives one public verifier tape and returns one classical
label for a proof. The verifier checks that proof against the fixed
statement. All calls use the same quantum workspace. No call returns a
witness table or a subtree. The probability of incompatible histories
is charged explicitly, including failure of the canonical-digit tests.

The tape order is public. The acceptance terms are for these particular
probes, not independent runs with fresh uniform Fiat–Shamir challenges.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.Transcript

open FoldExtract
open scoped Classical

variable {q n : ℕ} [NeZero q] {S A : Type} [Fintype S] [Fintype A]
  (p : Params q) (seed : Challenge p) (st : Statement q)
  (order : Fin (n+1) ≃ Slot p) (decode : A → Proof q)
  (U : Strategy S (Coins q) A) (x : State S)

/-- All current and future coins may be known to the response circuit.
The extractor calls it with one fixed tape and then applies its inverse. -/
def queries (i : Fin (n+1)) : Coins q := tape p seed (order i)

def check (d : Coins q) (a : A) : Prop :=
  (decode a).opening = st.op ∧ p.verify st.cm st.r st.v d (decode a) = true

/-- Decode exactly the measured labels, in the declared order. -/
def histories (a : Fin (n+1) → A) : Slot p → Proof q :=
  fun s => decode (a (order.symm s))

variable (half third : Fin q)

/-- The measured history has a valid weak opening and the decoded grid
evaluates to the original claimed scalar. -/
def recovered (a : Fin (n+1) → A) : Prop :=
  extracted p seed st (histories p order decode a) half

def issue (a : Fin (n+1) → A) : Prop :=
  obstruction p st (histories p order decode a) half

def recoveredMass := U.event (check p st decode) (queries p seed order) x
  (recovered p seed st order decode half)

def issueMass := U.event (check p st decode) (queries p seed order) x
  (issue p st order decode half)

def probeBase := U.tapeBase (check p st decode) (queries p seed order) x

def recordingCost := ∑ k ∈ Finset.range n,
  U.tapeGap (check p st decode) (queries p seed order) x k

theorem covers (hq : 2 < q) (hhalf : half + half = 1) (hthird : third + third + third = 1) :
    U.mass (check p st decode) (queries p seed order) x ≤
      recoveredMass p seed st order decode U x half + issueMass p seed st order decode U x half := by
  apply Strategy.event_split_le
  intro a ok
  apply assemble p seed st _ half third hq hhalf hthird
  intro s
  have h := ok (order.symm s)
  rw [queries, Equiv.apply_symm_apply] at h
  exact h

/-- The additive inequality for individual calls to the interactive
verifier. Neither consistency of transcripts nor a measurement
indistinguishability theorem is assumed. -/
theorem extraction (hx : ‖x‖ ^ 2 = 1) (hq : 2 < q) (hhalf : half + half = 1)
    (hthird : third + third + third = 1) :
    probeBase p seed st order decode U x - recordingCost p seed st order decode U x -
      issueMass p seed st order decode U x half ≤
      recoveredMass p seed st order decode U x half := by
  rw [sub_le_iff_le_add]
  refine le_trans ?_ (covers p seed st order decode U x half third hq hhalf hthird)
  exact sub_le_iff_le_add.mpr (U.tape_hybrid _ _ _ hx)

/-- The alternative, unconditional counting bound, useful when few
distinct labels can be accepted for any given tape. -/
theorem extraction_count [Nonempty A] (hx : ‖x‖ ^ 2 = 1)
    (hq : 2 < q) (hhalf : half + half = 1) (hthird : third + third + third = 1) :
    probeBase p seed st order decode U x / (Fintype.card A : ℝ)^n -
      issueMass p seed st order decode U x half ≤
      recoveredMass p seed st order decode U x half := by
  rw [sub_le_iff_le_add]
  exact (U.tape_count _ _ _ hx).trans
    (covers p seed st order decode U x half third hq hhalf hthird)

end Cryptix.CertiAkita.Quantum.Transcript
