import CryptixProofs.CertiAkita.OracleReplayTagged
import Cryptix.CertiAkita.TerminalExtract

/-!
# A fixed comparison table for each tagged image vector

The terminal opening relation already determines the zero suffix of the
recovered table. Two different certified tables for one image vector
must therefore differ at a live block. Both blocks obey the original
scaled size bounds and authenticate to that very row. No uniqueness
property of a sampled setup is assumed or established here.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

variable {q : ℕ} [NeZero q] (p : Params q) (I : Rows p)

/-- A weak opening under the fixed setup and cap, with exactly these images.
The terminal point, partials and claimed evaluation may vary. -/
def certified (w : ℕ → Fin q) : Prop :=
  ∃ (st : TerminalExtract.Statement q) (o : TerminalExtract.Opening st),
    st.setup = p.setup ∧ st.cap = p.cap ∧ st.r.blocks.length = p.tail ∧
    rows p st.images = I ∧ TerminalExtract.WeakOpening st o ∧ o.table = w

def ambiguous : Prop := ∃ u v, certified p I u ∧ certified p I v ∧ u ≠ v

open scoped Classical in
/-- A mathematical choice depending only on the pinned parameters and images. -/
noncomputable def chosen : ℕ → Fin q :=
  if h : ∃ w, certified p I w then Classical.choose h else 0

theorem chosen_eq {w : ℕ → Fin q} (cert : certified p I w) (hu : ¬ambiguous p I) :
    chosen p I = w := by
  have h : ∃ u, certified p I u := ⟨w, cert⟩
  rw [chosen, dite_eq_left h]
  by_contra diff
  exact hu ⟨_, w, Classical.choose_spec h, cert, diff⟩

/-- The two ring elements at a terminal block, in the table's original order. -/
def terminalBlock (w : ℕ → Fin q) (i : ℕ) : TerminalExtract.Response q :=
  (R.pair w (2*i), R.pair w (2*i+1))

/-- Keep the sign and both bounds together for each certified block. -/
def scaled (b : TerminalExtract.Response q) : Prop :=
  ∃ s : FoldExtract.Sign, let d := FoldExtract.Sign.delta q s
    (∃ inv : R q, inv * d = ⟨1,0⟩) ∧
    Terminal.magnitude d.re + Terminal.magnitude d.im ≤ 2 ∧
    FoldExtract.Small (2*p.cap) (d * b.1) ∧ FoldExtract.Small (2*p.cap) (d * b.2)

theorem certified_block {w : ℕ → Fin q} (cert : certified p I w) (i : Fin (2^p.tail)) :
    let b := terminalBlock w i.val
    pair (Terminal.image p.setup b.1 b.2) = I i ∧ scaled p b := by
  obtain ⟨st, o, setup, cap, len, images, weak, rfl⟩ := cert
  dsimp only [terminalBlock]
  constructor
  · have row := congrFun images i
    rw [← weak.1, setup, len] at row
    simpa [rows, Terminal.images, List.getElem?_range i.isLt] using row
  · let j : Fin st.params.count := ⟨i.val, by
      change i.val < 2^st.r.blocks.length
      rw [len]
      exact i.isLt⟩
    have ⟨hx, hy⟩ := TerminalExtract.table_block o j
    have bound := weak.2.2.2 j
    unfold TerminalExtract.BlockBound at bound
    rw [cap] at bound
    change scaled p (R.pair o.table (2*j.val), R.pair o.table (2*j.val+1))
    rw [hx, hy, Prod.mk.eta]
    exact ⟨o.signs j, bound⟩

/-- All coefficients beyond the final block are fixed, including those
that the verifier's image vector cannot address. -/
theorem certified_padding {w : ℕ → Fin q} (cert : certified p I w) (k : ℕ)
    (hk : 2^p.tail ≤ k / 2 / 2) : w k = 0 := by
  obtain ⟨st, o, _, _, len, _, _, rfl⟩ := cert
  have off : ¬ k / 2 / 2 < st.params.count := by
    change ¬ k / 2 / 2 < 2^st.r.blocks.length
    rw [len]
    exact not_lt.mpr hk
  let x := if k / 2 % 2 = 0 then FoldExtract.extend (fun i => (o.source i).1) (k / 2 / 2)
    else FoldExtract.extend (fun i => (o.source i).2) (k / 2 / 2)
  change (if k % 2 = 0 then x.re else x.im) = 0
  have hx : x = 0 := by simp [x, FoldExtract.extend, off]
  simp [hx]

private theorem differ {u v : ℕ → Fin q} (hu : certified p I u) (hv : certified p I v)
    (hne : u ≠ v) : ∃ i : Fin (2^p.tail), terminalBlock u i.val ≠ terminalBlock v i.val := by
  by_contra! same
  apply hne
  funext k
  by_cases hk : k / 2 / 2 < 2^p.tail
  · let i : Fin (2^p.tail) := ⟨k / 2 / 2, hk⟩
    have h := same i
    have e : R.pair u (k / 2) = R.pair v (k / 2) := by
      rcases show k / 2 = 2*i.val ∨ k / 2 = 2*i.val+1 by dsimp [i]; omega with he | he
      · rw [he]
        exact congrArg Prod.fst h
      · rw [he]
        exact congrArg Prod.snd h
    rcases show k = 2*(k/2) ∨ k = 2*(k/2)+1 by omega with he | he
    · rw [he]
      exact congrArg R.re e
    · rw [he]
      exact congrArg R.im e
  · rw [certified_padding p I hu k (le_of_not_gt hk), certified_padding p I hv k (le_of_not_gt hk)]

/-- Ambiguity requires distinct scaled blocks at the same live index
with exactly the same terminal image. -/
theorem ambiguous_blocks (h : ambiguous p I) :
    ∃ (i : Fin (2^p.tail)) (b c : TerminalExtract.Response q),
      b ≠ c ∧ Terminal.image p.setup b.1 b.2 = Terminal.image p.setup c.1 c.2 ∧
      pair (Terminal.image p.setup b.1 b.2) = I i ∧ scaled p b ∧ scaled p c := by
  obtain ⟨u, v, hu, hv, hne⟩ := h
  obtain ⟨i, diff⟩ := differ p I hu hv hne
  have ⟨h₁, small₁⟩ := certified_block p I hu i
  have ⟨h₂, small₂⟩ := certified_block p I hv i
  have he := h₁.trans h₂.symm
  exact ⟨i, _, _, diff, R.ext (congrArg Prod.fst he) (congrArg Prod.snd he), h₁, small₁, small₂⟩

end Cryptix.CertiAkita.OracleReplay.Tagged
