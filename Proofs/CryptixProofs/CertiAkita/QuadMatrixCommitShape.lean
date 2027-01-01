import CryptixProofs.CertiAkita.QuadMatrixCommitRows

/-!
# Dimension checks and implicit zero extension

The entire active prefix must fit, and the two setup requirements
are simultaneous lower bounds on one array. Supplying an explicit
zero suffix or changing the unused setup suffix preserves the result.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadMatrixCommit

open QuadField (F)

variable {setup cells out : Array F} {m n : ℕ}

def Shape (setup cells : Array F) (m n : ℕ) : Prop :=
  0 < m ∧ 0 < n ∧ 8*m*1024 ≤ setup.size ∧ 8*(4*n)*256 ≤ setup.size ∧
    cells.size ≤ n*m*1024

private theorem accept (P : Prop) [Decidable P] (x y : Array F) :
    (if P then some x else none) = some y ↔ P ∧ x = y := by
  by_cases h : P <;> simp [h]

theorem inner?_iff (setup cells : Array F) (m b : ℕ) (out : Array F) :
    inner? setup cells m b = some out ↔
      (0 < m ∧ 8*m*1024 ≤ setup.size) ∧ (inner setup cells m b).toArray = out :=
  accept _ _ _

theorem outer?_iff (setup imgs : Array F) (n : ℕ) (out : Array F) :
    outer? setup imgs n = some out ↔
      (0 < n ∧ 8*(4*n)*256 ≤ setup.size ∧ imgs.size = n*1024) ∧
      (outer setup imgs n).toArray = out :=
  accept _ _ _

theorem accepted (setup cells : Array F) (m n : ℕ) (out : Array F) :
    commit? setup cells m n = some out ↔ Shape setup cells m n ∧
      (outer setup (images setup cells m n) n).toArray = out := by
  unfold commit? Shape
  exact accept _ _ _

theorem stages (ok : commit? setup cells m n = some out) :
    (∀ b : Fin n, inner? setup cells m b.val = some (inner setup cells m b.val).toArray) ∧
    outer? setup (images setup cells m n) n = some out := by
  obtain ⟨⟨hm,hn,roomA,roomB,_⟩,eq⟩ := (accepted ..).mp ok
  exact ⟨fun _ => (inner?_iff ..).mpr ⟨⟨hm,roomA⟩,rfl⟩,
    (outer?_iff ..).mpr ⟨⟨hn,roomB,images_size ..⟩,eq⟩⟩

def padded (cells : Array F) (len : ℕ) : Array F :=
  Array.ofFn fun i : Fin len => cells.getD i.val 0

theorem padded_size (cells : Array F) (len : ℕ) : (padded cells len).size = len :=
  Array.size_ofFn

theorem padded_at {len : ℕ} (fit : cells.size ≤ len) (i : ℕ) :
    (padded cells len).getD i 0 = cells.getD i 0 := by
  rw [padded,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  split
  · rfl
  · rename_i late
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega)]

theorem images_padded {len : ℕ} (fit : cells.size ≤ len) (setup : Array F) (m n : ℕ) :
    images setup (padded cells len) m n = images setup cells m n := by
  have same (start : ℕ) : digits (padded cells len) 1024 m start = digits cells 1024 m start := by
    funext j k
    rw [digits,digits,padded_at fit]
  simp only [images,inner,row,same]

theorem commit_padded (fit : cells.size ≤ n*m*1024) (setup : Array F) :
    commit? setup (padded cells (n*m*1024)) m n = commit? setup cells m n := by
  have size : (padded cells (n*m*1024)).size ≤ n*m*1024 := (padded_size ..).le
  simp only [commit?,size,fit,images_padded fit]

theorem commit_prefix {other : Array F} (cells : Array F) (m n : ℕ)
    (room : max (8*m*1024) (8*(4*n)*256) ≤ setup.size)
    (room' : max (8*m*1024) (8*(4*n)*256) ≤ other.size)
    (same : ∀ i, i < max (8*m*1024) (8*(4*n)*256) →
      setup.getD i 0 = other.getD i 0) :
    commit? setup cells m n = commit? other cells m n := by
  have a : matrix setup 1024 m = matrix other 1024 m := by
    rw [matrix_eq,matrix_eq]
    apply Poly.setup_prefix
    intro i hi
    rw [Nat.one_mul] at hi
    exact same i (hi.trans_le (le_max_left ..))
  have b : matrix setup 256 (4*n) = matrix other 256 (4*n) := by
    rw [matrix_eq,matrix_eq]
    apply Poly.setup_prefix
    intro i hi
    rw [Nat.one_mul] at hi
    exact same i (hi.trans_le (le_max_right ..))
  obtain ⟨ha,hb⟩ := max_le_iff.mp room
  obtain ⟨ha',hb'⟩ := max_le_iff.mp room'
  simp only [commit?,ha,hb,ha',hb',images,inner,outer,row,a,b]

end Cryptix.CertiAkita.QuadMatrixCommit
