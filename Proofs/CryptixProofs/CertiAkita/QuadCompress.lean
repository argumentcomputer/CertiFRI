import CryptixProofs.CertiAkita.QuadCompressRows
import CryptixProofs.CertiAkita.QuadMatrixCommitBinding

/-!
# Equal compressed images and the two individual rows

The alternatives below locate a differing negative bit at a row with
equal images. They concern the concrete rows computed on one setup.
They give no probability bound for such an equality.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadCompress

open QuadField (F)
open QuadProduct (encodeRow)
open QuadMatrixCommit (outer images padded)

variable {setup : Array F} {m d n : ℕ}

def Disagreement (setup : Array F) (d n : ℕ) {m : ℕ} [NeZero m]
    (x y : Vector F m) : Prop :=
  (∃ (j : Fin n) (k : Fin d), digits d n x j k ≠ digits d n y j k) ∧
    Poly.action (matrix setup d n) (digits d n x) 0 =
    Poly.action (matrix setup d n) (digits d n y) 0

theorem row_disagreement [NeZero m] {x y : Vector F m}
    (shape : n*d = 128*m) (ne : x ≠ y) (same : row setup d n x = row setup d n y) :
    Disagreement setup d n x y := by
  constructor
  · by_contra no
    apply ne
    apply digits_injective shape
    funext j k
    exact Classical.byContradiction fun diff => no ⟨j,k,diff⟩
  · funext k
    rw [← row_action,← row_action,same]

def Collision (setup : Array F) (x y : Vector F 256) : Prop :=
  Disagreement setup 32 1024 x y ∨
    Disagreement setup 16 256 (first setup x) (first setup y)

variable {x y : Vector F 256}

attribute [local irreducible] row Poly.action digits

theorem binding (ne : x ≠ y) (same : compress setup x = compress setup y) :
    Collision setup x y := by
  by_cases eq : first setup x = first setup y
  · exact .inl (row_disagreement (by decide) ne eq)
  · exact .inr (row_disagreement (by decide) eq same)

theorem identical_or_collision (same : compress setup x = compress setup y) :
    x = y ∨ Collision setup x y := by
  by_cases eq : x = y
  · exact .inl eq
  · exact .inr (binding eq same)

theorem binding_bytes (ne : x ≠ y)
    (same : encodeRow (compress setup x) = encodeRow (compress setup y)) :
    Collision setup x y :=
  binding ne (QuadMatrixCommit.encodeRow_injective same)

/-- Compose the alternatives through the preceding two commitment stages. -/
theorem commitment_binding_bytes {cells other : Array F}
    (ne : padded cells (n*m*1024) ≠ padded other (n*m*1024))
    (same : encodeRow (compress setup (outer setup (images setup cells m n) n)) =
      encodeRow (compress setup (outer setup (images setup other m n) n))) :
    QuadMatrixCommit.Collision setup cells other m n ∨
    Collision setup (outer setup (images setup cells m n) n)
      (outer setup (images setup other m n) n) := by
  by_cases h : outer setup (images setup cells m n) n = outer setup (images setup other m n) n
  · exact .inl (QuadMatrixCommit.binding ne h)
  · exact .inr (binding_bytes h same)

end Cryptix.CertiAkita.QuadCompress
