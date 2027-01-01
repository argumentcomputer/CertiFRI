import CryptixProofs.CertiAkita.DirectTailPathValue
import CryptixProofs.CertiAkita.DirectPairReportRows

/-!
# Comparing paths under coefficient bounds

Equality of the public payloads propagates from the last binary
matrix backwards. At the first unequal input encountered, both
matrix images are equal and the centered coefficient differences
are bounded by the sum of the two input bounds. This argument
does not require a digit alphabet for either input.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (F scalar)
open QuadSuccessor (Columns Path decodeBits load)
open Product.Physical.Pair (SharedRow)

def ColumnBound {d n : ℕ} (x : Columns d n) (r : ℕ) :=
  ∀ i j, (scalar (x i j)).valMinAbs.natAbs ≤ r

structure PathBound {w : ℕ} (x : Path w) (mainBound bitBound : ℕ) : Prop where
  main : ColumnBound x.main mainBound
  first : ColumnBound x.first bitBound
  second : ColumnBound x.second bitBound

def PathDisagreement {w : ℕ} (s : Array F) (x y : Path w) (mainBound bitBound : ℕ) :=
  SharedRow s x.main y.main mainBound ∨
    SharedRow s x.first y.first bitBound ∨ SharedRow s x.second y.second bitBound

theorem load_bound {d n : ℕ} (u : Array F) (start : ℕ) {r : ℕ}
    (small : ∀ i, Sum.magnitude u i ≤ r) : ColumnBound (load u start : Columns d n) r :=
  fun i j => small (start+i.val*d+j.val)

theorem loaded_bound (a : Profile) (u : Array F) (w start first second : ℕ) {r : ℕ}
    (small : ∀ i, Sum.magnitude u i ≤ r) :
    PathBound (loadedPath a u w start first second) r r :=
  ⟨load_bound u (start*256) small,load_bound u (offset a+first) small,
    load_bound u (offset a+second) small⟩

theorem shared_difference {d n left right : ℕ} {x y : Columns d n} {s : Array F}
    (room : n*d ≤ s.size) (small : ColumnBound x left) (small' : ColumnBound y right)
    (diff : x ≠ y) (same : Poly.action (QuadCompress.matrix s d n) x 0 =
      Poly.action (QuadCompress.matrix s d n) y 0) :
    SharedRow s x y (left+right) := by
  refine ⟨QuadCompress.matrix_read room,diff,same,?_⟩
  intro i j
  rw [sub_eq_add_neg]
  refine (ZMod.natAbs_valMinAbs_add_le ..).trans ?_
  refine (Int.natAbs_add_le ..).trans ?_
  rw [ZMod.natAbs_valMinAbs_neg]
  exact Nat.add_le_add (small i j) (small' i j)

theorem path_compare {w m n b c : ℕ} {s : Array F} {out : Image} {x y : Path w}
    (room : 8*w*256 ≤ s.size) (bits : 32768 ≤ s.size)
    (small : PathBound x m b) (small' : PathBound y n c)
    (ex : x.Equations s out) (ey : y.Equations s out) :
    x = y ∨ PathDisagreement s x y (m+n) (b+c) := by
  by_cases last : x.second = y.second
  · by_cases mid : x.first = y.first
    · by_cases main : x.main = y.main
      · left
        cases x
        cases y
        dsimp only at main mid last
        cases main
        cases mid
        cases last
        rfl
      · right
        refine .inl (shared_difference room small.main small'.main main ?_)
        unfold QuadCompress.matrix
        rw [← QuadMatrixCommit.matrix_eq]
        funext i
        apply QuadField.scalar_injective
        rw [← ex.first,← ey.first,mid]
    · right
      refine .inr (.inl (shared_difference bits small.first small'.first mid ?_))
      funext i
      apply QuadField.scalar_injective
      rw [← ex.second,← ey.second,last]
  · right
    refine .inr (.inr (shared_difference (by omega) small.second small'.second last ?_))
    funext i
    exact (ex.payload i).trans (ey.payload i).symm

end Cryptix.CertiAkita.Direct.Tail.Rows
