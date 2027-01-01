import CryptixProofs.CertiAkita.DirectPairReport

/-!
# Bounded rows in a single setup array

Every row here consists of the two concrete column families and
the shared matrix used on them. The matrix coefficient reads are
successful array lookups, including for the binary compression rows.
The predecessor and the partial-image path may use different row
lengths while reading the same setup prefix.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F K L)
open Reduction (Header)
open DigitCheck (shape Ranged)
open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadProduct (encodeRow encodeRow_size)
open QuadSuccessor (Columns RowConflict)
open Fold

open QuadSuccessor (balanced_iff negativeBit_iff main_difference bit_difference)
open QuadMatrixCommit (matrix digits row_eq)

def SharedRow (s : Array F) {d n : ℕ} (left right : Columns d n) (radius : ℕ) : Prop :=
  let M := Poly.setupMatrix (fun i => s.getD i 0) d 1 n
  (∀ (j : Fin n) (k : Fin d), s[j.val*d+k.val]? = some (M 0 j k)) ∧
    RowConflict M left right radius

private theorem shared {s : Array F} {d n radius : ℕ} {u v : Columns d n}
    (room : n*d ≤ s.size)
    (hit : RowConflict (Poly.setupMatrix (fun i => s.getD i 0) d 1 n) u v radius) :
    SharedRow s u v radius :=
  ⟨QuadCompress.matrix_read room,hit⟩

private theorem main_shared {s : Array F} {d w radius : ℕ} {u v : Columns d (8*w)}
    (room : 8*w*d ≤ s.size) (hit : RowConflict (matrix s d w) u v radius) :
    SharedRow s u v radius := by
  rw [QuadMatrixCommit.matrix_eq] at hit
  exact shared room hit

theorem shared_digits {s x y : Array F} {d w start : ℕ} (room : 8*w*d ≤ s.size)
    (ne : digits x d w start ≠ digits y d w start)
    (eq : QuadMatrixCommit.row s x d w start = QuadMatrixCommit.row s y d w start) :
    SharedRow s (digits x d w start) (digits y d w start) 65535 := by
  refine main_shared room ⟨ne,?_,main_difference ?_ ?_⟩
  · funext k
    rw [← row_eq,← row_eq,eq]
  · exact fun j k => (balanced_iff _).mpr (QuadMatrixCommit.digits_bound x start j k)
  · exact fun j k => (balanced_iff _).mpr (QuadMatrixCommit.digits_bound y start j k)

theorem shared_bits {s : Array F} {d n m : ℕ} [NeZero m] {x y : Vector F m}
    (room : n*d ≤ s.size) (hit : QuadCompress.Disagreement s d n x y) :
    SharedRow s (QuadCompress.digits d n x) (QuadCompress.digits d n y) 1 := by
  obtain ⟨⟨j,k,ne⟩,eq⟩ := hit
  refine shared room ⟨fun h => ne (congrFun (congrFun h j) k),eq,bit_difference ?_ ?_⟩
  · exact fun i t => (negativeBit_iff _).mpr (QuadCompress.digits_mem x i t)
  · exact fun i t => (negativeBit_iff _).mpr (QuadCompress.digits_mem y i t)

def PathRows (s : Array F) {w : ℕ} (u v : QuadSuccessor.Path w) (radius : ℕ) :=
  SharedRow s u.main v.main radius ∨ SharedRow s u.first v.first 1 ∨
    SharedRow s u.second v.second 1

theorem shared_paths {s : Array F} {w radius : ℕ} {u v : QuadSuccessor.Path w}
    (main : 8*w*256 ≤ s.size) (bits : 32768 ≤ s.size)
    (hit : RowConflict (matrix s 256 w) u.main v.main radius ∨
      RowConflict (QuadCompress.matrix s 32 1024) u.first v.first 1 ∨
      RowConflict (QuadCompress.matrix s 16 256) u.second v.second 1) :
    PathRows s u v radius := by
  rcases hit with first|second|third
  · exact .inl (main_shared main first)
  · exact .inr (.inl (shared bits second))
  · exact .inr (.inr (shared ((by decide : 256*16 ≤ 32768).trans bits) third))

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
