import Cryptix.CertiAkita.DirectTailBase
import CryptixProofs.CertiAkita.QuadCompressRows
import CryptixProofs.CertiAkita.QuadMatrixCommitShape

/-!
# Commitment to the signed packed-tail successor

The first action reads 256 unexpanded polynomials of degree below
256 in each padded block. Its 32 or 64 images are inputs to the
eight-digit radix-65536 matrix row. The ordinary pair of negative
binary compression rows returns the final 16-coefficient image.
All four matrix actions reuse the same public setup prefix.
-/

namespace Cryptix.CertiAkita.Direct.Tail

open QuadField (p F)

def commitRows (a : Profile) := a.width / 16

def commitBlock (u : Array F) (b : ℕ) : Fin 256 → Poly p 256 :=
  fun i k => u.getD ((b*256+i.val)*256+k.val) 0

def commitImages (a : Profile) (s u : Array F) : Array F :=
  (Vector.ofFn fun b : Fin (commitRows a) =>
    Poly.Packed.row (QuadCompress.matrix s 256 256 0) (commitBlock u b.val)).flatten.toArray

def commitRow (a : Profile) (s u : Array F) : Vector F 256 :=
  QuadMatrixCommit.row s (commitImages a s u) 256 (commitRows a) 0

def commit (a : Profile) (s u : Array F) : Image :=
  QuadCompress.compress s (commitRow a s u)

theorem commit_shape (a : Profile) :
    (commitRows a = 32 ∨ commitRows a = 64) ∧
    commitRows a * 256 * 256 = 2^Tail.variables a ∧
    active a ≤ 2^Tail.variables a ∧
    65536 ≤ 8*commitRows a*256 ∧ 8*commitRows a*256 ≤ a.capacity := by
  cases a <;> decide +kernel

theorem commit_grid (a : Profile) (b : Fin (commitRows a)) (i k : Fin 256) :
    (b.val*256+i.val)*256+k.val < 2^Tail.variables a := by
  rw [← (commit_shape a).2.1]
  omega

theorem commitBlock_padding (a : Profile) (u : Array F) (size : u.size = active a)
    (b : ℕ) (i k : Fin 256) (past : active a ≤ (b*256+i.val)*256+k.val) :
    commitBlock u b i k = 0 := by
  rw [commitBlock,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),Option.getD_none]

theorem commitImages_size (a : Profile) (s u : Array F) :
    (commitImages a s u).size = commitRows a * 256 := Vector.size_toArray _

theorem commitImages_at (a : Profile) (s u : Array F) (b : Fin (commitRows a)) (k : Fin 256) :
    (commitImages a s u).getD (b.val*256+k.val) 0 =
      Poly.action (QuadCompress.matrix s 256 256) (commitBlock u b.val) 0 k := by
  have live : b.val*256+k.val < (commitImages a s u).size := by rw [commitImages_size];omega
  rw [← Array.getElem_eq_getD (h:=live)]
  simp only [commitImages,Vector.getElem_toArray,Vector.getElem_flatten,Vector.getElem_ofFn,
    show (b.val*256+k.val)/256 = b.val by omega,show (b.val*256+k.val)%256 = k.val by omega]
  exact Poly.Packed.row_correct _ _ 0 k

theorem commitRow_at (a : Profile) (s u : Array F) (k : Fin 256) :
    (commitRow a s u)[k.val] =
      Poly.action (QuadMatrixCommit.matrix s 256 (commitRows a))
        (QuadMatrixCommit.digits (commitImages a s u) 256 (commitRows a) 0) 0 k :=
  QuadMatrixCommit.row_eq _ _ _ k

theorem commit_digit (a : Profile) (s u : Array F) (b : Fin (commitRows a))
    (d : Fin 8) (k : Fin 256) :
    QuadMatrixCommit.digits (commitImages a s u) 256 (commitRows a) 0
      (QuadMatrixCommit.slot b d) k =
    QuadMatrixCommit.digit
      (Poly.action (QuadCompress.matrix s 256 256) (commitBlock u b.val) 0 k) d.val := by
  rw [QuadMatrixCommit.digits_eq,Nat.zero_add,commitImages_at]

theorem commit_congr (a : Profile) (s u v : Array F)
    (same : ∀ i, i < 2^Tail.variables a → u.getD i 0 = v.getD i 0) :
    commit a s u = commit a s v := by
  have eq (b : Fin (commitRows a)) : commitBlock u b.val = commitBlock v b.val :=
    funext fun i => funext fun k => same _ (commit_grid a b i k)
  simp only [commit,commitRow,commitImages,eq]

theorem commit_padded (a : Profile) (s u : Array F) {len : ℕ} (fit : u.size ≤ len) :
    commit a s (QuadMatrixCommit.padded u len) = commit a s u :=
  commit_congr a s _ _ fun i _ => QuadMatrixCommit.padded_at fit i

theorem commit_full (a : Profile) (s u : Array F) (size : u.size = active a) :
    commit a s (QuadMatrixCommit.padded u (2^Tail.variables a)) = commit a s u :=
  commit_padded a s u (size.trans_le (commit_shape a).2.2.1)

theorem commit_append_zero (a : Profile) (s u : Array F) (n : ℕ) :
    commit a s (u ++ Array.replicate n 0) = commit a s u := by
  apply commit_congr
  intro i _
  rw [Array.getD_eq_getD_getElem?,Array.getD_eq_getD_getElem?]
  by_cases live : i < u.size
  · rw [Array.getElem?_append_left live]
  · have past := Nat.le_of_not_gt live
    rw [Array.getElem?_append_right past,Array.getElem?_eq_none past]
    by_cases inside : i-u.size < (Array.replicate n (0 : F)).size
    · rw [Array.getElem?_eq_getElem inside,Array.getElem_replicate]
      rfl
    · rw [Array.getElem?_eq_none (Nat.le_of_not_gt inside)]

theorem commit_prefix (a : Profile) (s t u : Array F)
    (same : ∀ i, i < 8*commitRows a*256 → s.getD i 0 = t.getD i 0) :
    commit a s u = commit a t u := by
  have room := (commit_shape a).2.2.2.1
  have inner : QuadCompress.matrix s 256 256 = QuadCompress.matrix t 256 256 := by
    unfold QuadCompress.matrix
    apply Poly.setup_prefix
    intro i hi
    exact same i (hi.trans_le room)
  have outer : QuadMatrixCommit.matrix s 256 (commitRows a) =
      QuadMatrixCommit.matrix t 256 (commitRows a) := by
    rw [QuadMatrixCommit.matrix_eq,QuadMatrixCommit.matrix_eq]
    apply Poly.setup_prefix
    intro i hi
    rw [Nat.one_mul] at hi
    exact same i hi
  have eq : commitRow a s u = commitRow a t u := by
    simp only [commitRow,QuadMatrixCommit.row,commitImages,inner,outer]
  rw [commit,commit,eq]
  exact QuadCompress.compress_prefix _ fun i hi => same i (hi.trans_le (by omega))

end Cryptix.CertiAkita.Direct.Tail
