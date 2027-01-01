import CryptixProofs.CertiAkita.QuadSuccessorBound

/-!
# Opening the two compressed images with carried digits

There is no canonical-digit condition on an opening. Both row
equations recompose the caller's actual bit planes, including for
the second matrix on the same setup prefix.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)

variable {w d n m : ℕ}

def decodeBits (shape : n*d = 128*m) (x : Columns d n) (j : Fin m) : K :=
  ∑ i : Fin 128, (2 : K)^i.val *
    scalar (x (QuadCompress.position shape (i,j)).1 (QuadCompress.position shape (i,j)).2)

namespace Path

structure Equations (r : Path w) (s : Array F) (out : Row) : Prop where
  first : ∀ j : Fin 256, decodeBits (by decide) r.first j =
    scalar (Poly.action (QuadMatrixCommit.matrix s 256 w) r.main 0 j)
  second : ∀ j : Fin 32, decodeBits (by decide) r.second j =
    scalar (Poly.action (QuadCompress.matrix s 32 1024) r.first 0 j)
  payload : ∀ j : Fin 16, Poly.action (QuadCompress.matrix s 16 256) r.second 0 j = out.get j

def canonical (s v : Array F) (w : ℕ) : Path w :=
  let raw := QuadMatrixCommit.row s v 256 w 0
  { main := QuadMatrixCommit.digits v 256 w 0
    first := QuadCompress.digits 32 1024 raw
    second := QuadCompress.digits 16 256 (QuadCompress.first s raw) }

theorem canonical_ranged (s v : Array F) (w : ℕ) : (canonical s v w).Ranged := by
  constructor
  · exact fun j k => (balanced_iff _).mpr (QuadMatrixCommit.digits_bound v 0 j k)
  · exact fun j k => (negativeBit_iff _).mpr (QuadCompress.digits_mem _ j k)
  · exact fun j k => (negativeBit_iff _).mpr (QuadCompress.digits_mem _ j k)

theorem canonical_eqns (s v : Array F) (w : ℕ) :
    (canonical s v w).Equations s (QuadCompress.compress s (QuadMatrixCommit.row s v 256 w 0)) := by
  simp only [canonical]
  constructor
  · intro j
    rw [← QuadMatrixCommit.row_eq (w:=w) s v 0 j]
    exact QuadCompress.digits_recompose (by decide : 1024*32 = 128*256) _ j
  · intro j
    let raw := QuadMatrixCommit.row s v 256 w 0
    rw [← QuadCompress.row_action s 1024 raw j]
    exact QuadCompress.digits_recompose (by decide : 256*16 = 128*32) _ j
  · intro j
    exact (QuadCompress.row_action s 256 (QuadCompress.first s
      (QuadMatrixCommit.row s v 256 w 0)) j).symm

end Path
end Cryptix.CertiAkita.QuadSuccessor
