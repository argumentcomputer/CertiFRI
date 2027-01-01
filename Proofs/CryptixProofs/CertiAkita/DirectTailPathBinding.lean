import CryptixProofs.CertiAkita.DirectTailPathCompare
import CryptixProofs.CertiAkita.DirectTailPathTotal
import CryptixProofs.CertiAkita.DirectTailScalarCommit

/-!
# Binding the loaded predecessor and opening paths

The canonical predecessor uses the actual live images and balanced
radix-16 planes. Its main bound is eight and its binary bound is one.
The two independently observed opening paths are compared using the
sum of their coefficient bounds. Only the setup size and path
equations enter the comparisons, along with those explicit bounds.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Rows

open QuadField (F scalar)
open QuadSuccessor (Path Columns Each negativeBit negativeBit_iff)
open QuadSuccessor.Radix16 (path planes planes_small small_bound)
open Product.Fold (wantPath)

theorem path_equations (a : Profile) (s u : Array F) (cm op : Image) :
    ((∀ j, pathSide a s u (.inl j) = wantPath cm j) ∧
      ∀ j, pathSide a s u (.inr (.inl j)) = wantPath op j) ↔
      (pathF a u).Equations s cm ∧ (pathH a u).Equations s op := by
  simp only [pathSide,Sum.elim_inl,Sum.elim_inr]
  exact and_congr (pathValue_iff s (pathF a u) cm) (pathValue_iff s (pathH a u) op)

def honestF (a : Profile) (s v : Array F) :=
  path s (liveImages a s v) (blocks a)

def FConflict (a : Profile) (s v u : Array F) (radius : ℕ) :=
  PathDisagreement s (pathF a u) (honestF a s v) (radius+8) (radius+1)

def HConflict (a : Profile) (s u u' : Array F) (left right : ℕ) :=
  PathDisagreement s (pathH a u) (pathH a u') (left+right) (left+right)

theorem path_capacity (a : Profile) :
    8*(16*blocks a)*256 ≤ a.capacity ∧
    8*(2*blocks a)*256 ≤ a.capacity ∧ 32768 ≤ a.capacity := by
  cases a <;> decide +kernel

private theorem binary_height {d n : ℕ} {x : Columns d n} (r : Each negativeBit x) :
    ColumnBound x 1 := by
  intro i j
  rcases (negativeBit_iff _).mp (r i j) with eq|eq <;> rw [eq] <;> decide +kernel

theorem honestF_bound (a : Profile) (s v : Array F) :
    PathBound (honestF a s v) 8 1 := by
  have hr := QuadSuccessor.Radix16.path_ranged s (liveImages a s v) (blocks a)
  refine ⟨?_,binary_height hr.first,binary_height hr.second⟩
  intro i j
  have h := small_bound (planes_small (liveImages a s v) (blocks a) i j)
  change (scalar (planes (liveImages a s v) (blocks a) i j)).valMinAbs.natAbs ≤ 8
  omega

theorem honestF_equations (a : Profile) (s v : Array F) :
    (honestF a s v).Equations s (liveCommit a s v) :=
  QuadSuccessor.Radix16.path_equations s (liveImages a s v) (blocks a)

theorem pathF_compare (a : Profile) (s v u : Array F) {radius : ℕ}
    (setup : s.size = a.capacity) (small : ∀ i, Sum.magnitude u i ≤ radius)
    (eq : (pathF a u).Equations s (liveCommit a s v)) :
    pathF a u = honestF a s v ∨ FConflict a s v u radius := by
  obtain ⟨room,_,bits⟩ := path_capacity a
  exact path_compare (room.trans_eq setup.symm) (bits.trans_eq setup.symm)
    (loaded_bound a u (16*blocks a) (1024+16*blocks a) 0 65536 small)
    (honestF_bound a s v) eq (honestF_equations a s v)

theorem pathH_compare (a : Profile) (s u u' : Array F) (op : Image) {left right : ℕ}
    (setup : s.size = a.capacity) (small : ∀ i, Sum.magnitude u i ≤ left)
    (small' : ∀ i, Sum.magnitude u' i ≤ right)
    (eq : (pathH a u).Equations s op) (eq' : (pathH a u').Equations s op) :
    pathH a u = pathH a u' ∨ HConflict a s u u' left right := by
  obtain ⟨_,room,bits⟩ := path_capacity a
  exact path_compare (room.trans_eq setup.symm) (bits.trans_eq setup.symm)
    (loaded_bound a u (2*blocks a) 1024 32768 69632 small)
    (loaded_bound a u' (2*blocks a) 1024 32768 69632 small') eq eq'

end Cryptix.CertiAkita.Direct.Tail.Rows
