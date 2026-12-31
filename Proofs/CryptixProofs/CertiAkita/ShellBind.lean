import Cryptix.CertiAkita.ShellBindDigits
import CryptixProofs.CertiAkita.ShellRecoverChecked
import CryptixProofs.CertiAkita.MatrixWitnessBounds

/-!
# Integer witnesses and the packed all-row matrix checker

Use the same centered representatives as the pinned matrix relation.
The actual integer difference is preserved before reducing every
coefficient. The checker tests all homogeneous rows and rejects the
zero reduction. This implication requires no computational assumption
on the matrix.
-/

namespace Cryptix.CertiAkita.Fp128.UnitShell.Bind

open OuterAir.Paired.Pinned
open scoped Fin.CommRing

variable {d n r : ℕ}

def Short (bound : ℕ) (w : Witness d n) :=
  ∀ j k, ((w.get j).get k).natAbs ≤ bound

def Relation (A : RingMatrix q d r n) (bound : ℕ) (w : Witness d n) :=
  (∃ j k, (w.get j).get k ≠ 0) ∧ Short bound w ∧
    Recover.read (residues w) ≠ (fun _ _ => 0) ∧
    Poly.action A (Recover.read (residues w)) = fun _ _ => 0

theorem residue_eq (a : ℤ) : residue a = (a : F) := by
  cases a with
  | ofNat a => rfl
  | negSucc a => rw [Int.cast_negSucc]; rfl

theorem residues_at (w : Witness d n) (j : Fin n) (k : Fin d) :
    Recover.read (residues w) j k = ((w.get j).get k : F) := by
  rw [Recover.read,residues,get_ofFn,get_ofFn,residue_eq]

theorem read_zero : Recover.read (zeros d n) = fun _ _ => 0 := by
  funext j k
  rw [Recover.read,zeros,get_ofFn,get_ofFn]

theorem nonzero {w : Witness d n} (h : Recover.read (residues w) ≠ fun _ _ => 0) :
    ∃ j k, (w.get j).get k ≠ 0 := by
  by_contra! all
  apply h
  funext j k
  rw [residues_at,all,Int.cast_zero]

theorem validate_iff (A : RingMatrix q d r n) (bound : ℕ) (w : Witness d n) :
    validate A bound w = true ↔ Relation A bound w := by
  have short :
      (w.all fun col => col.all fun a => decide (a.natAbs ≤ bound)) = true ↔ Short bound w := by
    simp only [Vector.all_eq_true,decide_eq_true_eq,Short,Fin.forall_iff]
    rfl
  have nz : residues w ≠ zeros d n ↔ Recover.read (residues w) ≠ fun _ _ => 0 := by
    rw [←read_zero,Recover.read_injective.ne_iff]
  have homogeneous : Recover.image A (residues w) = zeros d r ↔
      Poly.action A (Recover.read (residues w)) = fun _ _ => 0 := by
    rw [←Recover.read_injective.eq_iff,Recover.read_image,read_zero]
  simp only [validate,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,short,nz,homogeneous,Relation]
  exact ⟨fun h => ⟨nonzero h.1.2,h.1.1,h.1.2,h.2⟩,
    fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩⟩

theorem difference_at (x y : Packed d n) (j : Fin n) (k : Fin d) :
    ((difference x y).get j).get k =
      MatrixWitness.signed (Recover.read x j k) - MatrixWitness.signed (Recover.read y j k) := by
  rw [difference,get_ofFn,get_ofFn]
  rfl

theorem reduce_difference (x y : Packed d n) :
    Recover.read (residues (difference x y)) =
      fun j => Poly.mix (-1) (Recover.read y j) (Recover.read x j) := by
  funext j k
  rw [residues_at,difference_at,Int.cast_sub,MatrixWitness.signed_mod,
    MatrixWitness.signed_mod,Poly.mix,neg_one_mul,sub_eq_add_neg,add_comm]

theorem of_images {A : RingMatrix q d r n} {bound : ℕ} {x y : Packed d n}
    (ne : x ≠ y) (eq : Recover.image A x = Recover.image A y)
    (small : Short bound (difference x y)) : Relation A bound (difference x y) := by
  have nz : Recover.read (residues (difference x y)) ≠ fun _ _ => 0 := by
    intro zero
    apply ne
    apply Recover.read_injective
    funext j k
    have h := congrFun (congrFun zero j) k
    rw [residues_at,difference_at,Int.cast_sub,MatrixWitness.signed_mod,
      MatrixWitness.signed_mod] at h
    exact sub_eq_zero.mp h
  have action := congrArg Recover.read eq
  rw [Recover.read_image,Recover.read_image] at action
  refine ⟨nonzero nz,small,nz,?_⟩
  funext row k
  rw [reduce_difference,Poly.action_mix,action,Poly.mix,neg_one_mul,neg_add_cancel]

end Cryptix.CertiAkita.Fp128.UnitShell.Bind
