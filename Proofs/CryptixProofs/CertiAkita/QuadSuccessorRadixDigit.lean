import Cryptix.CertiAkita.QuadSuccessorRadix
import CryptixProofs.CertiAkita.QuadSuccessorRangeSecurity

/-!
# Exact signed coefficient encoding

Adding 32768 before decomposing, then centering every nibble, gives
the affine constant 2184 in the inverse formula. In particular a
zero original coefficient has a nonzero representation, distinct
from the padding outside the active domain.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F K L scalar model)
open QuadRoot (Profile Row Packet Key)

theorem small_iff (x : F) :
    small x = true ↔ ∃ n : Fin 16, scalar x = (n.val : K)-8 := by
  rw [small,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨⟨(x+8).val,h⟩,?_⟩
    apply eq_sub_iff_add_eq.mpr
    exact (ZMod.natCast_zmod_val (scalar x + 8)).symm
  · rintro ⟨n,eq⟩
    have h : scalar x + 8 = (n.val : K) := eq_sub_iff_add_eq.mp eq
    change (scalar x + 8).val < 16
    rw [h,ZMod.val_natCast,Nat.mod_eq_of_lt (n.isLt.trans (by decide +kernel : 16 < p))]
    exact n.isLt

theorem small_predicate (x : F) :
    small x = true ↔ Nibble.predicate (Nibble.pair (scalar x)) = 0 :=
  (small_iff _).trans (Nibble.roots _).symm

theorem small_bound {x : F} (h : small x = true) :
    -8 ≤ (scalar x).valMinAbs ∧ (scalar x).valMinAbs ≤ 7 := by
  obtain ⟨i,eq⟩ := (small_iff x).mp h
  have wide : 65536 < p := by decide +kernel
  have val : (scalar x).valMinAbs = (i.val : ℤ)-8 := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
    exact ⟨eq,by constructor <;> omega⟩
  omega

theorem scalar_project (c : Fin 4 → F) :
    scalar (project c) = Nibble.project (fun i => scalar (c i)) := rfl

theorem small_digit (x : F) (i : ℕ) : small (digit x i) = true := by
  apply (small_iff _).mpr
  refine ⟨⟨(x+32768).val / 16^i % 16,by omega⟩,?_⟩
  rfl

theorem shift {x : F} {w : Fin 65536} (h : scalar x = (w.val : K)-32768) :
    (x+32768).val = w.val := by
  change (scalar x + 32768).val = _
  rw [eq_sub_iff_add_eq.mp h,ZMod.val_natCast,
    Nat.mod_eq_of_lt (w.isLt.trans (by decide +kernel : 65536 < p))]

theorem digit_formula {x : F} {w : Fin 65536} (h : scalar x = (w.val : K)-32768)
    (i : Fin 4) :
    scalar (digit x i.val) = Nibble.lift (Nibble.splitWord w) i := by
  rw [digit,shift h]
  rfl

theorem project_digit {x : F} (h : balanced x = true) :
    project (fun i => digit x i.val) = x := by
  obtain ⟨w,hw⟩ := (Nibble.word_iff x).mp h
  apply QuadField.scalar_injective
  rw [scalar_project,funext (digit_formula hw),Nibble.project_lift,Nibble.word_split,hw]

theorem split_word (u : Fin 4 → Fin 16) : Nibble.splitWord (Nibble.word u) = u := by
  funext i
  apply Fin.ext
  fin_cases i <;> norm_num [Nibble.splitWord,Nibble.word] <;> omega

theorem digit_project {c : Fin 4 → F} (h : ∀ j, small (c j) = true) (i : Fin 4) :
    digit (project c) i.val = c i := by
  have ok (j : Fin 4) := (small_iff _).mp (h j)
  choose u hu using ok
  have eq : (fun j => scalar (c j)) = Nibble.lift u := funext hu
  have rep : scalar (project c) = ((Nibble.word u).val : K)-32768 := by
    rw [scalar_project,eq,Nibble.project_lift]
  apply QuadField.scalar_injective
  rw [digit_formula rep,split_word]
  exact (hu i).symm

end Cryptix.CertiAkita.QuadSuccessor.Radix16
