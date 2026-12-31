import CryptixProofs.CertiAkita.SeparationNative
import CryptixProofs.CertiAkita.PairedEvents

/-!
# Separation for every paired partial table

A difference at any position of either quadratic coordinate supplies a
nonzero coefficient of a block. Cancellation only uses smallness of the
challenge difference. The partials themselves are unrestricted.
-/

namespace Cryptix.CertiAkita.OuterAir.Paired

open Fp128
open Fp128.QuadraticRoot (Partials Side)

theorem challenge_injective {x : Poly q 64} (nz : x ≠ fun _ => 0) :
    Function.Injective fun u : Qrom.Word => Poly.mul (Sparse.candidate u.val).get x := by
  intro u v e
  have words := Separation.unique (Sparse.candidate_valid _ u.isLt)
    (Sparse.candidate_valid _ v.isLt) nz e
  have h := congrArg Sparse.encodeCandidate words
  rw [Sparse.encode_candidate _ u.isLt,Sparse.encode_candidate _ v.isLt] at h
  exact Fin.ext h

private theorem gap_zero {a b : Partials} (all : ∀ side i, gap a b side i = fun _ => 0) :
    a = b := by
  apply Vector.ext
  intro j hj
  let i : Fin 8 := ⟨j/64,by omega⟩
  let k : Fin 64 := ⟨j%64,by omega⟩
  have pos : i.val * 64 + k.val = j := by dsimp [i,k]; omega
  have same (side : Side) : side.pick a[j] = side.pick b[j] := by
    have eq := congrFun (all side i) k
    simp only [gap,Poly.mix,neg_one_mul,add_comm,← sub_eq_add_neg,sub_eq_zero] at eq
    have index : (⟨i.val*64 + k.val,by omega⟩ : Fin 512) = ⟨j,hj⟩ := Fin.ext pos
    rw [component,component,index] at eq
    exact eq
  exact Ext.ext (same .real) (same .imag)

theorem dense_separates {a b : Partials} (ne : a ≠ b) : Separates a b := by
  have h : ¬∀ side i, gap a b side i = fun _ => 0 := fun he => ne (gap_zero he)
  obtain ⟨side,h⟩ := not_forall.mp h
  obtain ⟨i,diff⟩ := not_forall.mp h
  exact ⟨side,i,challenge_injective diff⟩

theorem never_exceptional (g : Grid) (x : Ticket) : ¬ Exceptional g x :=
  fun h => h.2 (dense_separates h.1.symm)

end Cryptix.CertiAkita.OuterAir.Paired
