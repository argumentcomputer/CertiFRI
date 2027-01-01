import CryptixProofs.CertiAkita.QuadWeightContract
import CryptixProofs.CertiAkita.QuadWeightMarginal
import CryptixProofs.CertiAkita.QuadWeightProduct

/-!
# Exact public endpoint of the quadratic link

A successful factor calculation uses two correctly sized axes and
the actual point stored by replay. Its value is the multilinear
extension of the public kernel on the full square domain.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadWeight

open QuadField (E L model)
open QuadWire (Channel Header)
open QuadCube (basis Index)
open QuadKernel (eqs marginal table weight)
open LinkAxis (Axes)

theorem low_eqs (point : Array E) (n : ℕ) (size : point.size = n) (i : Index n) :
    model ((eqs (point.extract 0 (n/2))).getD i.val 0) =
      basis ((point.toList.map model).take (n/2)) i.val := by
  have len : (point.extract 0 (n/2)).size = n/2 := by rw [Array.size_extract]; omega
  rw [model_eqs (point.extract 0 (n/2)) i.val (by rw [len]; exact i.isLt),
    Array.toList_extract,List.extract_eq_take_drop,
    List.drop_zero,Nat.sub_zero,List.map_take]

theorem high_eqs (point : Array E) (n : ℕ) (size : point.size = n)
    (sel : n = 30 ∨ n = 32) (i : Index n) :
    model ((eqs (point.extract (n/2) n)).getD i.val 0) =
      basis ((point.toList.map model).drop (n/2)) i.val := by
  have len : (point.extract (n/2) n).size = n/2 := by rw [Array.size_extract]; omega
  have full : (point.toList.drop (n/2)).length ≤ n-n/2 := by
    rw [List.length_drop,Array.length_toList,size]
  rw [model_eqs (point.extract (n/2) n) i.val (by rw [len]; exact i.isLt),
    Array.toList_extract,List.extract_eq_take_drop,
    List.take_of_length_le full,List.map_drop]

private theorem held {c : Prop} [Decidable c] {u : Unit} (h : (guard c : Option Unit) = some u) :
    c := by
  by_cases ok : c
  · exact ok
  · simp [guard,ok] at h

attribute [local irreducible] marginal table weight eqs QuadCube.evaluate kernel contract

theorem weight_exact (H : Channel) (h : Header) (a : Axes) (point : Array E) (w : E)
    (ok : QuadKernel.factor? H h a point = some w) :
    model w = QuadCube.evaluate h.nv (kernel H h a) (point.toList.map model) := by
  obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,lengths,last⟩ := Option.bind_eq_some_iff.mp rest
  have good := held guarded
  have dims := held lengths
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at good dims
  obtain rfl := Option.some.inj last
  let u := fun i : Index h.nv => basis ((point.toList.map model).take (h.nv/2)) i.val
  let v := fun j : Index h.nv => basis ((point.toList.map model).drop (h.nv/2)) j.val
  have lo := marginal_model H h.seed 0 h.r (eqs (point.extract 0 (h.nv/2))) a.a h.nv u
    dims.1 (low_eqs point h.nv good.1)
  have hi := marginal_model H h.seed 1 h.r (eqs (point.extract (h.nv/2) h.nv)) a.b h.nv v
    dims.2 (high_eqs point h.nv good.1 good.2)
  rw [QuadCube.evaluate]
  exact (weight_model h.s h.w lo hi).trans (contract_eq H h a u v)

end Cryptix.CertiAkita.QuadWeight
