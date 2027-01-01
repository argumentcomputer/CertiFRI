import CryptixProofs.CertiAkita.QuadPartialData

/-!
# Recovering the exact linked evaluation from partials

Cut the point at bit 2, bit 10, and the end of the position axis.
Regrouping the four finite sums then gives the evaluation on the
entire square domain, including all implicitly padded addresses.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPartial

open QuadRoot (Profile)
open QuadField (F K L scalar)
open QuadCube (Index basis basis_append basis_mod)

theorem basis_cut (point : List L) (k : ℕ) (room : k ≤ point.length) (i : ℕ) :
    basis point i = basis (point.take k) (i % 2^k) * basis (point.drop k) (i / 2^k) := by
  have len : (point.take k).length = k := by rw [List.length_take,Nat.min_eq_left room]
  calc
    _ = basis (point.take k ++ point.drop k) i := by rw [List.take_append_drop]
    _ = _ := by rw [basis_append,← basis_mod (point.take k) i,len]

theorem basis_address (a : Profile) (point : List L) (size : point.length = a.nv)
    (b : Fin a.width) (j : Fin 256) (pos : Fin a.width) (low : Fin 4) :
    basis point (address a b j pos low) =
      basis (point.take 2) low.val *
      (basis ((point.drop 2).take 8) j.val *
      (basis ((point.drop 10).take a.width.log2) pos.val *
       basis (point.drop (10+a.width.log2)) b.val)) := by
  obtain ⟨count,width⟩ := dimensions a
  have bottom : address a b j pos low % 2^2 = low.val := by unfold address; omega
  have tail : address a b j pos low / 2^2 % 2^8 = j.val := by unfold address; omega
  have high : address a b j pos low / 2^2 / 2^8 = b.val*a.width+pos.val := by
    unfold address
    omega
  have rest : (point.drop 2).drop 8 = point.drop 10 := List.drop_drop
  have live : 0 < a.width := Nat.zero_lt_of_lt pos.isLt
  have rem : (b.val*a.width+pos.val) % a.width = pos.val := by
    rw [Nat.mul_comm b.val,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt pos.isLt]
  have div : (b.val*a.width+pos.val) / a.width = b.val := by
    rw [Nat.mul_comm b.val,Nat.add_comm,Nat.add_mul_div_left _ _ live,
      Nat.div_eq_of_lt pos.isLt,Nat.zero_add]
  rw [basis_cut point 2 (by omega),bottom,
    basis_cut (point.drop 2) 8 (by rw [List.length_drop]; omega),tail,rest,high,
    basis_cut (point.drop 10) a.width.log2 (by rw [List.length_drop]; omega),
    List.drop_drop,width,rem,div]

attribute [local irreducible] basis address

theorem recover_eq (a : Profile) (cells : Array F) (point : List L)
    (size : point.length = a.nv) :
    recover a point (e a cells point) =
      QuadCube.evaluate a.nv (QuadDot.embedded (grid a cells)) point := by
  let f := fun i => basis point i * algebraMap K L (scalar (cells.getD i 0))
  have flat : QuadCube.evaluate a.nv (QuadDot.embedded (grid a cells)) point =
      ∑ i : Index a.nv, ∑ j : Index a.nv, f (QuadCube.address a.nv i j) := by
    rw [QuadCube.evaluate_flat]
    rfl
  rw [flat,sum_layout,recover]
  simp only [e,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun pos _ => Finset.sum_congr rfl fun low _ => ?_
  dsimp only [f]
  rw [basis_address a point size]
  ac_rfl

theorem evaluate (a : Profile) (cells : Array F) (point : List L)
    (size : point.length = a.nv) :
    (∑ b : Fin a.width, ∑ j : Fin 256, basis (point.drop (10+a.width.log2)) b.val *
      basis ((point.drop 2).take 8) j.val * e a cells point b j) =
    QuadCube.evaluate a.nv (QuadDot.embedded (grid a cells)) point :=
  recover_eq a cells point size

end Cryptix.CertiAkita.QuadPartial
