import CryptixProofs.CertiAkita.DirectOpeningCodec
import CryptixProofs.CertiAkita.QuadCubeData

/-!
# Native Aiur flat MLE and the two p275² partial planes

This factorization directly indexes the native 28- or 30-axis cube.
The first two and the position coordinates are contracted before the
fold. Every address beyond the live prefix contributes zero.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.MLE

open QuadField (F K L scalar model)
open QuadCube (basis basis_append basis_mod)

abbrev Partial (a : Profile) := Fin a.width → Fin 256 → L
abbrev Axes (a : Profile) := Fin a.width × Fin 256 × Fin a.width × Fin 4

def address (a : Profile) (b : Fin a.width) (j : Fin 256)
    (pos : Fin a.width) (low : Fin 4) : ℕ :=
  (b.val*a.width+pos.val)*1024+(4*j.val+low.val)

def planes (a : Profile) (cells : Array F) (point : List L) : Partial a :=
  fun b j => ∑ pos : Fin a.width, ∑ low : Fin 4,
    basis (point.take 2) low.val * basis ((point.drop 10).take a.width.log2) pos.val *
      algebraMap K L (scalar (cells.getD (address a b j pos low) 0))

def recover (a : Profile) (point : List L) (T : Partial a) : L :=
  ∑ b : Fin a.width, ∑ j : Fin 256,
    basis (point.drop (10+a.width.log2)) b.val * basis ((point.drop 2).take 8) j.val * T b j

theorem dimensions (a : Profile) : a.nv = 10+a.width.log2+a.width.log2 ∧
    2^a.width.log2 = a.width := by
  cases a <;> decide +kernel

private def order (a : Profile) :
    Axes a ≃ (Fin a.width × Fin a.width) × (Fin 256 × Fin 4) where
  toFun x := ((x.1,x.2.2.1),(x.2.1,x.2.2.2))
  invFun x := (x.1.1,x.2.1,x.1.2,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def layout (a : Profile) : Axes a ≃ Fin (a.width*a.width*1024) :=
  ((order a).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)).trans finProdFinEquiv

theorem layout_val (a : Profile) (b : Fin a.width) (j : Fin 256)
    (pos : Fin a.width) (low : Fin 4) :
    (layout a (b,j,pos,low)).val = address a b j pos low := by
  change low.val+4*j.val+1024*(pos.val+a.width*b.val) = _
  rw [address,Nat.add_comm low.val,Nat.mul_comm a.width b.val,Nat.add_comm pos.val,
    Nat.mul_comm 1024,Nat.add_comm]


theorem sum_layout (a : Profile) (f : ℕ → L) :
    (∑ i : Fin (2^a.nv), f i.val) =
      ∑ b : Fin a.width, ∑ j : Fin 256, ∑ pos : Fin a.width, ∑ low : Fin 4,
        f (address a b j pos low) := by
  calc
    _ = ∑ u : Fin (a.width*a.width*1024), f u.val :=
      (Equiv.sum_comp (finCongr (geometry a).1) (fun u => f u.val)).symm
    _ = ∑ x : Axes a, f (layout a x).val :=
      (Equiv.sum_comp (layout a) (fun u => f u.val)).symm
    _ = _ := by simp only [Fintype.sum_prod_type,layout_val]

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

def value (a : Profile) (cells : Array F) (point : List L) : L :=
  ∑ i : Fin (2^a.nv), basis point i.val * algebraMap K L (scalar (cells.getD i.val 0))

theorem recover_eq (a : Profile) (cells : Array F) (point : List L)
    (size : point.length = a.nv) :
    recover a point (planes a cells point) = value a cells point := by
  let f := fun i => basis point i * algebraMap K L (scalar (cells.getD i 0))
  change _ = ∑ i : Fin (2^a.nv), f i.val
  rw [sum_layout,recover]
  simp only [planes,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun pos _ => Finset.sum_congr rfl fun low _ => ?_
  dsimp only [f]
  rw [basis_address a point size]
  ac_rfl

/-- Express the single MLE claim returned by the arithmetic verifier
as the value recovered from both planes of partial evaluations. -/
theorem derived_value {front : Front} {x : Input} {cm arithmetic : ByteArray}
    {q : OpeningRequestV1} (read : derive? front x cm arithmetic = some q) (cells : Array F) :
    let r := q.point.map model
    model q.value = recover x.profile r (planes x.profile cells r) ↔
      model q.value = value x.profile cells r := by
  obtain ⟨_,_,_,_,_,_,len⟩ := derive_iff.mp read
  dsimp only
  rw [recover_eq _ _ _ (by rw [List.length_map,len])]

end Cryptix.CertiAkita.Direct.MLE
