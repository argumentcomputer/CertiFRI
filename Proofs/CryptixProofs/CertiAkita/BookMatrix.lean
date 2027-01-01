import Cryptix.CertiAkita.BookMatrix
import Cryptix.CertiAkita.BookWireTerminal

/-!
# Correctness of the flattened terminal matrix product

The four rows and 256 columns read one contiguous public setup prefix.
Every accepted response is represented by 256 signed 64-coefficient
rings in the same order used by the wire reader.
-/

namespace Cryptix.CertiAkita.BookMatrix

open Fp128 (F q)

attribute [local irreducible] Fp128.setup?

theorem matrix_eq (s : Vector F 65536) :
    matrix s = Poly.setupMatrix (Poly.read s.get) 64 4 256 := by
  funext i j k
  have bound : (i.val * 256 + j.val) * 64 + k.val < 65536 := Poly.setup_index i j k
  simp only [matrix,Poly.setupMatrix,Poly.read,dite_eq_left bound]

theorem product_size (s : Vector F 65536) (z : Vector Int 16384) :
    (product s z).size = 256 := by
  rw [product,Vector.size_toArray]

theorem product_at (s : Vector F 65536) (z : Vector Int 16384) (i : Fin 4) (k : Fin 64) :
    (product s z)[i.val*64 + k.val]? = some (Poly.action (matrix s) (columns z) i k) := by
  have live : i.val*64 + k.val < (product s z).size := by rw [product_size]; omega
  rw [Array.getElem?_eq_getElem live]
  simp only [product,Vector.getElem_toArray,Vector.getElem_flatten,Vector.getElem_ofFn,
    show (i.val*64+k.val)/64 = i.val by omega,show (i.val*64+k.val)%64 = k.val by omega]
  exact congrArg some (Poly.Packed.row_correct (matrix s) (columns z) i k)

def IsProduct (s : Vector F 65536) (z : Vector Int 16384) (out : Array F) : Prop :=
  out.size = 256 ∧ ∀ (i : Fin 4) (k : Fin 64),
    out[i.val*64 + k.val]? = some (Poly.action (matrix s) (columns z) i k)

theorem product_iff (s : Vector F 65536) (z : Vector Int 16384) (out : Array F) :
    product s z = out ↔ IsProduct s z out := by
  constructor
  · rintro rfl
    exact ⟨product_size s z,product_at s z⟩
  · rintro ⟨len,rows⟩
    apply Array.ext ((product_size s z).trans len.symm)
    intro a ha hb
    let i : Fin 4 := ⟨a / 64,by omega⟩
    let k : Fin 64 := ⟨a % 64,by omega⟩
    have address : i.val*64 + k.val = a := by dsimp [i,k]; omega
    have eq := (product_at s z i k).trans (rows i k).symm
    rw [address,Array.getElem?_eq_getElem ha,Array.getElem?_eq_getElem hb] at eq
    exact Option.some.inj eq

theorem IsProduct.row {s : Vector F 65536} {z : Vector Int 16384} {out : Array F}
    (h : IsProduct s z out) (i : Fin 4) :
    out.extract (i.val*64) (i.val*64+64) =
      Array.ofFn (Poly.action (matrix s) (columns z) i) := by
  apply Array.ext
  · rw [Array.size_extract,Array.size_ofFn,h.1]
    omega
  · intro a ha hb
    have live : a < 64 := by rw [Array.size_ofFn] at hb; exact hb
    have addr : i.val * 64 + a < out.size := by rw [h.1]; omega
    have one := h.2 i ⟨a,live⟩
    rw [Array.getElem?_eq_getElem addr] at one
    rw [Array.getElem_extract,Array.getElem_ofFn]
    exact Option.some.inj one

theorem mul?_iff (z : Array Int) (out : Array F) :
    mul? z = some out ↔
      ∃ size : z.size = 16384, (∀ x ∈ z, -32768 ≤ x ∧ x ≤ 32767) ∧
        ∃ s, Fp128.setup? Fp128.seed = some s ∧ IsProduct s ⟨z,size⟩ out := by
  have all : z.all (fun x => decide (-32768 ≤ x ∧ x ≤ 32767)) = true ↔
      ∀ x ∈ z, -32768 ≤ x ∧ x ≤ 32767 := by
    rw [Array.all_eq_true_iff_forall_mem]
    simp only [decide_eq_true_eq]
  unfold mul?
  split
  · next len =>
    split
    · next valid =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨s,setup,eq⟩
        exact ⟨len,all.mp valid,s,setup,(product_iff ..).mp eq⟩
      · rintro ⟨_,_,s,setup,ok⟩
        exact ⟨s,setup,(product_iff ..).mpr ok⟩
    · next invalid =>
      exact iff_of_false (by simp) (fun h => invalid (all.mpr h.choose_spec.1))
  · next bad =>
    exact iff_of_false (by simp) (fun h => bad h.choose)

/-- Parsing already gives the exact size and signed range. On such input
the only remaining failure case here is the bounded public seed reader. -/
theorem terminal_product {f : Fp128.Wire.Framed} {v : BookWire.Terminal}
    (h : BookWire.TerminalSpec f v) (s : Vector F 65536)
    (hs : Fp128.setup? Fp128.seed = some s) :
    mul? v.z = some (product s ⟨v.z,h.dimensions.1⟩) :=
  (mul?_iff ..).mpr ⟨h.dimensions.1,fun _ mem => h.signed mem,s,hs,(product_iff ..).mp rfl⟩

end Cryptix.CertiAkita.BookMatrix
