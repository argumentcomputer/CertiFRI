import CryptixProofs.CertiAkita.QuadMatrixCommitShape
import CryptixProofs.CertiAkita.QuadProductCodec

/-!
# Structural alternatives for equal commitment rows

Two different padded source grids give different digit strings at
some block. If their inner rows agree, that block has the same inner
image. Otherwise the outer digit strings differ. Both alternatives
use the same public setup. The statement is deterministic.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadMatrixCommit

open QuadField (F)
open QuadProduct (encodeRow encodeRow_at)

variable {d w m n : ℕ} {setup x y : Array F}

theorem encodeRow_injective : Function.Injective (encodeRow (d := d)) := by
  intro u v eq
  apply Vector.ext
  intro i hi
  let k : Fin d := ⟨i,hi⟩
  have a := (QuadField.limb_iff _ _ _).mpr (encodeRow_at u k)
  have b := (QuadField.limb_iff _ _ _).mpr (encodeRow_at v k)
  rw [eq] at a
  exact Option.some.inj (a.symm.trans b)

theorem padded_eq_iff {len : ℕ} (size : x.size = y.size) (fit : x.size ≤ len) :
    padded x len = padded y len ↔ x = y := by
  constructor
  · intro eq
    apply Array.ext size
    intro i hi hj
    have same := congrArg (fun a : Array F => a.getD i 0) eq
    have fit' : y.size ≤ len := size.symm.trans_le fit
    change (padded x len).getD i 0 = (padded y len).getD i 0 at same
    rw [padded_at fit,padded_at fit',← Array.getElem_eq_getD (h := hi),
      ← Array.getElem_eq_getD (h := hj)] at same
    exact same
  · rintro rfl
    rfl

theorem digits_value {start : ℕ} (same : digits x d w start = digits y d w start)
    (j : Fin w) (k : Fin d) :
    x.getD ((start+j.val)*d+k.val) 0 = y.getD ((start+j.val)*d+k.val) 0 := by
  apply QuadField.scalar_injective
  rw [← digits_recompose x start j k,← digits_recompose y start j k,same]

theorem source_eq (same : ∀ b : Fin n, digits x 1024 m (b.val*m) =
    digits y 1024 m (b.val*m)) :
    padded x (n*m*1024) = padded y (n*m*1024) := by
  apply congrArg (fun f : Fin (n*m*1024) → F => Array.ofFn f)
    (a₁ := fun i => x.getD i.val 0) (a₂ := fun i => y.getD i.val 0)
  funext i
  obtain ⟨⟨⟨b,j⟩,k⟩,rfl⟩ := (grid m n).surjective i
  rw [grid_index]
  exact digits_value (same b) j k

theorem images_eq (same : digits (images setup x m n) 256 (4*n) 0 =
    digits (images setup y m n) 256 (4*n) 0) :
    images setup x m n = images setup y m n := by
  apply Array.ext ((images_size ..).trans (images_size ..).symm)
  intro i hi hj
  have live : i < n*1024 := hi.trans_eq (images_size ..)
  let j : Fin (4*n) := ⟨i/256,by omega⟩
  let k : Fin 256 := ⟨i%256,by omega⟩
  have addr : (0+j.val)*256+k.val = i := by dsimp [j,k]; omega
  have eq := digits_value same j k
  rw [addr,← Array.getElem_eq_getD (h := hi),← Array.getElem_eq_getD (h := hj)] at eq
  exact eq

theorem inner_eq (same : images setup x m n = images setup y m n) (b : Fin n) :
    inner setup x m b.val = inner setup y m b.val := by
  apply Vector.ext
  intro k hk
  have eq := images_at setup x m b ⟨k,hk⟩
  rw [same] at eq
  exact Option.some.inj (eq.symm.trans (images_at setup y m b ⟨k,hk⟩))

def Collision (setup x y : Array F) (m n : ℕ) : Prop :=
  (∃ b : Fin n, digits x 1024 m (b.val*m) ≠ digits y 1024 m (b.val*m) ∧
    inner setup x m b.val = inner setup y m b.val) ∨
  (digits (images setup x m n) 256 (4*n) 0 ≠ digits (images setup y m n) 256 (4*n) 0 ∧
    outer setup (images setup x m n) n = outer setup (images setup y m n) n)

theorem binding (ne : padded x (n*m*1024) ≠ padded y (n*m*1024))
    (eq : outer setup (images setup x m n) n = outer setup (images setup y m n) n) :
    Collision setup x y m n := by
  by_cases same : images setup x m n = images setup y m n
  · left
    by_contra none
    apply ne
    apply source_eq
    intro b
    by_contra diff
    exact none ⟨b,diff,inner_eq same b⟩
  · exact .inr ⟨fun e => same (images_eq e),eq⟩

theorem binding_bytes (ne : padded x (n*m*1024) ≠ padded y (n*m*1024))
    (eq : encodeRow (outer setup (images setup x m n) n) =
      encodeRow (outer setup (images setup y m n) n)) :
    Collision setup x y m n :=
  binding ne (encodeRow_injective eq)

end Cryptix.CertiAkita.QuadMatrixCommit
