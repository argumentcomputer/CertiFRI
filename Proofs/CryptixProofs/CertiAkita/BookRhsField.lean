import CryptixProofs.CertiAkita.BookRhs
import CryptixProofs.CertiAkita.BookSumRound

/-!
# The two Stage 2 input claims in the fp128 field

The matrix model evaluates a polynomial for each physical row at alpha
and interpolates over its low-bit-first Boolean address. The scalar
opening uses the next address. All zero rows are retained in the model.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookRhs

open BookWire (Profile)
open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_one scalar_zero scalar_add scalar_mul scalar_sub scalar_injective)

def basis (tau1 : Array F) (i : Nat) : K :=
  (tau1.toList.zipIdx.map (fun x =>
    if i.testBit x.2 then scalar x.1 else 1 - scalar x.1)).prod

theorem scalar_weight (tau1 : Array F) (i : Nat) :
    scalar (weight tau1 i) = basis tau1 i := by
  rw [weight_eq,basis]
  generalize tau1.toList.zipIdx = xs
  induction xs with
  | nil => exact scalar_one
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,scalar_mul,ih,List.map_cons,List.prod_cons]
    split
    · rfl
    · rw [scalar_sub,scalar_one]

def interpolate (alpha : F) (tau1 : Array F) (rows : List (List F)) : K :=
  (rows.zipIdx.map (fun r =>
    basis tau1 r.2 * (BookSum.polynomial r.1).eval (scalar alpha))).sum

theorem scalar_matrix (alpha : F) (tau1 : Array F) (rows : List (List F)) :
    scalar (matrix alpha tau1 rows) = interpolate alpha tau1 rows := by
  rw [matrix,interpolate]
  generalize rows.zipIdx = xs
  induction xs with
  | nil => exact scalar_zero
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,scalar_add,ih,scalar_mul,scalar_weight,
      ← eval_eq_dot,BookSum.evaluate,List.map_cons,List.sum_cons]

/-- Quantify over every zero prefix with the public row count, including
the actual mixed-width consistency and commitment rows. -/
def Realizes (l : Layout) (cm h₂ : Array F) (opening alpha : F)
    (tau1 : Array F) (out : Claims) : Prop :=
  ∀ pad : List (List F), pad.length = l.first → (∀ r ∈ pad, ∀ x ∈ r, x = 0) →
    scalar out.relation = interpolate alpha tau1 (pad ++ l.rows cm h₂) ∧
    scalar out.opening = basis tau1 (pad ++ l.rows cm h₂).length * scalar opening

theorem realizes_iff (l : Layout) (cm h₂ : Array F) (opening alpha : F)
    (tau1 : Array F) (out : Claims) :
    Realizes l cm h₂ opening alpha tau1 out ↔ out = compute l cm h₂ opening alpha tau1 := by
  constructor
  · intro ok
    let pad : List (List F) := List.replicate l.first []
    have count : pad.length = l.first := by simp [pad]
    have zero : ∀ r ∈ pad, ∀ x ∈ r, x = 0 := by
      intro r hr
      obtain rfl := (List.mem_replicate.mp hr).2
      simp
    obtain ⟨hr,ho⟩ := ok pad count zero
    rw [compute_matrix l cm h₂ opening alpha tau1 pad count zero]
    rw [← scalar_matrix] at hr
    rw [← scalar_weight,← scalar_mul] at ho
    exact congrArg₂ Claims.mk (scalar_injective hr) (scalar_injective ho)
  · rintro rfl pad count zero
    rw [compute_matrix l cm h₂ opening alpha tau1 pad count zero]
    exact ⟨scalar_matrix ..,(scalar_mul ..).trans (congrArg (· * scalar opening)
      (scalar_weight ..))⟩

theorem level_field_iff (p : Profile) (i : Nat) (cm h₂ : Array F)
    (opening alpha : F) (tau1 : Array F) (out : Claims) :
    level? p i cm h₂ opening alpha tau1 = some out ↔
      ∃ l : Layout, (layouts p)[i]? = some l ∧ cm.size = l.cmRows * l.width ∧
        h₂.size = l.width ∧ tau1.size = l.rowBits ∧
        Realizes l cm h₂ opening alpha tau1 out := by
  simp only [level?_iff,realizes_iff]

end Cryptix.CertiAkita.BookRhs
