import CryptixProofs.CertiAkita.BookSumReplay

/-!
# The compact replay interface and the terminal equation

The equivalence retains the checked 64-bit shape, the exact body
and point lengths and the history of full polynomials. A continuation
can receive the replayed claim only with that history.
-/

noncomputable section
namespace Cryptix.CertiAkita.BookSum

open Fp128 (F q)
open Fp128.Ext (scalar)

def Shape (n d : ℕ) (tau : Option (Array F)) :=
  (0 < d ∧ n < 2^32 ∧ n * d < 2^64) ∧
    match tau with
    | none => True
    | some xs => 0 < n ∧ xs.size = n

def Accepted (n d : ℕ) (claim : F) (tau : Option (Array F))
    (bs : Array (Array F)) (rs : Array F) (last : F) :=
  Shape n d tau ∧ bs.size = n ∧ rs.size = n ∧
    History d claim (coordinates n tau) bs.toList rs.toList last

variable {n d : ℕ} {tau : Option (Array F)} {claim last : F}
    {bs : Array (Array F)} {rs : Array F}

theorem shape_iff : shapeOK n d tau = true ↔ Shape n d tau := by
  cases tau <;> simp [shapeOK,Shape]

theorem replay_iff :
    replay? n d claim tau bs rs = some last ↔ Accepted n d claim tau bs rs last := by
  unfold replay? Accepted
  split
  · rename_i valid
    rw [Bool.and_eq_true,Bool.and_eq_true,shape_iff,beq_iff_eq,beq_iff_eq] at valid
    exact ⟨fun h => ⟨valid.1.1,valid.1.2,valid.2,list_iff.mp h⟩,fun h => list_iff.mpr h.2.2.2⟩
  · rename_i invalid
    refine ⟨(fun h => by cases h),?_⟩
    rintro ⟨shape,bodies,point,_⟩
    apply False.elim
    apply invalid
    rw [Bool.and_eq_true,Bool.and_eq_true,shape_iff,beq_iff_eq,beq_iff_eq]
    exact ⟨⟨shape,bodies⟩,point⟩

theorem continue_iff {A : Type} {finish : F → Array F → Option A} {out : A} :
    continue? n d claim tau bs rs finish = some out ↔
      ∃ x, Accepted n d claim tau bs rs x ∧ finish x rs = some out := by
  simp only [continue?,Option.bind_eq_bind,Option.bind_eq_some_iff,replay_iff]

theorem verify_iff :
    verify n d claim tau bs rs last = true ↔ Accepted n d claim tau bs rs last := by
  rw [verify,beq_iff_eq,replay_iff]

theorem Accepted.unique {other : F} (h : Accepted n d claim tau bs rs last)
    (g : Accepted n d claim tau bs rs other) : last = other :=
  h.2.2.2.unique g.2.2.2

theorem Accepted.scalar_check (h : Accepted n d claim tau bs rs last) (other : F) :
    verify n d claim tau bs rs other = true ↔ scalar last = scalar other :=
  ⟨fun ok => congrArg scalar (h.unique (verify_iff.mp ok)),
    fun eq => verify_iff.mpr (scalar_injective eq ▸ h)⟩

theorem zero_standard (claim : F) {d : ℕ} (hd : 0 < d) :
    replay? 0 d claim none #[] #[] = some claim := by
  refine replay_iff.mpr ⟨?_,rfl,rfl,.nil _⟩
  exact ⟨⟨hd,by decide,by simp⟩,trivial⟩

theorem zero_factored (d : ℕ) (claim : F) (tau : Array F) (bs : Array (Array F)) (rs : Array F) :
    replay? 0 d claim (some tau) bs rs = none := by
  simp [replay?,shapeOK]

end Cryptix.CertiAkita.BookSum
