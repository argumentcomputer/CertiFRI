import Cryptix.CertiAkita.Shallow
import Cryptix.CertiAkita.Packed

/-!
# Executable row of signed unit shell challenges

Each input block is a negacyclic polynomial of the chosen dimension.
The level and transcript link are fixed across the row. Only the lane
index varies, and its zero-based index fits exactly in the 64-bit slot.
-/

namespace Cryptix.CertiAkita.ShellRow

open Fp128 Fp128.UnitShell
open Cryptix.CertiBlake2b (Digest64)

variable {d n : Nat}

def pack (c x : Fin n → Poly q d) := Poly.Packed.row c x

def diff (x y : Fin n → Poly q d) : Fin n → Poly q d :=
  fun i j => x i j - y i j

def coefficients (p : Profile) (ds : Fin n → Digest64) : Fin n → Poly q p.d :=
  fun i => (draw p (ds i)).get

/-- Cache each challenge vector once before coefficient access. -/
def packDraws (c : Fin n → Vector F d) (x : Fin n → Poly q d) :=
  let cache := Vector.ofFn c
  pack (fun i => (cache.get i).get) x

theorem packDraws_eq (c : Fin n → Vector F d) (x : Fin n → Poly q d) :
    packDraws c x = pack (fun i => (c i).get) x := by
  have eq : (fun i => ((Vector.ofFn c).get i).get) = (fun i => (c i).get) := by
    funext i
    have item : (Vector.ofFn c).get i = c i := by
      change (Vector.ofFn c)[i.val] = _
      rw [Vector.getElem_ofFn]
    rw [item]
  exact congrArg (fun a => pack a x) eq

def fold (p : Profile) (ds : Fin n → Digest64) (x : Fin n → Poly q p.d) :=
  packDraws (fun i => draw p (ds i)) x

theorem fold_eq (p : Profile) (ds : Fin n → Digest64) (x : Fin n → Poly q p.d) :
    fold p ds x = pack (coefficients p ds) x := packDraws_eq _ _

theorem pack_correct (c x : Fin n → Poly q d) (k : Fin d) :
    (pack c x).get k = Poly.action (fun _ : Fin 1 => c) x 0 k :=
  Poly.Packed.row_correct (fun _ : Fin 1 => c) x 0 k

/-- Compare the actual input coefficients, including zero-width rows. -/
def different (x y : Fin n → Poly q d) :=
  !((List.finRange n).all fun i => (List.finRange d).all fun j => x i j == y i j)

theorem different_iff (x y : Fin n → Poly q d) : different x y = true ↔ x ≠ y := by
  simp only [different,Bool.not_eq_true',←Bool.not_eq_true,List.all_eq_true,List.mem_finRange,
    forall_const,beq_iff_eq]
  exact not_congr ⟨fun h => funext fun i => funext (h i),fun h => by rw [h];simp⟩

variable (plan : Shallow.Plan) (level : Fin plan.levels.length) (link : Digest64)
    (fits : n ≤ 2^64)

def native (x : Fin n → Poly q (plan.levels.get level).d) :=
  packDraws (d := (plan.levels.get level).d)
    (fun i => Shallow.challenge plan (level,Fin.castLE fits i,link)) x

def collision (x y : Fin n → Poly q (plan.levels.get level).d) : Bool :=
  different x y && (native plan level link fits x == native plan level link fits y)

theorem collision_iff (x y : Fin n → Poly q (plan.levels.get level).d) :
    collision plan level link fits x y = true ↔
    native plan level link fits x = native plan level link fits y ∧ x ≠ y := by
  rw [collision,Bool.and_eq_true,beq_iff_eq,different_iff,and_comm]

end Cryptix.CertiAkita.ShellRow
