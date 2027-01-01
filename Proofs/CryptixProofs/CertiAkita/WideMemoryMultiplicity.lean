import CryptixProofs.CertiWHIR.Exec.Ext5AirSound
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model

/-!
# Exact multiplicities of two equally weighted lists

Given balance at the formal fingerprint polynomial, a fixed message
length and injective encoding identify the count of each raw tuple.
Both counts are strictly below the characteristic, so the field
equality gives equality of natural multiplicities. This lemma makes
no assumption on a sampled fingerprint.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideMemory

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Stark.Model (Balanced fpPoly)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (fpPoly_eq_iff_of_length_eq)
open scoped Classical

abbrev Item := Fp5Model × List Fp5Model

open Classical in
def matching {K : Type} [Field K] (args : List K) (it : K × List K) : Bool :=
  decide (fpPoly it.2 = fpPoly args)

theorem matching_iff {K : Type} [Field K] (args : List K) (it : K × List K) :
    matching args it = true ↔ fpPoly it.2 = fpPoly args := by
  simp [matching]

variable {A : Type} (encode : A → List Fp5Model)

def signed (pos neg : List A) : List Item :=
  (pos.map fun x => ((1 : Fp5Model),encode x)) ++
    neg.map fun x => ((-1 : Fp5Model),encode x)

theorem weight [DecidableEq A] (inj : Function.Injective (fpPoly ∘ encode))
    (x : A) (v : Fp5Model) (xs : List A) :
    (((xs.map fun y => (v,encode y)).filter (matching (encode x))).map Prod.fst).sum =
      (xs.count x : Fp5Model) * v := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons]
    by_cases same : y = x
    · subst y
      have yes : matching (encode x) (v,encode x) = true := by simp [matching]
      rw [List.filter_cons_of_pos yes,List.map_cons,List.sum_cons,ih,List.count_cons_self,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_comm _ _
    · have no : ¬matching (encode x) (v,encode y) = true := by
        intro hit
        exact same (inj ((matching_iff _ _).mp hit))
      rw [List.filter_cons_of_neg no,List.count_cons_of_ne same,ih]

theorem perm_of_balance (inj : Function.Injective encode)
    (width : ∀ x y, (encode x).length = (encode y).length) {pos neg : List A}
    (boundedPos : pos.length < Goldilocks.order) (boundedNeg : neg.length < Goldilocks.order)
    (balance : Balanced (signed encode pos neg)) : pos.Perm neg := by
  have faithful : Function.Injective (fpPoly ∘ encode) := by
    intro x y eq
    exact inj ((fpPoly_eq_iff_of_length_eq (width x y)).mp eq)
  apply List.perm_iff_count.mpr
  intro x
  have eq := balance (fpPoly (encode x))
  change (((signed encode pos neg).filter (matching (encode x))).map Prod.fst).sum = 0 at eq
  rw [signed,List.filter_append,List.map_append,List.sum_append,
    weight encode faithful x 1 pos,weight encode faithful x (-1) neg,
    mul_one,mul_neg,mul_one,←sub_eq_add_neg,sub_eq_zero] at eq
  exact Fp5Model.natCast_inj (List.count_le_length.trans_lt boundedPos)
    (List.count_le_length.trans_lt boundedNeg) eq

end Cryptix.CertiAkita.WideMemory
