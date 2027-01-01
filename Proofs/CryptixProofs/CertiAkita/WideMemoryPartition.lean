import CryptixProofs.CertiAkita.WideMemoryBalance

/-!
# Partition a globally balanced formal bus by its leading tags

Evaluating the formal fingerprint at zero returns the first field
element of its argument list. This separates differently tagged
messages of arbitrary lengths, including encodings ending in zeros.
No argument about equality at one random point is used here.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideMemory

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagMem tagMemInit)
open Cryptix.CertiWHIR.Hop4Air (selMem selCpuMemExt)
open Cryptix.CertiAkita.WideLimb

open Cryptix.CertiFRI.Stark.Model (Balanced fpPoly)
open Cryptix.CertiWHIR.Ext5Air (tagXor)
open scoped Classical

def first (it : Item) := it.2.head?.getD 0

def Tagged (t : Fp5Model) (xs : List Item) :=
  ∀ it ∈ xs, first it = t

def Apart (t : Fp5Model) (xs : List Item) :=
  ∀ it ∈ xs, first it ≠ t

open Classical in
def bucket {K : Type} [Field K] (p : Polynomial K) (it : K × List K) : Bool :=
  decide (fpPoly it.2 = p)

theorem bucket_iff {K : Type} [Field K] (p : Polynomial K) (it : K × List K) :
    bucket p it = true ↔ fpPoly it.2 = p := by
  simp [bucket]

def mass (p : Polynomial Fp5Model) (xs : List Item) :=
  ((xs.filter (bucket p)).map Prod.fst).sum

theorem first_eq (it : Item) : (fpPoly it.2).eval 0 = first it := by
  obtain ⟨_,xs⟩ := it
  cases xs <;> simp [first,fpPoly]

theorem missing (p : Polynomial Fp5Model) (xs : List Item)
    (absent : ∀ it ∈ xs, first it ≠ p.eval 0) :
    mass p xs = 0 := by
  have no : xs.filter (bucket p) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro it mem hit
    apply absent it mem
    rw [←first_eq,(bucket_iff p it).mp hit]
  simp only [mass,no,List.map_nil,List.sum_nil]

variable {xs ys : List Item} {t u : Fp5Model}

theorem permuted (order : xs.Perm ys) (balance : Balanced xs) : Balanced ys := by
  intro p
  have same : mass p xs = mass p ys := ((order.filter (bucket p)).map Prod.fst).sum_eq
  exact same.symm.trans (balance p)

theorem split_balance (left : Tagged t xs) (right : Apart t ys)
    (balance : Balanced (xs ++ ys)) : Balanced xs ∧ Balanced ys := by
  have each (p : Polynomial Fp5Model) : mass p xs = 0 ∧ mass p ys = 0 := by
    have h : mass p (xs ++ ys) = 0 := balance p
    have add : mass p (xs ++ ys) = mass p xs + mass p ys := by
      rw [mass,mass,mass,List.filter_append,List.map_append,List.sum_append]
    rw [add] at h
    by_cases same : p.eval 0 = t
    · have hr : mass p ys = 0 := missing _ _ (by rw [same]; exact right)
      rw [hr,add_zero] at h
      exact ⟨h,hr⟩
    · have hl : mass p xs = 0 := missing _ _ (fun it mem eq => same (eq.symm.trans (left it mem)))
      rw [hl,zero_add] at h
      exact ⟨hl,h⟩
  exact ⟨fun p => (each p).1,fun p => (each p).2⟩

theorem Tagged.apart (h : Tagged t xs) (ne : t ≠ u) : Apart u xs :=
  fun it mem eq => ne ((h it mem).symm.trans eq)

theorem Apart.append (a : Apart t xs) (b : Apart t ys) : Apart t (xs ++ ys) := by
  intro it mem
  exact (List.mem_append.mp mem).elim (a it) (b it)

end Cryptix.CertiAkita.WideMemory
