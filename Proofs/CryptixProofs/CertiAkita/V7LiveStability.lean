import CryptixProofs.CertiAkita.LiveChain
import CryptixProofs.CertiAkita.V7LiveCollision
import CryptixProofs.CertiAkita.V7RowChange
import CryptixProofs.CertiAkita.V7RowLocalRead

/-!
# Controlling edits to a recorded history by a later Merkle response

Every active parent names at most two relevant roots. One additional
response preserves all the named row functions unless its digest
occurs in that list or in the input of an old Merkle node. Counting
over the two database supports charges every recorded path together.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.LiveRows

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiAkita.Qrom
open Oracle (FractionLE Balanced)
open RowLog (Log Query Collision Distinct)
open Chain (Row)
open scoped Classical

set_option exponentiation.threshold 1024

variable {M : Type} (roots : M → List Digest64)

def names : Chain.Key M → List Digest64
  | .inl m => roots m
  | .inr _ => []

variable [Fintype M] {k : ℕ}

def watched (D : Chain.DB M k) := (domain D).toList.flatMap (names roots)

private theorem lengths {X : Type} (xs : List X) (f : X → List Digest64)
    (bound : ∀ x, (f x).length ≤ 2) : (xs.flatMap f).length ≤ 2 * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have size := bound x
    omega

theorem watch_size (bound : ∀ m, (roots m).length ≤ 2) (D : Chain.DB M k) :
    (watched roots D).length ≤ 2 * dbSize D := by
  have size (x : Chain.Key M) : (names roots x).length ≤ 2 := by
    cases x with
    | inl m => exact bound m
    | inr => exact Nat.zero_le _
  exact (lengths _ _ size).trans_eq (by rw [Finset.length_toList]; rfl)

theorem watch_path {prev : M → WireHash.Reply} {D : Chain.DB M k} {ms : List M}
    {d : WireHash.Reply} (h : Chain.path prev D ms d) : ms.flatMap roots ⊆ watched roots D := by
  induction ms generalizing d with
  | nil => exact List.nil_subset _
  | cons m ms ih =>
    obtain ⟨v,read,_,path⟩ := h
    intro a ha
    rw [List.flatMap_cons] at ha
    rcases List.mem_append.mp ha with e|e
    · exact List.mem_flatMap.mpr ⟨.inl m,Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [read]⟩),e⟩
    · exact ih path e

variable {A : Type} [Fintype A] [DecidableEq A] (label : A ↪ Query)
    (prev : M → WireHash.Reply) (n : ℕ)
    (test : DrawPins.Rows → List M → Row k → Prop)

def Local (refs : M → List Digest64)
    (check : DrawPins.Rows → List M → Row k → Prop) :=
  ∀ c d ms, RowLocal.Agree c d (ms.flatMap refs) → check c ms = check d ms

def applyRows (D : LiveChain.Aux A k) := test (RowLog.com (log label D))

theorem stable (bound : ∀ m, (roots m).length ≤ 2) (respect : Local roots test) (N : ℕ) :
    LiveChain.Stable (clash label) prev n (applyRows label test) N (4*(N:ℝ)/2^512) := by
  intro D R a sd sr absent _ _
  let xs := RowLog.references (log label D) ++ watched roots R
  refine ((list_rate (k := k) xs).mono_right ?_).mono_left ?_
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have size := RowLog.references_length (log label D)
    rw [length] at size
    have mark := watch_size roots bound R
    have total : xs.length ≤ 4*N := by
      unfold xs
      rw [List.length_append]
      omega
    exact_mod_cast total
  · rintro v ⟨_,ms,d,w,_,path,_,diff⟩
    by_contra miss
    have free : first v ∉ RowLog.references (log label D) :=
      fun h => miss (List.mem_append_left _ h)
    have agree : RowLocal.Agree (RowLog.com (log label (Function.update D a (some v))))
        (RowLog.com (log label D)) (ms.flatMap roots) := by
      intro r hr
      have ne : first v ≠ r := fun h =>
        miss (List.mem_append_right _ (watch_path roots path (h.symm ▸ hr)))
      exact RowLog.com_graph_cons (distinct label D) (distinct label _)
        (cons label absent v) (fresh label absent) ne free
    exact diff (iff_of_eq (congrFun (respect _ _ ms agree) w))

end Cryptix.CertiAkita.V7.LiveRows
