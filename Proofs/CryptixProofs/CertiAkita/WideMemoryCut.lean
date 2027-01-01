import CryptixProofs.CertiAkita.WideMemorySize
import Mathlib.Data.List.Nodup

/-!
# Count memory tuples at a fixed address and time

At time t the number of initialized cells at an address equals the
number of cells already drained plus the number of accesses whose
half-open interval [old time, new time) contains t. Exact multiset
balance is needed here, since inclusion alone could allow branching.
-/

namespace Cryptix.CertiAkita.WideMemory

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagMem tagMemInit)
open Cryptix.CertiWHIR.Hop4Air (selMem selCpuMemExt)
open Cryptix.CertiAkita.WideLimb

def through (a t : ℕ) (e : Entry) := (e.addr.toNat == a) && decide (e.time.toNat ≤ t)

def crosses (a t : ℕ) (w : Row) :=
  through a t (old w) && !through a t (fresh w)

theorem through_iff (a t : ℕ) (e : Entry) :
    through a t e = true ↔ e.addr.toNat = a ∧ e.time.toNat ≤ t := by
  simp [through]

theorem crosses_iff (a t : ℕ) (w : Row) :
    crosses a t w = true ↔
      (address w).toNat = a ∧ (memPrev w).toNat ≤ t ∧ t < (tsNew w).toNat := by
  have not_true (b : Bool) : (!b) = true ↔ ¬b = true := by cases b <;> decide
  rw [crosses,Bool.and_eq_true,not_true,through_iff,through_iff]
  simp only [old,fresh]
  omega

private theorem split_count {α : Type} (p q : α → Bool) (xs : List α)
    (sub : ∀ x ∈ xs, q x = true → p x = true) :
    xs.countP p = xs.countP q + xs.countP (fun x => p x && !q x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rest := ih (fun y hy => sub y (List.mem_cons_of_mem _ hy))
    have one :
        (if p x then 1 else 0 : ℕ) =
        (if q x then 1 else 0) + (if p x && !q x then 1 else 0) := by
      by_cases yes : q x = true
      · simp [yes,sub x List.mem_cons_self yes]
      · simp [Bool.eq_false_iff.mpr yes]
    rw [List.countP_cons,List.countP_cons,List.countP_cons,one,rest]
    omega

variable {trace : List Row} {w : Row} {e : Entry}

theorem initial_count (trace : List Row) (a t : ℕ) :
    ((cells trace).map initial).countP (through a t) = (addresses trace).count a := by
  rw [List.countP_map,addresses,List.count_eq_countP,List.countP_map]
  have eq : through a t ∘ initial = (fun x : ℕ => x == a) ∘ (fun m : Row => (m 0 0).toNat) := by
    funext m
    simp [Function.comp_apply,through,initial,show (0 : Goldilocks).toNat = 0 by decide]
  rw [eq]

namespace Checked

variable (h : Checked trace)
include h

theorem edge_count (a t : ℕ) :
    ((accesses trace).map old).countP (through a t) =
    ((accesses trace).map fresh).countP (through a t) +
      (accesses trace).countP (crosses a t) := by
  have le : ∀ v ∈ accesses trace, (through a t ∘ fresh) v = true →
      (through a t ∘ old) v = true := by
    intro v hv yes
    rw [Function.comp_apply,through_iff] at yes
    rw [Function.comp_apply,through_iff]
    exact ⟨yes.1,(h.transition hv).2.2.2.1.le.trans yes.2⟩
  have same : crosses a t = (fun w => (through a t ∘ old) w && !(through a t ∘ fresh) w) := by
    funext v
    rw [crosses,Function.comp_apply,Function.comp_apply]
  rw [List.countP_map,List.countP_map,same]
  exact split_count (through a t ∘ old) (through a t ∘ fresh) (accesses trace) le

theorem cut (a t : ℕ) :
    (addresses trace).count a =
      ((cells trace).map drain).countP (through a t) + (accesses trace).countP (crosses a t) := by
  have eq := (exact_iff.mp h.bus).countP_eq (through a t)
  rw [positive,negative,List.countP_append,List.countP_append,initial_count,h.edge_count] at eq
  omega

variable {size : ℕ} (init : InitExact trace size) (fit : size ≤ 2^24)
include init fit

theorem cut_le (a t : ℕ) :
    ((cells trace).map drain).countP (through a t) + (accesses trace).countP (crosses a t) ≤ 1 := by
  rw [← h.cut]
  exact List.nodup_iff_count_le_one.mp (h.distinct init fit) a

theorem unique_crossing {a t : ℕ} {v : Row}
    (hv : v ∈ accesses trace) (hw : w ∈ accesses trace)
    (cv : crosses a t v = true) (cw : crosses a t w = true) : v = w := by
  have le : (accesses trace).countP (crosses a t) ≤ 1 :=
    (Nat.le_add_left _ _).trans (h.cut_le init fit a t)
  rw [List.countP_eq_length_filter] at le
  have x : v ∈ (accesses trace).filter (crosses a t) := List.mem_filter.mpr ⟨hv,cv⟩
  have y : w ∈ (accesses trace).filter (crosses a t) := List.mem_filter.mpr ⟨hw,cw⟩
  generalize (accesses trace).filter (crosses a t) = l at le x y
  cases l with
  | nil => cases x
  | cons m ms =>
    rw [List.length_cons] at le
    have empty := List.length_eq_zero_iff.mp (show ms.length = 0 by omega)
    subst ms
    exact (List.mem_singleton.mp x).trans (List.mem_singleton.mp y).symm

end Checked
end Cryptix.CertiAkita.WideMemory
