import CryptixProofs.CertiAkita.BookSetupBytes
import CryptixProofs.CertiAkita.BookSetupTerminal

/-!
# Public setup receipts for direct Akita verification

A successful setup consists of all scheduled SHAKE256 pages, in order.
Every selected level fits this array. Both schedules agree on their
shared prefix. The terminal reader is bound to the same prefix by the
separate equality check in `small_setup`.
-/

namespace Cryptix.CertiAkita.BookSetup

open BookWire (Profile)
open Fp128 (F)

private theorem capacities (p : Profile) :
    (List.range (BookOracle.shapes p).size).all (fun i =>
      match BookOracle.plan? p i with
      | none => false
      | some plan => decide (need plan ≤ size p ∧ need plan % plan.width = 0 ∧
          (i = 0 → need plan = size p))) = true := by
  cases p <;> decide +kernel

theorem capacity {p : Profile} {i : Nat} {plan : BookOracle.Plan}
    (selected : BookOracle.plan? p i = some plan) :
    need plan ≤ size p ∧ need plan % plan.width = 0 ∧ (i = 0 → need plan = size p) := by
  obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp selected
  have live := (Array.getElem?_eq_some_iff.mp read).choose
  have result := List.all_eq_true.mp (capacities p) i (List.mem_range.mpr live)
  rw [selected] at result
  exact of_decide_eq_true result

attribute [local irreducible] page? words accepted rejections fields Fp128.setup? derive?

theorem derive_exhausted (p : Profile) :
    derive? p = none ↔ ∃ i, i < pages p ∧ 64 < rejections i := by
  constructor
  · intro fail
    apply Classical.byContradiction
    intro no
    have all : Ready (pages p) := by
      intro i hi
      exact (full_iff i).mpr (Nat.le_of_not_lt (fun many => no ⟨i,hi,many⟩))
    have ok := (derive_iff p (fields (pages p)).toArray).mpr ⟨all,rfl⟩
    rw [fail] at ok
    contradiction
  · rintro ⟨i,hi,many⟩
    exact Option.eq_none_iff_forall_ne_some.mpr fun out ok =>
      Nat.not_le_of_lt many ((full_iff i).mp (((derive_iff p out).mp ok).1 i hi))

structure Receipt (p : Profile) (out : Array F) : Prop where
  length : out.size = size p
  bounds : ∀ i, i < pages p → rejections i ≤ 64
  ordered : out.toList = (List.range (pages p)).flatMap words
  page : ∀ i, i < pages p → (out.extract (i*4096) (i*4096+4096)).toList = words i
  fits : ∀ i plan, BookOracle.plan? p i = some plan →
    need plan ≤ out.size ∧ need plan % plan.width = 0
  terminal : ∃ s, small? out = some s ∧ out.extract 0 65536 = s.toArray ∧
    s.toArray.toList = fields 16

theorem derive_receipt {p : Profile} {out : Array F} (ok : derive? p = some out) :
    Receipt p out := by
  obtain ⟨ready,order⟩ := (derive_iff ..).mp ok
  rw [fields] at order
  refine ⟨derive_size ok,fun i hi => (full_iff i).mp (ready i hi),order,?_,?_,small_eq ok⟩
  · intro i hi
    exact ((page_iff ..).mp (derive_page ok hi)).2
  · intro i plan pick
    rw [derive_size ok]
    exact ⟨(capacity pick).1,(capacity pick).2.1⟩

theorem receipt_iff (p : Profile) (out : Array F) : derive? p = some out ↔ Receipt p out := by
  refine ⟨derive_receipt,fun h => (derive_iff p out).mpr ⟨?_,?_⟩⟩
  · exact fun i hi => (full_iff i).mpr (h.bounds i hi)
  · rw [fields]
    exact h.ordered

theorem profile_prefix {short long : Array F} (hs : derive? .nv28 = some short)
    (hl : derive? .nv30 = some long) : long.extract 0 short.size = short := by
  apply Array.toList_inj.mp
  obtain ⟨ready,order⟩ := (derive_iff ..).mp hl
  rw [Array.toList_extract,List.extract_eq_take_drop,List.drop_zero,Nat.sub_zero,
    derive_size hs,← aligned,order,((derive_iff ..).mp hs).2]
  exact fields_take ready (by decide)

end Cryptix.CertiAkita.BookSetup
