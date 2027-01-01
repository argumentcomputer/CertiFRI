import CryptixProofs.CertiAkita.WideMemoryOrder

/-!
# Address and value provenance by chronological induction

Time strictly decreases when a produced tuple is followed backwards
through an access. The remaining time to the clock limit strictly
decreases in the forward direction. The permutation gives matching
tuples even when the trace is not ordered by address or timestamp.
These are path-existence results and do not presume unique rows.
-/

namespace Cryptix.CertiAkita.WideMemory

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagMem tagMemInit)
open Cryptix.CertiWHIR.Hop4Air (selMem selCpuMemExt)
open Cryptix.CertiAkita.WideLimb

/-- A finite path from a zero-initialized memory cell. -/
inductive FromInit (trace : List Row) : Entry → Prop where
  | start {w} : w ∈ cells trace → FromInit trace (initial w)
  | advance {w} : w ∈ accesses trace → FromInit trace (old w) → FromInit trace (fresh w)

/-- A finite path to a selected final memory cell. -/
inductive ToFinal (trace : List Row) : Entry → Prop where
  | stop {w} : w ∈ cells trace → ToFinal trace (drain w)
  | follow {w} : w ∈ accesses trace → ToFinal trace (fresh w) → ToFinal trace (old w)

variable {trace : List Row} {w : Row} {e : Entry}

theorem FromInit.origin (path : FromInit trace e) :
    ∃ m ∈ cells trace, m 0 0 = e.addr := by
  induction path with
  | start hm => exact ⟨_,hm,rfl⟩
  | advance _ _ ih => exact ih

theorem ToFinal.destination (path : ToFinal trace e) :
    ∃ m ∈ cells trace, m 0 0 = e.addr := by
  induction path with
  | stop hm => exact ⟨_,hm,rfl⟩
  | follow _ _ ih => exact ih

namespace Checked

variable (h : Checked trace)
include h

theorem backward (he : e ∈ positive trace) : FromInit trace e := by
  have all : ∀ t : ℕ, ∀ x ∈ positive trace, x.time.toNat = t → FromInit trace x := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro x hx eq
      rcases produced.mp hx with ⟨m,hm,rfl⟩ | ⟨v,hv,rfl⟩
      · exact .start hm
      · have lt : (old v).time.toNat < (fresh v).time.toNat := (h.transition hv).2.2.2.1
        exact .advance hv (ih _ (lt.trans_eq eq) (old v) (h.old_produced hv) rfl)
  exact all _ _ he rfl

theorem forward (he : e ∈ negative trace) : ToFinal trace e := by
  have all : ∀ t : ℕ, ∀ x ∈ negative trace, 2^32 - x.time.toNat = t → ToFinal trace x := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro x hx eq
      rcases consumed.mp hx with ⟨m,hm,rfl⟩ | ⟨v,hv,rfl⟩
      · exact .stop hm
      · have next : fresh v ∈ negative trace :=
          h.matching.mp (produced.mpr (.inr ⟨v,hv,rfl⟩))
        have lt : (old v).time.toNat < (fresh v).time.toNat := (h.transition hv).2.2.2.1
        have limit := h.consumer_lt next
        exact .follow hv (ih (2^32 - (fresh v).time.toNat) (by omega) (fresh v) next rfl)
  exact all _ _ he rfl

theorem origin (hw : w ∈ accesses trace) :
    ∃ m ∈ cells trace, m 0 0 = address w :=
  (h.backward (h.old_produced hw)).origin

theorem address_lt (hw : w ∈ accesses trace) :
    (address w).toNat < 2^24 := by
  obtain ⟨m,hm,eq⟩ := h.origin hw
  rw [← eq]
  exact (h.toInputs.cell_bounds hm).1

/-- Every nonzero value on the selected path was produced by a store
at this address. The bound is on its successor timestamp. -/
theorem value_source (path : FromInit trace e) :
    e.value = 0 ∨ ∃ v ∈ accesses trace, v 2 10 = 1 ∧ address v = e.addr ∧
      (tsNew v).toNat ≤ e.time.toNat ∧ store v = e.value := by
  induction path with
  | start _ => exact .inl rfl
  | @advance w hw _ ih =>
    by_cases write : w 2 10 = 1
    · exact .inr ⟨w,hw,write,rfl,le_rfl,by simp only [fresh,ite_eq_left write]⟩
    have pass : (fresh w).value = (old w).value := by
      simp only [fresh,old,ite_eq_right write]
    rcases ih with zero | ⟨v,hv,storeOn,addr,le,value⟩
    · exact .inl (pass.trans zero)
    · have lt : (old w).time.toNat < (fresh w).time.toNat := (h.transition hw).2.2.2.1
      exact .inr ⟨v,hv,storeOn,addr,le.trans lt.le,value.trans pass.symm⟩

theorem old_source (hw : w ∈ accesses trace) :
    before w = 0 ∨ ∃ v ∈ accesses trace, v 2 10 = 1 ∧ address v = address w ∧
      (step v).toNat < (step w).toNat ∧ store v = before w := by
  rcases h.value_source (h.backward (h.old_produced hw)) with zero | ⟨v,hv,wr,addr,le,val⟩
  · exact .inl zero
  · have tick := (h.transition hv).2.2.1
    have upper : (tsNew v).toNat ≤ (step w).toNat := le.trans (h.transition hw).2.1
    exact .inr ⟨v,hv,wr,addr,by omega,val⟩

theorem paths (mem : w ∈ trace) (on : enabled w) :
    FromInit trace (old w) ∧ ToFinal trace (fresh w) ∧
      (w 1 3 + w 1 19).toNat < 2^24 := by
  have hw := mem_access.mpr ⟨mem,on⟩
  exact ⟨h.backward (h.old_produced hw),
    h.forward (h.matching.mp (produced.mpr (.inr ⟨w,hw,rfl⟩))),h.address_lt hw⟩

end Checked
end Cryptix.CertiAkita.WideMemory
