import CryptixProofs.CertiAkita.WideMemory

/-!
# Chronology from both directions of the memory permutation

Producers bound every previous timestamp by 2^32. With that premise
the checked field difference yields an ordinary integer ordering.
Every consumer then has a timestamp strictly below 2^32, so even
a last access with no later read cannot emit timestamp 2^32.
-/

namespace Cryptix.CertiAkita.WideMemory

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagMem tagMemInit)
open Cryptix.CertiWHIR.Hop4Air (selMem selCpuMemExt)
open Cryptix.CertiAkita.WideLimb

variable {trace : List Row} {w : Row} {e : Entry}

theorem Inputs.cell_bounds (h : Inputs trace) (hw : w ∈ cells trace) :
    (w 0 0).toNat < 2^24 ∧ (w 0 3).toNat < 2^32 := by
  obtain ⟨mem,on⟩ := mem_cell.mp hw
  obtain ⟨addr,time⟩ := h.memory mem on
  exact memory_record addr time

theorem Inputs.access_clock (h : Inputs trace) (hw : w ∈ accesses trace) :
    Clock (step w) ∧ Clock (dt w) := by
  obtain ⟨mem,on⟩ := mem_access.mp hw
  obtain ⟨cpu,delta⟩ := h.access mem on
  exact ⟨cpu.clock,delta.clock⟩

theorem Inputs.provenance (h : Inputs trace) (he : e ∈ positive trace) : Prior e.time := by
  rcases produced.mp he with ⟨m,_,rfl⟩ | ⟨v,hv,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨step v,(h.access_clock hv).1,rfl⟩

namespace Checked

variable (h : Checked trace)
include h

theorem old_produced (hw : w ∈ accesses trace) : old w ∈ positive trace :=
  h.matching.mpr (consumed.mpr (.inr ⟨w,hw,rfl⟩))

theorem prior (hw : w ∈ accesses trace) : Prior (memPrev w) :=
  h.toInputs.provenance (h.old_produced hw)

/-- All arithmetic on this edge is exact, including the modular
subtraction used by the difference lookup. -/
theorem transition (hw : w ∈ accesses trace) :
    (step w).toNat = (memPrev w).toNat + (dt w).toNat ∧
    (memPrev w).toNat ≤ (step w).toNat ∧
    (tsNew w).toNat = (step w).toNat + 1 ∧
    (memPrev w).toNat < (tsNew w).toNat ∧ Prior (tsNew w) := by
  obtain ⟨mem,on⟩ := mem_access.mp hw
  obtain ⟨cpu,delta⟩ := h.access mem on
  exact enabled_edge cpu (h.prior hw) delta

theorem consumer_lt (he : e ∈ negative trace) : e.time.toNat < 2^32 := by
  rcases consumed.mp he with ⟨m,hm,rfl⟩ | ⟨v,hv,rfl⟩
  · exact (h.toInputs.cell_bounds hm).2
  · exact ((h.transition hv).2.1).trans_lt (clock_lt (h.toInputs.access_clock hv).1)

theorem producer_lt (he : e ∈ positive trace) : e.time.toNat < 2^32 :=
  h.consumer_lt (h.matching.mp he)

theorem successor_lt (hw : w ∈ accesses trace) : (tsNew w).toNat < 2^32 :=
  h.producer_lt (e := fresh w) (produced.mpr (.inr ⟨w,hw,rfl⟩))

theorem ordered (hw : w ∈ accesses trace) :
    (dt w).toNat = (step w).toNat - (memPrev w).toNat ∧
    (memPrev w).toNat ≤ (step w).toNat ∧
    (tsNew w).toNat = (step w).toNat + 1 ∧
    (memPrev w).toNat < (tsNew w).toNat ∧ (tsNew w).toNat < 2^32 ∧
    (step w).toNat < 2^32 - 1 := by
  obtain ⟨eq,le,tick,lt,_⟩ := h.transition hw
  have limit := h.successor_lt hw
  exact ⟨by omega,le,tick,lt,limit,by omega⟩

theorem enabled_order (mem : w ∈ trace) (on : enabled w) :
    Prior (w 2 5) ∧
    (w 1 0 - w 2 5).toNat = (w 1 0).toNat - (w 2 5).toNat ∧
    (w 2 5).toNat ≤ (w 1 0).toNat ∧
    (w 1 0 + 1).toNat = (w 1 0).toNat + 1 ∧
    (w 2 5).toNat < (w 1 0 + 1).toNat ∧ (w 1 0 + 1).toNat < 2^32 ∧
    (w 1 0).toNat < 2^32 - 1 :=
  ⟨h.prior (mem_access.mpr ⟨mem,on⟩),h.ordered (mem_access.mpr ⟨mem,on⟩)⟩

end Checked
end Cryptix.CertiAkita.WideMemory
