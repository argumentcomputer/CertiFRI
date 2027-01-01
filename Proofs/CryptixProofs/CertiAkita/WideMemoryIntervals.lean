import CryptixProofs.CertiAkita.WideMemoryCut

/-!
# Disjoint memory intervals and the final drain

Each access occupies the half-open interval from its previous
timestamp through its CPU step. Simultaneous occupancy forces
the same access. No access at that address can extend beyond
a selected drain.
-/

namespace Cryptix.CertiAkita.WideMemory

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagMem tagMemInit)
open Cryptix.CertiWHIR.Hop4Air (selMem selCpuMemExt)
open Cryptix.CertiAkita.WideLimb

namespace Checked

variable {trace : List Row} {size : ℕ} {v w m : Row} {e : Entry}
    (h : Checked trace) (init : InitExact trace size) (fit : size ≤ 2^24)
include h init fit

theorem overlap (hv : v ∈ accesses trace) (hw : w ∈ accesses trace)
    (addr : address v = address w)
    (vw : (memPrev v).toNat < (tsNew w).toNat)
    (wv : (memPrev w).toNat < (tsNew v).toNat) : v = w := by
  have ltV := (h.transition hv).2.2.2.1
  have ltW := (h.transition hw).2.2.2.1
  let t := max (memPrev v).toNat (memPrev w).toNat
  apply h.unique_crossing init fit (a := (address w).toNat) (t := t) hv hw
  · exact (crosses_iff ..).mpr ⟨congrArg Goldilocks.toNat addr,le_max_left _ _,max_lt ltV wv⟩
  · exact (crosses_iff ..).mpr ⟨rfl,le_max_right _ _,max_lt vw ltW⟩

theorem no_overlap (hv : v ∈ accesses trace) (hw : w ∈ accesses trace)
    (addr : address v = address w) (ne : v ≠ w) :
    (tsNew v).toNat ≤ (memPrev w).toNat ∨ (tsNew w).toNat ≤ (memPrev v).toNat := by
  by_contra neither
  obtain ⟨l,r⟩ := not_or.mp neither
  exact ne (h.overlap init fit hv hw addr (lt_of_not_ge r) (lt_of_not_ge l))

theorem unique_step (hv : v ∈ accesses trace) (hw : w ∈ accesses trace)
    (addr : address v = address w) (eq : (step v).toNat = (step w).toNat) :
    v = w := by
  obtain ⟨_,leV,tickV,_⟩ := h.transition hv
  obtain ⟨_,leW,tickW,_⟩ := h.transition hw
  exact h.overlap init fit hv hw addr (by omega) (by omega)

theorem before_le (hv : v ∈ accesses trace) (hw : w ∈ accesses trace)
    (addr : address v = address w) (lt : (step v).toNat < (step w).toNat) :
    (tsNew v).toNat ≤ (memPrev w).toNat := by
  have ne : v ≠ w := by rintro rfl; exact lt_irrefl _ lt
  have leV := (h.transition hv).2.1
  have tickW := (h.transition hw).2.2.1
  exact (h.no_overlap init fit hv hw addr ne).resolve_right (by omega)

theorem prior_step_iff (hv : v ∈ accesses trace) (hw : w ∈ accesses trace)
    (addr : address v = address w) :
    (step v).toNat < (step w).toNat ↔ (step v).toNat < (memPrev w).toNat := by
  constructor
  · intro lt
    have earlier := h.before_le init fit hv hw addr lt
    have tickV := (h.transition hv).2.2.1
    omega
  · intro lt
    exact lt.trans_le (h.transition hw).2.1

theorem drain_after (hw : w ∈ accesses trace) (hm : m ∈ cells trace)
    (addr : address w = m 0 0) :
    (tsNew w).toNat ≤ (m 0 3).toNat := by
  let t := (step w).toNat
  let a := (address w).toNat
  obtain ⟨_,le,tick,_⟩ := h.transition hw
  have hit : 0 < (accesses trace).countP (crosses a t) :=
    List.countP_pos_iff.mpr ⟨w,hw,(crosses_iff ..).mpr ⟨rfl,le,by unfold t; omega⟩⟩
  by_contra no
  have early : (m 0 3).toNat ≤ t := by unfold t; omega
  have ended : 0 < ((cells trace).map drain).countP (through a t) :=
    List.countP_pos_iff.mpr ⟨drain m,List.mem_map.mpr ⟨m,hm,rfl⟩,
      (through_iff ..).mpr ⟨congrArg Goldilocks.toNat addr.symm,early⟩⟩
  have bound := h.cut_le init fit a t
  omega

end Checked
end Cryptix.CertiAkita.WideMemory
