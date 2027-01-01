import CryptixProofs.CertiAkita.WideMemoryIntervals

/-!
# Latest-store semantics of a wide access and a final drain

A write is visible at time t if its CPU step is strictly smaller
than t. This is equivalent to its successor timestamp being at most
t. An unwritten cell supplies zero. Otherwise the most recent write
supplies its complete five-coordinate value.
-/

namespace Cryptix.CertiAkita.WideMemory

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagMem tagMemInit)
open Cryptix.CertiWHIR.Hop4Air (selMem selCpuMemExt)
open Cryptix.CertiAkita.WideLimb

def WroteBefore (trace : List Row) (a : Goldilocks) (t : ℕ) (v : Row) :=
  v ∈ accesses trace ∧ v 2 10 = 1 ∧ address v = a ∧ (step v).toNat < t

def Latest (trace : List Row) (a : Goldilocks) (t : ℕ) (value : GoldilocksExt5) :=
  (value = 0 ∧ ∀ v, ¬WroteBefore trace a t v) ∨
  ∃ v, WroteBefore trace a t v ∧ value = store v ∧
    ∀ u, WroteBefore trace a t u → (step u).toNat ≤ (step v).toNat

variable {a : Goldilocks} {t t' : ℕ} {value value' : GoldilocksExt5}

theorem Latest.extend {trace : List Row} (h : Latest trace a t value) (le : t ≤ t')
    (noNew : ∀ v, WroteBefore trace a t' v → WroteBefore trace a t v) :
    Latest trace a t' value := by
  rcases h with ⟨zero,none⟩ | ⟨v,⟨mem,flag,addr,lt⟩,eq,latest⟩
  · exact .inl ⟨zero,fun u seen => none u (noNew u seen)⟩
  · exact .inr ⟨v,⟨mem,flag,addr,lt.trans_le le⟩,eq,fun u seen => latest u (noNew u seen)⟩

namespace Checked

variable {trace : List Row} {size : ℕ} {v w m : Row} {e : Entry}
    (h : Checked trace) (init : InitExact trace size) (fit : size ≤ 2^24)
include h init fit

theorem latest_unique (x : Latest trace a t value) (y : Latest trace a t value') :
    value = value' := by
  rcases x with ⟨z,none⟩ | ⟨v,hv,eq,left⟩
  · rcases y with ⟨z',_⟩ | ⟨w,hw,_⟩
    · exact z.trans z'.symm
    · exact (none w hw).elim
  · rcases y with ⟨_,none⟩ | ⟨w,hw,eq',right⟩
    · exact (none v hv).elim
    · have same := h.unique_step init fit hv.1 hw.1
        (hv.2.2.1.trans hw.2.2.1.symm) (le_antisymm (right v hv) (left w hw))
      exact eq.trans ((congrArg store same).trans eq'.symm)

/-- A load cannot hide another store inside its time interval. -/
theorem load_visible (hw : w ∈ accesses trace) (load : w 2 10 ≠ 1)
    (seen : WroteBefore trace (address w) (tsNew w).toNat v) :
    WroteBefore trace (address w) (memPrev w).toNat v := by
  obtain ⟨hv,flag,addr,early⟩ := seen
  have ne : (step v).toNat ≠ (step w).toNat := by
    intro eq
    have same := h.unique_step init fit hv hw addr eq
    exact load ((congrArg (fun r : Row => r 2 10) same).symm.trans flag)
  have tick := (h.transition hw).2.2.1
  exact ⟨hv,flag,addr,(h.prior_step_iff init fit hv hw addr).mp (by omega)⟩

theorem current (path : FromInit trace e) :
    Latest trace e.addr e.time.toNat e.value := by
  induction path with
  | start _ =>
    refine .inl ⟨rfl,?_⟩
    intro v earlier
    exact Nat.not_lt_zero _ earlier.2.2.2
  | @advance w hw _ ih =>
    have tick := (h.transition hw).2.2.1
    change Latest trace (address w) (tsNew w).toNat (fresh w).value
    by_cases write : w 2 10 = 1
    · refine .inr ⟨w,⟨hw,write,rfl,by omega⟩,?_,?_⟩
      · simp only [fresh,ite_eq_left write]
      · intro u seen
        have bound := seen.2.2.2
        omega
    · have pass : (fresh w).value = (old w).value := by
        simp only [fresh,old,ite_eq_right write]
      rw [pass]
      exact ih.extend (h.transition hw).2.2.2.1.le
        (fun _ seen => h.load_visible init fit hw write seen)

/-- The previous value is the last store strictly before this step,
including when the current operation is itself a store. -/
theorem latest_before (hw : w ∈ accesses trace) :
    Latest trace (address w) (step w).toNat (before w) := by
  have now := h.current init fit (h.backward (h.old_produced hw))
  refine now.extend (h.transition hw).2.1 ?_
  rintro v ⟨hv,flag,addr,lt⟩
  exact ⟨hv,flag,addr,(h.prior_step_iff init fit hv hw addr).mp lt⟩

/-- The drain sees every enabled write at its address. -/
theorem latest_final (hm : m ∈ cells trace) :
    Latest trace (m 0 0) (2^32) (drain m).value := by
  have matched : drain m ∈ positive trace :=
    h.matching.mpr (consumed.mpr (.inl ⟨m,hm,rfl⟩))
  have now := h.current init fit (h.backward matched)
  refine now.extend (h.producer_lt matched).le ?_
  rintro v ⟨hv,flag,addr,_⟩
  have limit := h.drain_after init fit hv hm addr
  have tick := (h.transition hv).2.2.1
  exact ⟨hv,flag,addr,show (step v).toNat < (m 0 3).toNat by omega⟩

end Checked
end Cryptix.CertiAkita.WideMemory
