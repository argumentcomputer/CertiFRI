import CryptixProofs.CertiAkita.WideMemoryOrigin
import Mathlib.Data.List.Count

/-!
# Memory address coverage from the public initialization boundary

A selected memory cell consumes its address and produces the next
one on TAG_MEM_INIT. Moving the public boundary terms to the opposite
sides gives the permutation below. Its natural-number projection
fixes the entire address multiset, including multiplicities.
-/

namespace Cryptix.CertiAkita.WideMemory

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagMem tagMemInit)
open Cryptix.CertiWHIR.Hop4Air (selMem selCpuMemExt)
open Cryptix.CertiAkita.WideLimb

def InitExact (trace : List Row) (size : ℕ) :=
  ((tagMemInit,(0 : Goldilocks)) ::
    (cells trace).map (fun m => (tagMemInit,m 0 0 + 1))).Perm
  ((tagMemInit,Goldilocks.ofNat size) ::
    (cells trace).map (fun m => (tagMemInit,m 0 0)))

def addresses (trace : List Row) :=
  (cells trace).map fun m => (m 0 0).toNat

/-- With exact multiset flow, zero and successor determine the count
at every natural address by induction, even for an empty memory. -/
theorem range_of_flow {xs : List ℕ} {size : ℕ}
    (flow : (0 :: xs.map Nat.succ).Perm (size :: xs)) :
    xs.Perm (List.range size) := by
  have standard : (0 :: (List.range size).map Nat.succ).Perm (size :: List.range size) := by
    rw [←List.range_succ_eq_map,List.range_succ]
    exact List.perm_append_singleton _ _
  have transfer (i : ℕ)
      (same : (xs.map Nat.succ).count i = ((List.range size).map Nat.succ).count i) :
      xs.count i = (List.range size).count i := by
    have l := flow.count_eq i
    have r := standard.count_eq i
    rw [List.count_cons,List.count_cons,same] at l
    rw [List.count_cons,List.count_cons] at r
    exact Nat.add_right_cancel (l.symm.trans r)
  apply List.perm_iff_count.mpr
  intro i
  induction i with
  | zero =>
    apply transfer
    have none (l : List ℕ) : (l.map Nat.succ).count 0 = 0 :=
      List.count_eq_zero_of_not_mem (by simp)
    rw [none,none]
  | succ i ih =>
    apply transfer
    rw [List.count_map_of_injective _ Nat.succ Nat.succ_injective,
      List.count_map_of_injective _ Nat.succ Nat.succ_injective]
    exact ih

variable {trace : List Row} {w : Row} {e : Entry}

variable {size : ℕ} (init : InitExact trace size) (fit : size ≤ 2^24)

include init fit in
theorem Inputs.addresses_perm (h : Inputs trace) :
    (addresses trace).Perm (List.range size) := by
  have last : (Goldilocks.ofNat size).toNat = size := by
    rw [← canonical,Cryptix.CertiWHIR.Exec.Ext5AirSound.toZMod_ofNat,
      ZMod.val_natCast_of_lt (fit.trans_lt (by decide : 2^24 < Goldilocks.order))]
  have shifted : (cells trace).map (fun m => (m 0 0 + 1).toNat) =
      (addresses trace).map Nat.succ := by
    rw [addresses,List.map_map]
    refine List.map_congr_left fun m hm => ?_
    exact next_time ((h.cell_bounds hm).1.trans (by decide : 2^24 < 2^32))
  unfold InitExact at init
  have flow := init.map (fun z : ℕ × Goldilocks => z.2.toNat)
  simp only [List.map_cons,List.map_map,Function.comp_def] at flow
  rw [shifted,last] at flow
  exact range_of_flow flow

namespace Checked

variable (h : Checked trace)
include h init fit

theorem size_eq : (cells trace).length = size := by
  have count := (h.toInputs.addresses_perm init fit).length_eq
  rwa [addresses,List.length_map,List.length_range] at count

theorem distinct : (addresses trace).Nodup :=
  (h.toInputs.addresses_perm init fit).nodup_iff.mpr List.nodup_range

theorem contains (a : ℕ) :
    (∃ m ∈ cells trace, (m 0 0).toNat = a) ↔ a < size := by
  have p : a ∈ addresses trace ↔ a ∈ List.range size :=
    (h.toInputs.addresses_perm init fit).mem_iff
  simpa only [addresses,List.mem_map,List.mem_range] using p

theorem in_bounds (mem : w ∈ trace) (on : enabled w) :
    (w 1 3 + w 1 19).toNat < size := by
  obtain ⟨m,hm,eq⟩ := h.origin (mem_access.mpr ⟨mem,on⟩)
  exact (h.contains init fit _).mp ⟨m,hm,congrArg Goldilocks.toNat eq⟩

end Checked
end Cryptix.CertiAkita.WideMemory
