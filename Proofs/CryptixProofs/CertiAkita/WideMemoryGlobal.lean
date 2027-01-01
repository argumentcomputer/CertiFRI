import CryptixProofs.CertiAkita.WideMemoryPartition

/-!
# Wide address and time soundness from one formal balance

The layout states which uncompressed interactions the selected
rows emitted and which signs the public boundaries contribute.
Only the first elements of unrelated messages matter. Their
payloads and multiplicities are unrestricted. The layout does
not require any of the three projected buses to balance.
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

theorem xor_tag (trace : List Row) (other : List WideSupply.Triple) :
    Tagged tagXor (WideSupply.bus trace other) := by
  intro it mem
  rcases List.mem_append.mp mem with m | m
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl

theorem memory_tag (trace : List Row) : Tagged tagMem (memoryItems trace) := by
  intro it mem
  rcases List.mem_append.mp mem with m | m
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl

theorem init_tag (trace : List Row) (size : ℕ) : Tagged tagMemInit (initItems trace size) := by
  intro it mem
  rcases List.mem_append.mp mem with m | m
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl

theorem distinct_tags :
    (tagMem : Fp5Model) ≠ tagXor ∧ (tagMemInit : Fp5Model) ≠ tagXor ∧
    (tagMemInit : Fp5Model) ≠ tagMem := by
  have small (a b : ℕ) (ha : a < Goldilocks.order) (hb : b < Goldilocks.order) (ne : a ≠ b) :
      (a : Fp5Model) ≠ b := fun eq => ne (Fp5Model.natCast_inj ha hb eq)
  exact ⟨small tagMem tagXor (by decide) (by decide) (by decide),
    small tagMemInit tagXor (by decide) (by decide) (by decide),
    small tagMemInit tagMem (by decide) (by decide) (by decide)⟩

structure Layout (trace : List Row) (size : ℕ) (other : List WideSupply.Triple)
    (rest all : List Item) : Prop where
  order : all.Perm (WideSupply.bus trace other ++
    (memoryItems trace ++ (initItems trace size ++ rest)))
  xorFree : Apart tagXor rest
  memoryFree : Apart tagMem rest
  initFree : Apart tagMemInit rest

variable {trace : List Row} {size : ℕ} {other : List WideSupply.Triple}
    {rest all : List Item} (layout : Layout trace size other rest all) (balanced : Balanced all)
include layout balanced

theorem balances :
    Balanced (WideSupply.bus trace other) ∧ Balanced (memoryItems trace) ∧
      Balanced (initItems trace size) := by
  obtain ⟨mx,ix,im⟩ := distinct_tags
  have mem := memory_tag trace
  have ini := init_tag trace size
  have split := permuted layout.order balanced
  obtain ⟨bytes,left⟩ := split_balance (xor_tag trace other)
    ((mem.apart mx).append ((ini.apart ix).append layout.xorFree)) split
  obtain ⟨memory,right⟩ := split_balance mem ((ini.apart im).append layout.memoryFree) left
  exact ⟨bytes,memory,(split_balance ini layout.initFree right).1⟩

variable (rows : trace.length ≤ 2^32) (extra : other.length ≤ 32 * trace.length)
include rows extra

theorem checked_of_global : Checked trace ∧ InitExact trace size := by
  obtain ⟨bytes,memory,boundary⟩ := balances layout balanced
  exact checked_of_balance rows extra bytes memory boundary

theorem access_of_global (fit : size ≤ 2^24) {w : Row} (mem : w ∈ trace) (on : enabled w) :
    (w 1 3 + w 1 19).toNat < size ∧
    (w 1 0 - w 2 5).toNat = (w 1 0).toNat - (w 2 5).toNat ∧
    (w 2 5).toNat ≤ (w 1 0).toNat ∧
    (w 1 0 + 1).toNat = (w 1 0).toNat + 1 ∧
    (w 2 5).toNat < (w 1 0 + 1).toNat ∧ (w 1 0 + 1).toNat < 2^32 ∧
    (w 1 0).toNat < 2^32 - 1 := by
  obtain ⟨bytes,memory,boundary⟩ := balances layout balanced
  exact access_of_balance rows extra bytes memory boundary fit mem on

end Cryptix.CertiAkita.WideMemory
