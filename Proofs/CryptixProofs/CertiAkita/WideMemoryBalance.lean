import CryptixProofs.CertiAkita.WideMemoryMultiplicity
import CryptixProofs.CertiAkita.WideMemorySize
import CryptixProofs.CertiAkita.WideSupplyMemory

/-!
# Recover the wide memory permutations from formal LogUp balances

TAG_MEM messages have seven coordinates following the tag. The
initialization flow has one. The public start and end of the flow
appear on opposite sides of the equality. The three balances here
are for the isolated interaction lists, before sampling bus points.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideMemory

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagMem tagMemInit)
open Cryptix.CertiWHIR.Hop4Air (selMem selCpuMemExt)
open Cryptix.CertiAkita.WideLimb

open Cryptix.CertiFRI.Stark.Model (Balanced)
open WideSupply (embed embed_injective)
open scoped Classical

def Entry.encode (e : Entry) : List Fp5Model :=
  [tagMem,embed e.addr,embed e.time,embed e.value.c0,embed e.value.c1,
    embed e.value.c2,embed e.value.c3,embed e.value.c4]

theorem Entry.encode_injective : Function.Injective Entry.encode := by
  rintro ⟨a,t,⟨x₀,x₁,x₂,x₃,x₄⟩⟩ ⟨b,u,⟨y₀,y₁,y₂,y₃,y₄⟩⟩ h
  simpa [Entry.encode,embed_injective.eq_iff] using h

def initCode (addr : Goldilocks) : List Fp5Model := [tagMemInit,embed addr]

theorem initCode_injective : Function.Injective initCode := by
  intro x y h
  simpa [initCode,embed_injective.eq_iff] using h

def memoryItems (trace : List Row) :=
  signed Entry.encode (positive trace) (negative trace)

def initItems (trace : List Row) (size : ℕ) :=
  signed initCode (0 :: (cells trace).map fun w => w 0 0 + 1)
    (Goldilocks.ofNat size :: (cells trace).map fun w => w 0 0)

variable {trace : List Row} {size : ℕ}

theorem short (rows : trace.length ≤ 2^32) :
    (cells trace).length + (accesses trace).length < Goldilocks.order ∧
    (cells trace).length + 1 < Goldilocks.order := by
  have c : (cells trace).length ≤ trace.length :=
    List.length_filter_le (fun w => decide (cell w)) trace
  have a : (accesses trace).length ≤ trace.length :=
    List.length_filter_le (fun w => decide (enabled w)) trace
  unfold Goldilocks.order
  omega

theorem memory_exact (rows : trace.length ≤ 2^32) (balance : Balanced (memoryItems trace)) :
    Exact trace := by
  apply exact_iff.mpr
  refine perm_of_balance Entry.encode Entry.encode_injective (fun _ _ => rfl) ?_ ?_ balance
  · simpa only [positive,List.length_append,List.length_map] using (short rows).1
  · simpa only [negative,List.length_append,List.length_map] using (short rows).1

theorem init_exact (rows : trace.length ≤ 2^32) (balance : Balanced (initItems trace size)) :
    InitExact trace size := by
  unfold initItems at balance
  have lengths (addr : Goldilocks) (next : Row → Goldilocks) :
      (addr :: (cells trace).map next).length < Goldilocks.order := by
    rw [List.length_cons,List.length_map]
    exact (short rows).2
  have permutation := perm_of_balance initCode initCode_injective (fun _ _ => rfl)
    (lengths _ _) (lengths _ _) balance
  have tagged := permutation.map (fun x : Goldilocks => (tagMemInit,x))
  simpa only [InitExact,List.map_cons,List.map_map,Function.comp_def] using tagged

theorem checked_of_balance {other : List WideSupply.Triple}
    (rows : trace.length ≤ 2^32) (extra : other.length ≤ 32 * trace.length)
    (bytes : Balanced (WideSupply.bus trace other))
    (memory : Balanced (memoryItems trace))
    (boundary : Balanced (initItems trace size)) :
    Checked trace ∧ InitExact trace size :=
  ⟨WideSupply.checked bytes rows extra (memory_exact rows memory),init_exact rows boundary⟩

theorem access_of_balance {other : List WideSupply.Triple}
    (rows : trace.length ≤ 2^32) (extra : other.length ≤ 32 * trace.length)
    (bytes : Balanced (WideSupply.bus trace other))
    (memory : Balanced (memoryItems trace))
    (boundary : Balanced (initItems trace size)) (fit : size ≤ 2^24)
    {w : Row} (mem : w ∈ trace) (on : enabled w) :
    (w 1 3 + w 1 19).toNat < size ∧
    (w 1 0 - w 2 5).toNat = (w 1 0).toNat - (w 2 5).toNat ∧
    (w 2 5).toNat ≤ (w 1 0).toNat ∧
    (w 1 0 + 1).toNat = (w 1 0).toNat + 1 ∧
    (w 2 5).toNat < (w 1 0 + 1).toNat ∧ (w 1 0 + 1).toNat < 2^32 ∧
    (w 1 0).toNat < 2^32 - 1 := by
  obtain ⟨h,init⟩ := checked_of_balance rows extra bytes memory boundary
  exact ⟨h.in_bounds init fit mem on,(h.enabled_order mem on).2⟩

end Cryptix.CertiAkita.WideMemory
