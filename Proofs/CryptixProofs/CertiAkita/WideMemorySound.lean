import CryptixProofs.CertiAkita.WideMemoryGlobal
import CryptixProofs.CertiAkita.WideMemoryLatest

/-!
# Memory guarantees obtained from the wide lookup balances

All times and addresses below are canonical Goldilocks representatives.
The field address is the sum of the register and immediate. The proof
does not require that adding their integer representatives is carry-free.
Interpreting the resulting memory operations as the instructions of an
enforced program requires separate CPU and ROM constraints.
-/

namespace Cryptix.CertiAkita.WideMemory

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagMem tagMemInit)
open Cryptix.CertiWHIR.Hop4Air (selMem selCpuMemExt)
open Cryptix.CertiAkita.WideLimb

open Cryptix.CertiFRI.Stark.Model (Balanced)

structure Sound (trace : List Row) (size : ℕ) : Prop where
  coverage : (addresses trace).Perm (List.range size)
  times : ∀ {w}, w ∈ trace → enabled w →
    Prior (memPrev w) ∧
    (dt w).toNat = (step w).toNat - (memPrev w).toNat ∧
    (memPrev w).toNat ≤ (step w).toNat ∧
    (tsNew w).toNat = (step w).toNat + 1 ∧
    (memPrev w).toNat < (tsNew w).toNat ∧ (tsNew w).toNat < 2^32 ∧
    (step w).toNat < 2^32 - 1
  bounds : ∀ {w}, w ∈ trace → enabled w → (address w).toNat < size
  separate : ∀ {v w}, v ∈ accesses trace → w ∈ accesses trace →
    address v = address w → v ≠ w →
    (tsNew v).toNat ≤ (memPrev w).toNat ∨ (tsNew w).toNat ≤ (memPrev v).toNat
  read : ∀ {w}, w ∈ trace → enabled w →
    Latest trace (address w) (step w).toNat (before w)
  final : ∀ {m}, m ∈ trace → cell m →
    Latest trace (m 0 0) (2^32) (drain m).value
  unique : ∀ {addr t x y}, Latest trace addr t x → Latest trace addr t y → x = y

variable {trace : List Row} {size : ℕ}

theorem Checked.sound (h : Checked trace) (init : InitExact trace size) (fit : size ≤ 2^24) :
    Sound trace size where
  coverage := h.toInputs.addresses_perm init fit
  times mem on := h.enabled_order mem on
  bounds mem on := h.in_bounds init fit mem on
  separate left right addr ne := h.no_overlap init fit left right addr ne
  read mem on := h.latest_before init fit (mem_access.mpr ⟨mem,on⟩)
  final mem on := h.latest_final init fit (mem_cell.mpr ⟨mem,on⟩)
  unique x y := h.latest_unique init fit x y

theorem sound_of_exact (inputs : Inputs trace) (memory : Exact trace)
    (init : InitExact trace size) (fit : size ≤ 2^24) : Sound trace size :=
  Checked.sound ⟨inputs,memory⟩ init fit

theorem sound_of_global {other : List WideSupply.Triple} {rest all : List Item}
    (layout : Layout trace size other rest all) (balanced : Balanced all)
    (rows : trace.length ≤ 2^32) (extra : other.length ≤ 32 * trace.length)
    (fit : size ≤ 2^24) : Sound trace size := by
  obtain ⟨h,init⟩ := checked_of_global layout balanced rows extra
  exact h.sound init fit

end Cryptix.CertiAkita.WideMemory
