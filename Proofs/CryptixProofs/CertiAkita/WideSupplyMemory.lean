import CryptixProofs.CertiAkita.WideSupplyBound
import CryptixProofs.CertiAkita.WideMemory

/-!
# Wide memory inputs from the raw XOR bus

The two bus hypotheses concern distinct interaction lists. The memory
bus must additionally match the full address, timestamp and five data
words on each enabled access.
-/

namespace Cryptix.CertiAkita.WideSupply

open Cryptix.CertiFRI.Stark.Model (Balanced)

variable {trace : List Row} {other : List Triple}

theorem Exact.inputs (h : Exact trace other) : WideMemory.Inputs trace :=
  ⟨fun mem on => h.memory mem on,fun mem on => h.access mem on⟩

theorem Exact.checked (h : Exact trace other) (matching : WideMemory.Exact trace) :
    WideMemory.Checked trace :=
  ⟨h.inputs,matching⟩

theorem checked (balanced : Balanced (bus trace other))
    (rows : trace.length ≤ 2^32) (extra : other.length ≤ 32 * trace.length)
    (matching : WideMemory.Exact trace) : WideMemory.Checked trace :=
  (of_balance balanced rows extra).checked matching

end Cryptix.CertiAkita.WideSupply
