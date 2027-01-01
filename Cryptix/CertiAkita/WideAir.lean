import Cryptix.CertiWHIR.Hop3Air

/-!
# Wide verifier AIR for an Akita-backed opening

The 20-column bank layout and the four shifted predecessors follow
the existing core chip. Four short limb equations are replaced at their
original positions by zero. Their high bytes are sent to the XOR lookup
table using spare slots. This applies at extension-field points as well
as Boolean rows. No v2 verifier dispatch or transcript is changed.
-/

set_option autoImplicit false

namespace Cryptix.CertiAkita.WideAir

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.Blake2b512Air Cryptix.CertiWHIR.Hop4Air

abbrev E := GoldilocksExt5

/-- Five FMA coordinates, six shared equations, eight opcode bits,
two opcode equations, ten limb equations and two index equations
precede the old three-byte delta equation. -/
def deltaSlot : Nat := 5 + 6 + 8 + 2 + 10 + 2

def residuals {F : Type} [FieldOps F] (inv32 inv2 inv256 : F)
    (point : Array F) (w : MacroRow F) (prev : ShiftIn F) : List F :=
  coreBlake2bAirResiduals inv32 point w prev ++
  [0] ++ cpuAluResiduals w ++ (cpuMemExtResiduals w).set deltaSlot 0 ++
  cpuIoResiduals w ++ sRomResiduals w ++ [0,0] ++
  dMerkleResiduals w ++ dPackResiduals inv2 inv256 w ++ dChainResiduals w

def evalAir (point : Array E) (w : MacroRow E) (prev : ShiftIn E) (zeta : E) : E :=
  foldResiduals zeta (residuals inv2_32Ext5 inv2Ext5 inv256Ext5 point w prev)

def address (w : MacroRow E) : E :=
  (w 0 0 - (w 0 1 + ext5OfNat 256 * w 0 2)) * ext5OfNat 0xFFFEFFFF00010001

def upper (x b₀ b₁ b₂ : E) : E :=
  (x - (b₀ + ext5OfNat 256 * b₁ + ext5OfNat 65536 * b₂)) * ext5OfNat 0xFFFFFEFF00000101

def step (w : MacroRow E) : E := upper (w 1 0) (w 1 12) (w 1 13) (w 1 14)
def delta (w : MacroRow E) : E := upper (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8)
def finalTime (w : MacroRow E) : E := upper (w 0 3) (w 0 4) (w 0 5) (w 0 6)

def cpu (w : MacroRow E) := selCpuAlu w + selCpuMemExt w + selCpuIo w
def enabled (w : MacroRow E) := w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13

/-- The selected mode already contributes the neutral fraction (0,1).
All modes must retain polynomial weights at a non-Boolean point. -/
def correction (α β gate high : E) : E × E :=
  (gate, gate * ((α - busFingerprint β tagXor [high,0,high]) - 1))

def addPair (a b : E × E) := (a.1 + b.1,a.2 + b.2)
def scale (s : E) (x : E × E) := (s * x.1,s * x.2)

def slot14 (α β : E) (w : MacroRow E) : E × E :=
  addPair (correction α β (selCpuMemExt w * enabled w) (delta w))
    (correction α β (selMem w) (address w))

def slot15 (α β : E) (w : MacroRow E) : E × E :=
  addPair (correction α β (cpu w) (step w))
    (correction α β (selMem w) (finalTime w))

/-- Multilinear weights for indices 1110 and 1111, with the least
significant bit folded first. -/
def foldedCorrection (α β r₀ r₁ r₂ r₃ : E) (w : MacroRow E) : E × E :=
  let both := r₁ * r₂ * r₃
  addPair (scale ((1 - r₀) * both) (slot14 α β w))
    (scale (r₀ * both) (slot15 α β w))

def evalLeaves (α β : E) (point r : Array E) (w : MacroRow E)
    (prev : ShiftIn E) : Option (E × E) := do
  if h : r.size = 4 then
    let old ← evalCore16LogupLeaves α β point r w prev
    return addPair old (foldedCorrection α β r[0] r[1] r[2] r[3] w)
  else failure

end Cryptix.CertiAkita.WideAir
