import CryptixProofs.CertiAkita.WideSupplyBus

/-!
# Wide CPU and memory checks from the exact raw XOR bus

Row selectors are the CoreChip selectors. An enabled operation asks
for every low byte and for the derived high byte. Additional positive
XOR demands, for example from the hash gadget, are arbitrary. A table
row supplies all sixteen tuples with their actual coefficients.

The reduction assumes exact balance on the expanded bus and the
indicated row enables. It leaves deriving those enables from the AIR
and deriving exact bus balance from sampled LogUp checks explicit.
-/

noncomputable section
namespace Cryptix.CertiAkita.WideSupply

open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Stark.Model (Balanced fpPoly)
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagXor selTCore selSubLut)
open Cryptix.CertiWHIR.Hop4Air (selCpuAlu selCpuMemExt selCpuIo selMem)
open Cryptix.CertiWHIR.Blake2b512Air (xorLutTriple)
open Cryptix.CertiWHIR.Exec.Blake2b512AirSound (xorLutTriple_sound)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (toZMod_ofNat toZMod_injective
  balanced_mem_of_positive_query fpPoly_eq_iff_of_length_eq)
open WideLimb (Checked24 Checked32 addressHigh upperByte32 supplied rowBits row_bit)
open scoped Classical

def cpuOn (w : Row) : Prop :=
  selCpuAlu w = 1 ∨ selCpuMemExt w = 1 ∨ selCpuIo w = 1

def enabled (w : Row) : Prop :=
  selCpuMemExt w = 1 ∧ w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1

def cell (w : Row) : Prop := selMem w = 1

def limbs24 (x a b : Goldilocks) := [a,b,addressHigh x a b]
def limbs32 (x a b c : Goldilocks) := [a,b,c,upperByte32 x a b c]

def requests (w : Row) : List Goldilocks :=
  (if cpuOn w then limbs32 (w 1 0) (w 1 12) (w 1 13) (w 1 14) else []) ++
  ((if enabled w then limbs32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8) else []) ++
   (if cell w then
      limbs24 (w 0 0) (w 0 1) (w 0 2) ++ limbs32 (w 0 3) (w 0 4) (w 0 5) (w 0 6)
    else []))

def slotsAt (p : Row × ℕ) : List Slot :=
  if selTCore p.1 * selSubLut p.1 = 1 then
    (List.finRange 16).map fun j => ⟨p.2,j,p.1 0 ⟨j.val,by omega⟩⟩
  else []

def bus (trace : List Row) (other : List Triple) :=
  items (((trace.flatMap requests).map byte) ++ other) (trace.zipIdx.flatMap slotsAt)

structure Exact (trace : List Row) (other : List Triple) : Prop where
  balanced : Balanced (bus trace other)
  short : (bus trace other).length < Goldilocks.order

private theorem from24 {x a b : Goldilocks} (all : ∀ v ∈ limbs24 x a b, supplied v) :
    Checked24 x a b :=
  ⟨all a (by simp [limbs24]),all b (by simp [limbs24]),
    all (addressHigh x a b) (by simp [limbs24])⟩

private theorem from32 {x a b c : Goldilocks} (all : ∀ v ∈ limbs32 x a b c, supplied v) :
    Checked32 x a b c :=
  ⟨all a (by simp [limbs32]),all b (by simp [limbs32]),all c (by simp [limbs32]),
    all (upperByte32 x a b c) (by simp [limbs32])⟩

variable {trace : List Row} {other : List Triple} {w : Row}

namespace Exact

variable (h : Exact trace other)
include h

theorem row (mem : w ∈ trace) {v : Goldilocks} (hit : v ∈ requests w) : supplied v := by
  have found : v ∈ trace.flatMap requests := List.mem_flatMap.mpr ⟨w,mem,hit⟩
  exact checked_byte (demands := (trace.flatMap requests).map byte ++ other)
    (table := trace.zipIdx.flatMap slotsAt) h.balanced h.short
    (List.mem_append_left _ (List.mem_map.mpr ⟨v,found,rfl⟩))

theorem cpu (mem : w ∈ trace) (on : cpuOn w) :
    Checked32 (w 1 0) (w 1 12) (w 1 13) (w 1 14) := by
  refine from32 ?_
  intro v hit
  apply h.row mem
  rw [requests,ite_eq_left on]
  exact List.mem_append_left _ hit

theorem delta (mem : w ∈ trace) (on : enabled w) :
    Checked32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8) := by
  refine from32 ?_
  intro v hit
  apply h.row mem
  rw [requests,ite_eq_left on]
  exact List.mem_append_right _ (List.mem_append_left _ hit)

theorem access (mem : w ∈ trace) (on : enabled w) :
    Checked32 (w 1 0) (w 1 12) (w 1 13) (w 1 14) ∧
      Checked32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8) :=
  ⟨h.cpu mem (.inr (.inl on.1)),h.delta mem on⟩

theorem memory (mem : w ∈ trace) (on : cell w) :
    Checked24 (w 0 0) (w 0 1) (w 0 2) ∧
      Checked32 (w 0 3) (w 0 4) (w 0 5) (w 0 6) := by
  refine ⟨from24 ?_,from32 ?_⟩
  · intro v hit
    apply h.row mem
    rw [requests,ite_eq_left on]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hit))
  · intro v hit
    apply h.row mem
    rw [requests,ite_eq_left on]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hit))

end Exact
end Cryptix.CertiAkita.WideSupply
