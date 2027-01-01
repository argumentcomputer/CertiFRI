import CryptixProofs.CertiAkita.WideSupply
import Cryptix.CertiAkita.WideAir

/-!
# Row selectors retained by the wide residual list

The core table has its own subselector list order. Its global
selector equations identify the legacy table selector and the core
selector. The existing one-hot theorem then applies to the reordered
list. A non-table row disables every CPU and memory gate.
-/

namespace Cryptix.CertiAkita.WideSupply

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.Hop4Air (selCpuAlu selCpuMemExt selCpuIo selMem cpuMemExtResiduals)
open Cryptix.CertiWHIR.Blake2b512Air (coreSTSubSelectorResiduals coreBlake2bAirResiduals ShiftIn)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (toZMod_injective coreGlobalSelector_partition
  sTSubSelector_partition)

structure Selectors (w : Row) : Prop where
  top : ∀ r ∈ coreGlobalSelectorResiduals w, r = Goldilocks.zero
  sub : ∀ r ∈ coreSTSubSelectorResiduals w, r = Goldilocks.zero
  mem : ∀ r ∈ (cpuMemExtResiduals w).set WideAir.deltaSlot 0, r = Goldilocks.zero

variable {w : Row} {inv32 inv2 inv256 : Goldilocks} {point : Array Goldilocks}
    {prev : ShiftIn Goldilocks}

theorem selectors (ok : ∀ r ∈ WideAir.residuals inv32 inv2 inv256 point w prev,
    r = Goldilocks.zero) : Selectors w := by
  constructor
  · intro r mem
    exact ok r (by simp [WideAir.residuals,coreBlake2bAirResiduals,mem])
  · intro r mem
    exact ok r (by simp [WideAir.residuals,coreBlake2bAirResiduals,mem])
  · intro r mem
    exact ok r (by simp [WideAir.residuals,mem])

def mode (w : Row) (j : Fin 13) := selTCore w * selTSub w j

def lut (w : Row) := selTCore w * selSubLut w

def stepGate (w : Row) := selCpuAlu w + selCpuMemExt w + selCpuIo w

def memFlag (w : Row) := w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13

def deltaGate (w : Row) := selCpuMemExt w * memFlag w

/-- The coefficient is the exact indicator on the Boolean trace. -/
def Gate (x : Goldilocks) (on : Prop) := (on → x = 1) ∧ (¬on → x = 0)

private theorem left_zero (x : Goldilocks) : (0 : Goldilocks) * x = 0 := by
  apply toZMod_injective
  rw [Goldilocks.toZMod_mul,Goldilocks.toZMod_zero,zero_mul]

private theorem left_one (x : Goldilocks) : (1 : Goldilocks) * x = x := by
  apply toZMod_injective
  rw [Goldilocks.toZMod_mul,Goldilocks.toZMod_one,one_mul]

namespace Selectors

variable (h : Selectors w)
include h

theorem partition :
    ((lut w = 0 ∨ lut w = 1) ∧ ∀ j, mode w j = 0) ∨
    (lut w = 0 ∧ ∃ k, mode w k = 1 ∧ ∀ j, j ≠ k → mode w j = 0) := by
  obtain ⟨_,eq,top⟩ := coreGlobalSelector_partition w h.top
  have binary : selTCore w = 0 ∨ selTCore w = 1 := by
    rcases top with ⟨_,_,_,a⟩|⟨_,_,_,a⟩|⟨_,_,_,a⟩|⟨_,_,_,a⟩
    · exact .inl a
    · exact .inl a
    · exact .inl a
    · exact .inr a
  rcases binary with off|on
  · left
    refine ⟨.inl ?_,fun j => ?_⟩
    · rw [lut,off,left_zero]
    · rw [mode,off,left_zero]
  have residual : ∀ r ∈ sTSubSelectorResiduals w, r = Goldilocks.zero := by
    intro r hr
    rw [sTSubSelectorResiduals,eq] at hr
    apply h.sub
    rw [coreSTSubSelectorResiduals]
    rcases List.mem_cons.mp hr with first|rest
    · exact List.mem_append_right _ (List.mem_singleton.mpr first)
    · exact List.mem_append_left _ rest
  rcases sTSubSelector_partition w (eq.trans on) residual with ⟨table,rest⟩|⟨table,k,⟨hk,left⟩,_⟩
  · left
    simp only [lut,mode,on,left_one]
    exact ⟨.inr table,rest⟩
  · right
    simp only [lut,mode,on,left_one]
    exact ⟨table,k,hk,left⟩

theorem binary (k : Fin 13) : mode w k = 0 ∨ mode w k = 1 := by
  rcases h.partition with ⟨_,none⟩|⟨_,j,active,rest⟩
  · exact .inl (none k)
  by_cases eq : k = j
  · exact .inr (eq.symm ▸ active)
  · exact .inl (rest k eq)

theorem apart {k j : Fin 13} (active : mode w k = 1) (diff : j ≠ k) : mode w j = 0 := by
  rcases h.partition with ⟨_,none⟩|⟨_,i,_,rest⟩
  · exact none j
  have eq : k = i := by
    by_contra ne
    exact absurd ((rest k ne).symm.trans active) (by decide : (0 : Goldilocks) ≠ 1)
  exact rest j (eq ▸ diff)

theorem cpu_gate : Gate (stepGate w) (cpuOn w) := by
  change Gate (mode w 0 + mode w 1 + mode w 2)
    (mode w 0 = 1 ∨ mode w 1 = 1 ∨ mode w 2 = 1)
  constructor
  · rintro (a|b|c)
    · rw [a,h.apart (j := 1) a (by decide),h.apart (j := 2) a (by decide)]
      decide
    · rw [b,h.apart (j := 0) b (by decide),h.apart (j := 2) b (by decide)]
      decide
    · rw [c,h.apart (j := 0) c (by decide),h.apart (j := 1) c (by decide)]
      decide
  · intro off
    have a := (h.binary 0).resolve_right (fun e => off (.inl e))
    have b := (h.binary 1).resolve_right (fun e => off (.inr (.inl e)))
    have c := (h.binary 2).resolve_right (fun e => off (.inr (.inr e)))
    rw [a,b,c]
    decide

theorem cell_gate : Gate (selMem w) (cell w) :=
  ⟨fun on => on,fun off => (h.binary 4).resolve_right off⟩

theorem exclusive (on : cpuOn w) : ¬cell w := by
  have off : mode w 4 = 0 := by
    rcases on with a|b|c
    · exact h.apart (k := 0) a (by decide)
    · exact h.apart (k := 1) b (by decide)
    · exact h.apart (k := 2) c (by decide)
  intro mem
  exact absurd (off.symm.trans mem) (by decide : (0 : Goldilocks) ≠ 1)

end Selectors
end Cryptix.CertiAkita.WideSupply
