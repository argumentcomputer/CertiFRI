import CryptixProofs.CertiAkita.WideSupplySelector
import CryptixProofs.CertiWHIR.Exec.Hop4AirSound

/-!
# Memory-enabled opcodes of the wide CPU

The old three-byte delta equality is replaced at position 33.
Positions 11 through 20, including the eight opcode bits, their
sum and the opcode equation, are untouched. They determine whether
the field in slot 14 has multiplicity one.
-/

namespace Cryptix.CertiAkita.WideSupply

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.Hop4Air (selCpuAlu selCpuMemExt selCpuIo selMem cpuMemExtResiduals)
open Cryptix.CertiWHIR.Blake2b512Air (coreSTSubSelectorResiduals coreBlake2bAirResiduals ShiftIn)
open Cryptix.CertiWHIR.Exec.Ext5AirSound (toZMod_injective coreGlobalSelector_partition
  sTSubSelector_partition)

open Cryptix.CertiFRI (fieldOfNat)
open Cryptix.CertiWHIR.Exec.Hop4AirSound
  (gl_mul_eq_zero_of_one gl_mul_sub_one_eq_zero gl_toZMod_sub_eq_zero gl_oneHot_unique)

def flag (w : Row) (i : Fin 8) := w 2 ⟨9 + i.val,by omega⟩

def sum8 (v : Fin 8 → Goldilocks) :=
  v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7

def op8 (v : Fin 8 → Goldilocks) :=
  fieldOfNat 10 + v 1 + fieldOfNat 2 * v 2 + fieldOfNat 3 * v 3 +
    fieldOfNat 4 * v 4 + fieldOfNat 5 * v 5 + fieldOfNat 6 * v 6 + fieldOfNat 7 * v 7

def opcodeTerms (w : Row) :=
  ((List.finRange 8).map fun k => selCpuMemExt w * flag w k * (flag w k - 1)) ++
    [selCpuMemExt w * (sum8 (flag w) - 1),selCpuMemExt w * (w 1 15 - op8 (flag w))]

private theorem window {α : Type} (a b c d e f g : List α) (v : α)
    (ha : a.length = 5) (hb : b.length = 6) (hc : c.length = 8) (hd : d.length = 2) :
    (((a ++ b ++ c ++ d ++ e ++ f ++ g).set WideAir.deltaSlot v).drop 11).take 10 =
      c ++ d := by
  have front : (a ++ b).length = 11 := by rw [List.length_append,ha,hb]
  have leading : (a ++ b ++ c ++ d).length = 11 + 10 := by
    rw [List.length_append,List.length_append,front,hc,hd]
  rw [List.take_drop,List.take_set_of_le (by decide : 11+10 ≤ WideAir.deltaSlot),
    List.append_assoc (a ++ b ++ c ++ d) e f,
    List.append_assoc (a ++ b ++ c ++ d) (e ++ f) g,List.take_left' leading,
    List.append_assoc (a ++ b) c d,List.drop_left' front]

theorem opcode_prefix (w : Row) :
    (((cpuMemExtResiduals w).set WideAir.deltaSlot 0).drop 11).take 10 = opcodeTerms w := by
  unfold cpuMemExtResiduals opcodeTerms
  refine window _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> rfl

private theorem add_eight {M : Type} [AddMonoid M] (v : Fin 8 → M) :
    ((List.finRange 8).map v).sum =
      v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 := by
  rw [show List.finRange 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]

private theorem project_sum (v : Fin 8 → Goldilocks) (xs : List (Fin 8)) :
    (xs.map v).sum.toZMod = (xs.map fun i => (v i).toZMod).sum := by
  induction xs with
  | nil => exact Goldilocks.toZMod_zero
  | cons i xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Goldilocks.toZMod_add,ih]

private theorem sum_eq (v : Fin 8 → Goldilocks) :
    ((List.finRange 8).map v).sum = sum8 v := by
  apply toZMod_injective
  rw [project_sum,add_eight,sum8]
  simp only [Goldilocks.toZMod_add]

variable {w : Row}

namespace Selectors

variable (h : Selectors w)
include h

theorem opcode_terms : ∀ r ∈ opcodeTerms w, r = Goldilocks.zero := by
  intro r mem
  rw [←opcode_prefix] at mem
  exact h.mem r (List.mem_of_mem_drop (List.mem_of_mem_take mem))

theorem one_hot (on : selCpuMemExt w = 1) :
    ∃ k : Fin 8, ∀ j : Fin 8, flag w j = if j = k then 1 else 0 := by
  have bools (k : Fin 8) : flag w k = 0 ∨ flag w k = 1 := by
    have eq : selCpuMemExt w * flag w k * (flag w k - 1) = Goldilocks.zero :=
      h.opcode_terms _ (List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩))
    apply gl_mul_sub_one_eq_zero
    apply toZMod_injective
    have hz := congrArg Goldilocks.toZMod eq
    simpa only [on,Goldilocks.toZMod_mul,Goldilocks.toZMod_one,one_mul] using hz
  have total : ((List.finRange 8).map (flag w)).sum = 1 := by
    rw [sum_eq]
    exact gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one on
      (h.opcode_terms _ (List.mem_append_right _ List.mem_cons_self)))
  obtain ⟨k,hk,others⟩ := gl_oneHot_unique (by decide) (flag w) bools total
  refine ⟨k,fun j => ?_⟩
  by_cases e : j = k
  · rw [ite_eq_left e,e,hk]
  · rw [ite_eq_right e,others _ e]

theorem opcode (on : selCpuMemExt w = 1) :
    ∃ k : Fin 8, w 1 15 = Goldilocks.ofNat (10+k.val) ∧
      memFlag w = if k.val < 5 then 1 else 0 := by
  obtain ⟨k,value⟩ := h.one_hot on
  have term : selCpuMemExt w * (w 1 15 - op8 (flag w)) = Goldilocks.zero :=
    h.opcode_terms _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have eq := gl_toZMod_sub_eq_zero (gl_mul_eq_zero_of_one on term)
  refine ⟨k,?_,?_⟩
  · rw [eq,op8,value 1,value 2,value 3,value 4,value 5,value 6,value 7]
    fin_cases k <;> decide
  · change flag w 0 + flag w 1 + flag w 2 + flag w 3 + flag w 4 = _
    rw [value 0,value 1,value 2,value 3,value 4]
    fin_cases k <;> decide

theorem delta_gate : Gate (deltaGate w) (enabled w) := by
  constructor
  · rintro ⟨a,b⟩
    change memFlag w = 1 at b
    rw [deltaGate,a,b]
    decide
  · intro off
    have bools : selCpuMemExt w = 0 ∨ selCpuMemExt w = 1 := h.binary 1
    rcases bools with z|on
    · apply toZMod_injective
      rw [deltaGate,z,Goldilocks.toZMod_mul,Goldilocks.toZMod_zero,zero_mul]
    obtain ⟨k,_,eq⟩ := h.opcode on
    by_cases lt : k.val < 5
    · rw [ite_eq_left lt] at eq
      exact (off ⟨on,eq⟩).elim
    rw [ite_eq_right lt] at eq
    rw [deltaGate,on,eq]
    decide

end Selectors
end Cryptix.CertiAkita.WideSupply
