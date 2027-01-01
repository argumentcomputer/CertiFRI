import CryptixProofs.CertiAkita.WideLimbBridge
import Cryptix.CertiWHIR.Hop4Air
import Mathlib.Data.List.Perm.Basic

/-!
# The exact wide CPU memory bus

The two lists retain the address, timestamp and all five value
coordinates of every selected TAG_MEM tuple. A zero-initialized
memory row produces an initial tuple and consumes a final tuple.
Each enabled access consumes an old tuple and produces a load or
store tuple. The hypothesis concerns the lists before fingerprinting.
It keeps selector and LogUp soundness separate from memory ordering.
-/

namespace Cryptix.CertiAkita.WideMemory

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR.Ext5Air (MacroRow tagMem tagMemInit)
open Cryptix.CertiWHIR.Hop4Air (selMem selCpuMemExt)
open Cryptix.CertiAkita.WideLimb

abbrev Row := MacroRow Goldilocks

abbrev cell (w : Row) := selMem w = 1

abbrev enabled (w : Row) :=
  selCpuMemExt w = 1 ∧ w 2 9 + w 2 10 + w 2 11 + w 2 12 + w 2 13 = 1

def cells (trace : List Row) := trace.filter fun w => decide (cell w)
def accesses (trace : List Row) := trace.filter fun w => decide (enabled w)

def address (w : Row) := w 1 3 + w 1 19
def step (w : Row) := w 1 0
def memPrev (w : Row) := w 2 5
def tsNew (w : Row) := step w + 1
def dt (w : Row) := step w - memPrev w

def before (w : Row) : GoldilocksExt5 :=
  ⟨w 0 5,w 0 6,w 0 7,w 0 8,w 0 9⟩

def store (w : Row) : GoldilocksExt5 :=
  ⟨w 2 0,w 2 1,w 2 2,w 2 3,w 2 4⟩

structure Entry where
  addr : Goldilocks
  time : Goldilocks
  value : GoldilocksExt5

def Entry.tagged (e : Entry) : ℕ × List Goldilocks :=
  (tagMem,[e.addr,e.time,e.value.c0,e.value.c1,e.value.c2,e.value.c3,e.value.c4])

theorem Entry.tagged_injective : Function.Injective Entry.tagged := by
  rintro ⟨a,t,⟨x₀,x₁,x₂,x₃,x₄⟩⟩ ⟨b,u,⟨y₀,y₁,y₂,y₃,y₄⟩⟩ h
  simpa [Entry.tagged] using h

def initial (w : Row) : Entry := ⟨w 0 0,0,0⟩

def drain (w : Row) : Entry :=
  ⟨w 0 0,w 0 3,⟨w 0 7,w 0 8,w 0 9,w 0 10,w 0 11⟩⟩

def old (w : Row) : Entry := ⟨address w,memPrev w,before w⟩

def fresh (w : Row) : Entry :=
  ⟨address w,tsNew w,if w 2 10 = 1 then store w else before w⟩

def positive (trace : List Row) :=
  (cells trace).map initial ++ (accesses trace).map fresh

def negative (trace : List Row) :=
  (cells trace).map drain ++ (accesses trace).map old

def Exact (trace : List Row) :=
  ((positive trace).map Entry.tagged).Perm ((negative trace).map Entry.tagged)

structure Inputs (trace : List Row) : Prop where
  memory : ∀ {w}, w ∈ trace → cell w →
    Checked24 (w 0 0) (w 0 1) (w 0 2) ∧ Checked32 (w 0 3) (w 0 4) (w 0 5) (w 0 6)
  access : ∀ {w}, w ∈ trace → enabled w →
    Checked32 (w 1 0) (w 1 12) (w 1 13) (w 1 14) ∧
      Checked32 (w 1 0 - w 2 5) (w 2 6) (w 2 7) (w 2 8)

structure Checked (trace : List Row) : Prop extends Inputs trace where
  bus : Exact trace

variable {trace : List Row} {w : Row} {e : Entry}

theorem exact_iff : Exact trace ↔ (positive trace).Perm (negative trace) :=
  List.map_perm_map_iff Entry.tagged_injective

theorem mem_cell : w ∈ cells trace ↔ w ∈ trace ∧ cell w := by
  simp only [cells,List.mem_filter,decide_eq_true_eq]

theorem mem_access : w ∈ accesses trace ↔ w ∈ trace ∧ enabled w := by
  simp only [accesses,List.mem_filter,decide_eq_true_eq]

theorem produced : e ∈ positive trace ↔
    (∃ w ∈ cells trace, initial w = e) ∨ (∃ w ∈ accesses trace, fresh w = e) := by
  simp only [positive,List.mem_append,List.mem_map]

theorem consumed : e ∈ negative trace ↔
    (∃ w ∈ cells trace, drain w = e) ∨ (∃ w ∈ accesses trace, old w = e) := by
  simp only [negative,List.mem_append,List.mem_map]

theorem Checked.matching (h : Checked trace) : e ∈ positive trace ↔ e ∈ negative trace :=
  (exact_iff.mp h.bus).mem_iff

end Cryptix.CertiAkita.WideMemory
