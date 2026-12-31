import CryptixProofs.CertiAkita.MeterBits

/-!
# In-place bit masking with two NAND instructions

The control may alias a target. Repeated targets retain the same
masked value. An entire packet slot takes one mask for the presence
bit and eight for the data. No extra memory is used.
-/

namespace Cryptix.CertiAkita.Meter.Compile

variable {n cap : ℕ}

def mask (control dst : Fin n) : List (BitOp n) :=
  [.nand dst control dst,.nand dst dst dst]

theorem mask_run (control dst : Fin n) (s : Word n) (x : Fin n) :
    BitOp.run (mask control dst) s x =
      if x = dst then (s control && s x) else s x := by
  by_cases h : x = dst
  · subst x
    simp [mask,BitOp.run,BitOp.step]
  · simp [mask,BitOp.run,BitOp.step,h]

def maskAll (control : Fin n) (dst : List (Fin n)) := dst.flatMap (mask control)

theorem maskAll_length (control : Fin n) (dst : List (Fin n)) :
    (maskAll control dst).length = 2*dst.length := by
  induction dst with
  | nil => rfl
  | cons d ds ih =>
    rw [maskAll,List.flatMap_cons,List.length_append]
    unfold maskAll at ih
    rw [ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

theorem maskAll_run (control : Fin n) (dst : List (Fin n)) (s : Word n) (x : Fin n) :
    BitOp.run (maskAll control dst) s x =
      if x ∈ dst then (s control && s x) else s x := by
  induction dst generalizing s with
  | nil => simp [maskAll,BitOp.run]
  | cons d ds ih =>
    have step : maskAll control (d :: ds) = mask control d ++ maskAll control ds := rfl
    rw [step,BitOp.append,ih,mask_run,mask_run]
    by_cases hd : x = d <;> by_cases hds : x ∈ ds <;> simp [hd,hds]

variable (wires : Packet.Wires n cap) (i : Fin cap)

def dataWires : List (Fin n) :=
  (List.finRange 8).map fun j => wires (i,j.succ)

def previous : Fin cap := ⟨i.val - 1,by omega⟩

def slot : List (BitOp n) :=
  mask (wires (previous i,0)) (wires (i,0)) ++ maskAll (wires (i,0)) (dataWires wires i)

theorem slot_length : (slot wires i).length = 18 := by
  rw [slot,List.length_append,maskAll_length,dataWires,List.length_map,List.length_finRange]
  rfl

theorem slot_off (s : Word n) (x : Fin n) (outside : ∀ j, x ≠ wires (i,j)) :
    BitOp.run (slot wires i) s x = s x := by
  have missed : x ∉ dataWires wires i := by
    intro found
    obtain ⟨j,_,eq⟩ := List.mem_map.mp found
    exact outside j.succ eq.symm
  rw [slot,BitOp.append,maskAll_run,ite_eq_right missed,mask_run,ite_eq_right (outside 0)]

theorem slot_run (s : Word n) (j : Fin 9) :
    BitOp.run (slot wires i) s (wires (i,j)) =
      ((s (wires (previous i,0)) && s (wires (i,0))) && s (wires (i,j))) := by
  rw [slot,BitOp.append,maskAll_run]
  cases j using Fin.cases with
  | zero =>
    have missed : wires (i,0) ∉ dataWires wires i := by
      intro found
      obtain ⟨j,_,eq⟩ := List.mem_map.mp found
      exact Fin.succ_ne_zero j (Prod.mk.inj (wires.injective eq)).2
    rw [ite_eq_right missed,mask_run,ite_eq_left rfl,Bool.and_assoc,Bool.and_self]
  | succ j =>
    have found : wires (i,j.succ) ∈ dataWires wires i :=
      List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩
    have diff : wires (i,j.succ) ≠ wires (i,0) := fun eq =>
      Fin.succ_ne_zero j (Prod.mk.inj (wires.injective eq)).2
    rw [ite_eq_left found,mask_run,mask_run,ite_eq_left rfl,ite_eq_right diff]

end Cryptix.CertiAkita.Meter.Compile
