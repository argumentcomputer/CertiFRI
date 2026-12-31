import CryptixProofs.CertiAkita.MeterCompileMask
import CryptixProofs.CertiAkita.MeterCompilePacket

/-!
# Linear normalization of measured packet slots

In increasing order, intersect each presence bit with the previous
normalized presence bit and clear all eight data bits if absent. Slot
zero uses its own presence bit as control. The instruction list is
independent of the input. Every slot costs eighteen gates even on an
empty packet.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Compile

variable {n cap : ℕ} (wires : Packet.Wires n cap)

def segment (m : ℕ) : List (BitOp n) :=
  (List.range m).flatMap fun i => if h : i < cap then slot wires ⟨i,h⟩ else []

def normalize := segment wires cap

theorem segment_next {m : ℕ} (h : m < cap) :
    segment wires (m+1) = segment wires m ++ slot wires ⟨m,h⟩ := by
  rw [segment,List.range_succ,List.flatMap_append,List.flatMap_singleton,dite_eq_left h]
  rfl

theorem segment_length {m : ℕ} (h : m ≤ cap) :
    (segment wires m).length = 18*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [segment_next wires h,List.length_append,slot_length,ih (Nat.le_of_succ_le h),Nat.mul_succ]

theorem normalize_length : (normalize wires).length = 18*cap :=
  segment_length wires le_rfl

theorem normalize_empty (out : Packet.Wires n 0) : normalize out = [] := rfl

theorem normalize_off (s : Word n) (x : Fin n) (outside : ∀ p, x ≠ wires p) :
    BitOp.run (normalize wires) s x = s x := by
  suffices ∀ m ≤ cap, BitOp.run (segment wires m) s x = s x from this cap le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [segment_next wires hm,BitOp.append,slot_off wires _ _ x (fun j => outside _)]
    exact ih (Nat.le_of_succ_le hm)

variable (w : Word (cap*9))

theorem active (i : Fin cap) :
    ((if (previous i).val < i.val then Packet.bit (packet cap w) (previous i,0)
      else row cap w (previous i) 0) && row cap w i 0) =
      decide (i.val < extent cap w) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_iff,live]
  by_cases h : i.val = 0
  · have same : previous i = i := Fin.ext (by simp [previous,h])
    simp [same,h]
  · have small : (previous i).val < i.val := by unfold previous; dsimp; omega
    have pred : (previous i).val < extent cap w ↔ i.val ≤ extent cap w := by
      unfold previous
      dsimp
      omega
    rw [ite_eq_left small]
    simp [Packet.bit,packet_size,pred]

theorem segment_run (s : Word n) (read : ∀ i j, s (wires (i,j)) = row cap w i j)
    {m : ℕ} (h : m ≤ cap) (i : Fin cap) (j : Fin 9) :
    BitOp.run (segment wires m) s (wires (i,j)) =
      if i.val < m then Packet.bit (packet cap w) (i,j) else row cap w i j := by
  induction m generalizing i j with
  | zero =>
    rw [ite_eq_right (Nat.not_lt_zero _)]
    exact read i j
  | succ m ih =>
    rw [segment_next wires h,BitOp.append]
    by_cases hi : i.val = m
    · have eq : i = ⟨m,h⟩ := Fin.ext hi
      subst i
      rw [slot_run,ih (Nat.le_of_succ_le h),ih (Nat.le_of_succ_le h),
        ih (Nat.le_of_succ_le h),ite_eq_right (lt_irrefl m),ite_eq_left (Nat.lt_succ_self m),
        active,ite_eq_right (lt_irrefl m),packet_bit]
    · have off : ∀ k, wires (i,j) ≠ wires (⟨m,h⟩,k) := fun _ eq =>
        hi (congrArg Fin.val (Prod.mk.inj (wires.injective eq)).1)
      rw [slot_off wires _ _ _ off,ih (Nat.le_of_succ_le h)]
      split_ifs <;> first | rfl | omega

theorem normalize_emits (s : Word n) (read : ∀ i j, s (wires (i,j)) = row cap w i j) :
    Packet.Emits wires (BitOp.run (normalize wires) s) (packet cap w) := by
  refine ⟨(packet_size ..).le.trans (extent_le ..),?_⟩
  rintro ⟨i,j⟩
  exact (segment_run wires w s read le_rfl i j).trans (ite_eq_left i.isLt)

end Cryptix.CertiAkita.Meter.Compile
