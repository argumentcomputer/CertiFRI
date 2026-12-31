import CryptixProofs.CertiAkita.MeterCompileMask

/-!
# Compiling a conjunction of bit tests

The accumulator starts as a copy of an input wire. Each literal
uses three commands. A negative literal first stores the complemented
input in scratch. A positive literal clears scratch and reads the
input directly. Both then mask the accumulator with two NAND gates.
At exit scratch is zero. All other wires remain unchanged.
-/

namespace Cryptix.CertiAkita.Meter.Compile

structure Test (n : ℕ) where
  flag : Fin n
  tmp : Fin n
  distinct : flag ≠ tmp

namespace Test

variable {n : ℕ} (t : Test n)

def safe (i : Fin n) := i ≠ t.flag ∧ i ≠ t.tmp

def agree (s : Word n) (xs : List (Fin n × Bool)) :=
  ∀ x ∈ xs, s x.1 = x.2

def start (src : Fin n) : List (BitOp n) :=
  [.nand t.flag src src,.nand t.flag t.flag t.flag]

def literal (x : Fin n × Bool) : List (BitOp n) :=
  if x.2 then .lit t.tmp false :: mask x.1 t.flag
  else .nand t.tmp x.1 x.1 :: mask t.tmp t.flag

def tests (xs : List (Fin n × Bool)) := xs.flatMap t.literal

def code (src : Fin n) (xs : List (Fin n × Bool)) :=
  t.start src ++ t.tests xs ++ [.lit t.tmp false]

theorem tests_length (xs : List (Fin n × Bool)) : (t.tests xs).length = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have single : (t.literal x).length = 3 := by unfold literal; split <;> rfl
    change (t.literal x ++ t.tests xs).length = _
    rw [List.length_append,single,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem code_length (src : Fin n) (xs : List (Fin n × Bool)) :
    (t.code src xs).length = 2 + 3*xs.length + 1 := by
  rw [code,List.length_append,List.length_append,tests_length]
  rfl

theorem literal_off (s : Word n) (x : Fin n × Bool) {i : Fin n} (safe : t.safe i) :
    BitOp.run (t.literal x) s i = s i := by
  unfold literal
  split <;> simp [mask,BitOp.run,BitOp.step,safe.1,safe.2]

theorem literal_flag (s : Word n) (x : Fin n × Bool) (safe : t.safe x.1) :
    BitOp.run (t.literal x) s t.flag = true ↔ s t.flag = true ∧ s x.1 = x.2 := by
  unfold literal
  split
  · next hx =>
    change BitOp.run (mask x.1 t.flag) ((BitOp.lit t.tmp false).step s) t.flag = true ↔ _
    rw [mask_run,ite_eq_left rfl,hx]
    simp [BitOp.step,safe.2,t.distinct,and_comm]
  · next hx =>
    change BitOp.run (mask t.tmp t.flag) ((BitOp.nand t.tmp x.1 x.1).step s) t.flag = true ↔ _
    rw [mask_run,ite_eq_left rfl,Bool.eq_false_iff.mpr hx]
    simp [BitOp.step,t.distinct,and_comm]

theorem tests_flag (s : Word n) (xs : List (Fin n × Bool))
    (guard : ∀ x ∈ xs, t.safe x.1) :
    BitOp.run (t.tests xs) s t.flag = true ↔ s t.flag = true ∧ agree s xs := by
  induction xs generalizing s with
  | nil => simp [tests,BitOp.run,agree]
  | cons x xs ih =>
    have eq : t.tests (x :: xs) = t.literal x ++ t.tests xs := rfl
    have rest := fun y hy => guard y (List.mem_cons_of_mem x hy)
    have stable : agree (BitOp.run (t.literal x) s) xs ↔ agree s xs := by
      unfold agree
      exact forall_congr' fun y => forall_congr' fun hy =>
        by rw [literal_off t s x (rest y hy)]
    rw [eq,BitOp.append,ih _ rest,stable,literal_flag t s x (guard x List.mem_cons_self)]
    simp only [agree,List.forall_mem_cons,and_assoc]

theorem tests_off (s : Word n) (xs : List (Fin n × Bool)) {i : Fin n} (safe : t.safe i) :
    BitOp.run (t.tests xs) s i = s i := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change BitOp.run (t.literal x ++ t.tests xs) s i = _
    rw [BitOp.append,ih,literal_off t s x safe]

theorem start_off (s : Word n) (src : Fin n) {i : Fin n} (safe : t.safe i) :
    BitOp.run (t.start src) s i = s i := by
  simp [BitOp.run,BitOp.step,start,safe.1]

theorem start_flag (s : Word n) (src : Fin n) : BitOp.run (t.start src) s t.flag = s src := by
  simp [BitOp.run,BitOp.step,start]

theorem result (s : Word n) (src : Fin n) (xs : List (Fin n × Bool))
    (guard : ∀ x ∈ xs, t.safe x.1) :
    BitOp.run (t.code src xs) s t.flag = true ↔ s src = true ∧ agree s xs := by
  rw [code,BitOp.append,BitOp.append]
  have clear (m : Word n) : BitOp.run [.lit t.tmp false] m t.flag = m t.flag := by
    simp [BitOp.run,BitOp.step,t.distinct]
  rw [clear,tests_flag t _ _ guard,start_flag]
  refine and_congr_right fun _ => ?_
  exact forall_congr' fun x => forall_congr' fun hx => by rw [start_off t s src (guard x hx)]

theorem unchanged (s : Word n) (src : Fin n) (xs : List (Fin n × Bool))
    {i : Fin n} (safe : t.safe i) : BitOp.run (t.code src xs) s i = s i := by
  rw [code,BitOp.append,BitOp.append]
  have clear (m : Word n) : BitOp.run [.lit t.tmp false] m i = m i := by
    simp [BitOp.run,BitOp.step,safe.2]
  rw [clear,tests_off t _ _ safe,start_off t _ _ safe]

theorem cleared (s : Word n) (src : Fin n) (xs : List (Fin n × Bool)) :
    BitOp.run (t.code src xs) s t.tmp = false := by
  rw [code,BitOp.append]
  simp [BitOp.run,BitOp.step]

end Test
end Cryptix.CertiAkita.Meter.Compile
