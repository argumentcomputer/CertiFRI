import CryptixProofs.CertiAkita.MeterCompileTest
import CryptixProofs.CertiAkita.MeterPost

/-!
# Comparing a fixed number of data bits

Presence is checked separately. The compiler lists exactly eight
predicates per byte and embeds a sequence of local bit operations as
commands without any oracle calls.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Compile

variable {n k : ℕ}

def checks (out : Packet.Wires n k) (b : ByteArray) : List (Fin n × Bool) :=
  (List.finRange (k*8)).map fun z =>
    let p : Fin k × Fin 8 := finProdFinEquiv.symm z
    (out (p.1,p.2.succ),Packet.bit b (p.1,p.2.succ))

theorem checks_length (out : Packet.Wires n k) (b : ByteArray) :
    (checks out b).length = k*8 := by
  rw [checks,List.length_map,List.length_finRange]

theorem checks_safe {t : Test n} {out : Packet.Wires n k}
    (safe : ∀ p, t.safe (out p)) (b : ByteArray) :
    ∀ x ∈ checks out b, t.safe x.1 := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  exact safe _

theorem checks_iff {s : Word n} {out : Packet.Wires n k} {b : ByteArray}
    (len : b.size = k) (present : ∀ i, s (out (i,0)) = true) :
    Test.agree s (checks out b) ↔ Packet.Emits out s b := by
  constructor
  · intro matchBits
    refine ⟨len.le,?_⟩
    rintro ⟨i,j⟩
    cases j using Fin.cases with
    | zero =>
      rw [present]
      simp [Packet.bit,i.isLt.trans_eq len.symm]
    | succ j =>
      have h := matchBits _ (List.mem_map_of_mem (f := fun z =>
        let p : Fin k × Fin 8 := finProdFinEquiv.symm z
        (out (p.1,p.2.succ),Packet.bit b (p.1,p.2.succ)))
        (List.mem_finRange (finProdFinEquiv (i,j))))
      simpa only [Equiv.symm_apply_apply] using h
  · intro emitted x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact emitted.2 _

theorem split_checks (s : Word n) (a b : List (Fin n × Bool)) :
    Test.agree s (a ++ b) ↔ Test.agree s a ∧ Test.agree s b := by
  simp only [Test.agree,List.forall_mem_append]

theorem local_commands {X Y W α : Type} [Fintype X] [Fintype Y] [Fintype W]
    (F : Format X Y W α) (bus : Bus F.keyWidth Y n) (H : X → Y)
    (ops : List (BitOp n)) (s : Word n) :
    Command.run F bus H (ops.map Command.bit) s =
      some ⟨BitOp.run ops s,[],ops.length⟩ := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons,Command.run,Command.step,Option.bind_some]
    dsimp only
    rw [ih,Option.map_some,Trail.before,List.length_cons,Nat.add_comm]
    rfl

end Cryptix.CertiAkita.Meter.Compile
