import CryptixProofs.CertiAkita.MeterGuardBits

/-!
# A guarded classical oracle instruction

Only the old key wires feed the oracle. Its answer can only change old
wires. With a clear guard the instruction does not attempt to decode
the address, even if the old enable bit is set.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Guard

variable {n width : ℕ} {X Y W α : Type} [Fintype Y]

def bus (io : Bus width Y n) : Bus width Y (n+2) :=
  ⟨io.key.trans (place n),io.answer.trans (place n)⟩

def command : Command n → List (Command (n+2))
  | .bit g => [.bit (liftBit g)]
  | .ask i => (enable i).map Command.bit ++ [.ask (control n).tmp]

variable [Fintype X] [Fintype W] (F : Format X Y W α)
  (io : Bus F.keyWidth Y n) (H : X → Y)

private theorem single {g : Command n} {s v : Word n} {entry : Option (X × Y)}
    (step : Command.step F io H g s = some (v,entry)) :
    ∃ t, Command.run F io H [g] s = some t ∧ t.memory = v ∧ t.log = entry.toList := by
  refine ⟨Trail.before F.keyWidth entry ⟨v,[],0⟩,?_,?_,?_⟩
  · rw [Command.run,step];rfl
  · cases entry <;> rfl
  · cases entry <;> rfl

theorem enabled_step (i : Fin n) {s : Word (n+2)} {v : Word n} {entry : Option (X × Y)}
    (yes : s (control n).flag = true)
    (step : Command.step F io H (.ask i) (low s) = some (v,entry)) :
    ∃ u, Command.step F (bus io) H (.ask (control n).tmp) (BitOp.run (enable i) s) =
        some (u,entry) ∧ low u = v ∧ u (control n).flag = true := by
  have key : BitOp.run (enable i) s ∘ (bus io).key = low s ∘ io.key := by
    change low (BitOp.run (enable i) s) ∘ io.key = _
    rw [enable_low]
  rw [Command.step] at step
  simp only [Command.step,enable_value,yes,Bool.true_and,key]
  split at step
  · next on =>
    obtain ⟨x,addr,eq⟩ := Option.map_eq_some_iff.mp step
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [ite_eq_left on,addr,Option.map_some]
    refine ⟨_,rfl,?_,?_⟩
    · exact (low_load io.answer _ _).trans (by rw [enable_low])
    · exact (flag_load io.answer _ _).trans ((enable_flag i s).trans yes)
  · next off =>
    cases Option.some.inj step
    rw [ite_eq_right off]
    exact ⟨_,rfl,enable_low i s,(enable_flag i s).trans yes⟩

theorem enabled_command {g : Command n} {s : Word (n+2)} {v : Word n}
    {entry : Option (X × Y)} (yes : s (control n).flag = true)
    (step : Command.step F io H g (low s) = some (v,entry)) :
    ∃ t, Command.run F (bus io) H (command g) s = some t ∧
      low t.memory = v ∧ t.log = entry.toList ∧ t.memory (control n).flag = true := by
  cases g with
  | bit op =>
    cases Option.some.inj step
    obtain ⟨u,h,mem,log⟩ := single F (bus io) H (g := .bit (liftBit op)) (s := s)
      (v := (liftBit op).step s) (entry := none) rfl
    exact ⟨u,h,mem.symm ▸ low_bit op s,log,by rw [mem,flag_bit,yes]⟩
  | ask i =>
    obtain ⟨u,hit,lo,flag⟩ := enabled_step F io H i yes step
    obtain ⟨t,run,mem,log⟩ := single F (bus io) H hit
    have first := Compile.local_commands F (bus io) H (enable i) s
    exact ⟨_,Command.append F _ H first run,by change low t.memory = _;rwa [mem],
      log,by change t.memory _ = _;rwa [mem]⟩

theorem disabled_command (g : Command n) {s : Word (n+2)} (no : s (control n).flag = false) :
    ∃ t, Command.run F (bus io) H (command g) s = some t ∧
      t.log = [] ∧ t.memory (control n).flag = false := by
  cases g with
  | bit op =>
    obtain ⟨u,h,mem,log⟩ := single F (bus io) H (g := .bit (liftBit op)) (s := s)
      (v := (liftBit op).step s) (entry := none) rfl
    exact ⟨u,h,log,by rw [mem,flag_bit,no]⟩
  | ask i =>
    have skip : Command.step F (bus io) H (.ask (control n).tmp) (BitOp.run (enable i) s) =
        some (BitOp.run (enable i) s,none) := by
      simp only [Command.step,enable_value,no,Bool.false_and,Bool.false_eq_true,ite_false]
    obtain ⟨t,run,mem,log⟩ := single F (bus io) H skip
    have first := Compile.local_commands F (bus io) H (enable i) s
    exact ⟨_,Command.append F _ H first run,log,
      by change t.memory _ = _;rw [mem,enable_flag,no]⟩

end Cryptix.CertiAkita.Meter.Guard
