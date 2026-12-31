import CryptixProofs.CertiAkita.MeterGuardCommand

/-!
# An entire guarded program

Every syntactic call site is gated, including the ones the source
would skip. A set flag preserves the complete ordered log, including
repeated keys. A clear flag forces the empty log and requires no
well-formedness or termination premise on the original address reads.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Guard

variable {n : ℕ}

def sites : List (Command n) → ℕ
  | [] => 0
  | .bit _ :: ops => sites ops
  | .ask _ :: ops => sites ops + 1

def guarded (ops : List (Command n)) := ops.flatMap command

theorem length (ops : List (Command n)) :
    (guarded ops).length = ops.length + 2*sites ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    change (command op ++ guarded ops).length = _
    rw [List.length_append,ih,List.length_cons]
    cases op <;> simp only [sites,command,enable,List.length_append,List.length_map,
      List.length_cons,List.length_nil] <;> omega

variable {X Y W α : Type} [Fintype X] [Fintype Y] [Fintype W]
  (F : Format X Y W α) (io : Bus F.keyWidth Y n) (H : X → Y)

theorem enabled {ops : List (Command n)} {s : Word (n+2)} {t : Trail X Y n}
    (yes : s (control n).flag = true) (old : Command.run F io H ops (low s) = some t) :
    ∃ u, Command.run F (bus io) H (guarded ops) s = some u ∧
      low u.memory = t.memory ∧ u.log = t.log ∧ u.memory (control n).flag = true := by
  induction ops generalizing s t with
  | nil =>
    cases Option.some.inj old
    exact ⟨⟨s,[],0⟩,rfl,rfl,rfl,yes⟩
  | cons g gs ih =>
    rw [Command.run] at old
    obtain ⟨⟨v,e⟩,step,rest⟩ := Option.bind_eq_some_iff.mp old
    obtain ⟨next,hnext,rfl⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨first,hit,lo,entries,on⟩ := enabled_command F io H yes step
    obtain ⟨last,finish,mem,log,ok⟩ := ih on (t := next) (by rw [lo];exact hnext)
    refine ⟨first.join last,Command.append F _ H hit finish,?_,?_,ok⟩
    · cases e <;> exact mem
    · rw [Trail.join]
      dsimp only
      rw [entries,log]
      cases e <;> rfl

theorem disabled (ops : List (Command n)) {s : Word (n+2)} (no : s (control n).flag = false) :
    ∃ u, Command.run F (bus io) H (guarded ops) s = some u ∧
      u.log = [] ∧ u.memory (control n).flag = false := by
  induction ops generalizing s with
  | nil => exact ⟨⟨s,[],0⟩,rfl,rfl,no⟩
  | cons g gs ih =>
    obtain ⟨first,hit,entries,off⟩ := disabled_command F io H g no
    obtain ⟨last,finish,log,ok⟩ := ih off
    exact ⟨first.join last,Command.append F _ H hit finish,by simp [Trail.join,entries,log],ok⟩

end Cryptix.CertiAkita.Meter.Guard
