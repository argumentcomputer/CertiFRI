import CryptixProofs.CertiAkita.MeterGuardProgram

/-!
# Guarded output and exact processing time

The last stage masks every output wire in place. This never changes
the reported value when the guard passes. On a rejection the complete
output is zero even if the old bit instructions computed other values.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Guard

variable {n k : ℕ} (dst : Fin k ↪ Fin n)

def output := dst.trans (place n)

def maskOut := Compile.maskAll (control n).flag ((List.finRange k).map (output dst))

def protect (ops : List (Command n)) := guarded ops ++ (maskOut dst).map Command.bit

theorem mask_length : (maskOut dst).length = 2*k := by
  rw [maskOut,Compile.maskAll_length,List.length_map,List.length_finRange]

theorem protect_length (ops : List (Command n)) :
    (protect dst ops).length = ops.length + 2*sites ops + 2*k := by
  rw [protect,List.length_append,length,List.length_map,mask_length]

theorem mask_read (s : Word (n+2)) (i : Fin k) :
    BitOp.run (maskOut dst) s (output dst i) = (s (control n).flag && low s (dst i)) := by
  have mem : output dst i ∈ (List.finRange k).map (output dst) :=
    List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  rw [maskOut,Compile.maskAll_run,ite_eq_left mem]
  rfl

variable {X Y W α : Type} [Fintype X] [Fintype Y] [Fintype W]
  (F : Format X Y W α) (io : Bus F.keyWidth Y n) (H : X → Y)

theorem pass {ops : List (Command n)} {s : Word (n+2)} {t : Trail X Y n}
    (yes : s (control n).flag = true) (old : Command.run F io H ops (low s) = some t) :
    ∃ u, Command.run F (bus io) H (protect dst ops) s = some u ∧
      u.log = t.log ∧ u.memory ∘ output dst = t.memory ∘ dst ∧
      u.ticks = t.ticks + 2*sites ops + 2*k := by
  obtain ⟨first,hit,lo,log,on⟩ := enabled F io H yes old
  have done := Compile.local_commands F (bus io) H (maskOut dst) first.memory
  let last : Trail X Y (n+2) :=
    ⟨BitOp.run (maskOut dst) first.memory,[],(maskOut dst).length⟩
  have run : Command.run F (bus io) H (protect dst ops) s = some (first.join last) :=
    Command.append F _ _ hit done
  have entries : (first.join last).log = t.log := by simp [Trail.join,last,log]
  refine ⟨_,run,entries,?_,?_⟩
  · funext i
    change BitOp.run (maskOut dst) first.memory (output dst i) = t.memory (dst i)
    rw [mask_read,on,lo,Bool.true_and]
  · rw [(Command.timing F _ _ run).1,(Command.timing F _ _ old).1,entries,protect_length]
    omega

theorem reject (ops : List (Command n)) {s : Word (n+2)} (no : s (control n).flag = false) :
    ∃ u, Command.run F (bus io) H (protect dst ops) s = some u ∧
      u.log = [] ∧ u.memory ∘ output dst = (fun _ => false) ∧
      u.ticks = ops.length + 2*sites ops + 2*k := by
  obtain ⟨first,hit,log,off⟩ := disabled F io H ops no
  have done := Compile.local_commands F (bus io) H (maskOut dst) first.memory
  let last : Trail X Y (n+2) :=
    ⟨BitOp.run (maskOut dst) first.memory,[],(maskOut dst).length⟩
  have run : Command.run F (bus io) H (protect dst ops) s = some (first.join last) :=
    Command.append F _ _ hit done
  have entries : (first.join last).log = [] := by simp [Trail.join,last,log]
  refine ⟨_,run,entries,?_,?_⟩
  · funext i
    change BitOp.run (maskOut dst) first.memory (output dst i) = false
    rw [mask_read,off,Bool.false_and]
  · rw [(Command.timing F _ _ run).1,entries,protect_length]
    simp

end Cryptix.CertiAkita.Meter.Guard
