import CryptixProofs.CertiAkita.V7Bus

/-!
# Regression of the widened address bus

The answer overwrites the old key. Two consecutive calls must
therefore issue distinct queries. A NAND clears the enable bit
and a third, disabled call contributes no query or log entry.
Setting the added tag bit would select the other domain.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.V7Bus
namespace Regression

def answer : Bool ↪ Word (bits Bool) where
  toFun b := fun _ => b
  inj' := fun _ _ eq => congrFun eq ⟨0,by decide⟩

def work : Unit ↪ Word (bits Unit) := ⟨fun _ _ => false,fun _ _ _ => rfl⟩

def out : Output Unit := ⟨1,fun _ => some (fun _ => false),fun _ _ => rfl⟩

def old : Format Bool Bool Unit Unit where
  keyWidth := 1
  key := ⟨fun x _ => x,fun _ _ eq => congrFun eq 0⟩
  answer := answer
  work := work
  result := out

def address : Bool ⊕ Bool → Word 2
  | .inl x => fun i => if i = 0 then x else false
  | .inr z => fun i => if i = 0 then z else true

def tagged : Format (Bool ⊕ Bool) Bool Unit Unit where
  keyWidth := 2
  key := ⟨address,by
    rintro (x|z) (y|w) h
    · exact congrArg Sum.inl (show x = y from congrFun h 0)
    · exact False.elim (Bool.false_ne_true (congrFun h 1))
    · exact False.elim (Bool.false_ne_true (congrFun h 1).symm)
    · exact congrArg Sum.inr (show z = w from congrFun h 0)⟩
  answer := answer
  work := work
  result := out

theorem widen : Extension old tagged 1 where
  width := rfl
  key x i := by
    change Fin 1 at i
    fin_cases i
    rfl
  pad x i := by fin_cases i;rfl
  answer := rfl

def io : Bus old.keyWidth Bool 2 where
  key := ⟨fun _ => 0,fun a b _ => (show ∀ i k : Fin 1, i = k from fun _ _ => Subsingleton.elim _ _) a b⟩
  answer := ⟨fun _ => 0,fun a b _ => by
    have one : bits Bool = 1 := by decide
    apply Fin.ext
    omega⟩

def H : Bool ⊕ Bool → Bool := Sum.elim (!·) id

def start : Word 2 := fun i => decide (i = 1)

def ops : List (Command 2) := [.ask 1,.ask 1,.bit (.nand 1 1 1),.ask 1]

private theorem read (s : Word 2) (v : Bool) :
    load io.answer (old.answer v) s 0 = v ∧ load io.answer (old.answer v) s 1 = s 1 := by
  refine ⟨load_at io.answer (old.answer v) s ⟨0,by decide⟩,?_⟩
  exact load_off _ _ _ _ fun _ => (by decide : (0 : Fin 2) ≠ 1)

theorem original :
    ∃ t, Command.run old io (H ∘ Sum.inl) ops start = some t ∧
      t.log = [(false,true),(true,false)] ∧ t.memory 0 = false ∧ t.memory 1 = false := by
  let a := load io.answer (old.answer true) start
  let b := load io.answer (old.answer false) a
  have a0 : a 0 = true := (read start true).1
  have a1 : a 1 = true := (read start true).2
  have b0 : b 0 = false := (read a false).1
  have b1 : b 1 = true := (read a false).2.trans a1
  have left : Command.step old io (H ∘ Sum.inl) (.ask 1) start = some (a,some (false,true)) :=
    Command.ask_enabled old io _ _ _ false rfl rfl
  have right : Command.step old io (H ∘ Sum.inl) (.ask 1) a = some (b,some (true,false)) :=
    Command.ask_enabled old io _ _ _ true a1 (funext fun _ => a0)
  let z := (BitOp.nand 1 1 1).step b
  have z0 : z 0 = false := (Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _).trans b0
  have z1 : z 1 = false := by simp [z,BitOp.step,b1]
  have skip : Command.step old io (H ∘ Sum.inl) (.ask 1) z = some (z,none) := by
    rw [Command.step,z1,ite_eq_right (by decide)]
  rw [ops,Command.run,left,Option.bind_some]
  dsimp only
  rw [Command.run,right,Option.bind_some]
  dsimp only
  rw [Command.run,Command.step,Option.bind_some]
  dsimp only
  rw [Command.run,skip]
  exact ⟨_,rfl,rfl,z0,z1⟩

theorem lifted :
    ∃ t, Command.run tagged (widen.bus io) H (code 1 ops)
        (load (wires 1 (Function.Embedding.refl (Fin 2))) start (fun _ => false)) = some t ∧
      t.log = [(.inl false,true),(.inl true,false)] ∧ t.ticks = 18 ∧
      t.memory 0 = false ∧ t.memory 1 = false ∧ t.memory 2 = false := by
  obtain ⟨t,ok,log,lo,hi⟩ := original
  have eq : load (Function.Embedding.refl (Fin 2)) start (fun _ => false) = start := by
    funext i
    exact load_at (Function.Embedding.refl (Fin 2)) start _ i
  have ticks : t.ticks = 14 := by
    rw [(Command.timing _ _ _ ok).1,log]
    decide
  obtain ⟨v,done,mem,zero,order,time⟩ := widen.run_load io H
    (Function.Embedding.refl (Fin 2)) start (t := t) (ops := ops) (by rw [eq];exact ok)
  rw [log] at order
  rw [ticks,log] at time
  exact ⟨v,done,order,time,(mem 0).trans lo,(mem 1).trans hi,zero 0⟩

theorem set_tag :
    let u : Word (2+1) := fun i => decide (i ≠ 0)
    Command.step tagged (widen.bus io) H (.ask 1) u =
      some (load (widen.bus io).answer (tagged.answer false) u,some (.inr false,false)) := by
  intro u
  apply Command.ask_enabled tagged _ H _ _ (.inr false)
  · rfl
  · funext i
    change Fin 2 at i
    fin_cases i <;> rfl

end Regression

end Cryptix.CertiAkita.Meter.V7Bus
