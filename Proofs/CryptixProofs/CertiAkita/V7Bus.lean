import CryptixProofs.CertiAkita.V7BusWires

/-!
# Running an existing processor on the left side of a tagged oracle

A successful original execution gives a successful execution of the
same instruction stream with the extended address bus. Only left calls
are issued. A disabled call stays disabled even on an invalid key. The
new key bits remain zero through every step, including answer writes.
Each enabled query incurs exactly twice the added width in extra ticks,
once for the input and once for the ordered log.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.V7Bus

variable {n j : ℕ} {X Z Y W V α I : Type}
  [Fintype X] [Fintype Z] [Fintype Y] [Fintype W] [Fintype V]
  {F : Format X Y W α} {G : Format (X ⊕ Z) Y V α}

namespace Extension

variable (e : Extension F G j) (io : Bus F.keyWidth Y n)

theorem address {u : Word (n+j)} {x : X} (old : low u ∘ io.key = F.key x)
    (zero : high u = fun _ => false) :
    u ∘ (e.bus io).key = G.key (.inl x) := by
  funext k
  obtain ⟨r,rfl⟩ := (finCongr e.width.symm).surjective k
  change u ((e.bus io).key (Fin.cast e.width.symm r)) = G.key (.inl x) (Fin.cast e.width.symm r)
  cases r using Fin.addCases with
  | left i =>
    rw [e.bus_key,e.key]
    exact congrFun old i
  | right i =>
    rw [e.bus_pad,e.pad]
    exact congrFun zero i

variable (H : X ⊕ Z → Y)

theorem step {g : Command n} {u : Word (n+j)} {s : Word n} {entry : Option (X × Y)}
    (yes : Command.step F io (H ∘ Sum.inl) g (low u) = some (s,entry))
    (zero : high u = fun _ => false) :
    ∃ v, Command.step G (e.bus io) H (command j g) u =
        some (v,entry.map (fun a => (Sum.inl a.1,a.2))) ∧
      low v = s ∧ high v = (fun _ => false) := by
  cases g with
  | bit op =>
    cases Option.some.inj yes
    exact ⟨_,rfl,low_bit op u,(high_bit op u).trans zero⟩
  | ask i =>
    rw [Command.step] at yes
    split at yes
    next on =>
      obtain ⟨x,read,outputs⟩ := Option.map_eq_some_iff.mp yes
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj outputs
      have key := e.address io ((F.decode_iff _ _).mp read).symm zero
      have call := Command.ask_enabled G (e.bus io) H u (Fin.castAdd j i) (.inl x) on key
      rw [e.bus_answer,e.answer] at call
      exact ⟨_,call,low_load ..,(high_load ..).trans zero⟩
    next off =>
      cases Option.some.inj yes
      have no : ¬ u (Fin.castAdd j i) = true := off
      rw [command,Command.step,ite_eq_right no]
      exact ⟨_,rfl,rfl,zero⟩

theorem loop {ops : List (Command n)} {u : Word (n+j)} {t : Trail X Y n}
    (yes : Command.run F io (H ∘ Sum.inl) ops (low u) = some t)
    (zero : high u = fun _ => false) :
    ∃ v, Command.run G (e.bus io) H (code j ops) u = some v ∧
      low v.memory = t.memory ∧ high v.memory = (fun _ => false) ∧
      v.log = t.log.map (fun a => (Sum.inl a.1,a.2)) := by
  induction ops generalizing u t with
  | nil =>
    cases Option.some.inj yes
    exact ⟨_,rfl,rfl,zero,rfl⟩
  | cons g gs ih =>
    rw [Command.run] at yes
    obtain ⟨⟨s,entry⟩,one,rest⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨tail,read,rfl⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨w,run,old,clear⟩ := e.step io H one zero
    have resume : Command.run F io (H ∘ Sum.inl) gs (low w) = some tail := old.symm ▸ read
    obtain ⟨v,done,mem,pad,log⟩ := ih resume clear
    rw [code,List.map_cons,Command.run,run,Option.bind_some]
    change ∃ a, (Command.run G (e.bus io) H (code j gs) w).map _ = some a ∧ _
    rw [done,Option.map_some]
    refine ⟨_,rfl,?_⟩
    cases entry <;> simp only [Option.map_none,Option.map_some,Trail.before,List.map_cons,mem,pad,log,and_true]

theorem charge {ops : List (Command n)} {u : Word (n+j)} {s : Word n}
    {t : Trail X Y n} {v : Trail (X ⊕ Z) Y (n+j)}
    (yes : Command.run F io (H ∘ Sum.inl) ops s = some t)
    (lifted : Command.run G (e.bus io) H (code j ops) u = some v)
    (log : v.log = t.log.map (fun a => (Sum.inl a.1,a.2))) :
    v.ticks = t.ticks + 2*j*t.log.length := by
  have extra : ioTicks G.keyWidth Y = ioTicks F.keyWidth Y + 2*j := by
    rw [ioTicks,ioTicks,e.width,logWidth,logWidth]
    omega
  rw [(Command.timing _ _ _ lifted).1,(Command.timing _ _ _ yes).1,log,List.length_map,
    code_length,extra]
  ring

theorem run {ops : List (Command n)} {s : Word n} {t : Trail X Y n} {u : Word (n+j)}
    (yes : Command.run F io (H ∘ Sum.inl) ops s = some t)
    (old : ∀ i, u (Fin.castAdd j i) = s i)
    (zero : ∀ i : Fin j, u (Fin.natAdd n i) = false) :
    ∃ v, Command.run G (e.bus io) H (code j ops) u = some v ∧
      (∀ i, v.memory (Fin.castAdd j i) = t.memory i) ∧
      (∀ i : Fin j, v.memory (Fin.natAdd n i) = false) ∧
      v.log = t.log.map (fun a => (Sum.inl a.1,a.2)) ∧
      v.ticks = t.ticks + 2*j*t.log.length := by
  have eq : low u = s := funext old
  obtain ⟨v,lifted,mem,pad,log⟩ := e.loop io H (u := u) (ops := ops) (t := t)
    (by rw [eq];exact yes) (funext zero)
  exact ⟨v,lifted,congrFun mem,congrFun pad,log,e.charge io H yes lifted log⟩

theorem run_load (out : I ↪ Fin n) (p : I → Bool) {ops : List (Command n)} {t : Trail X Y n}
    (yes : Command.run F io (H ∘ Sum.inl) ops (load out p (fun _ => false)) = some t) :
    ∃ v, Command.run G (e.bus io) H (code j ops)
        (load (wires j out) p (fun _ => false)) = some v ∧
      (∀ i, v.memory (Fin.castAdd j i) = t.memory i) ∧
      (∀ i : Fin j, v.memory (Fin.natAdd n i) = false) ∧
      v.log = t.log.map (fun a => (Sum.inl a.1,a.2)) ∧
      v.ticks = t.ticks + 2*j*t.log.length :=
  e.run io H yes (load_low j out p) (load_high j out p)

end Extension

end Cryptix.CertiAkita.Meter.V7Bus
