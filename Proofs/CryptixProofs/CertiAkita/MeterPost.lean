import CryptixProofs.CertiAkita.MeterBits

/-!
# Deterministic processing with recorded oracle calls

The only local operations are constant writes and NAND. Enabled calls
read the prescribed key wires and write the prescribed answer wires.
An invalid key aborts. Decoding here models the naming convention at
the oracle port, fixed for the whole experiment.

Each command costs one tick. Each active call additionally pays for
reading the key, writing the answer and recording both with a presence
bit. The log is append-only and unavailable as free scratch space.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter

open scoped Classical

inductive Command (n : ℕ) where
  | bit (op : BitOp n)
  | ask (enable : Fin n)

structure Trail (X Y : Type) (n : ℕ) where
  memory : Word n
  log : List (X × Y)
  ticks : ℕ

structure Bus (keyWidth : ℕ) (Y : Type) [Fintype Y] (n : ℕ) where
  key : Fin keyWidth ↪ Fin n
  answer : Fin (bits Y) ↪ Fin n

variable {X Y W α : Type} {n : ℕ}

def Trail.join (a b : Trail X Y n) : Trail X Y n :=
  ⟨b.memory,a.log ++ b.log,a.ticks + b.ticks⟩

variable [Fintype X] [Fintype Y] [Fintype W]

def logWidth (keyWidth : ℕ) (Y : Type) [Fintype Y] := 1 + keyWidth + bits Y

def ioTicks (keyWidth : ℕ) (Y : Type) [Fintype Y] := keyWidth + bits Y + logWidth keyWidth Y

def Trail.before (keyWidth : ℕ) (entry : Option (X × Y)) (t : Trail X Y n) : Trail X Y n :=
  match entry with
  | none => ⟨t.memory,t.log,1 + t.ticks⟩
  | some pair => ⟨t.memory,pair :: t.log,1 + ioTicks keyWidth Y + t.ticks⟩

omit [Fintype X] in
theorem Trail.before_join (keyWidth : ℕ) (e : Option (X × Y)) (a b : Trail X Y n) :
    Trail.before keyWidth e (a.join b) = (Trail.before keyWidth e a).join b := by
  cases e <;> simp only [before,join,List.cons_append,Nat.add_assoc]

variable (F : Format X Y W α) (io : Bus F.keyWidth Y n) (H : X → Y)

def Format.decode (v : Word F.keyWidth) : Option X :=
  if h : ∃ x, F.key x = v then some h.choose else none

theorem Format.decode_iff (v : Word F.keyWidth) (x : X) :
    F.decode v = some x ↔ F.key x = v := by
  unfold decode
  split
  · next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => (congrArg F.key e.symm).trans h.choose_spec,
      fun e => F.key.injective (h.choose_spec.trans e.symm)⟩
  · next nh => exact iff_of_false (by simp) (fun e => nh ⟨x,e⟩)

namespace Command

def step : Command n → Word n → Option (Word n × Option (X × Y))
  | .bit op,s => some (op.step s,none)
  | .ask enable,s =>
    if s enable then
      (F.decode (s ∘ io.key)).map fun x =>
        (load io.answer (F.answer (H x)) s,some (x,H x))
    else some (s,none)

theorem ask_enabled (s : Word n) (enable : Fin n) (x : X)
    (on : s enable = true) (addr : s ∘ io.key = F.key x) :
    step F io H (.ask enable) s = some (load io.answer (F.answer (H x)) s,some (x,H x)) := by
  rw [step,ite_eq_left on,(F.decode_iff _ x).mpr addr.symm]
  rfl

def run : List (Command n) → Word n → Option (Trail X Y n)
  | [],s => some ⟨s,[],0⟩
  | g :: gs,s =>
    (step F io H g s).bind fun p => (run gs p.1).map (Trail.before F.keyWidth p.2)

theorem append {a b : List (Command n)} {s : Word n} {t u : Trail X Y n}
    (first : run F io H a s = some t) (second : run F io H b t.memory = some u) :
    run F io H (a ++ b) s = some (t.join u) := by
  induction a generalizing s t with
  | nil =>
    cases Option.some.inj first
    simpa only [List.nil_append,Trail.join,Nat.zero_add] using second
  | cons g gs ih =>
    rw [run] at first
    obtain ⟨p,hp,rest⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp rest
    have h : run F io H b v.memory = some u := by
      have eq : (Trail.before F.keyWidth p.2 v).memory = v.memory := by cases p.2 <;> rfl
      rwa [eq] at second
    rw [List.cons_append,run,hp,Option.bind_some,ih hv h,Option.map_some,Trail.before_join]

theorem timing {ops : List (Command n)} {s : Word n} {t : Trail X Y n}
    (done : run F io H ops s = some t) :
    t.ticks = ops.length + t.log.length * ioTicks F.keyWidth Y ∧ t.log.length ≤ ops.length ∧
      ∀ pair ∈ t.log, H pair.1 = pair.2 := by
  induction ops generalizing s t with
  | nil =>
    cases Option.some.inj done
    simp
  | cons g gs ih =>
    rw [run] at done
    obtain ⟨p,hp,rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨time,num,valid⟩ := ih hv
    cases entry : p.2 with
    | none =>
      simp only [Trail.before,List.length_cons]
      exact ⟨by omega,by omega,valid⟩
    | some pair =>
      have hit : H pair.1 = pair.2 := by
        cases g with
        | bit =>
          cases Option.some.inj hp
          cases entry
        | ask enable =>
          rw [step] at hp
          split at hp
          · obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp hp
            cases Option.some.inj entry
            rfl
          · cases Option.some.inj hp
            cases entry
      simp only [Trail.before,List.length_cons,Nat.add_mul,one_mul]
      exact ⟨by omega,by omega,fun z hz => (List.mem_cons.mp hz).elim
        (fun e => e.symm ▸ hit) (valid z)⟩

end Command
end Cryptix.CertiAkita.Meter
