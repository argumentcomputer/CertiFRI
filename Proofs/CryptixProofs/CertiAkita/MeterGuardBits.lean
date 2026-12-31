import CryptixProofs.CertiAkita.MeterCompileTestBytes

/-!
# Lifting bit instructions beneath an external guard

The old register occupies the low wires. Exactly two new wires hold
the pass flag and temporary enable bit. The old program cannot address
either wire. Before each conditional oracle call, two NANDs compute
the conjunction of its original enable bit with the guard.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Guard

variable {n : ℕ}

def place (n : ℕ) : Fin n ↪ Fin (n+2) := Fin.castAddEmb 2

def control (n : ℕ) : Compile.Test (n+2) :=
  ⟨⟨n,by omega⟩,⟨n+1,by omega⟩,by intro h; have := congrArg Fin.val h; simp at this⟩

def low (s : Word (n+2)) : Word n := s ∘ place n

theorem safe (i : Fin n) : (control n).safe (place n i) := by
  have h : (place n i).val < n := i.isLt
  constructor <;> intro eq <;> rw [eq] at h <;> simp [control] at h

theorem low_update (s : Word (n+2)) (i : Fin n) (v : Bool) :
    low (Function.update s (place n i) v) = Function.update (low s) i v := by
  funext j
  by_cases h : j = i
  · subst j
    simp [low]
  · have ne : place n j ≠ place n i := fun eq => h ((place n).injective eq)
    simp [low,ne,h]

theorem flag_update (s : Word (n+2)) (i : Fin n) (v : Bool) :
    Function.update s (place n i) v (control n).flag = s (control n).flag :=
  Function.update_of_ne (safe i).1.symm _ _

theorem low_load {I : Type} (dst : I ↪ Fin n) (v : I → Bool) (s : Word (n+2)) :
    low (load (dst.trans (place n)) v s) = load dst v (low s) := by
  funext j
  change load (dst.trans (place n)) v s (place n j) = _
  by_cases hit : ∃ i, dst i = j
  · obtain ⟨i,rfl⟩ := hit
    exact (load_at (dst.trans (place n)) _ _ i).trans (load_at dst _ _ i).symm
  · have miss : ∀ i, dst i ≠ j := not_exists.mp hit
    have outside : ∀ i, (dst.trans (place n)) i ≠ place n j :=
      fun i eq => miss i ((place n).injective eq)
    rw [load_off _ _ _ _ outside,load_off _ _ _ _ miss]
    rfl

theorem flag_load {I : Type} (dst : I ↪ Fin n) (v : I → Bool) (s : Word (n+2)) :
    load (dst.trans (place n)) v s (control n).flag = s (control n).flag :=
  load_off _ _ _ _ (fun i => (safe (dst i)).1)

def liftBit : BitOp n → BitOp (n+2)
  | .lit i v => .lit (place n i) v
  | .nand i j k => .nand (place n i) (place n j) (place n k)

theorem low_bit (g : BitOp n) (s : Word (n+2)) :
    low ((liftBit g).step s) = g.step (low s) := by
  cases g <;> exact low_update _ _ _

theorem flag_bit (g : BitOp n) (s : Word (n+2)) :
    (liftBit g).step s (control n).flag = s (control n).flag := by
  cases g <;> exact flag_update _ _ _

def enable (i : Fin n) : List (BitOp (n+2)) :=
  [.nand (control n).tmp (control n).flag (place n i),
    .nand (control n).tmp (control n).tmp (control n).tmp]

theorem enable_low (i : Fin n) (s : Word (n+2)) :
    low (BitOp.run (enable i) s) = low s := by
  funext j
  simp [low,enable,BitOp.run,BitOp.step,(safe j).2]

theorem enable_flag (i : Fin n) (s : Word (n+2)) :
    BitOp.run (enable i) s (control n).flag = s (control n).flag := by
  simp [enable,BitOp.run,BitOp.step,(control n).distinct]

theorem enable_value (i : Fin n) (s : Word (n+2)) :
    BitOp.run (enable i) s (control n).tmp = (s (control n).flag && low s i) := by
  simp [enable,BitOp.run,BitOp.step,low]

end Cryptix.CertiAkita.Meter.Guard
