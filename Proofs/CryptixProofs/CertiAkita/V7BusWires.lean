import CryptixProofs.CertiAkita.MeterPost

/-!
# Zero-extension of an existing oracle bus

The old circuit keeps all wire positions in the first n bits. Its
new key suffix lives in exactly j additional bits that no lifted
instruction can write. The left tag has the old key followed by zeros.
The original answer wires receive the same bits. Key and answer wires
may overlap, just as they may in the original processor.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.V7Bus

variable {n j k : ℕ} {X Z Y W V α I : Type}
  [Fintype X] [Fintype Z] [Fintype Y] [Fintype W] [Fintype V]

structure Extension (F : Format X Y W α) (G : Format (X ⊕ Z) Y V α) (j : ℕ) : Prop where
  width : G.keyWidth = F.keyWidth + j
  key : ∀ x i, G.key (.inl x) (Fin.cast width.symm (Fin.castAdd j i)) = F.key x i
  pad : ∀ x (i : Fin j), G.key (.inl x) (Fin.cast width.symm (Fin.natAdd F.keyWidth i)) = false
  answer : G.answer = F.answer

def wires (j : ℕ) (out : I ↪ Fin n) : I ↪ Fin (n+j) := out.trans (Fin.castAddEmb j)

theorem wires_apply (out : I ↪ Fin n) (i : I) :
    wires j out i = Fin.castAdd j (out i) := rfl

private theorem separate (i : Fin n) (r : Fin j) :
    Fin.castAdd j i ≠ Fin.natAdd n r := by
  intro h
  have eq := congrArg Fin.val h
  simp only [Fin.val_castAdd,Fin.val_natAdd] at eq
  omega

private def widenKey (j : ℕ) (io : Fin k ↪ Fin n) : Fin (k+j) ↪ Fin (n+j) where
  toFun := Fin.addCases (fun i => Fin.castAdd j (io i)) (fun r => Fin.natAdd n r)
  inj' := by
    intro x y eq
    cases x using Fin.addCases <;> cases y using Fin.addCases <;>
      simp only [Fin.addCases_left,Fin.addCases_right] at eq
    · exact congrArg (Fin.castAdd j) (io.injective ((Fin.castAddEmb j).injective eq))
    · exact False.elim (separate _ _ eq)
    · exact False.elim (separate _ _ eq.symm)
    · exact congrArg (Fin.natAdd k) ((Fin.natAddEmb n).injective eq)

variable {F : Format X Y W α} {G : Format (X ⊕ Z) Y V α}

def Extension.bus (e : Extension F G j) (io : Bus F.keyWidth Y n) : Bus G.keyWidth Y (n+j) where
  key := (finCongr e.width).toEmbedding.trans (widenKey j io.key)
  answer := wires j io.answer

theorem Extension.bus_key (e : Extension F G j) (io : Bus F.keyWidth Y n) (i : Fin F.keyWidth) :
    (e.bus io).key (Fin.cast e.width.symm (Fin.castAdd j i)) = Fin.castAdd j (io.key i) := by
  change widenKey j io.key (Fin.cast e.width (Fin.cast e.width.symm _)) = _
  rw [Fin.cast_cast,Fin.cast_refl]
  change Fin.addCases (motive := fun _ => Fin (n+j)) (fun k => Fin.castAdd j (io.key k))
    (Fin.natAdd n) (Fin.castAdd j i) = _
  rw [Fin.addCases_left]

theorem Extension.bus_pad (e : Extension F G j) (io : Bus F.keyWidth Y n) (i : Fin j) :
    (e.bus io).key (Fin.cast e.width.symm (Fin.natAdd F.keyWidth i)) = Fin.natAdd n i := by
  change widenKey j io.key (Fin.cast e.width (Fin.cast e.width.symm _)) = _
  rw [Fin.cast_cast,Fin.cast_refl]
  change Fin.addCases (motive := fun _ => Fin (n+j)) (fun k => Fin.castAdd j (io.key k))
    (Fin.natAdd n) (Fin.natAdd F.keyWidth i) = _
  rw [Fin.addCases_right]

theorem Extension.bus_answer (e : Extension F G j) (io : Bus F.keyWidth Y n) :
    (e.bus io).answer = wires j io.answer := rfl

def low (u : Word (n+j)) : Word n := fun i => u (Fin.castAdd j i)

def high (u : Word (n+j)) : Word j := fun i => u (Fin.natAdd n i)

theorem low_load (out : I ↪ Fin n) (v : I → Bool) (u : Word (n+j)) :
    low (load (wires j out) v u) = load out v (low u) := by
  funext i
  by_cases hit : ∃ a, out a = i
  · obtain ⟨a,rfl⟩ := hit
    exact (load_at (wires j out) v u a).trans (load_at out v (low u) a).symm
  · have miss := not_exists.mp hit
    have skip : ∀ a, wires j out a ≠ Fin.castAdd j i :=
      fun a eq => miss a ((Fin.castAddEmb j).injective eq)
    rw [low,load_off _ _ _ _ skip,load_off _ _ _ _ miss]
    rfl

theorem high_load (out : I ↪ Fin n) (v : I → Bool) (u : Word (n+j)) :
    high (load (wires j out) v u) = high u := by
  funext r
  exact load_off _ _ _ _ fun i => separate (out i) r

theorem load_low (j : ℕ) (out : I ↪ Fin n) (v : I → Bool) (i : Fin n) :
    load (wires j out) v (fun _ => false) (Fin.castAdd j i) =
      load out v (fun _ => false) i :=
  congrFun (low_load out v (fun _ : Fin (n+j) => false)) i

theorem load_high (j : ℕ) (out : I ↪ Fin n) (v : I → Bool) (r : Fin j) :
    load (wires j out) v (fun _ => false) (Fin.natAdd n r) = false :=
  congrFun (high_load out v (fun _ : Fin (n+j) => false)) r

theorem low_update (u : Word (n+j)) (i : Fin n) (v : Bool) :
    low (Function.update u (Fin.castAdd j i) v) = Function.update (low u) i v := by
  funext r
  by_cases eq : r = i
  · subst r
    simp [low]
  · have ne : Fin.castAdd j r ≠ Fin.castAdd j i := fun h => eq ((Fin.castAddEmb j).injective h)
    simp only [low,Function.update_of_ne eq,Function.update_of_ne ne]

theorem high_update (u : Word (n+j)) (i : Fin n) (v : Bool) :
    high (Function.update u (Fin.castAdd j i) v) = high u := by
  funext r
  exact Function.update_of_ne (separate i r).symm _ _

def bit (j : ℕ) : BitOp n → BitOp (n+j)
  | .lit i v => .lit (Fin.castAdd j i) v
  | .nand i a b => .nand (Fin.castAdd j i) (Fin.castAdd j a) (Fin.castAdd j b)

theorem low_bit (g : BitOp n) (u : Word (n+j)) :
    low ((bit j g).step u) = g.step (low u) := by
  cases g <;> exact low_update ..

theorem high_bit (g : BitOp n) (u : Word (n+j)) :
    high ((bit j g).step u) = high u := by
  cases g <;> exact high_update ..

def prepare (j : ℕ) (ops : List (BitOp n)) := ops.map (bit j)

theorem prepare_length (j : ℕ) (ops : List (BitOp n)) : (prepare j ops).length = ops.length :=
  List.length_map (bit j)

theorem low_prepare (ops : List (BitOp n)) (u : Word (n+j)) :
    low (BitOp.run (prepare j ops) u) = BitOp.run ops (low u) := by
  induction ops generalizing u with
  | nil => rfl
  | cons g ops ih =>
    change low (BitOp.run (prepare j ops) ((bit j g).step u)) = _
    rw [ih,low_bit]
    rfl

theorem high_prepare (ops : List (BitOp n)) (u : Word (n+j)) :
    high (BitOp.run (prepare j ops) u) = high u := by
  induction ops generalizing u with
  | nil => rfl
  | cons g ops ih =>
    change high (BitOp.run (prepare j ops) ((bit j g).step u)) = _
    rw [ih,high_bit]

def command (j : ℕ) : Command n → Command (n+j)
  | .bit op => .bit (bit j op)
  | .ask i => .ask (Fin.castAdd j i)

def code (j : ℕ) (ops : List (Command n)) := ops.map (command j)

theorem code_length (j : ℕ) (ops : List (Command n)) : (code j ops).length = ops.length :=
  List.length_map (command j)

end Cryptix.CertiAkita.Meter.V7Bus
