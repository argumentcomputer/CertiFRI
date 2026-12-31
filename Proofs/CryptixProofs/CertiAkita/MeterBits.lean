import CryptixProofs.CertiAkita.MeterCircuit

/-!
# Fixed bit interfaces and the measured packet

The experimental interface fixes the labels of measured words, oracle
inputs, oracle replies and returned objects before choosing any circuit.
Only the measured work word is loaded. The remaining memory starts at
zero. Creating constants and computing the packet take instructions.
After the packet stage a fresh memory receives only the packet wires.

The result type may contain unbounded mathematical witnesses. A partial
encoding allows a bounded subset, with at most one object per bit string.
The output relation must use the fixed public encoding. Choosing a new
encoding after seeing a particular program could hide computation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter

abbrev Word (n : ℕ) := Fin n → Bool

structure Output (α : Type) where
  width : ℕ
  code : α → Option (Word width)
  unique : ∀ {a b : α} {v}, code a = some v → code b = some v → a = b

structure Format (X Y W α : Type) [Fintype X] [Fintype Y] [Fintype W] where
  keyWidth : ℕ
  key : X ↪ Word keyWidth
  answer : Y ↪ Word (bits Y)
  work : W ↪ Word (bits W)
  result : Output α

section Port

variable {X Y W α : Type} [Fintype X] [Fintype Y] [Fintype W]

theorem Format.key_fits (F : Format X Y W α) : bits X ≤ F.keyWidth := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  simpa only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_le_of_injective F.key F.key.injective

/-- An expanded public key encoding is charged even during basis
initialization. The readout is the unchanged work register. -/
def Circuit.portCost (A : Circuit X Y W) (F : Format X Y W α) : Cost :=
  let width := F.keyWidth + bits Y + bits W
  ⟨width + A.tape.length + bits W,width,A.calls⟩

theorem Circuit.cost_le_port (A : Circuit X Y W) (F : Format X Y W α) :
    A.cost.Fits (A.portCost F) := by
  have h := F.key_fits
  simp only [Cost.Fits,Circuit.cost,portCost]
  omega

end Port

variable {n k : ℕ}

def load {I : Type} (dst : I ↪ Fin n) (v : I → Bool) (s : Word n) : Word n :=
  Function.extend dst v s

theorem load_at {I : Type} (dst : I ↪ Fin n) (v : I → Bool) (s : Word n) (i : I) :
    load dst v s (dst i) = v i :=
  dst.injective.extend_apply v s i

theorem load_off {I : Type} (dst : I ↪ Fin n) (v : I → Bool) (s : Word n) (j : Fin n)
    (h : ∀ i, dst i ≠ j) : load dst v s j = s j :=
  Function.extend_apply' _ _ _ (not_exists.mpr h)

inductive BitOp (n : ℕ) where
  | lit (out : Fin n) (value : Bool)
  | nand (out left right : Fin n)

def BitOp.step : BitOp n → Word n → Word n
  | .lit out b, s => Function.update s out b
  | .nand out l r, s => Function.update s out (!(s l && s r))

def BitOp.run (ops : List (BitOp n)) (s : Word n) :=
  ops.foldl (fun m op => op.step m) s

theorem BitOp.append (a b : List (BitOp n)) (s : Word n) :
    run (a ++ b) s = run b (run a s) := List.foldl_append

namespace Packet

/-- Every slot has a presence bit followed by the eight data bits,
least significant first. All bits of an unused slot are zero. -/
def bit (b : ByteArray) (p : Fin k × Fin 9) : Bool :=
  if h : p.1.val < b.size then
    if p.2.val = 0 then true else (b[p.1.val]'h).toBitVec.getLsbD (p.2.val - 1)
  else false

abbrev Wires (n k : ℕ) := (Fin k × Fin 9) ↪ Fin n

def Emits (out : Wires n k) (s : Word n) (b : ByteArray) : Prop :=
  b.size ≤ k ∧ ∀ p, s (out p) = bit b p

theorem present (out : Wires n k) (s : Word n) (b : ByteArray)
    (h : Emits out s b) (i : Fin k) :
    s (out (i,0)) = true ↔ i.val < b.size := by
  rw [h.2]
  simp [bit]

theorem unique {out : Wires n k} {s : Word n} {b c : ByteArray}
    (hb : Emits out s b) (hc : Emits out s c) : b = c := by
  have len : b.size = c.size := by
    have bx := hb.1
    have cx := hc.1
    rcases lt_trichotomy b.size c.size with lt|eq|gt
    · let i : Fin k := ⟨b.size,by omega⟩
      exact False.elim ((Nat.lt_irrefl _) ((present out s b hb i).mp
        ((present out s c hc i).mpr lt)))
    · exact eq
    · let i : Fin k := ⟨c.size,by omega⟩
      exact False.elim ((Nat.lt_irrefl _) ((present out s c hc i).mp
        ((present out s b hb i).mpr gt)))
  apply ByteArray.ext
  apply Array.ext len
  intro i hi hj
  apply UInt8.toBitVec_injective
  apply BitVec.eq_of_getLsbD_eq
  intro j hj'
  let p : Fin k × Fin 9 := (⟨i,lt_of_lt_of_le hi hb.1⟩,⟨j+1,by omega⟩)
  have h := (hb.2 p).symm.trans (hc.2 p)
  change i < b.size at hi
  change i < c.size at hj
  simpa only [bit,p,hi,hj,↓reduceDIte,Nat.succ_ne_zero,↓reduceIte,
    Nat.add_sub_cancel,ByteArray.getElem_eq_getElem_data] using h

def clean (out : Wires n k) (s : Word n) : Word n :=
  load out (s ∘ out) (fun _ => false)

theorem only_packet {out : Wires n k} {s : Word n} {b : ByteArray} (h : Emits out s b) :
    clean out s = load out (bit b) (fun _ => false) := by
  unfold clean
  exact congrArg (fun v => load out v (fun _ => false)) (funext h.2)

end Packet
end Cryptix.CertiAkita.Meter
