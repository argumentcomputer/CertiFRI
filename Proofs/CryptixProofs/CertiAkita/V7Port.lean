import CryptixProofs.CertiAkita.MeterCompileAPQ2

/-!
# The tagged oracle port and measured output

Every address includes a full APQ2 key, a tag, and room for an
independently fixed inner address. Unused wires are zero. The tag
distinguishes even two all-zero keys. An inner encoding is fixed before
the experiment. The bit count charges its entire width.

A measured word also has an auxiliary suffix. That suffix can carry
arbitrary data alongside the packet. The processor discards it after
normalization. The same suffix is available when defining the original
joint event.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Port

open Meter Meter.Compile Meter.Compile.APQ2
open OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable {Z : Type} [Fintype Z] {z : ℕ} (inner : Z ↪ Word z)

def encoding : Family.Domain Public.Statement ⊕ Z → Word (Ports.keyWidth + (z+1))
  | .inl x => Fin.append (Ports.key x) (fun _ => false)
  | .inr y => Fin.append (fun _ => false) (Fin.cons true (inner y))

omit [Fintype Z] in
theorem disjoint (x : Family.Domain Public.Statement) (y : Z) :
    encoding inner (.inl x) ≠ encoding inner (.inr y) := by
  intro eq
  have h := congrFun eq (Fin.natAdd Ports.keyWidth 0)
  simp only [encoding,Fin.append_right,Fin.cons_zero] at h
  contradiction

omit [Fintype Z] in
theorem injective : Function.Injective (encoding inner) := by
  intro x y eq
  cases x <;> cases y
  · apply congrArg Sum.inl
    apply Ports.key.injective
    funext i
    simpa only [encoding,Fin.append_left] using congrFun eq (Fin.castAdd (z+1) i)
  · exact False.elim (disjoint inner _ _ eq)
  · exact False.elim (disjoint inner _ _ eq.symm)
  · apply congrArg Sum.inr
    apply inner.injective
    funext i
    simpa only [encoding,Fin.append_right,Fin.cons_succ] using
      congrFun eq (Fin.natAdd Ports.keyWidth i.succ)

abbrev OutputWord (j : ℕ) := Word (cap*9+j)

def format : Format (Family.Domain Public.Statement ⊕ Z) Digest64 (OutputWord (z+1))
    (Option Pinned.MatrixWitness.Witness) where
  keyWidth := Ports.keyWidth + (z+1)
  key := ⟨encoding inner,injective inner⟩
  answer := Ports.answer
  result := Ports.result
  work := (Matrix.portCast (Matrix.word_width _).symm).toEmbedding

theorem lengths : (format inner).keyWidth = 162333 + (z+1) ∧
    logWidth (format inner).keyWidth Digest64 = 162846 + (z+1) ∧
    ioTicks (format inner).keyWidth Digest64 = 325691 + 2*(z+1) ∧
    (format inner).result.width = 532483 := by
  have h : (format inner).keyWidth = 162333 + (z+1) := rfl
  rw [ioTicks,logWidth,h,Matrix.answer_width]
  exact ⟨rfl,by omega,by omega,rfl⟩

variable {j : ℕ}

def frame (w : OutputWord j) : ByteArray :=
  packet cap (fun i => w (Fin.castAdd j i))

theorem frame_append (u : Register) (v : Word j) :
    frame (Fin.append u v) = packet cap u := by
  simp only [frame,Fin.append_left]

theorem cover (b : ByteArray) (v : Word j) (h : b.size < 100000) :
    ∃ w : OutputWord j, frame w = b ∧ (∀ i, w (Fin.natAdd (cap*9) i) = v i) := by
  obtain ⟨u,rfl⟩ := (measured_iff b).mpr h
  exact ⟨Fin.append u v,frame_append u v,Fin.append_right u v⟩

end Cryptix.CertiAkita.V7.Port
