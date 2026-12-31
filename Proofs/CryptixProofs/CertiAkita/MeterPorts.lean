import CryptixProofs.CertiAkita.MeterMatrix
import CryptixProofs.CertiAkita.MatrixWitnessOutput

/-!
# Public bit conventions for the matrix experiment

The key port uses one presence bit and eight little-endian data bits
per byte position. The digest port uses consecutive digest bytes,
least significant bit first within each byte. The measured word
is transferred bit for bit and the witness encoding is fixed.
-/

noncomputable section
namespace Cryptix.CertiAkita.Meter.Matrix

open OuterAir.Paired.Pinned.MatrixWitness
open Cryptix.CertiBlake2b (Digest64)

def slots (cap : ℕ) (b : ByteArray) : Word (cap*9) :=
  Packet.bit b ∘ finProdFinEquiv.symm

theorem slots_emit {cap : ℕ} {b : ByteArray} (h : b.size ≤ cap) :
    Packet.Emits finProdFinEquiv.toEmbedding (slots cap b) b := by
  exact ⟨h,fun _ => by simp [slots]⟩

theorem slots_inj {cap : ℕ} {b c : ByteArray} (hb : b.size ≤ cap) (hc : c.size ≤ cap)
    (eq : slots cap b = slots cap c) : b = c :=
  Packet.unique (slots_emit hb) (eq.symm ▸ slots_emit hc)

theorem word_width (n : ℕ) : bits (Word n) = n := by
  rw [bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.clog_pow _ _ (by decide)]

theorem answer_width : bits Digest64 = 512 := by
  rw [bits,Qrom.digest_card,Nat.clog_pow _ _ (by decide)]

attribute [local irreducible] Digest64.toBytes

def answerBits (d : Digest64) : Word (64*8) := fun i =>
  let p : Fin 64 × Fin 8 := finProdFinEquiv.symm i
  (d.toBytes[p.1.val]'(p.1.isLt.trans_eq (Digest64.toBytes_size d).symm)).toBitVec.getLsbD p.2.val

theorem answerBits_injective : Function.Injective answerBits := by
  intro a b eq
  apply Digest64.toBytes_injective
  apply ByteArray.ext_getElem ((Digest64.toBytes_size a).trans (Digest64.toBytes_size b).symm)
  intro i hi hj
  apply UInt8.toBitVec_injective
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  let pair : Fin 64 × Fin 8 := (⟨i,hi.trans_eq (Digest64.toBytes_size a)⟩,⟨j,bound⟩)
  have h := congrFun eq (finProdFinEquiv pair)
  simpa only [answerBits,Equiv.symm_apply_apply,pair] using h

def portCast {m n : ℕ} (h : m = n) : Word m ≃ Word n :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl _)

theorem portCast_bit {m n : ℕ} (h : m = n) (v : Word m) (i : Fin n) :
    portCast h v i = v (Fin.cast h.symm i) := rfl

variable {X : Type} [Fintype X] (n cap : ℕ) (bytes : X → ByteArray)
  (inj : Function.Injective bytes) (fit : ∀ x, (bytes x).size ≤ cap)

def ofBytes : Format X Digest64 (Word n) (Option Witness) where
  keyWidth := cap*9
  key := ⟨slots cap ∘ bytes, fun a b eq => inj (slots_inj (fit a) (fit b) eq)⟩
  answer := (⟨answerBits,answerBits_injective⟩ : Digest64 ↪ Word 512).trans
    (portCast answer_width.symm).toEmbedding
  work := (portCast (word_width n).symm).toEmbedding
  result := output

theorem key_bit (x : X) (i : Fin cap × Fin 9) :
    (ofBytes n cap bytes inj fit).key x (finProdFinEquiv i) = Packet.bit (bytes x) i := by
  change Packet.bit (bytes x) (finProdFinEquiv.symm (finProdFinEquiv i)) = _
  rw [Equiv.symm_apply_apply]

theorem port_resources (A : Circuit X Digest64 (Word n)) :
    let F := ofBytes n cap bytes inj fit
    A.portCost F = ⟨cap*9 + 512 + n + A.tape.length + n,cap*9 + 512 + n,A.calls⟩ ∧
    logWidth F.keyWidth Digest64 = 1 + cap*9 + 512 ∧
    ioTicks F.keyWidth Digest64 = cap*9 + 512 + (1 + cap*9 + 512) ∧
    F.result.width = 532483 := by
  intro F
  simp only [Circuit.portCost,logWidth,ioTicks,answer_width,word_width,F,ofBytes,width,and_self]

end Cryptix.CertiAkita.Meter.Matrix
