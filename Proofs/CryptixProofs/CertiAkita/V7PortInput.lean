import CryptixProofs.CertiAkita.V7Port

/-!
# Loading the measured packet and side information

The input mapping sends the first 899991 bits to the original packet
wires and the extra bits to fresh wires. No projection of the work
register is supplied free of charge. All extra bits are discarded when
the packet is copied to the second stage.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Port

open Meter Meter.Compile Meter.Compile.APQ2
open OuterAir OuterAir.Paired
open Cryptix.CertiBlake2b (Digest64)
open scoped Classical

variable {Z : Type} [Fintype Z] {z : ℕ} (inner : Z ↪ Word z)

variable (B : Processor) (j : ℕ)

def loadMap : Fin (cap*9+j) ↪ Fin (B.width+j) :=
  let left := finProdFinEquiv.symm.toEmbedding.trans B.packet
  finSumFinEquiv.symm.toEmbedding.trans
    ((left.sumMap (Function.Embedding.refl _)).trans finSumFinEquiv.toEmbedding)

theorem loadMap_left (i : Fin cap × Fin 9) :
    loadMap B j (Fin.castAdd j (finProdFinEquiv i)) = Fin.castAdd j (B.packet i) := by
  simp only [loadMap,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    finSumFinEquiv_symm_apply_castAdd]
  change Fin.castAdd j (B.packet (finProdFinEquiv.symm (finProdFinEquiv i))) = _
  rw [Equiv.symm_apply_apply]

theorem loadMap_right (i : Fin j) :
    loadMap B j (Fin.natAdd (cap*9) i) = Fin.natAdd B.width i := by
  simp only [loadMap,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    finSumFinEquiv_symm_apply_natAdd]
  rfl

def input : Fin (bits (OutputWord j)) ↪ Fin (B.width+j) :=
  (finCongr (Matrix.word_width _)).toEmbedding.trans (loadMap B j)

def positions : Packet.Wires (B.width+j) cap :=
  B.packet.trans (Fin.castAddEmb j)

theorem read (w : OutputWord (z+1)) (i : Fin (cap*9+(z+1))) :
    load (input B (z+1)) ((format inner).work w) (fun _ => false) (loadMap B (z+1) i) = w i := by
  let e := finCongr (Matrix.word_width (cap*9+(z+1)))
  have eq : input B (z+1) (e.symm i) = loadMap B (z+1) i :=
    congrArg (loadMap B (z+1)) (e.apply_symm_apply i)
  rw [← eq,load_at]
  exact congrArg w (e.apply_symm_apply i)

theorem emitted (w : OutputWord (z+1)) :
    let out := positions B (z+1)
    let mem := load (input B (z+1)) ((format inner).work w) (fun _ => false)
    Packet.Emits out (BitOp.run (normalize out) mem) (frame w) := by
  refine normalize_emits (positions B (z+1)) (fun i => w (Fin.castAdd (z+1) i)) _ ?_
  intro a b
  have h := read inner B w (Fin.castAdd (z+1) (finProdFinEquiv (a,b)))
  rw [loadMap_left] at h
  exact h

end Cryptix.CertiAkita.V7.Port
