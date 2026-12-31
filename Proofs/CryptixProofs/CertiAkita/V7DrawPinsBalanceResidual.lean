import CryptixProofs.CertiAkita.V7DrawPinsBalanceChecks

/-!
# The aggregate equation obtained from the sampled acceptance checks

The successful message accumulator and final residual comparison are
transported to the extension-field model. A shard's last intermediate
accumulator is its residual because the verified shape is nonempty.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.DrawPins

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open GoldilocksExt5 (starkModel)
open Polynomial

variable {sys : System5} {a : V7.Sponge.Attempt} {β γ : GoldilocksExt5}

theorem Checks.residual (h : Checks sys a β γ) :
    lookupSum β.toModel γ.toModel (msgItems starkModel a.batch.preamble) +
      (a.batch.proofs.toList.map fun π => (Stark.residual π).toModel).sum = 0 := by
  obtain ⟨_,_,_,msgs,zero⟩ := h
  have map := (messagesAccumulator_model starkModel β γ _ msgs).2.trans
    (congrArg _ List.map_map)
  have eq := ((starkModel.ext.beq_iff _ _).mp zero).trans starkModel.ext.map_zero
  rw [← Array.foldl_toList,toModel_foldl_residual,map] at eq
  exact eq

theorem Checks.aggregate (h : Checks sys a β γ) :
    lookupSum β.toModel γ.toModel (msgItems starkModel a.batch.preamble) +
      (a.batch.preamble.headers.toList.zipIdx.map fun e =>
        (accsOf starkModel a.batch.proofs e.2).back?.getD
          (lookupSum β.toModel γ.toModel (claimItems starkModel e.1.claims))).sum = 0 := by
  refine Eq.trans ?_ h.residual
  apply congrArg (_ + ·)
  apply congrArg List.sum
  obtain ⟨sizes,_,parts,_⟩ := h
  refine List.ext_getElem (by simp [sizes]) fun i hi hj => ?_
  have head : i < a.batch.preamble.headers.size := by simpa using hi
  have proof : i < a.batch.proofs.size := by simpa using hj
  have shape := (parts i _ _ (Array.getElem?_eq_getElem head) (Array.getElem?_eq_getElem proof)).1
  obtain ⟨_,positive,size⟩ := sizes_of_shapeOk shape
  simp only [List.getElem_map,List.getElem_zipIdx,Array.getElem_toList,Nat.zero_add]
  have eq := toModel_residual (M := starkModel) (proof := a.batch.proofs[i])
    (by omega) (lookupSum β.toModel γ.toModel (claimItems starkModel a.batch.preamble.headers[i].claims))
  simp only [accsOf,Array.getElem?_eq_getElem proof]
  exact eq.symm

end Cryptix.CertiAkita.V7.DrawPins
