import CertiFriProofs.Exec.Stark.CompletenessShard
import CertiFriProofs.Exec.HonestTensor

/-!
# The honest opening prover of the pinned verifier

`tensorPcsProver`: the honest tensor-batched prover of the opening proof
(`Exec/HonestTensor.lean`), with variable-arity folding when the verifier folds with variable
arity, as a complete prover (`PcsProver`) for the opening check of the pinned verifier
(`pinnedPcsCheck`), over any commitment schemes with honest provers (`HonestMmcs`).

It is complete under two hypotheses on the challenger and the witness search: the challenger
samples integers in range (`hbits`), and the search returns a passing proof-of-work witness in
every state and for every difficulty (`hgrind`). With no proof of work the second holds for any
search on a valid challenger (`checkWitness_of_bits_eq_zero`).
-/

namespace CertiFri.Exec.Stark

open CertiFri.Stark CertiFri.Fri

variable {σ F EF D K : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Field K] [DecidableEq K] [DecidableEq D] [Inhabited D]

/-- The honest opening proof of the pinned verifier: the tensor-batched honest prover, folding
with the canonical variable-arity schedule if `multiArity`, by two otherwise; an empty proof for
claims whose first domain does not exist in the field. -/
noncomputable def tensorPcsProve (M : StarkModel F EF K) (multiArity : Bool)
    {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} (inH : HonestMmcs inputMmcs)
    (friH : HonestMmcs friMmcs) (chal : Challenger σ F EF D) (grind : σ → ℕ → F) (s : σ)
    (params : FriParams) (w : Committed F K) (claims : Array (CommitmentOpening EF D)) :
  FriProof F EF D inputMmcs.MultiProof friMmcs.MultiProof :=
  if h : logMaxHeight params.logBlowup (claimShape claims) ≤ TwoAdicOps.twoAdicity (F := F) then
    if multiArity then
      honestProofTensorMulti M.toFieldModel params (claimShape claims)
        (M.wellFormed params _ h) inH friH chal s w (claimPoints claims) (claimValues claims)
        grind
    else
      honestProofTensor M.toFieldModel params (claimShape claims)
        (M.wellFormed params _ h) inH friH chal s w (claimPoints claims) (claimValues claims)
        grind
    else ⟨#[], #[], #[], #[], #[], 0⟩

/-- **The honest opening prover of the pinned verifier** (`tensorPcsProve`), a complete prover. -/
noncomputable def tensorPcsProver (M : StarkModel F EF K) (multiArity : Bool)
    {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} (inH : HonestMmcs inputMmcs)
    (friH : HonestMmcs friMmcs) (chal : Challenger σ F EF D) (grind : σ → ℕ → F)
    (hinj : Function.Injective M.ext.toModel)
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits)
    (hgrind : ∀ s bits, (chal.checkWitness s bits (grind s bits)).1 = true) :
    PcsProver M inH.commit (pinnedPcsCheck multiArity inputMmcs friMmcs chal) where
  prove := tensorPcsProve M multiArity inH friH chal grind
  complete s params w claims hlog hst hshape hbatch hwidth hunif hcomm := by
    simp only [tensorPcsProve, hlog, ↓reduceDIte]
    unfold pinnedPcsCheck
    cases multiArity
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact completeness_verifyClaimsFromTensor M.toFieldModel params claims _ inH friH chal s w
        grind hunif hcomm hinj hst hshape hbatch hwidth hbits hgrind
    · simp only [↓reduceIte]
      exact completeness_verifyClaimsFromTensorMultiArity M.toFieldModel params claims _ inH friH
        chal s w grind hunif hcomm hinj hst hshape hbatch hwidth hbits hgrind

end CertiFri.Exec.Stark
