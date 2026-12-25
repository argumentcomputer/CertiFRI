import CryptixProofs.CertiFRI.Exec.Stark.CompletenessShard
import CryptixProofs.CertiFRI.Exec.HonestTensor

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

namespace Cryptix.CertiFRI.Exec.Stark

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri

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
  complete s params w claims hlog hst hshape hbatch hwidth hunif hcomm _hpre := by
    simp only [tensorPcsProve, hlog, ↓reduceDIte]
    unfold pinnedPcsCheck
    cases multiArity
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact completeness_verifyClaimsFromTensor M.toFieldModel params claims _ inH friH chal s w
        grind hunif hcomm hinj hst hshape hbatch hwidth hbits hgrind
    · simp only [↓reduceIte]
      exact completeness_verifyClaimsFromTensorMultiArity M.toFieldModel params claims _ inH friH
        chal s w grind hunif hcomm hinj hst hshape hbatch hwidth hbits hgrind

/-! ## With the proof of work as a condition -/

/-- The proof-of-work witnesses of the honest opening proof's own run pass their checks: the
condition under which the honest opening prover is complete for any witness search. True for
claims whose first domain does not exist in the field. -/
def tensorPowOk (M : StarkModel F EF K) (multiArity : Bool)
    {friMmcs : Mmcs EF D} (friH : HonestMmcs friMmcs) (chal : Challenger σ F EF D) (grind : σ → ℕ → F) (s : σ)
    (params : FriParams) (w : Committed F K) (claims : Array (CommitmentOpening EF D)) : Prop :=
  ∀ h : logMaxHeight params.logBlowup (claimShape claims) ≤ TwoAdicOps.twoAdicity (F := F),
    if multiArity then
      (honestChallengesTensorMulti M.toFieldModel params (claimShape claims)
        (M.wellFormed params _ h) friH chal s w (claimPoints claims) (claimValues claims)
        grind).powOk = true
    else
      (honestChallengesTensor M.toFieldModel params (claimShape claims)
        (M.wellFormed params _ h) friH chal s w (claimPoints claims) (claimValues claims)
        grind).powOk = true

/-- **The honest opening prover with the proof of work as its condition** (`tensorPcsProverPow`):
the prover of `tensorPcsProver`, complete for any witness search at every call where the
witnesses of its own run pass (`tensorPowOk`). -/
noncomputable def tensorPcsProverPow (M : StarkModel F EF K) (multiArity : Bool)
    {inputMmcs : Mmcs F D} {friMmcs : Mmcs EF D} (inH : HonestMmcs inputMmcs)
    (friH : HonestMmcs friMmcs) (chal : Challenger σ F EF D) (grind : σ → ℕ → F)
    (hinj : Function.Injective M.ext.toModel)
    (hbits : ∀ s bits, (chal.sampleBits s bits).1 < 2 ^ bits) :
    PcsProver M inH.commit (pinnedPcsCheck multiArity inputMmcs friMmcs chal) where
  prove := tensorPcsProve M multiArity inH friH chal grind
  pre := tensorPowOk M multiArity friH chal grind
  complete s params w claims hlog hst hshape hbatch hwidth hunif hcomm hpow := by
    have hp := hpow hlog
    simp only [tensorPcsProve, hlog, ↓reduceDIte]
    unfold pinnedPcsCheck
    cases multiArity
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
      unfold verifyClaimsFromTensor
      rw [hunif, hcomm, Bool.true_and]
      exact completeness_honestProverTensor_from_of_pow M.toFieldModel params _ _ inH friH chal s w
        _ _ grind hinj hst hshape hbatch hwidth hbits hp
    · simp only [↓reduceIte] at hp ⊢
      unfold verifyClaimsFromTensorMultiArity
      rw [hunif, hcomm, Bool.true_and]
      exact completeness_honestProverTensorMulti_from_of_pow M.toFieldModel params _ _ inH friH
        chal s w _ _ grind hinj hst hshape hbatch hwidth hbits hp

end Cryptix.CertiFRI.Exec.Stark
