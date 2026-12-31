import CryptixProofs.CertiAkita.WeightedUpdate
import CryptixProofs.CertiAkita.WeightedStepsReplay
import CryptixProofs.CertiAkita.WeightedRecorderLinkBound

/-!
# Three recorded steps under one setup and response test

The conclusion is the weighted round-zero reduction to agreement and
truth of the third folded claim. Receipt of a valid proof is never
assumed in the probability experiment. The scope mismatch is charged
separately for adaptively chosen public parameters.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Hop4AirSound
open scoped Classical

attribute [local irreducible] Recorded ReadSetup ThroughThree AllQueriesInDb
  verifyWhirZkWithWeightWith

theorem three_of_accept {D : Table} {scope : Scope} {H : Answers}
    {point targets : Array EF} {em : ExtraMaskOpening} {proof : ByteArray}
    {root : Digest64} {mask : EF}
    (clean : ¬ Trouble (Steps.joint scope) D)
    (aligned : Aligned scope D point targets em)
    (run : verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params point targets
      (some em) proof = some (root,mask))
    (keys : AllQueriesInDb H D (recorder point targets em proof)) :
    ThroughThree H D point targets em proof root mask := by
  have nc := Steps.no_collision clean
  obtain ⟨_,_,_,_,targetsSize,dots,weights⟩ :=
    p1_2_verifyWhirZkWithWeight_extraMask_guards _ _ _ _ _ _ _ _ run
  have recorded := recorder_sound nc run keys
  have start := read_setup nc aligned (Steps.setup_clean clean) targetsSize dots recorded
  exact transfer_three nc targetsSize dots weights start (fun h hm hr =>
    Steps.no_update_hit clean h hm hr)

variable {W : Type*} (scope : Scope) (input : Adv W → Input)

def MissingThree (Nv : ℕ) (st : Outcome W Nv) : Prop :=
  let b := input (verSavedAdv st.1)
  ∃ root mask, verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 st.2) cert.params
      b.point b.targets (some b.em) b.proof = some (root,mask) ∧
    ¬∃ H : Answers, ThroughThree H st.2 b.point b.targets b.em b.proof root mask

theorem three_cases (Nv : ℕ) (st : Outcome W Nv) (h : MissingThree input Nv st) :
    ScopeError scope input Nv st ∨ Trouble (Steps.joint scope) st.2 ∨
      Missing (programOf input) Nv st := by
  obtain ⟨root,mask,run,bad⟩ := h
  let b := input (verSavedAdv st.1)
  by_cases aligned : Aligned scope st.2 b.point b.targets b.em
  · right
    by_cases problem : Trouble (Steps.joint scope) st.2
    · exact Or.inl problem
    refine Or.inr ?_
    rintro ⟨H,keys⟩
    exact bad ⟨H,three_of_accept problem aligned run keys⟩
  · exact Or.inl ⟨root,mask,run,aligned⟩

end Cryptix.CertiAkita.BlindedHop.Weighted
