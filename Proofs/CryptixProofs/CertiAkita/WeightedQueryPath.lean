import CryptixProofs.CertiAkita.WeightedQueryAdvance
import CryptixProofs.CertiAkita.WeightedExecutionRecorded

/-!
# Recovering the weighted opening from the recorded successor

The continuation is indexed by the verifier's own cursor, challenger,
round data and keys. The same execution supplies the three initial
sum-check answers, the work answer and the rest of the chain.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.WhirMCA
  Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Exec.Hop4AirSound

attribute [local irreducible] AllQueriesInDb dbExtractZkCols dbExtractZkMaskCol dom rc
  verifyWhirZkWithWeightWith

variable {D : Table} {scope : Scope} {i : Input} {root : Digest64} {mask : EF}

/-- It suffices to prove the opening at the first successor, for the
actual tail of this execution and the entry found at its initial state. -/
def Suffix (scope : Scope) (D : Table) :=
  ∀ {point targets : Array EF} {em : ExtraMaskOpening} {c : TwoCursor} {t : V7Challenger}
    {v : EF} {root : Digest64} {ρ γ β ξ : EF} {oods : Array (EF × EF)}
    (f : Execution.M22 D point targets em c t v root ρ γ β ξ oods)
    (_ : Execution.Keys f) (rd : Round D c t v root γ ρ) (rest : Later f rd),
    point.size = 22 → oods.size = 2 → f.inter = .cons rd rest →
    InterChainKeysInDbGen 5 D (context point targets).pAct γ (some ρ)
      (fun j => ((context point targets).rcAt j).numQueries) rest →
    ChMeta rd.t6 8 rd.t6.state .empty →
    let e := firstEntry rd (Execution.weight point em β ξ oods)
    Entry.read (seed scope) 1 D rd.t6.state = some e → Inter.Open 1 D e

theorem of_accept {H : Answers}
    (clean : ¬Trouble (joint scope) D) (aligned : Aligned scope D i.point i.targets i.em)
    (run : verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets
      (some i.em) i.proof = some (root,mask))
    (keys : AllQueriesInDb H D (recorder i.point i.targets i.em i.proof))
    (tail : Suffix scope D) : ValidOpening D i root mask := by
  have fold := fold_clean clean
  have steps := FoldMarker.step_clean fold
  have nc := Steps.no_collision steps
  obtain ⟨_,_,_,pt,ht,hd,hw⟩ :=
    p1_2_verifyWhirZkWithWeight_extraMask_guards _ _ _ _ _ _ _ _ run
  have recd := recorder_sound nc run keys
  have setup := read_setup nc aligned (Steps.setup_clean steps) ht hd recd
  obtain ⟨c,t,ρ,γ,β,ξ,claim,oods,init,_,hm,first,more,sz,eq,hr,hg,hb,hx,start⟩ := setup
  have scal := scalar_eq D root i.point i.targets i.em mask ρ γ β ξ claim oods ht hd sz eq
  obtain ⟨f⟩ := Execution.complete run init sz scal
  obtain ⟨k⟩ := Execution.recorded nc hm f more
  obtain ⟨rd,rest,he,⟨k0⟩,⟨kr⟩⟩ := Execution.Keys.head k
  obtain ⟨u,replay⟩ := first_updates nc hm first
  have no := Steps.no_update_hit steps start hm replay
  have lines := FoldMarker.lines_clean fold start hm replay
  have read := read_third steps start hm replay
  let w := Execution.weight i.point i.em β ξ oods
  obtain ⟨lookup,pull⟩ := next_open rd k0 clean u replay i.point i.targets i.em mask w read lines
  have metaOut : ChMeta rd.t6 8 rd.t6.state .empty := by
    rw [k0.hMetaOut.2.2.2.1]
    exact k0.hMetaOut
  have next := tail f k rd rest pt sz he kr metaOut lookup
  obtain ⟨P,B,sub,large,deg,agree,out⟩ := pull next
  let a := fromDb D root i.point i.targets i.em mask
  have mem : P ∈ a.candidates ρ.toModel γ.toModel := by
    rw [Instance.candidates,mem_singleJohnsonList]
    exact ⟨deg,large.trans (Finset.card_le_card fun z hz => Finset.mem_filter.mpr
      ⟨sub hz,agree z hz⟩)⟩
  have initial := (u.backward_or_hit w claim replay mem out).resolve_right no
  exact ⟨B,sub,large,(a.recover hw sub large deg agree (initial.trans scal) hr hg hb hx).1⟩

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
