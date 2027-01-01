import CryptixProofs.CertiAkita.WideAirPrefixChecks

/-!
# Trace extraction for the current wide admission path

Successful preparation entails every actual layer and sumcheck on
one challenger, including the explicit AIR gate equality, the full
target vector and the exhausted cursor. No algebraic consistency of
unopened trace rows is assumed or concluded.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.WideAirPrefix

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Ext5Air (MacroRow)
open Cryptix.CertiWHIR.Blake2b512Air (ShiftIn)
open Cryptix.CertiWHIR.Ext5Air (macroRowOfArray)
open Cryptix.CertiWHIR.Blake2b512Air (shiftInOfArray)
open WideAir (Public Shape Obligations prepareWith)
open Gkr (E State Values Reads Rounds)

private theorem checked {A : Type} {b : Bool} {k : PUnit → Option A} {out : A}
    (h : (if b = true then (failure >>= k) else k PUnit.unit) = some out) :
    b = false ∧ k PUnit.unit = some out := by
  cases b
  · exact ⟨rfl,h⟩
  · cases h

private theorem same {A : Type} [BEq A] [LawfulBEq A] {x y : A} (h : (x != y) = false) :
    x = y := by
  by_contra ne
  have yes : (x != y) = true := bne_iff_ne.mpr ne
  rw [h] at yes
  contradiction

variable {H : WhirHashOracle} {x : Public} {ctx pcs air : ByteArray}
    {s : Shape} {out : OuterAirTransparentResult}

attribute [local irreducible] sampleChallengeExt5With verifyGkrLogupTransparentWith
  initAirChallengerWith computeSignedPubRat observeExt5SliceWith recvSumcheckPolyWith
  WideAir.evalLeaves WideAir.evalAir eqEval macroRowOfArray shiftInOfArray
  evalShiftBatchTarget evalShiftBatchWeights shiftBatchInitialClaim TwoCursor.readFrontExt5

theorem linked (ok : verifyAirSectionTransparentWithSpec H WideAir.evalAir WideAir.evalLeaves
    s.params ctx (WideAir.entries x) air = some out) :
    ∃ t, Linked H x ctx air s out t := by
  unfold verifyAirSectionTransparentWithSpec at ok
  rcases checked ok with ⟨_,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨mode,c₀⟩,init,ok⟩
  rcases checked ok with ⟨modeOk,ok⟩
  have initOk : TwoCursor.init air = some (.transparent,c₀) := by
    cases mode with
    | transparent => exact init
    | zk => cases modeOk
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨c₁,root⟩,read,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨ch₂,α⟩,first,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨ch₃,β⟩,second,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨rat,publicEval,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨c₂,ch₄,r,num,den⟩,gkr,ok⟩
  rcases checked ok with ⟨size,ok⟩
  let g : State := (c₂,ch₄,r,num,den)
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨tτ,τ⟩,tau,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨tz,ζ⟩,zeta,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨tn,lamN⟩,mixN,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨td,lamD⟩,mixD,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨ta,claim,ca,z⟩,sc,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨c₃,fields⟩,readFields,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨row,parseRow,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨shift,parseShift,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨eqτ,eqAir,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨eqr,eqLog,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨luN,luD⟩,leaves,ok⟩
  rcases checked ok with ⟨airOk,ok⟩
  let a : Evaluation :=
    ⟨tτ,τ,tz,ζ,tn,lamN,td,lamD,ta,claim,ca,z,c₃,fields,row,shift,eqτ,eqr,luN,luD⟩
  have airTrace : AirChecks H s.logN α β g a := by
    refine ⟨?_,zeta,mixN,mixD,?_,?_,parseRow,parseShift,eqAir,eqLog,leaves,?_⟩
    · exact tau_trace (H := H) (n := s.logN - 2) (s := (ch₄,Array.mkEmpty (s.logN - 2)))
        (t := (tτ,τ)) tau
    · exact air_trace (H := H) (n := s.logN - 2)
        (s := (td,initialAir a g,c₂,Array.mkEmpty (s.logN - 2))) (t := (ta,claim,ca,z)) sc
    · exact Gkr.read_trace (n := 120) (c := ca) (out := (c₃,fields)) readFields
    · exact same airOk
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨t₀,z₀⟩,draw₀,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨t₁,z₁⟩,draw₁,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨tA,mA⟩,drawA,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨tB,mB⟩,drawB,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨tC,mC⟩,drawC,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨tD,mD⟩,drawD,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨tG,γ⟩,drawG,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨ts,cs,value,point⟩,shiftSc,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨c₄,targets⟩,readTargets,ok⟩
  rcases checked ok with ⟨finish,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨⟨wA,wB,wS,wC⟩,weights,ok⟩
  rcases Option.bind_eq_some_iff.mp ok with ⟨rhs,target,ok⟩
  rcases checked ok with ⟨shiftOk,ok⟩
  let b : Shift := ⟨t₀,z₀,t₁,z₁,tA,mA,tB,mB,tC,mC,tD,mD,tG,γ,ts,cs,value,c₄,wA,wB,wS,wC⟩
  have shiftTrace : ShiftChecks H s.logN a b point targets := by
    refine ⟨draw₀,draw₁,drawA,drawB,drawC,drawD,drawG,?_,?_,?_,weights,?_⟩
    · exact shift_trace (H := H) (n := s.logN)
        (s := (tG,c₃,initialShift a b,Array.mkEmpty s.logN)) (t := (ts,cs,value,point)) shiftSc
    · exact Gkr.read_trace (n := 20) (c := cs) (out := (c₄,targets)) readTargets
    · change c₄.finish = true
      cases h : c₄.finish
      · rw [h] at finish
        cases finish
      · rfl
    · exact target.trans (congrArg some (same shiftOk))
  have result : (⟨root,point,targets⟩ : OuterAirTransparentResult) = out := Option.some.inj ok
  subst out
  exact ⟨⟨c₀,c₁,ch₂,α,ch₃,β,rat,g,a,b⟩,initOk,read,first,second,publicEval,gkr,
    Gkr.accepted gkr,same size,airTrace,shiftTrace⟩

theorem prepared_complete {o : Obligations} (ok : prepareWith H x ctx pcs air = some o) :
    ∃ t, Linked H x ctx air o.shape o.air t ∧
      Receipt H x ctx air o.shape o.pcs.root t.alpha t.beta := by
  obtain ⟨_,eq,_,run,rootEq,_⟩ := prepared_full ok
  have accepted : verifyAirSectionTransparentWithSpec H WideAir.evalAir WideAir.evalLeaves
      o.shape.params ctx (WideAir.entries x) air = some o.air := by
    rw [←eq]
    exact run
  obtain ⟨t,h⟩ := linked accepted
  exact ⟨t,h,by rw [←rootEq]; exact h.receipt⟩

end Cryptix.CertiAkita.WideAirPrefix
