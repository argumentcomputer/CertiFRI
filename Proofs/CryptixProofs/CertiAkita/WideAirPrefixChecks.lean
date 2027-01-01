import CryptixProofs.CertiAkita.WideAirPrefixAirLoops

/-!
# The AIR and shift checks on one transcript

The state leaving the final GKR layer supplies both the cursor and
the challenge state of the AIR sumcheck. The shift sumcheck starts
after observing the actual 120 fields read from the AIR cursor and
ends at the exact point and twenty targets returned to PCS checking.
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

structure Evaluation where
  chTau : V7Challenger
  tau : Values
  chZ : V7Challenger
  zeta : E
  chN : V7Challenger
  lamN : E
  chD : V7Challenger
  lamD : E
  chSc : V7Challenger
  claim : E
  curSc : TwoCursor
  zHi : Values
  cur : TwoCursor
  fields : Values
  row : MacroRow E
  shift : ShiftIn E
  eqTau : E
  eqLog : E
  luNum : E
  luDen : E

def initialAir (a : Evaluation) (g : State) :=
  (a.lamN.mul g.2.2.2.1).add (a.lamD.mul g.2.2.2.2)

def expectedAir (a : Evaluation) :=
  (a.eqTau.mul (WideAir.evalAir a.zHi a.row a.shift a.zeta)).add
    (a.eqLog.mul ((a.lamN.mul a.luNum).add (a.lamD.mul a.luDen)))

structure AirChecks (H : WhirHashOracle) (m : Nat) (α β : E) (g : State)
    (a : Evaluation) : Prop where
  tau : Draws H (m-2) (g.2.1,Array.mkEmpty (m-2)) (a.chTau,a.tau)
  zeta : sampleChallengeExt5With H a.chTau = some (a.chZ,a.zeta)
  numerator : sampleChallengeExt5With H a.chZ = some (a.chN,a.lamN)
  denominator : sampleChallengeExt5With H a.chN = some (a.chD,a.lamD)
  rounds : Rounds H 5 (m-2) (g.1,a.chD,initialAir a g,Array.mkEmpty (m-2))
    (a.curSc,a.chSc,a.claim,a.zHi)
  read : Reads 120 (a.curSc,Array.mkEmpty 120) (a.cur,a.fields)
  current : macroRowOfArray (a.fields.extract 0 80) = some a.row
  shifted : shiftInOfArray (a.fields.extract 80 120) = some a.shift
  weightAir : eqEval a.tau a.zHi = some a.eqTau
  weightLog : eqEval (g.2.2.1.extract 4 g.2.2.1.size) a.zHi = some a.eqLog
  leaves : WideAir.evalLeaves α β a.zHi (g.2.2.1.extract 0 4) a.row a.shift =
    some (a.luNum,a.luDen)
  gate : expectedAir a = a.claim

structure Shift where
  ch₀ : V7Challenger
  z₀ : E
  ch₁ : V7Challenger
  z₁ : E
  chA : V7Challenger
  muA : E
  chB : V7Challenger
  muB : E
  chC : V7Challenger
  muC : E
  chD : V7Challenger
  muD : E
  chG : V7Challenger
  gamma : E
  chSc : V7Challenger
  curSc : TwoCursor
  claim : E
  cur : TwoCursor
  wA : E
  wB : E
  wS : E
  wC : E

def initialShift (a : Evaluation) (b : Shift) :=
  shiftBatchInitialClaim a.row a.shift b.z₀ b.z₁ b.muA b.muB b.muC b.muD b.gamma

structure ShiftChecks (H : WhirHashOracle) (m : Nat) (a : Evaluation) (b : Shift)
    (point targets : Values) : Prop where
  first : sampleChallengeExt5With H (observeExt5SliceWith H a.chSc a.fields) = some (b.ch₀,b.z₀)
  second : sampleChallengeExt5With H b.ch₀ = some (b.ch₁,b.z₁)
  mixA : sampleChallengeExt5With H b.ch₁ = some (b.chA,b.muA)
  mixB : sampleChallengeExt5With H b.chA = some (b.chB,b.muB)
  mixC : sampleChallengeExt5With H b.chB = some (b.chC,b.muC)
  mixD : sampleChallengeExt5With H b.chC = some (b.chD,b.muD)
  gamma : sampleChallengeExt5With H b.chD = some (b.chG,b.gamma)
  rounds : Rounds H 2 m (a.cur,b.chG,initialShift a b,Array.mkEmpty m)
    (b.curSc,b.chSc,b.claim,point)
  read : Reads 20 (b.curSc,Array.mkEmpty 20) (b.cur,targets)
  finish : b.cur.finish = true
  weights : evalShiftBatchWeights b.z₀ b.z₁ b.muA b.muB b.muC b.muD a.zHi point =
    some (b.wA,b.wB,b.wS,b.wC)
  target : evalShiftBatchTarget b.wA b.wB b.wS b.wC b.gamma targets = some b.claim

structure Trace where
  start : TwoCursor
  cur : TwoCursor
  ch₂ : V7Challenger
  alpha : E
  ch₃ : V7Challenger
  beta : E
  rat : E
  gkr : State
  eval : Evaluation
  shift : Shift

structure Linked (H : WhirHashOracle) (x : Public) (ctx air : ByteArray)
    (s : Shape) (out : OuterAirTransparentResult) (t : Trace) : Prop where
  init : TwoCursor.init air = some (.transparent,t.start)
  root : t.start.readFrontDigest64 = some (t.cur,out.root0)
  first : sampleChallengeExt5With H
    ((initAirChallengerWith H s.params ctx).observeDigest64 out.root0) = some (t.ch₂,t.alpha)
  second : sampleChallengeExt5With H t.ch₂ = some (t.ch₃,t.beta)
  signed : computeSignedPubRat t.alpha t.beta (WideAir.entries x) = some t.rat
  gkr : verifyGkrLogupTransparentWith H (s.logN+2) t.rat t.cur t.ch₃ = some t.gkr
  layers : Gkr.Execution H (s.logN+2) t.rat t.cur t.ch₃ t.gkr
  width : t.gkr.2.2.1.size = s.logN + 2
  airChecks : AirChecks H s.logN t.alpha t.beta t.gkr t.eval
  shiftChecks : ShiftChecks H s.logN t.eval t.shift out.zWhir out.targets

variable {H : WhirHashOracle} {x : Public} {ctx air : ByteArray} {s : Shape}
    {out : OuterAirTransparentResult} {t : Trace}

theorem Linked.receipt (h : Linked H x ctx air s out t) :
    Receipt H x ctx air s out.root0 t.alpha t.beta :=
  ⟨⟨t.start,t.cur,t.ch₂,t.ch₃,t.rat,t.gkr.1,t.gkr.2.1,t.gkr.2.2.1,t.gkr.2.2.2.1,
    t.gkr.2.2.2.2,h.init,h.root,h.first,h.second,h.signed,h.gkr,h.width⟩⟩

theorem Linked.sizes (h : Linked H x ctx air s out t) :
    t.eval.tau.size = s.logN - 2 ∧ t.eval.zHi.size = s.logN - 2 ∧ t.eval.fields.size = 120 ∧
      out.zWhir.size = s.logN ∧ out.targets.size = 20 := by
  exact ⟨by simpa using h.airChecks.tau.size,by simpa using h.airChecks.rounds.size,
    by simpa using h.airChecks.read.size,by simpa using h.shiftChecks.rounds.size,
    by simpa using h.shiftChecks.read.size⟩

end Cryptix.CertiAkita.WideAirPrefix
