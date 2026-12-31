import CryptixProofs.CertiAkita.WeightedTerminalPath

/-!
# Recover the weighted terminal claim

The input weight must agree with the executed terminal weight at the
eight tail coordinates. The preceding rounds are responsible for this
identity and for the state at the terminal entry. Each exception named
below must refer to one of the eight recorded steps of this execution.
-/

noncomputable section

namespace Cryptix.CertiAkita.BlindedHop.Weighted.Terminal

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR
  Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines Execution

attribute [local irreducible] xofScanExt5 sampleChallengeExt5With read
  termScStepOpt dbAbsorbInfo whirClaimSum

variable {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64}
  {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  {f : M22 D point targets em c t claim root ρ γ β ξ oods}

abbrev Weight := (Fin 8 → Bool) → Fp5Model

def entry (f : M22 D point targets em c t claim root ρ γ β ξ oods) (w : Weight) : TermScState 8 :=
  ⟨w,polyTable 8 (polyOfArrayExt5 f.rdFin.residual),f.rdFin.claimOut.toModel⟩

def Hit (start : Seed) (k : TerminalKeys f) :=
  ∃ (j : Fin 8) (m y : WhirQromY),
    D (scHashKey (k.c0s j) (k.c2s j)) = some m ∧
    D (absorb1Key (round j) (k.chsSc j.castSucc).state (m 0)) = some y ∧
    mark start D (absorb1Key (round j) (k.chsSc j.castSucc).state (m 0)) y

private def Path (start : Seed) (k : TerminalKeys f) (s₀ : TermScState 8) (j : Fin 9) :=
  ∃ s : TermScState (8-j.val),
    read start D j.val (k.chsSc j).state = some s ∧
    ChMeta (k.chsSc j) (31+j.val.toUInt64) (k.chsSc j).state .empty ∧
    s.claim = (k.sigmasSc j).toModel ∧
    Multilinear.mleEval s.wt (suffix f.td.tail j) =
      Multilinear.mleEval s₀.wt (Qrom.arrayToFinExt5 8 f.td.tail) ∧
    Multilinear.mleEval s.poly (suffix f.td.tail j) =
      Multilinear.mleEval s₀.poly (Qrom.arrayToFinExt5 8 f.td.tail) ∧
    (Correct s → Correct s₀)

variable {start : Seed} {k : TerminalKeys f} {s₀ : TermScState 8}

private theorem first (k : TerminalKeys f) (prior : start D f.rdFin.t5.state = some s₀)
    (hm : ChMeta f.rdFin.t5 31 f.rdFin.t5.state .empty)
    (eq : s₀.claim = f.rdFin.claimOut.toModel) : Path start k s₀ 0 := by
  have zero : suffix f.td.tail 0 = Qrom.arrayToFinExt5 8 f.td.tail := by
    funext i
    simp [suffix,Qrom.arrayToFinExt5]
  refine ⟨s₀,?_,?_,?_,?_,?_,id⟩
  · rw [k.hSc0.2.1]
    change read start D 0 f.rdFin.t5.state = some s₀
    rw [read]
    exact prior
  · rw [k.hSc0.2.1]; exact hm
  · rw [k.hSc0.2.2.2.1]; exact eq
  · rw [zero]
  · rw [zero]

private theorem forward (nc : ¬ DbHasCollision whirObs D) (clean : ¬ Hit start k)
    (j : Fin 8) (prev : Path start k s₀ j.castSucc) : Path start k s₀ j.succ := by
  obtain ⟨s,hread,hm,hv,hw,hp,back⟩ := prev
  obtain ⟨m,y,msg,absorb,next⟩ := k.hScDb j
  obtain ⟨_,_,_,sample,claimStep⟩ := k.hScStep j
  have current : ¬ Bad (before j s) (k.c0s j) (k.c2s j) y :=
    fun h => clean ⟨j,m,y,msg,absorb,⟨_,target_read nc hread msg,h⟩⟩
  obtain ⟨⟨n,scan⟩,reduce⟩ := step_back (aligned (j := j) nc hm msg absorb) sample current
  obtain ⟨hw',hp'⟩ := eval_next f.td.tail j s (k.c0s j) (k.c2s j)
  refine ⟨termScStepOpt (before j s) (k.c0s j) (k.c2s j) f.td.tail[j.val]!,
    ?_,?_,?_,hw'.trans hw,hp'.trans hp,fun good => back ((before_correct j s).mp (reduce good))⟩
  · rw [next.2.2.2.1]
    exact read_next (j := j) nc hread msg absorb scan
  · rw [next.2.2.2.1]
    exact next
  · rw [claimStep,Qrom.sumcheckEvalDeg2_refines]
    unfold termScStepOpt before
    dsimp only
    rw [castTermScState_claim,hv]

private theorem all_steps (k : TerminalKeys f)
    (nc : ¬ DbHasCollision whirObs D) (clean : ¬ Hit start k)
    (prior : start D f.rdFin.t5.state = some s₀)
    (hm : ChMeta f.rdFin.t5 31 f.rdFin.t5.state .empty)
    (eq : s₀.claim = f.rdFin.claimOut.toModel) : ∀ j, Path start k s₀ j :=
  Fin.induction (first k prior hm eq) (forward nc clean)

theorem peel (k : Keys f) (nc : ¬ DbHasCollision whirObs D) {w : Weight}
    (prior : start D f.rdFin.t5.state = some (entry f w))
    (alignedEnd : f.td.claimFin.toModel =
      Multilinear.mleEval w (Qrom.arrayToFinExt5 8 f.td.tail) *
      Multilinear.mleEval (polyTable 8 (polyOfArrayExt5 f.rdFin.residual))
        (Qrom.arrayToFinExt5 8 f.td.tail)) :
    f.rdFin.claimOut.toModel = whirClaimSum w (polyTable 8 (polyOfArrayExt5 f.rdFin.residual)) ∨
    Hit start k.kTerm := by
  apply or_iff_not_imp_right.mpr
  intro clean
  have hm : ChMeta f.rdFin.t5 31 f.rdFin.t5.state .empty := by
    rw [k.kFin.hMetaOut.2.2.2.1]
    exact k.kFin.hMetaOut
  obtain ⟨s,_,_,hv,hw,hp,back⟩ := all_steps k.kTerm nc clean prior hm rfl 8
  apply back
  rw [Correct,hv,k.kTerm.hSc0.2.2.2.2,last_sum s (suffix f.td.tail 8),hw,hp]
  exact alignedEnd

theorem weighted_peel (k : Keys f) (nc : ¬ DbHasCollision whirObs D) {w : Weight}
    (prior : start D f.rdFin.t5.state = some (entry f w))
    (size : point.size = 22) (len : oods.size = 2)
    (align : Multilinear.mleEval w (Qrom.arrayToFinExt5 8 f.td.tail) =
      Multilinear.mleEval (weight point em β ξ oods) (Qrom.arrayToFinExt5 23 (fullPoint f)) +
        ∑ i : Fin f.gluedMid.size, gluedValue (fullPoint f) f.gluedMid[i.val]) :
    f.rdFin.claimOut.toModel = whirClaimSum w (polyTable 8 (polyOfArrayExt5 f.rdFin.residual)) ∨
    Hit start k.kTerm := by
  apply peel k nc prior
  rw [align]
  exact terminal_identity f size len

end Cryptix.CertiAkita.BlindedHop.Weighted.Terminal
