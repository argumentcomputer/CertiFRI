import CryptixProofs.CertiAkita.WeightedQueryGlueChain

/-!
# The weighted terminal scalar for the executed M22 chain

Starting from the actual 23-variable weight, four intermediate rounds
each consume three coordinates and insert the observed OOD and queried
points. Three more folds lead to the final eight variables. No
database-recovered entry, acceptance probability or low-degree premise
is used in this identity.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Query

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

attribute [local irreducible] Multilinear.mleEval

variable {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {c : TwoCursor} {t : V7Challenger} {claim : EF} {root : Digest64}
  {ρ γ β ξ : EF} {oods : Array (EF × EF)}
  (f : Execution.M22 D point targets em c t claim root ρ γ β ξ oods)

def terminalWeight : Weight 8 :=
  threeFolds f.rdFin.roundAlphas (carry f.inter (Execution.weight point em β ξ oods))

theorem middle_eval (size : point.size = 22) :
    Multilinear.mleEval (carry (m := 11) f.inter (Execution.weight point em β ξ oods))
      (suffix (Execution.fullPoint f) f.foldsMid.size 11) =
      Multilinear.mleEval (Execution.weight point em β ξ oods)
        (Qrom.arrayToFinExt5 23 (Execution.fullPoint f)) +
      gluedSum (Execution.fullPoint f) f.gluedMid := by
  have len : (#[] : Array EF).size + (11 + 3*((context point targets).pAct.numRounds-1)) =
      (Execution.fullPoint f).size := (Execution.sizes f size).1.symm
  have ext : ∃ extra, Execution.fullPoint f = f.foldsMid ++ extra :=
    ⟨f.rdFin.roundAlphas ++ f.td.tail,Array.append_assoc ..⟩
  have e := propagate (m := 11) rfl rfl f.inter _ len ext (Execution.weight point em β ξ oods)
  have zero : gluedSum (Execution.fullPoint f) #[] = 0 := by simp [gluedSum]
  have first : suffix (Execution.fullPoint f) 0 23 =
      Qrom.arrayToFinExt5 23 (Execution.fullPoint f) := by
    funext i; simp only [suffix,Qrom.arrayToFinExt5,Nat.zero_add]
  rw [zero,sub_zero] at e
  rw [← first]
  exact e

theorem terminal_eval (size : point.size = 22) :
    Multilinear.mleEval (terminalWeight f) (Qrom.arrayToFinExt5 8 f.td.tail) =
      Multilinear.mleEval (Execution.weight point em β ξ oods)
        (Qrom.arrayToFinExt5 23 (Execution.fullPoint f)) +
      gluedSum (Execution.fullPoint f) f.gluedMid := by
  have dim : f.rdFin.roundAlphas.size = 3 :=
    (runSumcheckRoundsWith_extract f.rdFin.hsc).choose
  have tail := (Execution.sizes f size).2.1
  have last : Qrom.arrayToFinExt5 8 f.td.tail =
      suffix (Execution.fullPoint f) (f.foldsMid.size+3) 8 := by
    funext i
    let xs := f.foldsMid ++ f.rdFin.roundAlphas
    have len : xs.size = f.foldsMid.size+3 := by rw [Array.size_append,dim]
    have hi : i.val < f.td.tail.size := i.isLt.trans_eq tail.symm
    change f.td.tail[i.val]!.toModel = (xs ++ f.td.tail)[f.foldsMid.size+3+i.val]!.toModel
    have fits : xs.size+i.val < (xs ++ f.td.tail).size := by simp only [Array.size_append];omega
    rw [←len,getElem!_pos (xs ++ f.td.tail) _ fits,Array.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left,getElem!_pos f.td.tail i.val hi]
  rw [terminalWeight,last,←middle_eval f size]
  exact three_eval f.foldsMid f.rdFin.roundAlphas f.td.tail dim _

theorem terminal_weight_value (size : point.size = 22) (len : oods.size = 2) :
    f.td.termW.toModel =
      Multilinear.mleEval (terminalWeight f) (Qrom.arrayToFinExt5 8 f.td.tail) := by
  rw [terminal_eval f size]
  exact (Execution.terminal_weight f size len).2

theorem terminal_weight_identity (size : point.size = 22) (len : oods.size = 2) :
    f.td.claimFin.toModel =
      Multilinear.mleEval (terminalWeight f) (Qrom.arrayToFinExt5 8 f.td.tail) *
      Multilinear.mleEval (polyTable 8 (polyOfArrayExt5 f.rdFin.residual))
        (Qrom.arrayToFinExt5 8 f.td.tail) := by
  rw [terminal_eval f size]
  exact Execution.terminal_identity f size len

end Cryptix.CertiAkita.BlindedHop.Weighted.Query
