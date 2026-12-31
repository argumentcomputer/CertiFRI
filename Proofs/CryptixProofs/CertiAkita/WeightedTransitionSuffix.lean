import CryptixProofs.CertiAkita.WeightedTransitionChain
import CryptixProofs.CertiAkita.WeightedTransitionResidual
import CryptixProofs.CertiAkita.WeightedEntryTerminal
import CryptixProofs.CertiAkita.WeightedQueryAdvance

/-!
# The executed M22 suffix from the weighted round-zero output

The terminal callback is invoked with the actual final claim,
residual and carried weight. Its database lookup follows from the
same execution used in all three intermediate links.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Transition

open Polynomial Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Qrom
  Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.Exec.Refines
  Cryptix.CertiWHIR.Multilinear

variable {D : Table} {point targets : Array EF} {em : ExtraMaskOpening}
  {c : TwoCursor} {t : V7Challenger} {v : EF} {root : Digest64}
  {ρ γ β ξ : EF} {oods : Array (EF × EF)} {seed : Entry.Seed}

attribute [local irreducible] Entry.read Entry.terminal Inter.Open whirClaimSum polyTable

theorem suffix (f : Execution.M22 D point targets em c t v root ρ γ β ξ oods)
    (k : Execution.Keys f) (rd : Query.Round D c t v root γ ρ) (rest : Query.Later f rd)
    (hinter : f.inter = .cons rd rest)
    (kRest : InterChainKeysInDbGen 5 D (context point targets).pAct γ (some ρ)
      (fun j => ((context point targets).rcAt j).numQueries) rest)
    (nc : ¬DbHasCollision whirObs D) (hm : ChMeta rd.t6 8 rd.t6.state .empty)
    (seed_entry : Entry.read seed 1 D rd.t6.state =
      some (Query.firstEntry rd (Execution.weight point em β ξ oods)))
    (clean : ¬Later.Hit seed D)
    (terminal : Entry.terminal seed D f.rdFin.t5.state =
        some ⟨Query.terminalWeight f,polyTable 8 (polyOfArrayExt5 f.rdFin.residual),
          f.rdFin.claimOut.toModel⟩ →
      f.rdFin.claimOut.toModel = whirClaimSum (Query.terminalWeight f)
        (polyTable 8 (polyOfArrayExt5 f.rdFin.residual))) :
    Inter.Open 1 D (Query.firstEntry rd (Execution.weight point em β ξ oods)) := by
  let w := Execution.weight point em β ξ oods
  let left : Query.Weight 20 := Query.shiftRound rd w
  let last : Query.Weight 11 := Query.carry rest left
  obtain ⟨before,read,back⟩ := chain (w := left) rest kRest nc clean hm seed_entry
  obtain ⟨db,finish⟩ := residual (w := last) f.rdFin k.kFin nc clean before read
  have scalar : (state f.rdFin k.kFin last).claim3 = f.rdFin.claimOut.toModel :=
    (finalPath f.rdFin k.kFin).claim (e := ⟨f.rootMid,last,f.claimMid.toModel⟩) rfl
  have carried : Query.terminalWeight f = Query.threeFolds f.rdFin.roundAlphas last := by
    rw [Query.terminalWeight,hinter]
    rfl
  have lookup := Entry.terminal_of_keys seed k nc db
  rw [scalar] at lookup
  rw [carried] at terminal
  exact back (Inter.final (finish (terminal lookup)))

end Cryptix.CertiAkita.BlindedHop.Weighted.Transition
