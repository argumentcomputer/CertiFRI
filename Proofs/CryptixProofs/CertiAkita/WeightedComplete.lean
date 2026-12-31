import CryptixProofs.CertiAkita.WeightedCombined
import CryptixProofs.CertiAkita.WeightedQueryPath
import CryptixProofs.CertiAkita.WeightedTransitionSuffix

/-!
# The complete weighted M22 opening implication

The terminal check on the eight remaining variables supplies the
last claim. The four later rounds pull it back to the first successor.
Replaying the first-round shift, subfolds and initial mixing then gives
all twenty column openings and the mask opening on one agreement set.
-/

noncomputable section
namespace Cryptix.CertiAkita.BlindedHop.Weighted.Complete

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom Cryptix.CertiWHIR Cryptix.CertiWHIR.Qrom

variable {D : Table} {scope : Scope} {f : Source.Reader}

theorem suffix (clean : ¬Trouble (sourceMark f) D) : Query.Suffix (f D) D := by
  obtain ⟨_,later,terminal⟩ := clean_parts clean
  have nc : ¬DbHasCollision whirObs D := fun h => clean (.inl h)
  intro point targets em c t v root ρ γ β ξ oods run k rd rest size len inter recorded hm e start
  have seen : Entry.read (Source.seed f) 1 D rd.t6.state = some e := by
    rw [Entry.read_one] at start ⊢
    exact start
  apply Transition.suffix run k rd rest inter recorded nc hm seen later
  intro prior
  have last := Terminal.peel (w := Query.terminalWeight run) k nc prior
    (Query.terminal_weight_identity run size len)
  exact last.resolve_right fun bad => terminal bad.stored

theorem from_source {i : Input} {root : Digest64} {mask : EF} {H : Answers}
    (clean : ¬Trouble (sourceMark f) D) (aligned : Aligned (f D) D i.point i.targets i.em)
    (run : verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets
      (some i.em) i.proof = some (root,mask))
    (keys : AllQueriesInDb H D (recorder i.point i.targets i.em i.proof)) :
    ValidOpening D i root mask :=
  Query.of_accept (clean_parts clean).1 aligned run keys (suffix clean)

theorem of_accept {i : Input} {root : Digest64} {mask : EF} {H : Answers}
    (clean : ¬Trouble (mark scope) D) (aligned : Aligned scope D i.point i.targets i.em)
    (run : verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) cert.params i.point i.targets
      (some i.em) i.proof = some (root,mask))
    (keys : AllQueriesInDb H D (recorder i.point i.targets i.em i.proof)) :
    ValidOpening D i root mask :=
  from_source (f := fun _ => scope) clean aligned run keys

end Cryptix.CertiAkita.BlindedHop.Weighted.Complete
