import CryptixProofs.CertiAkita.LinkWireReceipt

/-!
# The linked verifier's parsed inputs

The signature of the byte parser supplies all dimensions, magnitude
bounds, Goldilocks draws, per-round canonical coefficients and ordered
field challenges used by the subsequent algebraic checks.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkWire

open Cryptix.CertiFRI.P3 (Digest64 Goldilocks)
open Fp128 (F readScalar? le)
open WideAir (hashParts)


variable {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript}

theorem Receipt.sizes (h : Receipt nv ctx root air wire t) :
    t.reports.size = 704 ∧ t.moments.size = 5*127 ∧ t.gold.size = 5 ∧
    t.bodies.size = nv ∧ t.point.size = nv :=
  ⟨h.reports.size,h.moments.size,h.gold.size,h.rounds.bodies,h.rounds.point⟩

theorem Receipt.reports_bounded (h : Receipt nv ctx root air wire t) :
    ∀ x ∈ t.reports, x.natAbs ≤ 2^83 :=
  h.reports.forall_mem fun _ _ read => (report_read read).1

theorem Receipt.report_bound (h : Receipt nv ctx root air wire t) (i : Fin 704) :
    (t.reports.getD i.val 0).natAbs ≤ 2^83 := by
  have live : i.val < t.reports.size := i.isLt.trans_eq h.sizes.1.symm
  rw [← Array.getElem_eq_getD (h := live)]
  exact h.reports_bounded _ (Array.getElem_mem _)

theorem Receipt.moments_bounded (h : Receipt nv ctx root air wire t) :
    LinkLift.Bounded (LinkLift.unflatten t.moments) :=
  bounded_moments h.moments

theorem Receipt.moment_at (h : Receipt nv ctx root air wire t) (k : Fin 5) (j : Fin 127) :
    t.moment? k.val j.val = some (LinkLift.unflatten t.moments k j) ∧
    moment? wire (k.val*127+j.val) = some (LinkLift.unflatten t.moments k j) := by
  have len := h.sizes.2.1
  have valid : k.val < componentCount ∧ j.val < momentCount := ⟨k.isLt,j.isLt⟩
  have live : k.val*127+j.val < t.moments.size := by omega
  rw [Transcript.moment?,ite_eq_left valid,LinkLift.unflatten_at len]
  exact ⟨Array.getElem?_eq_getElem live,h.moments.at_index _ (live.trans_eq h.moments.size)⟩

theorem Receipt.gold_at (h : Receipt nv ctx root air wire t) (k : Fin 5) :
    Earliest (goldTrial t.seed k.val) (t.gold[k.val]'(k.isLt.trans_eq h.sizes.2.2.1.symm)) :=
  gold_first (h.gold.at_index _ k.isLt)

theorem Receipt.round_at (h : Receipt nv ctx root air wire t) (i : Fin nv) :
    AtRound wire t.state0 i.val t.bodies[i.val]? t.point[i.val]? :=
  h.rounds.round i.val i.isLt

theorem Receipt.session_at (h : Receipt nv ctx root air wire t) :
    t.session = hashParts "IX.Akita.LOpen01"
      [root,(stateAt wire (bodyHash t.seed wire) nv).toBytes] := by
  have last : t.finalState = stateAt wire t.state0 nv := h.rounds.last
  rw [h.session,last,h.initial]

theorem parse_bounds (h : parse? nv ctx root air wire = some t) :
    (∀ i : Fin 704, (t.reports.getD i.val 0).natAbs ≤ 2^83) ∧
    LinkLift.Bounded (LinkLift.unflatten t.moments) ∧
    ∀ i : Fin nv, AtRound wire t.state0 i.val t.bodies[i.val]? t.point[i.val]? := by
  have receipt := parse_receipt h
  exact ⟨receipt.report_bound,receipt.moments_bounded,receipt.round_at⟩

end Cryptix.CertiAkita.LinkWire
