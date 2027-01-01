import CryptixProofs.CertiAkita.LinkGameReceipt
import CryptixProofs.CertiAkita.LinkGameConcrete

/-!
# Exact ideal-oracle replay of the linked packet

Receipt projections give the original ordered arrays, signed bounds
and every live oracle transition. Specialization at fullHash gives the
concrete parser for every AIR admitted by the public outer size check.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkGame

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest ofP3Digest_toP3Digest)
open Cryptix.CertiFRI
open Fp128 (F readScalar?)
open LinkDigest (Full Key Message Seed Bind toDigest fullHash)
open LinkWire (Transcript Rounds roundsStart wireSize reportCount componentCount momentCount)


variable {coins : Fields} {H : Full} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64}
    {t : Transcript}

private theorem reads {A : Type} {f : ℕ → Option A} {n : ℕ} {xs : Array A}
    (h : (List.range n).mapM f = some xs.toList) : LinkWire.Reads n f xs := by
  simpa only [Array.toArray_toList] using LinkWire.mapped h

theorem Receipt.sizes (h : Receipt H nv ctx root air wire t coins) :
    t.reports.size = 704 ∧ t.moments.size = 5*127 ∧ t.gold.size = 5 ∧
    t.bodies.size = nv ∧ t.point.size = nv :=
  ⟨(reads h.reports).size,(reads h.moments).size,(reads h.gold).size,
    h.rounds.bodies,h.rounds.point⟩

theorem Receipt.report_bound (h : Receipt H nv ctx root air wire t coins) (i : Fin 704) :
    (t.reports.getD i.val 0).natAbs ≤ 2^83 := by
  have live : i.val < t.reports.size := i.isLt.trans_eq h.sizes.1.symm
  rw [← Array.getElem_eq_getD (h := live)]
  exact (LinkWire.report_read ((reads h.reports).at_index i.val i.isLt)).1

theorem Receipt.moments_bounded (h : Receipt H nv ctx root air wire t coins) :
    LinkLift.Bounded (LinkLift.unflatten t.moments) :=
  LinkWire.bounded_moments (reads h.moments)

theorem Receipt.round_at (h : Receipt H nv ctx root air wire t coins) (i : Fin nv) :
    AtRound H wire (toDigest t.state0) i.val t.bodies[i.val]? t.point[i.val]? :=
  h.rounds.round i.val i.isLt

theorem Receipt.last (h : Receipt H nv ctx root air wire t coins) :
    toDigest t.finalState = stateAt H wire (toDigest t.state0) nv := h.rounds.last

theorem Receipt.read_at (h : Receipt H nv ctx root air wire t coins) (i : Fin nv) :
    LinkDigest.read (row H (stateAt H wire (toDigest t.state0) (i.val+1))) = t.point[i.val]? := by
  obtain ⟨_,_,_,x,_,point,_,_,_,_,_,read⟩ := h.round_at i
  exact read.trans point.symm

theorem Receipt.coeffs_at (h : Receipt H nv ctx root air wire t coins) (i : Fin nv) :
    t.bodies[i.val]? = some #[(coeffs wire i.val).1,(coeffs wire i.val).2] := by
  obtain ⟨_,_,_,_,body,_,_,_,pair,_⟩ := h.round_at i
  rw [pair]
  exact body

theorem concrete_receipt (bound : air.size ≤ 2^20)
    (h : LinkWire.replay? nv ctx root air wire = some t) :
    Receipt fullHash nv ctx root air wire t := by
  apply replay_receipt
  rw [replay_concrete nv ctx root air wire bound]
  exact h

end Cryptix.CertiAkita.LinkGame
