import CryptixProofs.CertiAkita.QuadHeaderRecover

/-!
# Checked inputs for the p275 batch discrepancy test

The report and diagonal bounds follow from the same byte reads
whether the full header or just its pre-draw data is reconstructed.
The ordered array lengths justify evaluating the executable initial
claim as the fixed signed-coefficient polynomial.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadHeader

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest ofP3Digest_toP3Digest)
open Cryptix.CertiFRI
open LinkDigest (Seed toDigest)
open LinkPath (Hash)
open LinkWire (reportCount componentCount momentCount)
open QuadPath (channel parent postView)
open QuadWire (Header first)


open QuadField (p model)

def reports (h : Header) : QuadBatch.Reports := fun i => h.reports.getD i.val 0

def diagonals (h : Header) : LinkLift.Diagonals := LinkLift.unflatten h.moments

structure Checked (h : Header) : Prop where
  goldSize : h.gold.size = 5
  reportsSize : h.reports.size = 704
  momentsSize : h.moments.size = 5*127
  reportBound : ∀ i, (reports h i).natAbs ≤ 2^83
  momentsBound : LinkLift.Bounded (diagonals h)

variable {t : Header}

theorem Checked.bounded (h : Checked t) : QuadBatch.Bounded (reports t) :=
  fun i => (h.reportBound i).trans (by decide +kernel : (2 : ℕ)^83 ≤ p/2)

theorem Checked.initial (h : Checked t) :
    model (QuadWire.initial t) = QuadBatch.eval (diagonals t) (reports t)
      (model t.r) (model t.s) (model t.w) :=
  QuadBatch.initial_eq t h.reportsSize h.momentsSize

theorem Checked.erased (h : Checked t) : Checked (erase t) :=
  ⟨h.goldSize,h.reportsSize,h.momentsSize,h.reportBound,h.momentsBound⟩

private theorem from_reads {bytes : ByteArray}
    (len : t.gold.size = 5)
    (rs : LinkWire.Reads reportCount (LinkWire.report? bytes) t.reports)
    (ms : LinkWire.Reads (componentCount*momentCount) (LinkWire.moment? bytes) t.moments) :
    Checked t := by
  refine ⟨len,rs.size,ms.size,?_,LinkWire.bounded_moments ms⟩
  intro i
  have live : i.val < t.reports.size := i.isLt.trans_eq rs.size.symm
  rw [reports,← Array.getElem_eq_getD (h := live)]
  exact (LinkWire.report_read (rs.at_index i.val i.isLt)).1

private theorem reads {A : Type} {f : ℕ → Option A} {n : ℕ} {xs : Array A}
    (h : (List.range n).mapM f = some xs.toList) : LinkWire.Reads n f xs := by
  simpa only [Array.toArray_toList] using LinkWire.mapped h

theorem Receipt.checked {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64}
    (h : Receipt H nv ctx root air wire t) : Checked t :=
  from_reads (reads h.gold).size (reads h.reports) (reads h.moments)

attribute [local irreducible] LinkWire.moment? LinkWire.report? List.mapM QuadDraw.post?

theorem before_checked {nv : ℕ} {a : Seed} {b : QuadPath.Bind} {gold : Gold}
    (hit : before? nv a b gold = some t) : Checked t := by
  obtain ⟨mixer,draw,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rs,values,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ms,diags,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := Option.some.inj hit
  exact from_reads (LinkWire.mapped draw).size (LinkWire.mapped values) (LinkWire.mapped diags)

theorem parse_checked {nv : ℕ} {a : Seed} {b : QuadPath.Bind} {d : Digest64}
    {gold : Gold} {row : Fin 3 → Digest64} (hit : parse? nv a b d gold row = some t) :
    Checked t := by
  obtain ⟨pre,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨r,s,w⟩,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain rfl := Option.some.inj hit
  have h := before_checked read
  exact ⟨h.goldSize,h.reportsSize,h.momentsSize,h.reportBound,h.momentsBound⟩

end Cryptix.CertiAkita.QuadHeader
