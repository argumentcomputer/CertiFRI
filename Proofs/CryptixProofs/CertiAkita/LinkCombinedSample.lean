import CryptixProofs.CertiAkita.LinkCombinedMarginal
import CryptixProofs.CertiAkita.LinkKernel
import CryptixProofs.CertiAkita.LinkLiftAxis
import CryptixProofs.CertiAkita.BookScanWeightsTable

/-!
# Matching a single fixed sample to the executable link

The equivalence with the uniform experiment is pointwise. In
particular, matching the signs specifies the actual digest bits.
It says nothing about the distribution of the realized sample.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCombined

open Cryptix.CertiFRI.P3 (Fp5Model)
open LinkSign (K Signs claimed observed mix Bad Good Wrong)
open LinkLift (Diagonals Bounded table evalAt)

open Fp128 (F)
open Fp128.Ext (scalar)
open LinkWire (Transcript Receipt)
open LinkAxis (Axes Index view)


abbrev Matrix (t : Transcript) := Index t → Index t → K
abbrev Draws (t : Transcript) := Signs (Index t) (Index t)

def lowPoint (t : Transcript) := t.point.extract 0 (t.nv/2)
def highPoint (t : Transcript) := t.point.extract (t.nv/2) t.nv

def lowBasis (t : Transcript) (i : Index t) : K := BookRhs.basis (lowPoint t) i.val
def highBasis (t : Transcript) (i : Index t) : K := BookRhs.basis (highPoint t) i.val

def mle (t : Transcript) (X : Matrix t) : K :=
  ∑ i, ∑ j, lowBasis t i * highBasis t j * X i j

def dot {t : Transcript} (X Y : Matrix t) : K := ∑ i, ∑ j, X i j * Y i j

def atWeight (t : Transcript) (axes : Axes) (draws : Draws t) : Matrix t :=
  publicWeight (view t axes.a) (view t axes.b) draws (scalar t.r) (scalar t.s) (scalar t.w)

def WeightExact (t : Transcript) (axes : Axes) (draws : Draws t) : Prop :=
  ∀ weight, LinkKernel.weight? t axes = some weight →
    scalar weight = contract (lowBasis t) (highBasis t) (view t axes.a) (view t axes.b)
      draws (scalar t.r) (scalar t.s) (scalar t.w)

structure SignBits (t : Transcript) (draws : Draws t) : Prop where
  low : ∀ (k : Fin 704) (i : Index t), LinkWire.sign? t.seed 0 i.val k.val = some ((draws k).1 i)
  high : ∀ (k : Fin 704) (j : Index t), LinkWire.sign? t.seed 1 j.val k.val = some ((draws k).2 j)

structure Fixed (t : Transcript) (axes : Axes)
    (c : Claims (Index t) (Index t) K) (x : Sample (Index t) (Index t) K) : Prop where
  signs : SignBits t x.1.1
  a : c.a x.1.1 = view t axes.a
  b : c.b x.1.1 = view t axes.b
  moments : c.moments x.1.1 = LinkLift.unflatten t.moments
  reports : c.reports x.1 = LinkKernel.reports t
  r : x.1.2.1 = scalar t.r
  s : x.1.2.2 = scalar t.s
  w : x.2 = scalar t.w

variable {nv : ℕ} {ctx root air wire : ByteArray} {t : Transcript}

theorem point_sizes (h : Receipt nv ctx root air wire t) :
    (lowPoint t).size = t.nv / 2 ∧ (highPoint t).size = t.nv / 2 := by
  have len := h.sizes.2.2.2.2
  have nvEq := h.nv_eq
  have good := h.selected
  rw [lowPoint,highPoint,Array.size_extract,Array.size_extract]
  omega

theorem lowBasis_table (h : Receipt nv ctx root air wire t) (i : Index t) :
    scalar ((BookScan.eqs (lowPoint t)).getD i.val 0) = lowBasis t i := by
  apply BookScan.Model.scalar_eqs
  rw [(point_sizes h).1]
  exact i.isLt

theorem highBasis_table (h : Receipt nv ctx root air wire t) (i : Index t) :
    scalar ((BookScan.eqs (highPoint t)).getD i.val 0) = highBasis t i := by
  apply BookScan.Model.scalar_eqs
  rw [(point_sizes h).2]
  exact i.isLt

theorem WeightExact.mle_eq {axes : Axes} {draws : Draws t} {weight : F}
    (h : WeightExact t axes draws) (read : LinkKernel.weight? t axes = some weight) :
    scalar weight = mle t (atWeight t axes draws) :=
  (h weight read).trans (contract_eq ..)

end Cryptix.CertiAkita.LinkCombined
