import CryptixProofs.CertiAkita.LinkPathMiss
import CryptixProofs.CertiAkita.LinkHeader
import CryptixProofs.CertiAkita.LinkAir

/-!
# Fixed table interpretation and reconstruction at a recorded header

A source assigns one fp128 matrix to each commitment digest before
the oracle experiment. The statement is fixed. The verifier computes
the other matrix from the AIR and the linked header. Neither matrix
depends on the subsequent round bodies.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkPath

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open LinkDigest (Full toDigest)
open LinkCombined (Matrix atWeight sampleSigns)
open LinkWire (Transcript)
open WideAir (Public Obligations)

abbrev Source := Digest64 → ℕ → ℕ → BookSum.K

def matrix (X : Source) (root : Digest64) (t : Transcript) : Matrix t :=
  fun i j => X root i.val j.val

def weight (t : Transcript) (a : LinkAxis.Axes) := atWeight t a (sampleSigns t)

def pair (X : Source) (root : Digest64) (t : Transcript) (a : LinkAxis.Axes) :=
  target t (matrix X root t) (weight t a)

def policy (X : Source) (A : WhirHashOracle) (x : Public) : Policy :=
  fun s b d => do
    let root := toP3Digest s.root
    let o ← WideAir.requestWith A x (s.ctx.extract 16 280) root s.air
    let n ← LinkAxis.nv? o.zWhir.size
    let t ← LinkHeader.parse? n s b d
    let a ← LinkAxis.axes? t o
    return pair X root t a

variable {H : Full} {A : WhirHashOracle} {x : Public} {b : LinkCheck.Packet}
    {o : Obligations} {t : Transcript} {a : LinkAxis.Axes}

theorem request (p : LinkCheck.Prepared A x b.ctx b.pcs b.air o) :
    WideAir.requestWith A x (b.ctx.extract 16 280) o.pcs.root b.air = some o.air :=
  (WideAir.request_iff ..).mpr ⟨o.shape,p.shape,p.replay,p.root,p.dimension,p.targets⟩

theorem truncate_axes (t : Transcript) (o : Obligations) :
    LinkAxis.axes? (LinkHeader.truncate t) o.air = LinkAxis.axes? t o.air := rfl

theorem truncate_pair (X : Source) (root : Digest64) (t : Transcript) (a : LinkAxis.Axes) :
    pair X root (LinkHeader.truncate t) a = pair X root t a := by rfl

attribute [local irreducible] LinkHeader.parse? LinkAxis.axes? WideAir.requestWith
  LinkHeader.truncate pair

private theorem apply_policy (X : Source) (A : WhirHashOracle) (x : Public)
    (s : LinkDigest.Seed) (b : LinkDigest.Bind) (d : Cryptix.CertiBlake2b.Digest64)
    (root : Digest64) (r : toP3Digest s.root = root)
    (air : WideAir.requestWith A x (s.ctx.extract 16 280) root s.air = some o.air)
    (dim : LinkAxis.nv? o.air.zWhir.size = some o.pcs.nv)
    (read : LinkHeader.parse? o.pcs.nv s b d = some (LinkHeader.truncate t))
    (axes : LinkAxis.axes? t o.air = some a) :
    policy X A x s b d = some (pair X root t a) := by
  subst root
  exact Option.bind_eq_some_iff.mpr ⟨_,air,Option.bind_eq_some_iff.mpr ⟨_,dim,
    Option.bind_eq_some_iff.mpr ⟨_,read,Option.bind_eq_some_iff.mpr
      ⟨_,(truncate_axes t o).trans axes,congrArg some (truncate_pair X _ t a)⟩⟩⟩⟩

theorem agrees (X : Source) (p : LinkCheck.Prepared A x b.ctx b.pcs b.air o)
    (h : LinkGame.Receipt H o.pcs.nv b.ctx o.pcs.root b.air b.link t)
    (axes : LinkAxis.axes? t o.air = some a) :
    Agrees h (policy X A x) (matrix X o.pcs.root t) (weight t a) := by
  have ready : LinkAxis.nv? o.air.zWhir.size = some o.pcs.nv := by
    obtain ⟨shape,_⟩ := (LinkAxis.axes_iff ..).mp axes
    have left := of_decide_eq_true (Bool.and_eq_true_iff.mp shape).1
    exact left.1.trans (congrArg some h.nv_eq)
  have parsed :
      LinkHeader.parse? o.pcs.nv (chosen h).seed ⟨toDigest t.seed,(chosen h).reports,h.bindSize⟩
        (toDigest t.state0) = some (LinkHeader.truncate t) := LinkHeader.parsed h
  have root : toP3Digest (chosen h).seed.root = o.pcs.root := toP3Digest_ofP3Digest _
  have done := apply_policy (o := o) X A x _ _ _ _ root (request (b := b) p) ready parsed axes
  unfold Agrees
  rw [pair] at done
  exact done

theorem marks (X : Source) (p : LinkCheck.Prepared A x b.ctx b.pcs b.air o)
    (h : LinkGame.Receipt H o.pcs.nv b.ctx o.pcs.root b.air b.link t)
    (axes : LinkAxis.axes? t o.air = some a)
    (miss : LinkCombined.SumcheckMiss t (matrix X o.pcs.root t) (weight t a)) :
    Marked (policy X A x) (select b.ctx o.pcs.root b.air b.link) H :=
  marked h (agrees X p h axes) miss

end Cryptix.CertiAkita.LinkPath
