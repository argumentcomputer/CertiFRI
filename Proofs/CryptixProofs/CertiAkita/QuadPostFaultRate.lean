import CryptixProofs.CertiAkita.QuadHeader
import CryptixProofs.CertiAkita.QuadBatchWide
import CryptixProofs.CertiAkita.QuadDot
import CryptixProofs.CertiAkita.LinkCoinMixer

/-!
# Fixed discrepancy for the post-report draw

The public output of the AIR parser, the dimension, the pre-draw
header and the axes are fixed before the three candidate digests.
The remaining inputs of the public factors are read from the
complement of the post-report embedding. A wrong sign coefficient
does not require a bound on the true integer moment table.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadFault

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (Seed Space toDigest)
open LinkPath (Hash)
open QuadPath (channel postPlace postPrior postView PostSide)
open QuadWire (Channel Header)
open QuadField (K L model)
open LinkAxis (Axes)
open LinkLift (Diagonals unflatten evalAt)


abbrev Source := P3.Digest64 → ℕ → ℕ → K

def matrix (X : Source) (root : P3.Digest64) (t : Header) : QuadDot.Base t.nv :=
  fun i j => X root i.val j.val

structure Case where
  pre : Header
  moments : Diagonals
  trueReports : Fin 704 → K

def chooseCase (X : Source) (A : WhirHashOracle) (x : WideAir.Public)
    (G : PostSide) (a : Seed) (b : QuadPath.Bind) : Option Case := do
  let o ← LinkCoin.air? A x a
  let nv ← LinkAxis.nv? o.zWhir.size
  let C := channel (LinkCoin.fill postPlace G)
  let t ← QuadHeader.before? nv a b C.gold
  let axes ← QuadKernel.axes? t o
  let M := matrix X o.root0 t
  return ⟨t,QuadDot.moments M axes,QuadDot.reports C t M⟩

def Case.invalid (c : Case) : Prop :=
  (LinkLift.Bounded c.moments ∧ unflatten c.pre.moments ≠ c.moments) ∨
    ∃ i, (QuadHeader.reports c.pre i : K) ≠ c.trueReports i

def Case.collision (c : Case) (v : Qrom.Chain.Row 2) : Prop :=
  ∃ r s w, QuadDraw.post? v = some (r,s,w) ∧
    QuadBatch.eval (unflatten c.pre.moments) (QuadHeader.reports c.pre)
      (model r) (model s) (model w) =
    LinkSign.mix (evalAt c.moments (model r) (model s))
      (fun i => algebraMap K L (c.trueReports i)) (model w)

def PostBad (X : Source) (A : WhirHashOracle) (x : WideAir.Public)
    (G : PostSide) (a : Seed) (b : QuadPath.Bind) (v : Qrom.Chain.Row 2) : Prop :=
  ∃ c, chooseCase X A x G a b = some c ∧ c.invalid ∧ c.collision v

variable {X : Source} {A : WhirHashOracle} {x : WideAir.Public}
  {G : PostSide} {a : Seed} {b : QuadPath.Bind} {c : Case}

attribute [local irreducible] LinkCoin.air? LinkAxis.nv? QuadHeader.before? QuadKernel.axes?
  QuadDot.moments QuadDot.reports QuadPath.channel

theorem chosen_checked (h : chooseCase X A x G a b = some c) : QuadHeader.Checked c.pre := by
  obtain ⟨o,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nv,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,read,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨axes,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  exact QuadHeader.before_checked read

theorem post_rate (X : Source) (A : WhirHashOracle) (x : WideAir.Public)
    (G : PostSide) (a : Seed) (b : QuadPath.Bind) :
    FractionLE (PostBad X A x G a b) (834/2^280) := by
  by_cases live : ∃ c, chooseCase X A x G a b = some c ∧ c.invalid
  · obtain ⟨c,selected,bad⟩ := live
    have ok := chosen_checked selected
    have rate : FractionLE c.collision (834/2^280) :=
      QuadBatch.field_post_rate' ok.momentsBound ok.bounded c.trueReports bad
    apply rate.mono_left
    rintro v ⟨_,same,_,hit⟩
    obtain rfl := Option.some.inj (same.symm.trans selected)
    exact hit
  · apply (FractionLE.false.mono_right (by positivity : (0 : ℝ) ≤ 834/2^280)).mono_left
    rintro v ⟨c,selected,bad,_⟩
    exact live ⟨c,selected,bad⟩

theorem post_bound {W : Type} [Fintype W] (X : Source) (A : WhirHashOracle)
    (x : WideAir.Public) (pick : W → QuadPath.Input)
    (C : Qrom.Prover Space Digest64 W) (Q : ℕ) :
    Qrom.probability C Qrom.xor Q (fun w H =>
      PostBad X A x (postPrior H) (pick w).seed (QuadPath.boundKey H (pick w))
        (postView H (QuadPath.d1 H (pick w)))) ≤ Qrom.Chain.price Q 3 (834/2^280) :=
  QuadPath.second_bound _ pick C Q (by positivity) (post_rate X A x)

end Cryptix.CertiAkita.QuadFault
