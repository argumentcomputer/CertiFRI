import CryptixProofs.CertiAkita.LinkCoinEvents

/-!
# Sumcheck comparison with all remaining hash inputs live

Condition on the complementary oracle only. The comparison reads
the two recorded headers and their digests. This suffices to recover
the mixer, sign rows and post-report challenges without access to
the current or any later round.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiFRI
open WideAir (Public Obligations)
open LinkCheck (Packet)
open LinkWire (Transcript)
open LinkPath (Source Hash Policy matrix target chosen Marked)
open LinkDigest (Seed place toDigest)
open LinkCombined (atWeight)
open Qrom.Restriction (Extra)

def targetAt (X : Source) (root : P3.Digest64) (S : Digest64 → SignRow)
    (t : Transcript) (a : LinkAxis.Axes) :=
  target t (matrix X root t) (atWeight t a (probes S t))

def policy (X : Source) (A : WhirHashOracle) (x : Public) (f : LinkGame.Fields)
    (S : Digest64 → SignRow) : Policy :=
  fun s b d => do
    let o ← air? A x s
    let n ← LinkAxis.nv? o.zWhir.size
    let t ← LinkHeader.parse? n s b d f
    let a ← LinkAxis.axes? t o
    return targetAt X (toP3Digest s.root) S t a

def fixed (X : Source) (A : WhirHashOracle) (x : Public)
    (G : Extra place → Digest64) : Policy :=
  let H := fill place G
  policy X A x (fields H) (signStream.view H)

theorem fixed_eq (X : Source) (A : WhirHashOracle) (x : Public) (H : Hash) :
    fixed X A x (LinkPath.outside place H) = policy X A x (fields H) (signStream.view H) := by
  have sig : signStream.view (fill place (LinkPath.outside place H)) = signStream.view H :=
    view_fixed place H signStream off_sign
  rw [fixed]
  dsimp only
  rw [fields_fixed,sig]

theorem erased_target (X : Source) (root : P3.Digest64) (S : Digest64 → SignRow)
    (t : Transcript) (a : LinkAxis.Axes) :
    targetAt X root S (LinkHeader.truncate t) a = targetAt X root S t a := rfl

variable {H : Hash} {A : WhirHashOracle} {x : Public} {b : Packet}
  {o : Obligations} {t : Transcript} {c : Book.Checked} {a : LinkAxis.Axes}

attribute [local irreducible] LinkHeader.parse? LinkHeader.truncate LinkAxis.axes?
  fields Stream.view WideAir.requestWith

private theorem recover_target (X : Source) (A : WhirHashOracle) (x : Public)
    (s : Seed) (b : LinkDigest.Bind) (d : Digest64)
    (f : LinkGame.Fields) (S : Digest64 → SignRow)
    (r : toP3Digest s.root = o.pcs.root)
    (air : air? A x s = some o.air)
    (dim : LinkAxis.nv? o.air.zWhir.size = some o.pcs.nv)
    (read : LinkHeader.parse? o.pcs.nv s b d f = some (LinkHeader.truncate t))
    (axes : LinkAxis.axes? t o.air = some a) :
    policy X A x f S s b d = some (targetAt X o.pcs.root S t a) := by
  rw [← r]
  exact Option.bind_eq_some_iff.mpr ⟨_,air,Option.bind_eq_some_iff.mpr ⟨_,dim,
    Option.bind_eq_some_iff.mpr ⟨_,read,Option.bind_eq_some_iff.mpr
      ⟨_,(LinkPath.truncate_axes t o).trans axes,congrArg some (erased_target X _ S t a)⟩⟩⟩⟩

theorem Run.agrees (run : Run H A x b o t c a) (X : Source) :
    LinkPath.Agrees run.receipt (fixed X A x (LinkPath.outside place H))
      (matrix X o.pcs.root t) (atWeight t a (probes (signStream.view H) t)) := by
  have r : toP3Digest (chosen run.receipt).seed.root = o.pcs.root := toP3Digest_ofP3Digest _
  have ar : air? A x (chosen run.receipt).seed = some o.air := by
    rw [air?,r]
    exact LinkPath.request (b := b) run.prepared
  have dim := (LinkAxis.nv_iff ..).mpr (LinkAxis.axes_receipt run.axes).domain.modes
  rw [run.receipt.nv_eq] at dim
  rw [fixed_eq]
  exact recover_target (o := o) X A x (chosen run.receipt).seed _ _ _ _ r ar dim
    (LinkHeader.parsed run.receipt) run.axes

theorem marked {X : Source} (bad : SumError X A x b H) :
    Marked (fixed X A x (LinkPath.outside place H)) (LinkPath.pick A x b) (H ∘ place) := by
  obtain ⟨o,t,c,a,run,miss⟩ := bad
  rw [run.pick,← LinkPath.select_eq run.receipt]
  exact LinkPath.marked run.receipt (run.agrees X) miss

end Cryptix.CertiAkita.LinkCoin
