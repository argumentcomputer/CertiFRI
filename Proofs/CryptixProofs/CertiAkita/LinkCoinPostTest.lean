import CryptixProofs.CertiAkita.LinkCoinHeader
import CryptixProofs.CertiAkita.LinkCoinSignTest
import CryptixProofs.CertiAkita.LinkCoinPost
import CryptixProofs.CertiAkita.LinkPathReduction

/-!
# The post-report test at fixed seed and binding keys

The public inputs and earlier rows determine the AIR opening, profile,
header, axes and signs before any post-report answers are read. Their
uniqueness permits a single application of the 48-digest row bound.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (Seed Bind)
open LinkPath (Source matrix observed)
open LinkWire (Transcript)
open LinkAxis (Axes mixer)
open LinkCombined (SignMiss)

def After (X : Source) (A : WhirHashOracle) (x : WideAir.Public)
    (G : Digest64 → GoldRow) (S : Digest64 → SignRow)
    (s : Seed) (b : Bind) (v : PostRow) : Prop :=
  ∃ o nv t a, air? A x s = some o ∧ LinkAxis.nv? o.zWhir.size = some nv ∧
    before? G nv s b = some t ∧ LinkAxis.axes? t o = some a ∧
    ¬ SignMiss (matrix X (toP3Digest s.root) t) (probes S t) ∧
    PostError (matrix X (toP3Digest s.root) t) (observed t a (mixer t)) (probes S t) v

attribute [local irreducible] air? before? LinkAxis.axes? PostError SignMiss

theorem after_rate (X : Source) (A : WhirHashOracle) (x : WideAir.Public)
    (G : Digest64 → GoldRow) (S : Digest64 → SignRow) (s : Seed) (b : Bind) :
    FractionLE (After X A x G S s b) (16*834/2^128) := by
  by_cases live : ∃ o nv t a, air? A x s = some o ∧ LinkAxis.nv? o.zWhir.size = some nv ∧
      before? G nv s b = some t ∧ LinkAxis.axes? t o = some a ∧
      ¬ SignMiss (matrix X (toP3Digest s.root) t) (probes S t)
  · obtain ⟨o,nv,t,a,air,dim,read,axes,clean⟩ := live
    have cells := (LinkAxis.axes_receipt axes).domain.cells
    apply (post_rate (matrix X (toP3Digest s.root) t) (observed t a (mixer t))
      (probes S t) cells clean).mono_left
    rintro v ⟨o',nv',t',a',air',dim',read',axes',_,fault⟩
    obtain rfl := Option.some.inj (air'.symm.trans air)
    obtain rfl := Option.some.inj (dim'.symm.trans dim)
    obtain rfl := Option.some.inj (read'.symm.trans read)
    obtain rfl := Option.some.inj (axes'.symm.trans axes)
    exact fault
  · refine (FractionLE.false.mono_right (by positivity : (0 : ℝ) ≤ 16*834/2^128)).mono_left ?_
    rintro v ⟨o,nv,t,a,air,dim,read,axes,clean,_⟩
    exact live ⟨o,nv,t,a,air,dim,read,axes,clean⟩

/-- Erasing the three draws and later data preserves every input of
the post-report test. Its challenge arguments come from the row v. -/
theorem after_hit {X : Source} {A : WhirHashOracle} {x : WideAir.Public}
    {G : Digest64 → GoldRow} {S : Digest64 → SignRow}
    {s : Seed} {b : Bind} {v : PostRow} {o : OuterAirTransparentResult}
    {nv : ℕ} {t : Transcript} {a : Axes}
    (air : air? A x s = some o) (dim : LinkAxis.nv? o.zWhir.size = some nv)
    (read : before? G nv s b = some (erase t)) (axes : LinkAxis.axes? t o = some a)
    (clean : ¬ SignMiss (matrix X (toP3Digest s.root) t) (probes S t))
    (fault : PostError (matrix X (toP3Digest s.root) t)
      (observed t a (mixer t)) (probes S t) v) : After X A x G S s b v :=
  ⟨o,nv,erase t,a,air,dim,read,(erase_axes t o).trans axes,clean,fault⟩

end Cryptix.CertiAkita.LinkCoin
