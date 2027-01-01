import CryptixProofs.CertiAkita.DirectForkSourcePhysical

/-!
# Recovering source arrays on the support of physical neighboring runs

Nonzero transcript weight supplies acceptance, a changed draw at each
designated index, and unchanged digests elsewhere. The decoder receives
only the anchor lanes, changed digests and observed response arrays.
The response agreements with a common predecessor are explicit local
premises. They do not follow from acceptance alone.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork

open QuadField (F K scalar)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open Product (ShellTape readLane)
open Product.Fold (signedZ₁ signedZ₂ honest₁ honest₂)
open ExtractRegistry (Bounded)
open Reduction (Header)

open Extract (Site)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Product.Physical (tape)
open scoped Classical

open Shallow.ShellAdvantage.Shared (Delays)
open Extract (Replies)
open Qrom (Prover)

theorem source_substitute (h : Header) (H : Hash) (d : Fin h.x.profile.width → Digest64)
    (i : Fin h.x.profile.width) (u : Array F) :
    sample₁ h.x.profile (substitute (siteLanes (sourceSite h) H) i (d i)) u =
      sourceSample h (tape (replaced (sourceSite h) H d i)) u := by
  have eq := (source_lanes h (replaced (sourceSite h) H d i) u).trans
    (site_update (sourceSite h) H d i)
  exact congrArg (fun lanes => sample₁ h.x.profile lanes u) eq.symm

theorem child_substitute (h : Second.Header) (H : Hash) (d : Fin (Second.blocks h.a) → Digest64)
    (i : Fin (Second.blocks h.a)) (v : Array F) :
    sample₂ h.a (substitute (siteLanes (childSite h) H) i (d i)) v =
      childSample h (tape (replaced (childSite h) H d i)) v := by
  have eq := (child_lanes h (replaced (childSite h) H d i) v).trans
    (site_update (childSite h) H d i)
  exact congrArg (fun lanes => sample₂ h.a lanes v) eq.symm

variable {W : Type} [Fintype W] {A : Prover Space Digest64 W} {Q R : ℕ}
    {P : W → Hash → Prop} {H : Hash} {w : W}

theorem initial_supported (h : Header) (cells : Array F) (read : W → Array F)
    {t : Delays (sourceSite h).width R} {zs : Replies W (sourceSite h)}
    (mass : Extract.weight A Q (sourceSite h) P H t w zs ≠ 0)
    (len : cells.size = h.x.live) (room : h.x.live ≤ 2^h.x.profile.nv)
    (base : P w H → signedZ₁ h.x.profile (read w) = @honest₁ _ (tape H) h cells)
    (family : ∀ i, let G := Function.update H ((sourceSite h).addr i) (zs i).1
      P (zs i).2 G → signedZ₁ h.x.profile (read (zs i).2) = @honest₁ _ (tape G) h cells) :
    initial? h.x.profile h.x.live (sourceSample h (tape H) (read w))
      (fun i => sample₁ h.x.profile (substitute (siteLanes (sourceSite h) H) i (zs i).1)
        (read (zs i).2)) = some cells := by
  obtain ⟨_,anchor,others⟩ := Extract.support A Q (sourceSite h) P H t w zs mass
  let d := fun i => (zs i).1
  let us := fun i => read (zs i).2
  have changed (i) : QuadShell.draw (d i) ≠ siteLanes (sourceSite h) H i := by
    have ne := (others i).2.1
    rw [Function.update_self] at ne
    exact ne
  have eq := initial_physical h H d cells (read w) us len room changed (base anchor)
    (fun i => family i (others i).1)
  rw [← eq]
  exact congrArg (initial? h.x.profile h.x.live (sourceSample h (tape H) (read w)))
    (funext fun i => source_substitute h H d i (us i))

theorem second_supported (h : Second.Header) (u : Array F) (read : W → Array F)
    {t : Delays (childSite h).width R} {zs : Replies W (childSite h)}
    (mass : Extract.weight A Q (childSite h) P H t w zs ≠ 0)
    (len : u.size = firstSize h.a) (short : Bounded 8 u)
    (base : P w H → signedZ₂ (read w) = @honest₂ _ (tape H) h u)
    (family : ∀ i, let G := Function.update H ((childSite h).addr i) (zs i).1
      P (zs i).2 G → signedZ₂ (read (zs i).2) = @honest₂ _ (tape G) h u) :
    second? h.a (childSample h (tape H) (read w))
      (fun i => sample₂ h.a (substitute (siteLanes (childSite h) H) i (zs i).1)
        (read (zs i).2)) = some u := by
  obtain ⟨_,anchor,others⟩ := Extract.support A Q (childSite h) P H t w zs mass
  let d := fun i => (zs i).1
  let vs := fun i => read (zs i).2
  have changed (i) : QuadShell.draw (d i) ≠ siteLanes (childSite h) H i := by
    have ne := (others i).2.1
    rw [Function.update_self] at ne
    exact ne
  have eq := second_physical h H d u (read w) vs len short changed (base anchor)
    (fun i => family i (others i).1)
  rw [← eq]
  exact congrArg (second? h.a (childSample h (tape H) (read w)))
    (funext fun i => child_substitute h H d i (vs i))

end Cryptix.CertiAkita.Direct.Fork
