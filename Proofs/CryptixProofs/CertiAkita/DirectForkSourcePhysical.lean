import CryptixProofs.CertiAkita.DirectForkSource
import CryptixProofs.CertiAkita.DirectSignedOracle
import CryptixProofs.CertiAkita.DirectExtractRepeatTranscript

/-!
# First and second samples under physical lane substitutions

The addresses use the protocol's own profile, edge and 64-byte
seed. Exactly one digest is replaced per neighboring run. Distinct
shell draws at the designated coordinate suffice for adjacency.
Consistency with a common predecessor remains explicit.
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

def sourceSite (h : Header) : Site :=
  ⟨.first,h.x.profile,seed h.x h.q h.opening⟩

def childSite (h : Second.Header) : Site :=
  ⟨.second,h.a,Second.seed h⟩

def siteLanes (s : Site) (H : Hash) (i : Fin s.width) := QuadShell.draw (H (s.addr i))

def replaced (s : Site) (H : Hash) (d : Fin s.width → Digest64) (i : Fin s.width) :=
  Function.update H (s.addr i) (d i)

theorem site_update (s : Site) (H : Hash) (d : Fin s.width → Digest64) (i : Fin s.width) :
    siteLanes s (replaced s H d i) = substitute (siteLanes s H) i (d i) := by
  funext j
  by_cases eq : j = i
  · subst j
    rw [siteLanes,replaced,Function.update_self,substitute,ite_eq_left rfl]
  · rw [siteLanes,replaced,Extract.untouched s H i j eq,substitute,ite_eq_right eq]
    rfl

theorem source_lanes (h : Header) (H : Hash) (u : Array F) :
    (sourceSample h (tape H) u).lanes = siteLanes (sourceSite h) H := by
  funext b
  simp only [sourceSample,sample₁,Product.Physical.draw]
  rfl

theorem child_lanes (h : Second.Header) (H : Hash) (v : Array F) :
    (childSample h (tape H) v).lanes = siteLanes (childSite h) H := by
  funext b
  simp only [childSample,sample₂,Product.Physical.draw]
  rfl

theorem site_neighbors {m : ℕ} (s : Site) (H : Hash) (d : Fin s.width → Digest64)
    (x : Sample s.width m) (ys : Fin s.width → Sample s.width m)
    (left : x.lanes = siteLanes s H)
    (right : ∀ i, (ys i).lanes = siteLanes s (replaced s H d i))
    (changed : ∀ i, QuadShell.draw (d i) ≠ siteLanes s H i) :
    Neighbors x ys := by
  intro i
  rw [Adjacent,left,right,site_update]
  have atI : substitute (siteLanes s H) i (d i) i = QuadShell.draw (d i) := ite_eq_left rfl
  rw [atI]
  exact ⟨⟨(changed i).symm,fun j diff => (ite_eq_right diff).symm⟩,
    QuadShell.draw_valid _,QuadShell.draw_valid _⟩

theorem initial_physical (h : Header) (H : Hash) (d : Fin h.x.profile.width → Digest64)
    (cells u : Array F) (us : Fin h.x.profile.width → Array F)
    (len : cells.size = h.x.live) (room : h.x.live ≤ 2^h.x.profile.nv)
    (changed : ∀ i, QuadShell.draw (d i) ≠ siteLanes (sourceSite h) H i)
    (base : signedZ₁ h.x.profile u = @honest₁ _ (tape H) h cells)
    (others : ∀ i, signedZ₁ h.x.profile (us i) =
      @honest₁ _ (tape (replaced (sourceSite h) H d i)) h cells) :
    initial? h.x.profile h.x.live (sourceSample h (tape H) u)
      (fun i => sourceSample h (tape (replaced (sourceSite h) H d i)) (us i)) = some cells := by
  refine initial_recover h (tape H) (fun i => tape (replaced (sourceSite h) H d i)) cells u us
    len room ?_ base others
  exact site_neighbors (sourceSite h) H d _ _ (source_lanes ..) (fun _ => source_lanes ..) changed

theorem second_physical (h : Second.Header) (H : Hash) (d : Fin (Second.blocks h.a) → Digest64)
    (u v : Array F) (vs : Fin (Second.blocks h.a) → Array F)
    (len : u.size = firstSize h.a) (short : Bounded 8 u)
    (changed : ∀ i, QuadShell.draw (d i) ≠ siteLanes (childSite h) H i)
    (base : signedZ₂ v = @honest₂ _ (tape H) h u)
    (others : ∀ i, signedZ₂ (vs i) =
      @honest₂ _ (tape (replaced (childSite h) H d i)) h u) :
    second? h.a (childSample h (tape H) v)
      (fun i => childSample h (tape (replaced (childSite h) H d i)) (vs i)) = some u := by
  refine second_recover h (tape H) (fun i => tape (replaced (childSite h) H d i)) u v vs
    len short ?_ base others
  exact site_neighbors (childSite h) H d _ _ (child_lanes ..) (fun _ => child_lanes ..) changed

end Cryptix.CertiAkita.Direct.Fork
