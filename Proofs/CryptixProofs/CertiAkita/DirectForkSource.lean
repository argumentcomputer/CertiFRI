import CryptixProofs.CertiAkita.DirectForkRecover
import CryptixProofs.CertiAkita.DirectSignedHonest

/-!
# Exact reconstruction on the first and second signed folds

The first equation recovers the balanced planes and then the live
source array. The second recovers the entire previous column,
including its zero padding and the explicit radius-eight check.
The same input must explain the anchor and every retained reply.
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

def sourceDigits (a : Profile) (cells : Array F) (b : Fin a.width) :=
  QuadMatrixCommit.digits cells 1024 a.width (b.val*a.width)

theorem initial_of_honest {a : Profile} {live : ℕ} {cells : Array F}
    {x : Sample a.width (8*a.width)} {ys : Fin a.width → Sample a.width (8*a.width)}
    (len : cells.size = live) (room : live ≤ 2^a.nv)
    (near : Neighbors x ys) (base : Honest x (sourceDigits a cells))
    (others : ∀ i, Honest (ys i) (sourceDigits a cells)) :
    initial? a live x ys = some cells := by
  have data := collect_exact near.ready base others
  have rejoin : reassemble a live (sourceDigits a cells) = cells :=
    reassemble_eq a live cells len room
  simp only [initial?,guard,ite_eq_left room,Option.bind_eq_bind,Option.pure_def,
    Option.bind_some,data,rejoin]

theorem firstSize_eq (a : Profile) : firstSize a = (DigitCheck.shape .first a).active := by
  cases a <;> decide +kernel

theorem firstSize_room (a : Profile) : firstSize a ≤ Second.blocks a * 1024 * 1024 := by
  cases a <;> decide +kernel

theorem second_of_honest {a : Profile} {u : Array F}
    {x : Sample (Second.blocks a) 1024}
    {ys : Fin (Second.blocks a) → Sample (Second.blocks a) 1024}
    (len : u.size = firstSize a) (short : Bounded 8 u)
    (near : Neighbors x ys) (base : Honest x (row u))
    (others : ∀ i, Honest (ys i) (row u)) :
    second? a x ys = some u :=
  carried_iff.mpr ⟨firstSize_room a,len,short,collect_exact near.ready base others⟩

variable {κ : Type}

def sourceSample (h : Header) (T : ShellTape κ) (u : Array F) :=
  sample₁ h.x.profile
    (fun i => @readLane _ T .first (seed h.x h.q h.opening) i.val) u

def childSample (h : Second.Header) (T : ShellTape κ) (v : Array F) :=
  sample₂ h.a (fun i => @readLane _ T .second (Second.seed h) i.val) v

theorem source_honest_iff (h : Header) (T : ShellTape κ) (cells u : Array F) :
    Honest (sourceSample h T u) (sourceDigits h.x.profile cells) ↔
      signedZ₁ h.x.profile u = @honest₁ _ T h cells := by
  rw [funext_iff (f:=signedZ₁ h.x.profile u)]
  simp only [Honest,sourceSample,sample₁,response₁_eq]
  exact forall_congr' fun _ => funext_iff.symm

theorem child_honest_iff (h : Second.Header) (T : ShellTape κ) (u v : Array F) :
    Honest (childSample h T v) (row u) ↔ signedZ₂ v = @honest₂ _ T h u := by
  rw [funext_iff (f:=signedZ₂ v)]
  simp only [Honest,childSample,sample₂,response₂_eq]
  exact forall_congr' fun _ => funext_iff.symm

theorem initial_recover (h : Header) (T : ShellTape κ)
    (family : Fin h.x.profile.width → ShellTape κ) (cells u : Array F)
    (us : Fin h.x.profile.width → Array F)
    (len : cells.size = h.x.live) (room : h.x.live ≤ 2^h.x.profile.nv)
    (near : Neighbors (sourceSample h T u) (fun i => sourceSample h (family i) (us i)))
    (base : signedZ₁ h.x.profile u = @honest₁ _ T h cells)
    (others : ∀ i, signedZ₁ h.x.profile (us i) = @honest₁ _ (family i) h cells) :
    initial? h.x.profile h.x.live (sourceSample h T u)
      (fun i => sourceSample h (family i) (us i)) = some cells :=
  initial_of_honest len room near ((source_honest_iff ..).mpr base)
    (fun i => (source_honest_iff ..).mpr (others i))

theorem second_recover (h : Second.Header) (T : ShellTape κ)
    (family : Fin (Second.blocks h.a) → ShellTape κ) (u v : Array F)
    (vs : Fin (Second.blocks h.a) → Array F)
    (len : u.size = firstSize h.a) (short : Bounded 8 u)
    (near : Neighbors (childSample h T v) (fun i => childSample h (family i) (vs i)))
    (base : signedZ₂ v = @honest₂ _ T h u)
    (others : ∀ i, signedZ₂ (vs i) = @honest₂ _ (family i) h u) :
    second? h.a (childSample h T v) (fun i => childSample h (family i) (vs i)) = some u :=
  second_of_honest len short near ((child_honest_iff ..).mpr base)
    (fun i => (child_honest_iff ..).mpr (others i))

end Cryptix.CertiAkita.Direct.Fork
