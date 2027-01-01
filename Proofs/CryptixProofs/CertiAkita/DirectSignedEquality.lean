import CryptixProofs.CertiAkita.DirectSignedProblem

/-!
# Equal carried H paths give equal signed targets

The two outcomes need not have equal successor commitments. Group
them by the seed of the preceding fold. The component comparisons
use only the H rows, never unrelated response or binary cells.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open QuadSuccessor (Path)

theorem load_eq {w start fst snd : ℕ} {t : Shape} {u v x y : Array F}
    (same : path t u x w start fst snd = path t v y w start fst snd)
    (j : Fin 256) {r : ℕ} (lo : start ≤ r) (hi : r < start+8*w) :
    cell x (r*256+j.val) = cell y (r*256+j.val) := by
  let k : Fin (8*w) := ⟨r-start,by omega⟩
  have entry := congrFun (congrFun (congrArg QuadSuccessor.Path.main same) k) j
  have eq : start*256+k.val*256+j.val = r*256+j.val := by dsimp only [k];omega
  simp only [path,QuadSuccessor.load,eq] at entry
  rw [cell,cell,entry]

theorem same₁ (a : Profile) (u v : Array F) (same : sourceH a u = sourceH a v) :
    decoded₁ a u = decoded₁ a v := by
  funext b j
  let radix := powers (Reduction.Projection.scalar 65536) 8
  have projected (t : Fin 2) :
      component 8 radix (fun r l => signed u (r*256+l.val)) (firstStart a b t) j =
      component 8 radix (fun r l => signed v (r*256+l.val)) (firstStart a b t) j := by
    apply component_agrees
    intro r lo hi
    unfold firstStart at lo hi
    have fit := prefix₁ a b j (r:=r) (by omega)
    rw [signed_eq _ _ fit,signed_eq _ _ fit]
    exact load_eq (w:=2*a.width) (start:=96*a.width) (fst:=32768) (snd:=69632)
      (t:=shape .first a) (u:=u) (v:=v) same j (by omega) (by omega)
  exact congrArg₂ (· + ·) (projected 0) (congrArg (model QuadField.u * ·) (projected 1))

theorem same₂ (a : Profile) (u v : Array F) (same : childH a u = childH a v) :
    decoded₂ a u = decoded₂ a v := by
  funext b j
  let radix := powers (Reduction.Projection.scalar 16) 32
  have projected (t : Fin 2) :
      component 32 radix (fun r l => cell u (r*256+l.val)) (secondStart a b t) j =
      component 32 radix (fun r l => cell v (r*256+l.val)) (secondStart a b t) j := by
    apply component_agrees
    intro r lo hi
    unfold secondStart at lo hi
    have width := half_width a
    exact load_eq (w:=16*(Second.blocks a/2)) (start:=5*1024*4) (fst:=32768) (snd:=69632)
      (t:=shape .second a) (u:=u) (v:=v) same j (by omega) (by omega)
  exact congrArg₂ (· + ·) (projected 0) (congrArg (model QuadField.u * ·) (projected 1))

end Cryptix.CertiAkita.Direct.Product.Physical
