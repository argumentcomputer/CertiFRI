import CryptixProofs.CertiAkita.DirectTailSignBound
import CryptixProofs.CertiAkita.DirectTailDecode
import CryptixProofs.CertiAkita.DirectTailSystem
import CryptixProofs.CertiAkita.DirectTailReadout

/-!
# The actual signed problem for the third opening

Each seed uses the prior claim and the image H. The saved table
is the main payload of the H path. The comparison table comes
from the previous recorded vector. The verifier chooses neither.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open Cryptix.CertiBlake2b (Digest64)
open QuadField (E F K L model)
open LinkDigest (Space blake)
open TraceLine (Hash Claim)
open SignedMask (Problem)
open DigitCheck (shape)
open Qrom (Prover probability xor)
open ExtractRegistry (World Basis Samples Trial born mass marginal born_nonneg)
open Replay (Route Before Done Explained)
open Rows (pathF pathH decodedE decodedT)
open scoped Classical

theorem blocks_bound (a : Profile) : blocks a ≤ 1024 := by cases a <;> decide +kernel

def problem (h : Header) (v u : Array F) : Problem :=
  ⟨blocks h.a,blocks_bound h.a,fun b => decodedE u b.val,fun b => partials v h.prev b.val⟩

theorem seedFrom_rest (H : Hash) (h : Header) : seedFrom (rest H) h = seedFrom H h := by
  unfold seedFrom
  split
  · next room =>
    exact OracleSplit.outside region
      (by change "IX.Akita.PFold03".toUTF8 ≠ tag;decide +kernel) H
  · rfl

theorem choose_rest {W : Type} (r : Route W) (w : W) (H : Hash) :
    r.pick (rest H) w = r.pick H w := by
  simp only [Route.pick,Replay.choose,Before,prefix_stable]

theorem same_correct {h : Header} {v u : Array F}
    (size : v.size = Second.active h.a) (len : h.prev.point.length = pointSize h.a)
    (direct : model h.prev.value = reconstruct h.a h.prev (decodedE u))
    (same : (problem h v u).saved = (problem h v u).actual) :
    TraceLine.Correct v h.prev := by
  rw [correct_iff h.a v h.prev len size,direct]
  refine Finset.sum_congr rfl fun b _ => ?_
  have cell : decodedE u b.val = partials v h.prev b.val := congrFun same b
  simp only [blockTotal,cell]

theorem same_problem {h k : Header} {v u u' : Array F}
    (a : h.a = k.a) (prev : h.prev = k.prev) (paths : (pathH h.a u).main = (pathH h.a u').main) :
    problem h v u = problem k v u' := by
  have saved : (fun b : Fin (blocks h.a) => decodedE u b.val) =
      (fun b : Fin (blocks h.a) => decodedE u' b.val) :=
    funext (Rows.decoded_partial paths)
  have first : problem h v u = problem h v u' := by
    unfold problem
    rw [saved]
  rw [first]
  cases h
  cases k
  dsimp only at a prev
  cases a
  cases prev
  rfl

variable {W : Type} (r : Route W)

def atSeed (w : W) (G : Hash) :=
  ((r.pick G w).map fun req => seedFrom G req.h).getD default

def reading (v u : W → Array F) (ω : World W) :=
  let w := ω.2.2.2
  ((r.pick ω.1 w).map (fun req => problem req.h (v w) (u w))).getD Product.Physical.empty

theorem parsed_seed {H : Hash} {w : W} {h : Header} {proof : ByteArray}
    (parsed : r.pick H w = some ⟨h,proof⟩) :
    atSeed r w (rest H) = seedFrom H h := by
  rw [atSeed,choose_rest,parsed,Option.map_some,Option.getD_some,seedFrom_rest]

theorem parsed_problem {ω : World W} {h : Header} {proof : ByteArray} (v u : W → Array F)
    (parsed : r.pick ω.1 ω.2.2.2 = some ⟨h,proof⟩) :
    reading r v u ω = problem h (v ω.2.2.2) (u ω.2.2.2) := by
  simp only [reading,parsed,Option.map_some,Option.getD_some]

end Cryptix.CertiAkita.Direct.Tail.Sign
