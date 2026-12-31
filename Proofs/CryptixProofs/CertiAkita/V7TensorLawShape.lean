import CryptixProofs.CertiAkita.V7RecoverLayout
import CryptixProofs.CertiAkita.V7PhysicalThreshold

/-!
# Geometry of every tensor batch in an accepted physical v7 opening

The checked FRI parameters and header bound supply the height, total
arity and final degree. A level uses all log-arity bits already folded.
The shifted domain has the same size as the unshifted domain, even
in a short final round.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.TensorLaw

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open DrawPins (Header Shard Rows)
open PcsStep (Run Frame frame)

structure Geometry (u : Run) (s : Schedule) : Prop where
  height : u.P.n ≤ s.height
  blowup : u.P.n = u.P.arities.sum + (8 + s.lb)
  degree : u.P.finalDegree = 2^8
  width : tensorNumChallenges u.W + tensorNumChallenges u.M ≤ 32
  inj : ∀ j, Function.Injective (u.coord j)

theorem geometry {s : Schedule} {f : Frame} {ok : f.Shape} (ad : s.Admits f.params)
    (height : (f.actual ok).P.n ≤ s.height)
    (width : tensorNumChallenges (maxWidth f.shape) +
      tensorNumChallenges (maxOpeningsPerHeight f.params.logBlowup f.shape) ≤ 32) :
    Geometry (f.actual ok) s := by
  refine ⟨height,?_,?_,width,tensorCoordMulti_injective f.params f.shape f.arities⟩
  · have valid := (scheduleValid_iff.mp (f.geometry ok).2.2).2.1
    change logMaxHeight f.params.logBlowup f.shape = f.arities.sum + (8+s.lb)
    rw [← valid,FriParams.logFinalHeight,ad.1,ad.2.1,Nat.add_comm s.lb 8]
  · change f.params.finalPolyLen = 2^8
    rw [FriParams.finalPolyLen,ad.2.1]

variable {sys : System5} {b : BatchBounds} {vk : Digest64} {a : V7.Sponge.Attempt}
    {H : WireHash.Table} {hdr : Header} {π : Shard}

theorem sampled_geometry (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    (yes : WireHash.execute (Profile.capped sys) vk a H = true)
    (hh : a.batch.preamble.headers[0]? = some hdr) (hp : a.batch.proofs[0]? = some π)
    (ok : (frame (Profile.capped sys) vk a H 0 π).Shape) :
    Geometry ((frame (Profile.capped sys) vk a H 0 π).actual ok) (Profile.schedule sys) := by
  have ad := ((Profile.prepared_iff ..).mp prepared).1
  refine geometry ad ?_ (RecoverLayout.tensor_cap yes hh hp)
  have facts := FixedKey.facts _ _ key
  have shape := ((DrawPins.sampled_checks yes).2.2.1 0 hdr π hh hp).1
  change logMaxHeight (Profile.capped sys).fri.logBlowup
    (frame (Profile.capped sys) vk a H 0 π).shape ≤ (Profile.schedule sys).height
  rw [PcsStep.shape yes hh hp facts.fixed,logMaxHeight_starkShapePinned]
  refine (logMaxHeight_starkShape_le facts.height shape _).trans ?_
  change (Profile.schedule sys).maximum + sys.fri.logBlowup ≤ _
  rw [ad.1,Schedule.maximum_eq]

namespace Geometry

variable {u : Run} {s : Schedule} (g : Geometry u s)

theorem size (u : Run) (j : ℕ) :
    (u.P.ldt.domain j).card = 2^(u.P.n - u.P.cum j) := by
  rw [Compiled.MultiParams.ldt_domain, card_twoAdicDomain u.P.prim (u.P.cum_le_n j)]

theorem size_le (u : Run) (j : ℕ) :
    ((u.P.ldt.domain j).card : ℝ) ≤ 2^u.P.n := by
  rw [size]
  exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.sub_le u.P.n (u.P.cum j))

include g

theorem size_eq (j : ℕ) : (u.P.ldt.domain j).card = 2^s.lb * u.P.ldt.degree j := by
  have bound : u.P.cum j ≤ u.P.arities.sum := cumLogArity_le_sum u.P.arities j
  rw [size,Compiled.MultiParams.ldt_degree,g.degree,← pow_add,← pow_add]
  apply congrArg (fun k : ℕ => 2^k)
  have eq := g.blowup
  omega

theorem rate (j : ℕ) :
    (u.P.ldt.degree j : ℝ) ≤ (1 / 2 : ℝ)^s.lb * (u.P.ldt.domain j).card := by
  rw [g.size_eq j,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_pow]
  norm_num

end Geometry

end Cryptix.CertiAkita.V7.TensorLaw
