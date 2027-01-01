import CryptixProofs.CertiAkita.DirectForkDelivery

/-!
# Charging distinct seeds from the physical verifier

Count each distinct PFold03 output only once across the work words
that pass the preceding reader and header checks. The candidate set
is invariant under every PLane03 replacement. Its cardinality is
explicit and may be large.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (p F E K L scalar model)
open QuadShell (Challenge)
open QuadSuccessor (Columns)
open QuadProduct (lift multiply)
open QuadPartial (iota liftCarrier coefficient)
open QuadTrace (convolution convolutionTerm)
open Direct.Tail (Header blocks imageTerms laneValues tape seedFrom)
open Direct.Tail.Rows (pathF pathH decodedT decodedE rawZ)
open Reduction.Projection (eqTable)
open Product.Fold (signedAction responseImage responseImage_base imageConvolution_base)
open TraceLine (Claim Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Direct.Tail.Replay (Route Before Done Explained)
open Direct.Tail.Sign (Prior)
open Qrom (Prover probability xor)
open scoped Classical
open Direct.Tail (seedMessage seedAddress parsed_seed_room header_exact header?)
open Direct.Tail.Rows (path_compare pathH_compare path_capacity loaded_bound PathDisagreement)
open Direct.Tail.Sign (pick_equiv tag)
open Direct.Tail.Replay.Route (fromWork)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open ExtractMeter (Strategy)
open Meter (Cost)

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (read : W → Array F)

open Cryptix.CertiFRI.Oracle.Program (avg)

def pool (H : Hash) : Finset Digest64 :=
  (Finset.univ.filter (fun w : W => (r.input w).x = x ∧ (r.pick H w).isSome)).image
    (fun w => Direct.Tail.Sign.atSeed r w H)

theorem included {w : W} {H : Hash} (ok : Accepted r x s w H) :
    Direct.Tail.Sign.atSeed r w H ∈ pool r x H := by
  obtain ⟨h,q,p⟩ := ok
  exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,p.1,Option.isSome_iff_exists.mpr ⟨_,p.picked⟩⟩,rfl⟩

theorem fixed_off {H : Hash} {d y : Digest64} {a : Profile} {i : Index a}
    (z : Space) (off : z.personal ≠ tag) :
    replace H d i y z = H z :=
  replace_off H d i y fun same => off (congrArg Space.personal same)

theorem pool_stable (H : Hash) (d : Digest64) (i : Index x.profile) (y : Digest64) :
    pool r x (replace H d i y) = pool r x H := by
  have obs : ∀ z : Space, z.personal ≠ tag → replace H d i y z = H z := fixed_off
  have same (w : W) : r.pick (replace H d i y) w = r.pick H w := pick_equiv r w obs
  have key (w : W) :
      Direct.Tail.Sign.atSeed r w (replace H d i y) = Direct.Tail.Sign.atSeed r w H := by
    simp only [Direct.Tail.Sign.atSeed,same,seed_preserved]
  simp only [pool,key,same]

theorem active_seeds (A : Prover Space Digest64 W) (Q : ℕ) :
    selectedOccupied A Q x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s) ≤
      avg fun H => (width x.profile : ℝ) * (pool r x H).card :=
  selected_expected A Q x.profile (Direct.Tail.Sign.atSeed r) (Accepted r x s) (pool r x)
    (fun _ _ hit => included r x s hit) (fun H d i y hit => by rwa [pool_stable] at hit)

end Cryptix.CertiAkita.Direct.Fork.Tail
