import CryptixProofs.CertiAkita.DirectForkStable
import CryptixProofs.CertiAkita.DirectForkAdaptiveSupport

/-!
# Common inputs under an actual PLane03 substitution

Each PFold03 input is outside the substituted site. Equal seed
inputs bind both images to the same public commitments, while the
third commitments, nonces, energies and output points may all vary.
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
open Direct.Tail.Sign (sameDigest seedTag)

variable {W : Type} {r : Route W} {x : Input} {s : Array F} {read : W → Array F}
    {w t : W} {H G : Hash} {h k : Header} {d : Digest64}

theorem Observed.small (ok : Observed r x s read w H h) :
    ∀ i, Direct.Tail.Sum.magnitude (read w) i ≤ radius x.profile := by
  obtain ⟨q,issued,exp⟩ := ok
  intro i
  exact (exp.2.2.2.2 i).trans (Nat.sqrt_le_sqrt (header_exact issued.header).2.2.2.1)

theorem Observed.path (ok : Observed r x s read w H h) :
    (pathF x.profile (read w)).Equations s h.prev.cm ∧
      (pathH x.profile (read w)).Equations s h.opening := by
  have rows := ok.system
  obtain ⟨_,issued,_⟩ := ok
  rw [← issued.shape.1]
  exact ⟨rows.source,rows.opening⟩

def collision (H : Hash) (h k : Header) :=
  sameDigest H (some (.digest seedTag (seedMessage h) (seedMessage k)))

theorem Observed.align (left : Observed r x s read w H h) (i : Index x.profile) (y : Digest64)
    (right : Observed r x s read t (replace H d i y) k)
    (first : Direct.Tail.Sign.atSeed r w H = d)
    (second : Direct.Tail.Sign.atSeed r t (replace H d i y) = d) :
    (h.prev = k.prev ∧ h.opening = k.opening) ∨ collision H h k := by
  obtain ⟨_,l,_⟩ := left
  obtain ⟨_,p,_⟩ := right
  have eq := (l.seed.symm.trans first).trans (second.symm.trans
    (p.seed.trans (seed_preserved H d i y k)))
  by_cases same : seedMessage h = seedMessage k
  · left
    exact Direct.Tail.seedAddress_injective (hr:=parsed_seed_room l.header)
      (kr:=parsed_seed_room p.header) (Space.label_injective (Prod.ext rfl same))
  · exact .inr (Direct.Tail.Sign.physical_digest l.header p.header same eq)

theorem Observed.neighbor (left : Observed r x s read w H h)
    (i : Index x.profile) (y : Digest64)
    (right : Observed r x s read t (replace H d i y) k)
    (first : Direct.Tail.Sign.atSeed r w H = d)
    (second : Direct.Tail.Sign.atSeed r t (replace H d i y) = d)
    (size : s.size = x.profile.capacity) :
    Validated x.profile s h.prev (read w) (physical x.profile d (replace H d i y) (read t)) ∨
      collision H h k ∨ Changed x.profile s (read w) (read t) := by
  rcases left.align i y right first second with ⟨prev,op⟩|hash
  · obtain ⟨t1,t2⟩ := right.path
    rw [← prev] at t1
    rw [← op] at t2
    rcases compare_paths size left.small right.small left.path.1 t1 left.path.2 t2 with same|conflict
    · rw [prev]
      exact .inl (same.transfer (right.at_draw second))
    · exact .inr (.inr conflict)
  · exact .inr (.inl hash)

end Cryptix.CertiAkita.Direct.Fork.Tail
