import CryptixProofs.CertiAkita.QuadSuccessorRelation

/-!
# Constructing a private successor on an actual request

Only the source, setup derivation and original packet obligations
are supplied. Both compression layers, the recomposed response and
all three residual equations follow for the vector in layout order.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)
open LinkPath (Hash)
open QuadFold (Issue Run point lanes)
open QuadPartial (e T recover liftCarrier contract G)
open QuadTrace (convolution)
open Cryptix.CertiWHIR (WhirHashOracle)
open WideAir (Public)
open Cryptix.CertiFRI.P3 (Digest64)
open QuadRootSplit (roots)
open QuadLane (rest)

theorem honest_decode (H : Hash) (out : Issue) (a : Profile) (cells : Array F) :
    decodeZ (a:=a) (encodeZ (QuadFold.response H out a cells)) =
      QuadFold.response H out a cells := by
  apply encodeZ_recompose
  intro j k
  obtain ⟨bound,cap,_⟩ := QuadFold.limbs H out a cells j k
  exact bound.trans cap

variable {A : WhirHashOracle} {pub : Public} {b : Packet} {H : Hash} {out : Issue}
    {k : Key} {ax : LinkAxis.Axes} {s cells : Array F}

theorem honest_equations (r : Run A pub b H out k ax) (h : QuadFold.SourceData s cells k out) :
    Equations s k out H (honest s cells k.profile out H) := by
  have len : (point out).length = k.profile.nv := by
    rw [point,List.length_map,Array.length_toList,r.point]
  constructor
  · rw [← h.commitment]
    exact Path.canonical_eqns s _ (4*k.profile.width)
  · rw [← h.opening]
    exact Path.canonical_eqns s _ (2*k.profile.width)
  · rw [honest,decodeE_opening,QuadPartial.recover_eq _ _ _ len]
    exact h.value
  · simp only [honest,honest_decode,decodeT_source]
    exact QuadPartial.A_Z ..
  · simp only [honest,honest_decode,decodeE_opening]
    exact QuadPartial.contract_Z ..

theorem complete (r : Run A pub b H out k ax) (h : QuadFold.SourceData s cells k out) :
    QuadSetup.Receipt k.profile.capacity s ∧
    Accepts s k out H (pack (honest s cells k.profile out H)) :=
  ⟨QuadSetup.derive_receipt h.setup,_,(read_iff ..).mpr ⟨rfl,honest_ranged ..⟩,honest_equations r h⟩

end Cryptix.CertiAkita.QuadSuccessor
