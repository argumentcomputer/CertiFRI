import Cryptix.CertiAkita.WideFrame
import CryptixProofs.CertiWHIR.Exec.WhirRefines

/-!
# The beginning of an accepted transparent AIR section

All outputs below are recovered from the original verifier call.
In particular the root read from the front cursor equals the root
in the final result, including after the two sumchecks.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.WideAirPrefix

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air
open Cryptix.CertiWHIR.Ext5Air (MacroRow)
open Cryptix.CertiWHIR.Blake2b512Air (ShiftIn)

/-- Ordered cursor and challenger states through the GKR invocation.
The two LogUp challenges are consecutive and GKR uses the signed
public rational evaluation at exactly this pair. -/
def Prefix (H : WhirHashOracle) (p : WhirParams) (ctx : ByteArray)
    (publicTerms : Array SignedPubEntry) (air : ByteArray) (root : Digest64)
    (α β : GoldilocksExt5) :=
  ∃ (c₀ c₁ : TwoCursor) (ch₂ ch₃ : V7Challenger) (pubRat : GoldilocksExt5)
    (c₂ : TwoCursor) (ch₄ : V7Challenger) (r : Array GoldilocksExt5) (num den : GoldilocksExt5),
    TwoCursor.init air = some (.transparent,c₀) ∧
    c₀.readFrontDigest64 = some (c₁,root) ∧
    sampleChallengeExt5With H ((initAirChallengerWith H p ctx).observeDigest64 root) =
      some (ch₂,α) ∧
    sampleChallengeExt5With H ch₂ = some (ch₃,β) ∧
    computeSignedPubRat α β publicTerms = some pubRat ∧
    verifyGkrLogupTransparentWith H (p.logNumRows + 2) pubRat c₁ ch₃ =
      some (c₂,ch₄,r,num,den) ∧
    r.size = p.logNumRows + 2

private theorem guard_ok {A : Type} {c : Bool} {next : PUnit → Option A} {out : A}
    (h : (if c = true then (failure >>= next) else next PUnit.unit) = some out) :
    c = false ∧ next PUnit.unit = some out := by
  cases c
  · exact ⟨rfl,h⟩
  · cases h

private theorem same_size {n m : Nat} (h : (n != m) = false) : n = m := by
  by_contra ne
  have yes : (n != m) = true := bne_iff_ne.mpr ne
  rw [h] at yes
  contradiction

private theorem transparent {bytes : ByteArray} {mode : WhirMode} {cur : TwoCursor}
    (init : TwoCursor.init bytes = some (mode,cur))
    (ok : (mode != .transparent) = false) :
    TwoCursor.init bytes = some (.transparent,cur) := by
  cases mode with
  | transparent => exact init
  | zk => cases ok

/-- Recover the first two field draws and GKR boundary for any
transparent evaluator accepted by the shared executable. -/
theorem spec {H : WhirHashOracle}
    {evalAir : Array GoldilocksExt5 → MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 →
      GoldilocksExt5 → GoldilocksExt5}
    {evalLeaves : GoldilocksExt5 → GoldilocksExt5 → Array GoldilocksExt5 → Array GoldilocksExt5 →
      MacroRow GoldilocksExt5 → ShiftIn GoldilocksExt5 → Option (GoldilocksExt5 × GoldilocksExt5)}
    {p : WhirParams} {ctx air : ByteArray} {publicTerms : Array SignedPubEntry}
    {out : OuterAirTransparentResult}
    (h : verifyAirSectionTransparentWithSpec H evalAir evalLeaves p ctx publicTerms air =
      some out) :
    ∃ α β, Prefix H p ctx publicTerms air out.root0 α β := by
  unfold verifyAirSectionTransparentWithSpec at h
  rcases guard_ok h with ⟨_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨mode,c₀⟩,init,h⟩
  rcases guard_ok h with ⟨ok,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c₁,root⟩,read,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch₂,α⟩,first,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ch₃,β⟩,second,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨rat,publicEval,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨c₂,ch₄,r,num,den⟩,gkr,h⟩
  rcases guard_ok h with ⟨size,h⟩
  have accepted : Prefix H p ctx publicTerms air root α β :=
    ⟨c₀,c₁,ch₂,ch₃,rat,c₂,ch₄,r,num,den,transparent init ok,read,first,second,
      publicEval,gkr,same_size size⟩
  -- The AIR challenge loop, the three draws, the sumcheck and 120 reads.
  rcases Option.bind_eq_some_iff.mp h with ⟨_,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_,_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  -- The row decoders, equality polynomials and LogUp leaf evaluations.
  rcases Option.bind_eq_some_iff.mp h with ⟨_,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases guard_ok h with ⟨_,h⟩
  -- Seven shift challenges, shift sumcheck and twenty final targets.
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_,_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_⟩,_,h⟩
  rcases guard_ok h with ⟨_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_,_,_,_⟩,_,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_,_,h⟩
  rcases guard_ok h with ⟨_,h⟩
  have result : root = out.root0 := congrArg OuterAirTransparentResult.root0 (Option.some.inj h)
  exact ⟨α,β,result ▸ accepted⟩

end Cryptix.CertiAkita.WideAirPrefix
