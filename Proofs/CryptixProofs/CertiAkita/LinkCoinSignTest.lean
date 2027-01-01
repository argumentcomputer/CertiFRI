import CryptixProofs.CertiAkita.LinkCoinSignStream
import CryptixProofs.CertiAkita.LinkCoinMixer

/-!
# Sign fault at a fixed seed query

Fixing the seed request fixes the commitment root and the AIR input.
Successful AIR replay selects one of the two matrix sizes. The sign
test then applies to a single fixed matrix, so the count does not
require a union over matrix cells or dimensions.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (Seed blake toDigest)
open LinkPath (Source)
open LinkCombined (SignMiss)
open LinkWire (Transcript)

def signMatrix (X : Source) (s : Seed) (nv : ℕ) :
    Fin (2^(nv/2)) → Fin (2^(nv/2)) → LinkSign.K :=
  fun i j => X (toP3Digest s.root) i.val j.val

def SignBad (X : Source) (A : WhirHashOracle) (x : WideAir.Public) (s : Seed)
    (v : SignRow) : Prop :=
  ∃ o nv, air? A x s = some o ∧ LinkAxis.nv? o.zWhir.size = some nv ∧
    SignMiss (signMatrix X s nv) (takeSigns (2^(nv/2)) v)

attribute [local irreducible] air? takeSigns SignMiss

private theorem selected {o : OuterAirTransparentResult} {nv : ℕ}
    (h : LinkAxis.nv? o.zWhir.size = some nv) : nv = 30 ∨ nv = 32 :=
  ((LinkAxis.nv_iff ..).mp h).imp And.right And.right

theorem sign_bad_rate (X : Source) (A : WhirHashOracle) (x : WideAir.Public) (s : Seed) :
    FractionLE (SignBad X A x s) (1/2^290) := by
  by_cases live : ∃ o nv, air? A x s = some o ∧ LinkAxis.nv? o.zWhir.size = some nv
  · obtain ⟨o,nv,read,dim⟩ := live
    have size := sign_width (selected dim)
    apply (sign_rate size (signMatrix X s nv)).mono_left
    rintro v ⟨other,k,same,otherDim,miss⟩
    have eq : other = o := Option.some.inj (same.symm.trans read)
    subst other
    have eq : k = nv := Option.some.inj (otherDim.symm.trans dim)
    subst k
    rw [takeSigns_eq size,SignMiss] at miss
    exact miss
  · refine (FractionLE.false.mono_right (by positivity : (0 : ℝ) ≤ 1/2^290)).mono_left ?_
    rintro v ⟨o,nv,read,dim,_⟩
    exact live ⟨o,nv,read,dim⟩

variable {X : Source} {A : WhirHashOracle} {x : WideAir.Public} {s : Seed}
  {o : OuterAirTransparentResult} {t : Transcript}

theorem sign_bad {v : SignRow}
    (miss : SignMiss (LinkPath.matrix X (toP3Digest s.root) t) (takeSigns (2^(t.nv/2)) v))
    (air : air? A x s = some o) (dim : LinkAxis.nv? o.zWhir.size = some t.nv) :
    SignBad X A x s v :=
  ⟨o,t.nv,air,dim,miss⟩

theorem sign_bad_probes {S : Digest64 → SignRow}
    (miss : SignMiss (LinkPath.matrix X (toP3Digest s.root) t) (probes S t))
    (air : air? A x s = some o) (dim : LinkAxis.nv? o.zWhir.size = some t.nv) :
    SignBad X A x s (S (toDigest t.seed)) :=
  sign_bad (X := X) (s := s) (t := t) (v := S (toDigest t.seed)) miss air dim

theorem sign_bad_blake
    (miss : SignMiss (LinkPath.matrix X (toP3Digest s.root) t) (LinkCombined.sampleSigns t))
    (air : air? A x s = some o) (dim : LinkAxis.nv? o.zWhir.size = some t.nv) :
    SignBad X A x s (signStream.view blake (toDigest t.seed)) := by
  rw [← probes_blake t (selected dim)] at miss
  exact sign_bad_probes (X := X) (s := s) (t := t) (S := signStream.view blake) miss air dim

end Cryptix.CertiAkita.LinkCoin
