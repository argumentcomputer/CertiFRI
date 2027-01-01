import CryptixProofs.CertiAkita.QuadPathFirst
import CryptixProofs.CertiAkita.QuadSign
import CryptixProofs.CertiAkita.LinkCoinMixer

/-!
# Measured sign failures at the quadratic link's seed query

At a fixed seed input the public AIR either fails or selects exactly
one matrix size. The commitment root selects the source at that size.
The measured prover may choose the entire packet, including the root,
after its queries to the common digest oracle.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSign

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Cryptix.CertiFRI
open Cryptix.CertiFRI.Oracle (FractionLE)
open Cryptix.CertiWHIR (WhirHashOracle)
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (Seed Space toDigest)
open LinkCoin (air? SignRow takeSigns signStream sign_width)
open QuadField (K)
open QuadCube (Index)
open QuadPath (Input d0 channel)
open Qrom (Prover probability xor)
open Qrom.Chain (price)
open scoped Classical

def signMatrix (X : P3.Digest64 → ℕ → ℕ → K) (s : Seed) (nv : ℕ) :
    Index nv → Index nv → K :=
  fun i j => X (toP3Digest s.root) i.val j.val

def SignBad (X : P3.Digest64 → ℕ → ℕ → K) (A : WhirHashOracle) (x : WideAir.Public)
    (s : Seed) (v : SignRow) : Prop :=
  ∃ o nv, air? A x s = some o ∧ LinkAxis.nv? o.zWhir.size = some nv ∧
    SignMiss (signMatrix X s nv) (takeSigns (2^(nv/2)) v)

attribute [local irreducible] air? takeSigns SignMiss

private theorem selected {o : OuterAirTransparentResult} {nv : ℕ}
    (h : LinkAxis.nv? o.zWhir.size = some nv) : nv = 30 ∨ nv = 32 :=
  ((LinkAxis.nv_iff ..).mp h).imp And.right And.right

theorem sign_bad_rate (X : P3.Digest64 → ℕ → ℕ → K) (A : WhirHashOracle)
    (x : WideAir.Public) (s : Seed) : FractionLE (SignBad X A x s) (1/2^290) := by
  by_cases live : ∃ o nv, air? A x s = some o ∧ LinkAxis.nv? o.zWhir.size = some nv
  · obtain ⟨o,nv,read,dim⟩ := live
    apply (sign_rate (sign_width (selected dim)) (signMatrix X s nv)).mono_left
    rintro v ⟨other,k,same,otherDim,miss⟩
    have eq : other = o := Option.some.inj (same.symm.trans read)
    subst other
    have eq : k = nv := Option.some.inj (otherDim.symm.trans dim)
    subst k
    exact miss
  · refine (FractionLE.false.mono_right (by positivity : (0 : ℝ) ≤ 1/2^290)).mono_left ?_
    rintro v ⟨o,nv,read,dim,_⟩
    exact live ⟨o,nv,read,dim⟩

theorem probes_bound {W : Type} [Fintype W] (X : P3.Digest64 → ℕ → ℕ → K)
    (A : WhirHashOracle) (x : WideAir.Public) (pick : W → Input)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H =>
      SignBad X A x (pick w).seed (signStream.view H (d0 H (pick w)))) ≤
      price Q 2 (1/2^290) :=
  QuadPath.first_bound signStream (SignBad X A x) pick C Q
    (by positivity) (sign_bad_rate X A x)

variable {X : P3.Digest64 → ℕ → ℕ → K} {A : WhirHashOracle} {x : WideAir.Public}
  {s : Seed} {o : OuterAirTransparentResult} {seed : P3.Digest64} {nv : ℕ}
  {H : LinkPath.Hash}

theorem sign_bad
    (miss : SignMiss (signMatrix X s nv) (flags (channel H) seed nv))
    (air : air? A x s = some o) (dim : LinkAxis.nv? o.zWhir.size = some nv) :
    SignBad X A x s (signStream.view H (toDigest seed)) := by
  rw [flags_eq H seed (selected dim)] at miss
  exact ⟨o,nv,air,dim,miss⟩

theorem sign_bad_path {p : Input}
    (miss : SignMiss (signMatrix X p.seed nv) (flags (channel H) seed nv))
    (air : air? A x p.seed = some o) (dim : LinkAxis.nv? o.zWhir.size = some nv)
    (initial : toDigest seed = d0 H p) :
    SignBad X A x p.seed (signStream.view H (d0 H p)) := by
  rw [← initial]
  exact sign_bad miss air dim

end Cryptix.CertiAkita.QuadSign
