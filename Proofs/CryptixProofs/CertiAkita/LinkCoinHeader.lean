import CryptixProofs.CertiAkita.LinkHeader
import CryptixProofs.CertiAkita.LinkCoinGold

/-!
# Public link data fixed before the three fp128 draws

The start and binding keys plus the Goldilocks row suffice to compute
the signed reports, moment table and both public axes. The digest
returned by the binding query and the later field challenges are not
inputs to this computation.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkCoin

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open Cryptix.CertiFRI
open Cryptix.CertiWHIR.Hop4Air (OuterAirTransparentResult)
open LinkDigest (Full Seed Bind toDigest)
open LinkWire (Transcript roundsStart reportCount componentCount momentCount)

def before? (G : Digest64 → GoldRow) (nv : ℕ) (s : Seed) (b : Bind) : Option Transcript := do
  let wire := LinkHeader.header s b
  let seed := toP3Digest b.seed
  let gold ← golds (G b.seed)
  let reports ← (List.range reportCount).mapM (LinkWire.report? wire)
  let moments ← (List.range (componentCount*momentCount)).mapM (LinkWire.moment? wire)
  return ⟨nv,s.nonce.val,reports.toArray,moments.toArray,seed,gold,seed,0,0,0,#[],#[],seed,seed⟩

def erase (t : Transcript) : Transcript :=
  {LinkHeader.truncate t with
    r := 0, s := 0, w := 0, state0 := t.seed, finalState := t.seed, session := t.seed}

theorem erase_axes (t : Transcript) (o : OuterAirTransparentResult) :
    LinkAxis.axes? (erase t) o = LinkAxis.axes? t o := rfl

attribute [local irreducible] golds LinkWire.moment? LinkWire.report? LinkHeader.header List.mapM

theorem before_parsed {H : Full} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64}
    {t : Transcript} {coins : LinkGame.Fields} {G : Digest64 → GoldRow}
    (h : LinkGame.Receipt H nv ctx root air wire t coins)
    (g : golds (G (toDigest t.seed)) = some t.gold) :
    before? G nv ⟨ctx,toDigest root,air,⟨t.nonce,h.work⟩,h.ctxSize,h.airBound⟩
      ⟨toDigest t.seed,wire.extract 4 roundsStart,h.bindSize⟩ = some (erase t) := by
  let s : Seed := ⟨ctx,toDigest root,air,⟨t.nonce,h.work⟩,h.ctxSize,h.airBound⟩
  let b : Bind := ⟨toDigest t.seed,wire.extract 4 roundsStart,h.bindSize⟩
  have same := LinkHeader.header_agrees s b wire rfl
  have nonce : s.nonce.val = t.nonce := rfl
  have seed : toP3Digest b.seed = t.seed := toP3Digest_ofP3Digest _
  have draw : golds (G b.seed) = some t.gold := g
  change before? G nv s b = some (erase t)
  simp only [before?,seed,draw,same.reports,same.moments,h.reports,h.moments,
    Option.bind_eq_bind,Option.bind_some,Array.toArray_toList,Option.pure_def,nonce,
    erase,LinkHeader.truncate,h.nv_eq]

end Cryptix.CertiAkita.LinkCoin
