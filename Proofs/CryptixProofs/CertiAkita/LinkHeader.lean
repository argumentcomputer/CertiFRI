import CryptixProofs.CertiAkita.LinkHeaderRead

/-!
# A replayed header determines the pre-round state

Reconstruction uses exactly the start key, the report-binding key and
the answer to that binding query. The successful draw results and the
signed reports come from the same receipt as the original transcript.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkHeader

open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest)
open Cryptix.CertiFRI.P3 (Digest64)
open LinkDigest (Full Seed Bind toDigest)
open LinkWire (Transcript roundsStart)

attribute [local irreducible] LinkWire.gold? LinkWire.draw? LinkWire.moment?
  LinkWire.report? header List.mapM

theorem parsed {coins : LinkGame.Fields} {H : Full} {nv : ℕ} {ctx air wire : ByteArray} {root : Digest64}
    {t : Transcript} (h : LinkGame.Receipt H nv ctx root air wire t coins) :
    parse? nv ⟨ctx,toDigest root,air,⟨t.nonce,h.work⟩,h.ctxSize,h.airBound⟩
      ⟨toDigest t.seed,wire.extract 4 roundsStart,h.bindSize⟩ (toDigest t.state0) coins =
      some (truncate t) := by
  let s : Seed := ⟨ctx,toDigest root,air,⟨t.nonce,h.work⟩,h.ctxSize,h.airBound⟩
  let b : Bind := ⟨toDigest t.seed,wire.extract 4 roundsStart,h.bindSize⟩
  have same := header_agrees s b wire rfl
  have nonce : s.nonce.val = t.nonce := rfl
  have seed : toP3Digest b.seed = t.seed := toP3Digest_ofP3Digest _
  have state : toP3Digest (toDigest t.state0) = t.state0 := toP3Digest_ofP3Digest _
  change parse? nv s b (toDigest t.state0) coins = some (truncate t)
  simp only [parse?,seed,state,same.reports,same.moments,h.gold,h.reports,h.moments,h.r,h.s,h.w,
    Option.bind_eq_bind,Option.bind_some,Array.toArray_toList,Option.pure_def,nonce,
    truncate,h.nv_eq]

end Cryptix.CertiAkita.LinkHeader
