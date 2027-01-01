import CryptixProofs.CertiAkita.QuadPathPost
import CryptixProofs.CertiAkita.QuadBatchHeader

/-!
# Receipt of the p275 header parser

All univariate coefficient arrays and all three challenge coordinates
are those read by the executable. The binding payload extends through
the four-byte work nonce, which follows the signed moment data.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadHeader

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest ofP3Digest_toP3Digest)
open Cryptix.CertiFRI
open LinkDigest (Seed toDigest)
open LinkPath (Hash)
open LinkWire (reportCount componentCount momentCount)
open QuadPath (channel parent postView)
open QuadWire (Header first)


abbrev Gold := P3.Digest64 → ℕ → Option P3.Goldilocks

structure Receipt (H : Hash) (nv : ℕ) (ctx : ByteArray) (root : P3.Digest64)
    (air wire : ByteArray) (t : Header) : Prop where
  selected : nv = 30 ∨ nv = 32
  nv_eq : t.nv = nv
  ctxSize : ctx.size = 280
  context : ctx.extract 0 16 = LinkWire.contextTag
  nonempty : air.size ≠ 0
  airBound : air.size ≤ 2^20
  length : wire.size = QuadWire.size nv
  nonce : LinkWire.unsigned? wire 0 4 = some t.nonce
  work : t.nonce < 16
  seedCall : t.seed = (channel H).seed ctx root air t.nonce
  bindSize : (wire.extract 4 first).size = 17908
  bindCall : t.state = (channel H).bind t.seed (wire.extract 4 first)
  gold : (List.range componentCount).mapM ((channel H).gold t.seed) = some t.gold.toList
  reports : (List.range reportCount).mapM (LinkWire.report? wire) = some t.reports.toList
  moments : (List.range (componentCount*momentCount)).mapM (LinkWire.moment? wire) =
    some t.moments.toList
  post : QuadDraw.post? (postView H (toDigest t.state)) = some (t.r,t.s,t.w)

variable {H : Hash} {nv : ℕ} {ctx air wire : ByteArray} {root : P3.Digest64} {t : Header}

def Receipt.startKey (h : Receipt H nv ctx root air wire t) : Seed :=
  ⟨ctx,toDigest root,air,⟨t.nonce,h.work⟩,h.ctxSize,h.airBound⟩

def Receipt.bindKey (h : Receipt H nv ctx root air wire t) : QuadPath.Bind :=
  ⟨toDigest t.seed,wire.extract 4 first,h.bindSize⟩

theorem Receipt.seed (h : Receipt H nv ctx root air wire t) :
    toDigest t.seed = H (parent (.start h.startKey)) := by
  have call := h.seedCall.trans
    (QuadPath.channel_seed H ctx root air t.nonce h.ctxSize h.airBound h.work)
  exact (congrArg toDigest call).trans (ofP3Digest_toP3Digest _)

theorem Receipt.state (h : Receipt H nv ctx root air wire t) :
    toDigest t.state = H (parent (.bind h.bindKey)) := by
  have call := h.bindCall.trans
    (QuadPath.channel_bind H t.seed (wire.extract 4 first) h.bindSize)
  exact (congrArg toDigest call).trans (ofP3Digest_toP3Digest _)

theorem bind_size (len : wire.size = QuadWire.size nv) :
    (wire.extract 4 first).size = 17908 := by
  rw [ByteArray.size_extract,len,QuadWire.size]
  have start : first = 17912 := rfl
  omega

private theorem guarded {A : Type} {cond : Prop} [Decidable cond]
    {k : Unit → Option A} {x : A}
    (h : ((guard cond : Option Unit) >>= k) = some x) : cond ∧ k () = some x := by
  by_cases yes : cond
  · exact ⟨yes,by simpa [guard,yes] using h⟩
  · simp [guard,yes] at h

attribute [local irreducible] QuadPath.channel QuadDraw.post? LinkWire.unsigned?
  LinkWire.report? LinkWire.moment? List.mapM

theorem receipt (ok : QuadWire.header? (channel H) nv ctx root air wire = some t) :
    Receipt H nv ctx root air wire t := by
  obtain ⟨selected,ok⟩ := guarded ok
  obtain ⟨shape,ok⟩ := guarded ok
  simp only [LinkWire.validContext,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq] at shape
  obtain ⟨⟨⟨⟨ctxSize,context⟩,nonempty⟩,bound⟩,len⟩ := shape
  obtain ⟨nonce,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨work,ok⟩ := guarded ok
  obtain ⟨gold,mix,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨reports,values,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨moments,diagonals,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨r,s,w⟩,draw,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj ok
  refine ⟨selected,rfl,ctxSize,context,nonempty,bound,len,read,work,rfl,bind_size len,
    rfl,?_,?_,?_,?_⟩
  · simpa only [List.toList_toArray] using mix
  · simpa only [List.toList_toArray] using values
  · simpa only [List.toList_toArray] using diagonals
  · rw [← QuadPath.channel_post_row]
    exact draw

end Cryptix.CertiAkita.QuadHeader
