import CryptixProofs.CertiAkita.LinkGameRounds

/-!
# Typed receipt of the oracle-parameterized parser

The two oracle-dependent header values retain their exact labeled
inputs. Ordinary field reads, the Goldilocks sampler, and the r, s, w
draws are the same functions as in the concrete parser. Each array
records the results in the original wire order.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkGame

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest toP3Digest_ofP3Digest ofP3Digest_toP3Digest)
open Cryptix.CertiFRI
open Fp128 (F readScalar?)
open LinkDigest (Full Key Message Seed Bind toDigest fullHash)
open LinkWire (Transcript Rounds roundsStart wireSize reportCount componentCount momentCount)


structure Receipt (H : Full) (nv : ℕ) (ctx : ByteArray) (root : P3.Digest64)
    (air wire : ByteArray) (t : Transcript) : Prop where
  selected : nv = 30 ∨ nv = 32
  nv_eq : t.nv = nv
  ctxSize : ctx.size = 280
  context : ctx.extract 0 16 = LinkWire.contextTag
  nonempty : air.size ≠ 0
  airBound : air.size ≤ 2^20
  length : wire.size = wireSize nv
  nonce : LinkWire.unsigned? wire 0 4 = some t.nonce
  work : t.nonce < 16
  seed : toDigest t.seed =
    H (.inl (.start ⟨ctx,toDigest root,air,⟨t.nonce,work⟩,ctxSize,airBound⟩))
  bindSize : (wire.extract 4 roundsStart).size = 17904
  initial : toDigest t.state0 =
    H (.inl (.bind ⟨toDigest t.seed,wire.extract 4 roundsStart,bindSize⟩))
  gold : (List.range componentCount).mapM (LinkWire.gold? t.seed) = some t.gold.toList
  reports : (List.range reportCount).mapM (LinkWire.report? wire) = some t.reports.toList
  moments : (List.range (componentCount*momentCount)).mapM (LinkWire.moment? wire) =
    some t.moments.toList
  r : LinkWire.draw? t.state0 0 = some t.r
  s : LinkWire.draw? t.state0 1 = some t.s
  w : LinkWire.draw? t.state0 2 = some t.w
  rounds : Ordered H wire (toDigest t.state0) nv ⟨t.finalState,t.bodies,t.point⟩
  session : t.session = LinkWire.sessionHash root t.finalState

variable {H : Full} {nv : ℕ} {ctx air wire : ByteArray} {root d : P3.Digest64}
    {t : Transcript}

private theorem guarded {A : Type} {cond : Prop} [Decidable cond] {k : Unit → Option A} {x : A}
    (h : ((guard cond : Option Unit) >>= k) = some x) : cond ∧ k () = some x := by
  by_cases yes : cond
  · exact ⟨yes,by simpa [guard,yes] using h⟩
  · simp [guard,yes] at h

theorem seed_read {nonce : ℕ} (h : seed? H ctx root air nonce = some d) :
    ∃ (hc : ctx.size = 280) (ha : air.size ≤ 2^20) (hn : nonce < 16),
      toDigest d = H (.inl (.start ⟨ctx,toDigest root,air,⟨nonce,hn⟩,hc,ha⟩)) := by
  unfold seed? at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    exact ⟨ok.1,ok.2.1,ok.2.2,ofP3Digest_toP3Digest _⟩
  · contradiction

theorem bind_read {seed : P3.Digest64} (h : bind? H seed wire = some d) :
    ∃ hs : (wire.extract 4 roundsStart).size = 17904,
      toDigest d = H (.inl (.bind ⟨toDigest seed,wire.extract 4 roundsStart,hs⟩)) := by
  unfold bind? at h
  split at h
  · rename_i size
    obtain rfl := Option.some.inj h
    exact ⟨size,ofP3Digest_toP3Digest _⟩
  · contradiction

attribute [local irreducible] WideAir.hashParts LinkWire.gold? LinkWire.draw? round?
  LinkWire.moment? LinkWire.report? LinkWire.unsigned? seed? bind?

theorem replay_receipt (h : replay? H nv ctx root air wire = some t) :
    Receipt H nv ctx root air wire t := by
  obtain ⟨selected,h⟩ := guarded h
  obtain ⟨shape,h⟩ := guarded h
  simp only [LinkWire.validContext,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    bne_iff_ne] at shape
  obtain ⟨nonce,read,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨work,h⟩ := guarded h
  obtain ⟨seed,seedRead,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨gold,lambda,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨reports,values,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨moments,diagonals,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨state0,stateRead,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rounds,replayed,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  obtain ⟨_,bound,_,seedEq⟩ := seed_read seedRead
  obtain ⟨width,stateEq⟩ := bind_read stateRead
  refine ⟨selected,rfl,shape.1.1.1,shape.1.1.2,shape.1.2,bound,shape.2,read,work,seedEq,
    width,stateEq,?_,?_,?_,hr,hs,hw,ordered replayed,rfl⟩
  · simpa only [List.toList_toArray] using lambda
  · simpa only [List.toList_toArray] using values
  · simpa only [List.toList_toArray] using diagonals

end Cryptix.CertiAkita.LinkGame
