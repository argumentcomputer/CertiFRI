import Cryptix.CertiBlake2b.P3Bridge
import CryptixProofs.CertiAkita.LinkWireRounds

/-!
# A receipt for an accepted link packet

The receipt binds the exact root bytes to the seed and session.
All field challenges are obtained by the specified rejection samplers.
The round states are indexed by the publicly chosen variable count.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkWire

open Cryptix.CertiFRI.P3 (Digest64 Goldilocks)
open Fp128 (F readScalar? le)
open WideAir (hashParts)


structure Receipt (nv : ℕ) (ctx root air wire : ByteArray) (t : Transcript) : Prop where
  selected : nv = 30 ∨ nv = 32
  nv_eq : t.nv = nv
  context : ctx.size = 280 ∧ ctx.extract 0 16 = contextTag
  rootSize : root.size = 64
  nonempty : air.size ≠ 0
  length : wire.size = wireSize nv
  nonce : unsigned? wire 0 4 = some t.nonce
  work : t.nonce < 16
  seed : t.seed = hashParts "IX.Akita.LSeed01" [ctx,root,air,le 4 t.nonce]
  gold : Reads componentCount (gold? t.seed) t.gold
  reports : Reads reportCount (report? wire) t.reports
  moments : Reads (componentCount*momentCount) (moment? wire) t.moments
  initial : t.state0 = bodyHash t.seed wire
  r : Earliest (fieldTrial t.state0 0) t.r
  s : Earliest (fieldTrial t.state0 1) t.s
  w : Earliest (fieldTrial t.state0 2) t.w
  rounds : Ordered wire t.state0 nv ⟨t.finalState,t.bodies,t.point⟩
  session : t.session = hashParts "IX.Akita.LOpen01" [root,t.finalState.toBytes]

private theorem guarded {A : Type} {cond : Prop} [Decidable cond] {k : Unit → Option A} {x : A}
    (h : ((guard cond : Option Unit) >>= k) = some x) : cond ∧ k () = some x := by
  by_cases yes : cond
  · exact ⟨yes,by simpa [guard,yes] using h⟩
  · simp [guard,yes] at h

variable {nv : ℕ} {ctx root air wire : ByteArray} {digest : Digest64} {t : Transcript}

attribute [local irreducible] WideAir.hashParts gold? draw? round? moment? report? unsigned?

theorem replay_receipt (h : replay? nv ctx digest air wire = some t) :
    Receipt nv ctx digest.toBytes air wire t := by
  obtain ⟨selected,h⟩ := guarded h
  obtain ⟨shape,h⟩ := guarded h
  simp only [validContext,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne] at shape
  obtain ⟨nonce,read,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨work,h⟩ := guarded h
  obtain ⟨gold,lambda,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨reports,values,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨moments,diagonals,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rounds,replayed,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  exact ⟨selected,rfl,shape.1.1,Digest64.toBytes_size digest,shape.1.2,shape.2,
    read,work,rfl,mapped lambda,mapped values,mapped diagonals,rfl,draw_first hr,
    draw_first hs,draw_first hw,ordered replayed,rfl⟩

theorem root_bytes (h : Digest64.ofBytes? root = some digest) : digest.toBytes = root := by
  rw [← CertiBlake2b.P3Bridge.ofBytes?_toP3Digest] at h
  obtain ⟨d,read,rfl⟩ := Option.map_eq_some_iff.mp h
  exact CertiBlake2b.Digest64.toBytes_ofBytes? read

theorem parse_receipt (h : parse? nv ctx root air wire = some t) :
    Receipt nv ctx root air wire t := by
  obtain ⟨d,read,replayed⟩ := Option.bind_eq_some_iff.mp h
  rw [← root_bytes read]
  exact replay_receipt replayed

end Cryptix.CertiAkita.LinkWire
