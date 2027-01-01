import CryptixProofs.CertiAkita.DirectTraceQrom
import CryptixProofs.CertiAkita.DirectBudget

/-!
# Executable direct trace handoff

The selector is computed from the two-fold verifier output. A
wire polynomial cannot choose another commitment, point or session.
The residual packed evaluation is an explicit obligation.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.TraceLine

open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadField (E F half embed u)
open Reduction (Pending)

open QuadField (K L model)
open QuadCube (basis)
open Polynomial (C X)

def Record (a : Profile) (p : Pending) (b : ByteArray) (c : Claim) : Prop :=
  ∃ z : Ticket, z.a = a ∧ z.prev = p ∧ z.bs = b ∧
    z.replay LinkDigest.blake = some c ∧ c.cm = p.cm ∧
    c.session = hashWithPersonal tag (payload p b) ∧
    c.point.length = Second.variables a ∧ (c.sel.low ≠ 0 ∨ c.sel.high ≠ 0) ∧
    b.size = size a

theorem replay_exact {a : Profile} {p : Pending} {b : ByteArray} {c : Claim}
    (ok : replay? a p b = some c) : Record a p b c := by
  obtain ⟨r,cut,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨m,read,run⟩ := Option.bind_eq_some_iff.mp rest
  let z : Ticket := ⟨a,p,b,r,m,cut,read⟩
  refine ⟨z,rfl,rfl,rfl,z.concrete.trans ok,?_⟩
  obtain ⟨t,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,live,last⟩ := Option.bind_eq_some_iff.mp run
  obtain rfl := Option.some.inj last
  unfold guard at live
  split at live
  · next yes =>
    exact ⟨rfl,rfl,show (r.z t).length = _ by rw [Split.z,List.length_map,(split_exact cut).2.2],yes,(exact_read read).1⟩
  · cases live

theorem checkEnv_exact {front : Front} {x : Input} {cm ar first second bs : ByteArray}
    {vk expected stmt wire : ByteArray} {out : Claim}
    (bound : leaf? vk expected stmt wire = some x.binding)
    (ok : derive? front x cm ar first second bs = some out) :
    stmt.size = 197 ∧ x.binding.vkAuth.toBytes = vk ∧
    x.binding.statement = Cryptix.B2M16.root stmt ∧ expected = x.binding.statement.toBytes ∧
    wire = leafWire x.binding.statement ∧ wire.size = 160 ∧
    x.binding.claims = hashWithPersonal claimTag wire ∧
    256+x.profile.heights+x.arithmeticSize+first.size+second.size+bs.size < 100000 ∧
    ∃ (f : Image) (q : OpeningRequestV1) (prev p : Pending),
      cm = QuadProduct.encodeRow f ∧ ar.size = x.arithmeticSize ∧
      front x ar (root x f) = some q ∧ Reduction.Record x f q first prev ∧
      Second.Record x.profile prev second p ∧ Record x.profile p bs out := by
  obtain ⟨_,pass,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,step,finish⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sz,key,digest,pin,claims,len,domain,_,f,q,prev,bytes,count,actual,record,tail⟩ :=
    Second.checkEnv_exact bound step
  unfold guard at pass
  split at pass
  · next cap =>
    exact ⟨sz,key,digest,pin,claims,len,domain,cap,f,q,prev,p,bytes,count,actual,record,tail,
      replay_exact finish⟩
  · cases pass

theorem exact_value_or_mark {a : Profile} {p : Pending} {b : ByteArray} {c : Claim}
    (record : Record a p b c) (book : Register) (next : Correct (book p.cm) c) :
    Original (book p.cm) p ∨
      ∃ z : Ticket, z.a = a ∧ z.prev = p ∧ z.bs = b ∧
        mark book z.addr (LinkDigest.blake z.addr) := by
  obtain ⟨z,rfl,rfl,rfl,run,_⟩ := record
  by_cases yes : Original (book z.prev.cm) z.prev
  · exact .inl yes
  · exact .inr ⟨z,rfl,rfl,rfl,z,rfl,yes,c,run,next⟩

def subtotal (a : Profile) := Budget.subtotal a + size a

theorem measured : subtotal .a26 = 53793 ∧ subtotal .a27 = 53857 ∧ subtotal .c30 = 60724 ∧
    99999-subtotal .a26 = 46206 ∧ 99999-subtotal .a27 = 46142 ∧
    99999-subtotal .c30 = 39275 := by decide +kernel

theorem allowance {front : Front} {x : Input} {cm ar first second bs : ByteArray}
    {out : Claim} {rest : Nat} (len : x.arithmeticSize = Budget.arithmetic x.profile)
    (ok : derive? front x cm ar first second bs = some out) :
    let used := cm.size + ar.size + first.size + second.size + x.profile.heights + bs.size
    used = subtotal x.profile ∧ (used + rest < 100000 ↔ rest ≤ 99999 - subtotal x.profile) := by
  obtain ⟨_,pass,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,step,finish⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,count⟩ := replay_exact finish
  have tally := (Budget.allowance (other := bs.size+rest) len step).1
  have fit : subtotal x.profile < 100000 := by cases x.profile <;> decide +kernel
  dsimp only [subtotal] at fit ⊢
  omega

end Cryptix.CertiAkita.Direct.TraceLine
