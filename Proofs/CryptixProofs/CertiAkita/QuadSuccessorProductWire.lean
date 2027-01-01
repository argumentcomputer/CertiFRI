import Cryptix.CertiAkita.QuadSuccessorProduct
import CryptixProofs.CertiAkita.QuadSuccessorTranspose

/-!
# Parsing the additional typed product messages

The full packet cap includes the original request, the radix
extension, both sum-checks and this product proof. The canonical
round trip recovers exactly the typed inputs used by the reduction.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion

open QuadField (p K L F scalar model)
open QuadRoot (Profile Key Row)
open QuadTrace (convolution convolutionTerm)
open QuadPartial (G T contract recover liftCarrier)
open QuadFold (Issue point)
open LinkPath (Hash)
open RangeSum (Claims Opened)

open QuadField (E)
open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space payload put put_size put_inj)
open Fp128 (le le_size)
open Qrom (Prover probability xor)
open RangeSum (PacketData)
open scoped Classical

open QuadRound (Wrong Target Cursor Hit beginAt step)
open OracleReplay (trace)
open RangeSum (Program)

open LinkDigest (blake)
open ProductWire (Data Pair)

def Step.wire (s : Step) : Pair := ⟨s.low,s.high,s.nonce⟩

def Ticket.data (x : Ticket) : Data :=
  ⟨x.nonce,x.rows.map Step.wire,x.value⟩

def Prior.bytes (p : Prior) :=
  ProductWire.context p.packet.bundle.packet p.packet.bundle.extension p.packet.proof p.profile

theorem prior_bytes (p : Prior) : p.bytes = payload p.parts := rfl

private theorem list_size {U V : Type} {xs : List U} {ys : List V} {f : U → Option V}
    (ok : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    have eq : [] = ys := Option.some.inj ok
    rw [← eq,List.length_nil,List.length_nil]
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨v,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,rest,last⟩ := Option.bind_eq_some_iff.mp ok
    obtain rfl := Option.some.inj last
    rw [List.length_cons,List.length_cons,ih rest]

theorem parse {a : Profile} {b : ByteArray} {v : Data} (h : ProductWire.parse? a b = some v) :
    v.steps.length = Radix16.variables a ∧ v.bytes = b ∧ b.size = size a := by
  unfold ProductWire.parse? at h
  obtain ⟨_,fit,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,steps,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,valid,last⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj last
  have len := list_size steps
  rw [List.length_range] at len
  unfold guard at fit valid
  split at fit
  · next right =>
    split at valid
    · next eq => exact ⟨len,eq,right⟩
    · cases valid
  · cases fit

theorem ticket {p : Prior} {raw : ByteArray} {v : Data}
    (h : ProductWire.parse? p.profile raw = some v)
    (cap : p.packet.bundle.packet.size + p.packet.bundle.extension.size +
      p.packet.proof.size + raw.size < 100000) :
    ∃ t : Ticket, t.prior = p ∧ t.data = v ∧ t.data.bytes = raw := by
  obtain ⟨len,bytes,sz⟩ := parse h
  rw [sz] at cap
  let stepOf := fun m : Pair => Step.mk m.low m.high m.nonce
  let t : Ticket := ⟨p,v.nonce,v.steps.map stepOf,v.value,by rw [List.length_map,len],cap⟩
  have eq : t.data = v := by
    simp only [Ticket.data,t,List.map_map,show Step.wire ∘ stepOf = id from rfl,List.map_id]
  exact ⟨t,rfl,eq,by rw [eq,bytes]⟩

def cursor (c : ProductWire.Cursor) : Cursor := ⟨c.point.map model,c.value⟩

theorem draw_step (p : Prior) (α : E) (c : ProductWire.Cursor) (m : Step)
    (h : (cursor c).point.length ≤ 29) :
    QuadDraw.draw? (blake (addr (roundKey p α (cursor c) m h))) =
      ProductWire.draw? p.bytes false α c.value c.point m.wire := by
  rw [show blake (addr (roundKey p α (cursor c) m h)) =
    LinkDigest.concrete (tag.toUTF8,payload (roundKey p α (cursor c) m h).parts) from rfl,
    LinkDigest.concrete_eq]
  simp only [roundKey,KeyData.parts,cursor,List.map_map,
    show QuadField.equiv.symm ∘ model = id from rfl,List.map_id,List.length_map]
  rfl

theorem draw_seed (p : Ticket) :
    QuadDraw.draw? (blake (addr p.seed)) =
      ProductWire.draw? p.prior.bytes true 0 0 [] ⟨0,0,p.nonce⟩ := by
  rw [show blake (addr p.seed) = LinkDigest.concrete (tag.toUTF8,payload p.seed.parts) from rfl,
    LinkDigest.concrete_eq]
  rfl

theorem walk_blake (p : Prior) (α : E) (rs : List Step) (c : ProductWire.Cursor)
    (limit : c.point.length+rs.length ≤ 29) :
    (walk p α rs (cursor c)).run blake =
      (ProductWire.rounds p.bytes α (rs.map Step.wire) c).map cursor := by
  induction rs generalizing c with
  | nil => rfl
  | cons m ms ih =>
    have len : (cursor c).point.length ≤ 29 := by rw [cursor,List.length_map];omega
    rw [walk,dite_eq_left len,call,OracleComp.run_queryBind,draw_step,List.map_cons,ProductWire.rounds]
    cases read : ProductWire.draw? p.bytes false α c.value c.point m.wire with
    | none => rfl
    | some x =>
      let c' : ProductWire.Cursor := ⟨c.point ++ [x],QuadWire.update c.value m.low m.high x⟩
      have same : step (cursor c) m.low m.high x = cursor c' := by
        simp only [cursor,c',step,List.map_append,List.map_cons,List.map_nil]
      have ok : c'.point.length+ms.length ≤ 29 := by
        simp only [c',List.length_append,List.length_cons,List.length_nil]
        rw [List.length_cons] at limit
        omega
      dsimp only
      rw [same]
      exact ih c' ok

end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
