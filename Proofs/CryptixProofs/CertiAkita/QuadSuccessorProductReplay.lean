import CryptixProofs.CertiAkita.QuadSuccessorProductWire

/-!
# Concrete product replay

With the public target and weight from the proved affine form,
the reader uses exactly the physical challenges of the oracle
program. A replacement weight implementation must establish equality
to these functions. Public input hints alone cannot supply this proof.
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

def initial (i : Instance) (α : E) := QuadField.equiv.symm (i.target (model α))

def weight (i : Instance) (α : E) (pt : List E) :=
  QuadField.equiv.symm (i.publicEval (model α) (pt.map model))

attribute [local irreducible] ProductWire.draw? ProductWire.rounds Instance.target Instance.publicEval

theorem play_blake (p : Ticket) (t : Trial) :
    (play p t).run blake =
      (ProductWire.replay p.prior.bytes (initial t.problem) p.data).map
        (fun z => (z.1,cursor z.2)) := by
  rw [play,call,OracleComp.run_queryBind,draw_seed,ProductWire.replay,Ticket.data]
  dsimp only
  cases read : ProductWire.draw? p.prior.bytes true 0 0 [] ⟨0,0,p.nonce⟩ with
  | none => rfl
  | some α =>
    let c : ProductWire.Cursor := ⟨[],initial t.problem α⟩
    have start : beginAt (t.goal α) = cursor c := rfl
    have limit : c.point.length+p.rows.length ≤ 29 := by
      rw [p.count]
      exact (Nat.zero_add _).trans_le (width _).1
    simp only [Option.bind_eq_bind,Option.bind_some,OracleComp.run_bind,OracleComp.run_pure,
      start,walk_blake _ _ _ _ limit]
    cases ProductWire.rounds p.prior.bytes α (p.rows.map Step.wire) c <;> rfl

theorem terminal_eq (p : Ticket) (i : Instance) (α : E) (c : ProductWire.Cursor) :
    model (cursor c).value = i.publicEval (model α) (cursor c).point * model p.value ↔
      c.value = weight i α c.point * p.value := by
  have via (x y : E) (z : L) : model x = z * model y ↔ x = QuadField.equiv.symm z * y := by
    rw [← QuadField.equiv.apply_symm_apply z]
    change model x = model _ * model y ↔ _
    rw [← QuadField.model_mul,QuadField.model_injective.eq_iff]
    simp
  dsimp only [cursor,weight]
  exact via c.value p.value (i.publicEval (model α) (c.point.map model))

theorem concrete_iff (p : Ticket) (i : Instance) :
    Check p i blake ↔
      ∃ pt, ProductWire.endpoint? p.prior.bytes (initial i) (weight i) p.data = some (pt,p.value) := by
  unfold Check ProductWire.endpoint?
  simp only [play_blake]
  cases h : ProductWire.replay p.prior.bytes (initial i) p.data with
  | none => simp
  | some z =>
    obtain ⟨α,c⟩ := z
    simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,Option.some.injEq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_,_,⟨rfl,rfl⟩,endEq⟩
      have eq := (terminal_eq p i α c).mp endEq
      exact ⟨c.point,by rw [show p.data.value = p.value from rfl,guard,ite_eq_left eq];rfl⟩
    · rintro ⟨_,ok⟩
      obtain ⟨_,passed,_⟩ := Option.bind_eq_some_iff.mp ok
      refine ⟨α,cursor c,⟨rfl,rfl⟩,(terminal_eq ..).mpr ?_⟩
      unfold guard at passed
      split at passed
      · assumption
      · cases passed

end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
