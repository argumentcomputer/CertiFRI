import CryptixProofs.CertiAkita.QuadSuccessorSumStages

/-!
# The work domain and the original verifier

The new sum-check addresses have code 283. The verifier producing
the earlier request makes no such calls, including its first-fold
challenge and the 26 or 27 probes. The register is fixed outside
both the range draws and the sum-check draws.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum

open QuadField (F K L E scalar model)
open QuadRoot (Profile Row Packet)
open Nibble (Table value)
open QuadCube (basis cube)
open Polynomial (C X)
open scoped Classical

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp FractionLE)
open LinkDigest (Space blake payload put put_size put_inj)
open LinkPath (Hash)
open Qrom (Prover probability xor)
open Fp128 (le le_size)

open QuadLane (Existing existing_root existing_parent existing_sign existing_gold
  existing_draw existing_session)

def hide (H : Hash) : Hash := fun z =>
  if LinkCoin.tagCode z = 283 then Digest64.zero else H z

def join (H G : Hash) : Hash := fun z =>
  if LinkCoin.tagCode z = 283 then H z else G z

theorem fixed_view (H G : Hash) : hide (outside (join H G)) = hide (outside G) := by
  funext z
  by_cases hit : LinkCoin.tagCode z = 283
  · simp [hide,hit]
  · simp [hide,outside,join,hit]

theorem active (H G : Hash) : oracle (join H G) = oracle H := by
  funext q
  by_cases live : q.live
  · simp only [oracle,dite_eq_left live,join,ite_eq_left (addr_code q live)]
  · simp [oracle,live]

theorem older (H G : Hash) {z : Space} (used : Existing z) : join H G z = G z := by
  unfold Existing at used
  rw [join,ite_eq_right (by omega : LinkCoin.tagCode z ≠ 283)]

theorem channel_join (H G : Hash) : QuadPath.channel (join H G) = QuadPath.channel G := by
  have gold : LinkCoin.goldStream.view (join H G) = LinkCoin.goldStream.view G :=
    funext fun d => funext fun i => older H G (existing_gold d i)
  have signs (d : Digest64) (i : Fin 262144) :
      join H G (LinkCoin.signPlace d i) = G (LinkCoin.signPlace d i) :=
    older H G (existing_sign d i)
  have parent (k : QuadPath.Key) : join H G (QuadPath.parent k) = G (QuadPath.parent k) :=
    older H G (existing_parent k)
  rw [QuadPath.channel,QuadPath.channel,QuadWire.Channel.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · funext ctx root air nonce
    simp only [QuadPath.seedFrom,parent]
  · simp only [LinkCoin.fields,gold]
  · funext seed side idx
    simp only [QuadPath.signFrom,signs]
  · funext seed body
    simp only [QuadPath.bindFrom,parent]
  · funext d i bytes
    simp only [QuadPath.stepFrom,parent]
  · exact funext fun d => funext fun i => older H G (existing_draw (LinkDigest.toDigest d) i)
  · exact funext fun d => funext fun i =>
      congrArg Cryptix.CertiBlake2b.P3Bridge.toP3Digest (older H G (existing_session d i))

theorem prior (H G : Hash) (b : Bundle) (x : WideAir.Public) :
    b.run x (join H G) = b.run x G := by
  have root : QuadRoot.oracle (join H G) = QuadRoot.oracle G :=
    funext fun k => congrArg Cryptix.CertiBlake2b.P3Bridge.toP3Digest (older H G (existing_root k))
  have fold : QuadFold.oracle (join H G) = QuadFold.oracle G := by
    funext s
    unfold QuadFold.oracle
    split
    · next live =>
      have eq := QuadLane.fold_code (z:=QuadFold.address s live) rfl
      rw [join,ite_eq_right (by omega : LinkCoin.tagCode (QuadFold.address s live) ≠ 283)]
    · rfl
  have range : Radix16.oracle (join H G) = Radix16.oracle G := by
    funext h xs
    have eq : LinkCoin.tagCode (label h xs) = 274 := by
      unfold label
      split <;> exact address_code ..
    rw [Radix16.oracle,join,ite_eq_right (by omega : LinkCoin.tagCode (label h xs) ≠ 283)]
    rfl
  rw [Bundle.run,Bundle.run,request,request,range,root,fold,channel_join]

end Cryptix.CertiAkita.QuadSuccessor.Radix16.RangeSum
