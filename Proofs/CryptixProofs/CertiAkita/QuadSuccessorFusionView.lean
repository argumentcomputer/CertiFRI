import CryptixProofs.CertiAkita.QuadSuccessorFusionBound

/-!
# The earlier transcript is outside the product domain

The fusion query code is 257. Replacing that entire address class
does not change the root, link, lanes, range probes, sum-checks or
any of the fold equations. The same public setup is used throughout.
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

open QuadLane (Existing existing_root existing_parent existing_sign existing_gold
  existing_draw existing_session)

theorem older (H : Hash) {z : Space} (used : Existing z) : priorView H z = H z := by
  unfold Existing at used
  rw [priorView,ite_eq_right (by omega : LinkCoin.tagCode z ≠ 257)]

theorem channel (H : Hash) : QuadPath.channel (priorView H) = QuadPath.channel H := by
  have gold : LinkCoin.goldStream.view (priorView H) = LinkCoin.goldStream.view H :=
    funext fun d => funext fun i => older H (existing_gold d i)
  have signs (d : Digest64) (i : Fin 262144) :
      priorView H (LinkCoin.signPlace d i) = H (LinkCoin.signPlace d i) :=
    older H (existing_sign d i)
  have parent (k : QuadPath.Key) : priorView H (QuadPath.parent k) = H (QuadPath.parent k) :=
    older H (existing_parent k)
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
  · exact funext fun d => funext fun i => older H (existing_draw (LinkDigest.toDigest d) i)
  · exact funext fun d => funext fun i =>
      congrArg Cryptix.CertiBlake2b.P3Bridge.toP3Digest (older H (existing_session d i))

theorem stable (H : Hash) (b : Bundle) (x : WideAir.Public) :
    b.run x (priorView H) = b.run x H := by
  have root : QuadRoot.oracle (priorView H) = QuadRoot.oracle H :=
    funext fun k => congrArg Cryptix.CertiBlake2b.P3Bridge.toP3Digest (older H (existing_root k))
  have fold : QuadFold.oracle (priorView H) = QuadFold.oracle H := by
    funext s
    unfold QuadFold.oracle
    split
    · next live =>
      have eq := QuadLane.fold_code (z:=QuadFold.address s live) rfl
      rw [priorView,ite_eq_right (by omega : LinkCoin.tagCode (QuadFold.address s live) ≠ 257)]
    · rfl
  have range : Radix16.oracle (priorView H) = Radix16.oracle H := by
    funext h xs
    have eq : LinkCoin.tagCode (label h xs) = 274 := by
      unfold label
      split <;> exact address_code ..
    rw [Radix16.oracle,priorView,ite_eq_right (by omega : LinkCoin.tagCode (label h xs) ≠ 257)]
    rfl
  rw [Bundle.run,Bundle.run,request,request,range,root,fold,channel]

theorem sum_stable (H : Hash) : RangeSum.oracle (priorView H) = RangeSum.oracle H := by
  funext q
  by_cases h : q.live
  · rw [RangeSum.oracle,RangeSum.oracle,dite_eq_left h,dite_eq_left h,priorView,
      RangeSum.addr_code q h,ite_eq_right (by decide : (283:ℕ) ≠ 257)]
  · simp [RangeSum.oracle,h]

theorem lanes_stable (H : Hash) (out : Issue) (a : Profile) :
    QuadFold.lanes (priorView H) out a = QuadFold.lanes H out a := by
  have eq : QuadFold.answers (priorView H) out a = QuadFold.answers H out a := by
    funext i
    rw [QuadFold.answers,QuadFold.answers,priorView,QuadLane.lane_code,
      ite_eq_right (by decide : (249:ℕ) ≠ 257)]
  rw [QuadFold.lanes,QuadFold.lanes,eq]

theorem restore {s : Array F} {k : Key} {out : Issue} {H : Hash} {x : Witness k.profile}
    (h : Equations s k out (priorView H) x) : Equations s k out H x := by
  refine ⟨h.source,h.opening,h.direct,?_,?_⟩
  · have ok := h.image
    rw [lanes_stable] at ok
    exact ok
  · have ok := h.folded
    rw [lanes_stable] at ok
    exact ok

theorem masked (H : Hash) :
    RangeSum.hide (outside (priorView H)) = priorView (RangeSum.hide (outside H)) := by
  funext z
  by_cases h : LinkCoin.tagCode z = 257
  · simp [priorView,outside,RangeSum.hide,h]
  · simp [priorView,outside,RangeSum.hide,h]

end Cryptix.CertiAkita.QuadSuccessor.Radix16.Fusion
