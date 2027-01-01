import CryptixProofs.CertiAkita.QuadLane

/-!
# The verifier's view outside the lane domain

Replacing all answers in the QLane01 tag-code class by zeros
preserves the seven link callbacks, the root callback and every
QFold01 call. The mask also zeroes other personalizations with
the same tag code as QLane01.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadLane

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space blake payload put put_inj put_size toDigest)
open LinkPath (Hash)
open Fp128 (le le_size)
open QuadShell (Challenge)
open QuadRoot (Profile)


open LinkCoin (tagCode)

def rest (H : Hash) : Hash := fun z =>
  if tagCode z = 249 then Digest64.zero else H z

theorem rest_lane (H : Hash) (d : P3.Digest64) (i : Fin 2048) :
    rest H (addr d i) = Digest64.zero := by
  rw [rest,ite_eq_left (lane_code d i)]

theorem fold_rest (H : Hash) {z : Space} (tagged : z.personal = foldTag.toUTF8) :
    rest H z = H z := by
  rw [rest,fold_code tagged,ite_eq_right (by decide : (251 : ℕ) ≠ 249)]

theorem rest_existing (H : Hash) {z : Space} (inUse : Existing z) : rest H z = H z := by
  unfold Existing at inUse
  rw [rest,ite_eq_right (by omega : tagCode z ≠ 249)]

theorem root_rest (H : Hash) : QuadRoot.oracle (rest H) = QuadRoot.oracle H := by
  funext k
  exact congrArg Cryptix.CertiBlake2b.P3Bridge.toP3Digest (rest_existing H (existing_root k))

theorem rest_parent (H : Hash) (k : QuadPath.Key) :
    rest H (QuadPath.parent k) = H (QuadPath.parent k) :=
  rest_existing H (existing_parent k)

theorem rest_sign (H : Hash) (d : Digest64) (i : Fin 262144) :
    rest H (LinkCoin.signPlace d i) = H (LinkCoin.signPlace d i) :=
  rest_existing H (existing_sign d i)

theorem rest_draw (H : Hash) (d : Digest64) (i : ℕ) :
    rest H (QuadPath.drawPlace d i) = H (QuadPath.drawPlace d i) :=
  rest_existing H (existing_draw d i)

theorem rest_session (H : Hash) (r d : P3.Digest64) :
    rest H (QuadPath.sessionPlace r d) = H (QuadPath.sessionPlace r d) :=
  rest_existing H (existing_session r d)

theorem channel_rest (H : Hash) : QuadPath.channel (rest H) = QuadPath.channel H := by
  have gold : LinkCoin.goldStream.view (rest H) = LinkCoin.goldStream.view H :=
    funext fun d => funext fun i => rest_existing H (existing_gold d i)
  rw [QuadPath.channel,QuadPath.channel,QuadWire.Channel.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · funext ctx root air nonce
    simp only [QuadPath.seedFrom,rest_parent]
  · simp only [LinkCoin.fields,gold]
  · funext seed side idx
    simp only [QuadPath.signFrom,rest_sign]
  · funext seed body
    simp only [QuadPath.bindFrom,rest_parent]
  · funext d i bytes
    simp only [QuadPath.stepFrom,rest_parent]
  · exact funext fun d => funext fun i => rest_draw H _ _
  · simp only [rest_session]

end Cryptix.CertiAkita.QuadLane
