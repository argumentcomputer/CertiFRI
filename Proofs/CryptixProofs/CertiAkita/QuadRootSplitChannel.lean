import CryptixProofs.CertiAkita.QuadPathSpace

/-!
# Root-only observations and the seven transcript families

The source observes the whole tag-code class of QRoot01. The
other addresses in that class are harmless because none of the
seven link callbacks consults the class. This is a separation of
inputs, independent of possible collisions of their outputs.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadRootSplit

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space)
open LinkCoin (tagCode)
open LinkPath (Hash)
open QuadPath (channel parent drawPlace sessionPlace)


def roots (H : Hash) : Hash := fun z =>
  if tagCode z = 275 then H z else Digest64.zero

def merge (F G : Hash) : Hash := fun z =>
  if tagCode z = 275 then G z else F z

theorem root_tag {z : Space} (h : z.personal = "IX.Akita.QRoot01".toUTF8) :
    tagCode z = 275 := by
  rw [tagCode,h]
  decide +kernel

theorem roots_at (H : Hash) {z : Space} (h : z.personal = "IX.Akita.QRoot01".toUTF8) :
    roots H z = H z := by
  rw [roots,ite_eq_left (root_tag h)]

theorem roots_merge (F G : Hash) : roots (merge F G) = roots G := by
  funext z
  by_cases live : tagCode z = 275 <;> simp [roots,merge,live]

theorem merge_parent (F G : Hash) (k : QuadPath.Key) :
    merge F G (parent k) = F (parent k) := by
  have away : tagCode (parent k) ≠ 275 := by
    rw [QuadPath.parent_code]
    cases k <;> simp [QuadPath.marker]
  rw [merge,ite_eq_right away]

theorem merge_draw (F G : Hash) (d : Digest64) (i : ℕ) :
    merge F G (drawPlace d i) = F (drawPlace d i) := by
  rw [merge,QuadPath.draw_code,ite_eq_right (by decide : (250 : ℕ) ≠ 275)]

theorem merge_session (F G : Hash) (r d : P3.Digest64) :
    merge F G (sessionPlace r d) = F (sessionPlace r d) := by
  rw [merge,QuadPath.session_code,ite_eq_right (by decide : (270 : ℕ) ≠ 275)]

theorem merge_sign (F G : Hash) (d : Digest64) (i : Fin 262144) :
    merge F G (LinkCoin.signPlace d i) = F (LinkCoin.signPlace d i) := by
  rw [merge,LinkCoin.sign_code,ite_eq_right (by decide : (271 : ℕ) ≠ 275)]

theorem merge_gold (F G : Hash) (d : Digest64) (i : Fin 80) :
    merge F G (LinkCoin.goldPlace d i) = F (LinkCoin.goldPlace d i) := by
  rw [merge,LinkCoin.gold_code,ite_eq_right (by decide : (253 : ℕ) ≠ 275)]

theorem channel_merge (F G : Hash) : channel (merge F G) = channel F := by
  have gold : LinkCoin.goldStream.view (merge F G) = LinkCoin.goldStream.view F :=
    funext fun d => funext fun i => merge_gold F G d i
  rw [channel,channel,QuadWire.Channel.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · funext ctx root air nonce
    simp only [QuadPath.seedFrom,merge_parent]
  · simp only [LinkCoin.fields,gold]
  · funext seed side idx
    simp only [QuadPath.signFrom,merge_sign]
  · funext seed body
    simp only [QuadPath.bindFrom,merge_parent]
  · funext d i bytes
    simp only [QuadPath.stepFrom,merge_parent]
  · exact funext fun d => funext fun i => merge_draw F G _ _
  · simp only [merge_session]

end Cryptix.CertiAkita.QuadRootSplit
