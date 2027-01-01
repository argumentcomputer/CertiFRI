import CryptixProofs.CertiAkita.QuadLaneAddress
import CryptixProofs.CertiAkita.QuadPathSpaceSeparate
import CryptixProofs.CertiAkita.QuadRootSplitChannel

/-!
# Domain separation of QFold01 and QLane01

The discriminator is sufficient to rule out both new domains at
every actual input of the root, seed, binding, step, draw, session,
Goldilocks and sign families. It need not classify arbitrary tags.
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


open LinkCoin (code tagCode goldPlace signPlace)

theorem lane_code (d : P3.Digest64) (i : Fin 2048) : tagCode (addr d i) = 249 := by
  rw [tagCode,addr_tag]
  decide +kernel

theorem fold_code {z : Space} (tagged : z.personal = foldTag.toUTF8) : tagCode z = 251 := by
  rw [tagCode,tagged]
  decide +kernel

theorem lane_ne_fold (d : P3.Digest64) (i : Fin 2048) {z : Space}
    (tagged : z.personal = foldTag.toUTF8) : addr d i ≠ z := by
  intro same
  have code := lane_code d i
  rw [same,fold_code tagged] at code
  contradiction

def Existing (z : Space) : Prop :=
  tagCode z = 275 ∨ tagCode z = 267 ∨ tagCode z = 243 ∨ tagCode z = 282 ∨
    tagCode z = 250 ∨ tagCode z = 270 ∨ tagCode z = 253 ∨ tagCode z = 271

theorem existing_root (k : QuadRoot.Key) : Existing (QuadRoot.address k) :=
  .inl (QuadRootSplit.root_tag (QuadRoot.root_tag k))

theorem existing_parent (a : QuadPath.Key) : Existing (QuadPath.parent a) := by
  rw [Existing,QuadPath.parent_code]
  cases a <;> simp [QuadPath.marker]

theorem existing_draw (d : Digest64) (i : ℕ) : Existing (QuadPath.drawPlace d i) := by
  rw [Existing,QuadPath.draw_code]
  omega

theorem existing_session (r d : P3.Digest64) : Existing (QuadPath.sessionPlace r d) := by
  rw [Existing,QuadPath.session_code]
  omega

theorem existing_gold (d : Digest64) (i : Fin 80) : Existing (goldPlace d i) := by
  rw [Existing,LinkCoin.gold_code]
  omega

theorem existing_sign (d : Digest64) (i : Fin 262144) : Existing (signPlace d i) := by
  rw [Existing,LinkCoin.sign_code]
  omega

theorem existing_place (x : QuadPath.Addr) : Existing (QuadPath.place x) := by
  rcases x with a|⟨⟨⟨⟩,d⟩,_⟩
  · exact existing_parent a
  · exact existing_draw d 3

theorem existing_post (x : QuadPath.PostAddr) : Existing (QuadPath.postPlace x) := by
  rcases x with a|⟨⟨⟨⟩,d⟩,i⟩
  · exact existing_parent a
  · exact existing_draw d i.val

theorem lane_fresh (d : P3.Digest64) (i : Fin 2048) : ¬ Existing (addr d i) := by
  rw [Existing,lane_code]
  omega

theorem fold_fresh {z : Space} (tagged : z.personal = foldTag.toUTF8) : ¬ Existing z := by
  rw [Existing,fold_code tagged]
  omega

theorem off_lanes {z : Space} (current : Existing z) : z ∉ Set.range embed := by
  rintro ⟨⟨d,i⟩,rfl⟩
  exact lane_fresh d i current

theorem off_fold {x z : Space} (current : Existing x) (tagged : z.personal = foldTag.toUTF8) :
    x ≠ z := fun same => fold_fresh tagged (same ▸ current)

end Cryptix.CertiAkita.QuadLane
