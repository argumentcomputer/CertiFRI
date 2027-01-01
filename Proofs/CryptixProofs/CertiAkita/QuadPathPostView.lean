import CryptixProofs.CertiAkita.QuadPathData
import CryptixProofs.CertiAkita.LinkMaskAmbient

/-!
# Active and complementary rows of the p275 post-report test

The active input domain contains the parents and only the three
post-report draw coordinates. Goldilocks mixing, all signs, the
opening session and the per-round draw therefore agree with the
complementary function even when the active table is replaced.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadPath

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space Seed toDigest blake payload put put_size put_inj)
open LinkPath (Hash)
open Fp128 (le le_size)


open Qrom.Restriction (Extra splice splice_off splice_on)
open LinkCoin (fill goldStream signStream)

abbrev PostSide := Extra postPlace → Digest64
abbrev PostOracle := Qrom.Chain.Oracle Key 2

def postPrior (H : Hash) : PostSide := fun z => H z.1

def postView (H : Hash) (d : Digest64) : Qrom.Chain.Row 2 :=
  fun i => H (drawPlace d i.val)

def d0 (H : Hash) (p : Input) := seedHash p (H ∘ place)
def d1 (H : Hash) (p : Input) := state p (H ∘ place) 0
def boundKey (H : Hash) (p : Input) : Bind := ⟨d0 H p,p.reports,p.size⟩

theorem d0_parent (H : Hash) (p : Input) : d0 H p = H (parent (.start p.seed)) := rfl

theorem d1_parent (H : Hash) (p : Input) : d1 H p = H (parent (.bind (boundKey H p))) := rfl

theorem post_prior_splice (F : PostOracle) (G : PostSide) :
    postPrior (splice postPlace F G) = G :=
  funext fun z => splice_off postPlace F G z.1 z.2

theorem post_view_splice (F : PostOracle) (G : PostSide) (d : Digest64) :
    postView (splice postPlace F G) d = fun i => F (.inr (((),d),i)) :=
  funext fun i => splice_on postPlace F G (.inr (((),d),i))

theorem post_parent_splice (F : PostOracle) (G : PostSide) (a : Key) :
    splice postPlace F G (parent a) = F (.inl a) :=
  splice_on postPlace F G (.inl a)

theorem channel_post (H : Hash) (d : P3.Digest64) (i : Fin 3) :
    (channel H).draw d i.val = postView H (toDigest d) i := rfl

theorem channel_post_row (H : Hash) (d : P3.Digest64) :
    (fun i : Fin 3 => (channel H).draw d i.val) = postView H (toDigest d) := rfl

theorem post_gold_view (H : Hash) :
    goldStream.view (fill postPlace (postPrior H)) = goldStream.view H :=
  LinkCoin.view_fixed postPlace H goldStream gold_off_post

theorem post_sign_view (H : Hash) :
    signStream.view (fill postPlace (postPrior H)) = signStream.view H :=
  LinkCoin.view_fixed postPlace H signStream sign_off_post

theorem post_gold_fixed (H : Hash) :
    (channel (fill postPlace (postPrior H))).gold = (channel H).gold := by
  simp only [channel_gold,LinkCoin.fields,post_gold_view]

theorem post_sign_fixed (H : Hash) :
    (channel (fill postPlace (postPrior H))).signs = (channel H).signs := by
  change signFrom (fill postPlace (postPrior H)) = signFrom H
  funext seed side i
  unfold signFrom
  split
  · apply congrArg LinkCoin.signBuffer
    funext b
    exact splice_off postPlace (fun _ => Digest64.zero) (postPrior H) _ (sign_off_post _ _)
  · rfl

theorem post_session_fixed (H : Hash) :
    (channel (fill postPlace (postPrior H))).session = (channel H).session := by
  funext r d
  rw [channel_session,channel_session]
  exact congrArg Cryptix.CertiBlake2b.P3Bridge.toP3Digest
    (splice_off postPlace (fun _ => Digest64.zero) (postPrior H) _ (session_off_post r d))

theorem post_draw_fixed (H : Hash) (d : P3.Digest64) :
    (channel (fill postPlace (postPrior H))).draw d 3 = (channel H).draw d 3 :=
  splice_off postPlace (fun _ => Digest64.zero) (postPrior H) _ (draw_off_post (toDigest d))

end Cryptix.CertiAkita.QuadPath
