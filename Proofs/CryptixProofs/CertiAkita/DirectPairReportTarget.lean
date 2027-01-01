import CryptixProofs.CertiAkita.DirectPairReportShape
import CryptixProofs.CertiAkita.DirectProductSamples

/-!
# Common computational target for signed and digit pairs

Both signed comparisons preserve the setup receipt. For digit
readouts the same shape theorem handles either edge and retains
the trial's actual coefficient radius. These deterministic
implications do not postulate a method for sampling the pairs.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F K L)
open Reduction (Header)
open DigitCheck (shape Ranged)
open Cryptix.CertiBlake2b (Digest64 hashWithPersonal)
open QuadProduct (encodeRow encodeRow_size)
open QuadSuccessor (Columns RowConflict)
open Fold

open DigitCheck (Edge Shape)
open ExtractRegistry (blocks positions Trial World)

theorem initial_hash_target {x : Input} {h k : Header} (hit : initialHash x h k) : HashTarget := by
  rcases hit with fold|root
  · exact ⟨foldTag,sourceMessage h,sourceMessage k,.inl rfl,fold⟩
  · exact ⟨rootTag,rootMessage x h.cm,rootMessage x k.cm,.inr (.inl rfl),root⟩

theorem child_hash_target {h k : Second.Header} (hit : childHash h k) : HashTarget :=
  ⟨"IX.Akita.PFold02".toUTF8,childMessage h,childMessage k,.inr (.inr rfl),hit⟩

theorem profile_pin {a : Profile} {s : Array F}
    (setup : QuadSetup.derive? a.capacity = some s) :
    QuadSetup.Receipt (setupSize (shape .first a).wide) s := by
  rw [shape_size]
  exact QuadSetup.derive_receipt setup

theorem initial_target {x : Input} {s cells u cells' u' : Array F} {h k : Header}
    (bad : initialBad x s h k cells u cells' u') : Target s 8 := by
  have pin := profile_pin (a:=x.profile) bad.1
  have w : width (shape .first x.profile).wide = x.profile.width := by cases x.profile <;> rfl
  rcases initial_report bad with hash|⟨b,block⟩|previous|opening
  · exact .inl (initial_hash_target hash)
  · exact .inr (score_row pin (by rw [← w]; exact .source) block)
  · exact .inr (score_path pin (by rw [← w]; exact .image) previous)
  · exact .inr (score_path pin (by rw [← w]; exact .opening) opening)

theorem child_target {x : Input} {s u v u' v' : Array F} {h k : Second.Header}
    (bad : childBad x s h k u v u' v') : Target s 8 := by
  have pin := profile_pin (a:=x.profile) bad.1
  have half : Second.blocks x.profile / 2 = blocks (shape .second x.profile) := by
    cases x.profile <;> rfl
  rcases child_report bad with hash|⟨b,block⟩|previous|opening
  · exact .inl (child_hash_target hash)
  · exact .inr (score_row pin (.digit .first) block)
  · exact .inr (score_path pin (.narrow .first) previous)
  · exact .inr (score_path pin (by rw [half]; exact .narrow .second) opening)

theorem digit_target (t : Shape) (s u v : Array F) {radius : ℕ}
    (pin : QuadSetup.Receipt (setupSize t.wide) s)
    (hit : ExtractRegistry.Conflict t s radius u v) : RowTarget s radius := by
  rcases hit with ⟨b,block⟩|path
  · have ok := ShapeOK.digit (wide:=t.wide) (radius:=radius) t.edge
    exact score_row pin ok ⟨QuadCompress.matrix_read (ok.room.trans_eq pin.size.symm),block⟩
  · have ok := ShapeOK.narrow (wide:=t.wide) (radius:=radius) t.edge
    have bits := (ShapeOK.firstBits (wide:=t.wide) (radius:=radius)).room
    exact score_path pin ok (shared_paths (ok.room.trans_eq pin.size.symm)
      (bits.trans_eq pin.size.symm) path)

theorem profile_target (e : Edge) {x : Input} {s u v : Array F}
    (setup : QuadSetup.derive? x.profile.capacity = some s)
    (hit : ExtractRegistry.Conflict (shape e x.profile) s 8 u v) : Target s 8 :=
  .inr (digit_target (shape e x.profile) s u v (profile_pin (a:=x.profile) setup) hit)

theorem disputed_target {W : Type} [Fintype W] (T : Trial W) (e : Edge) (ω τ : World W)
    (hit : Readout.disputed T e ω τ) : RowTarget T.setup T.radius :=
  digit_target ⟨e,T.wide⟩ T.setup (T.read e τ) (T.read e ω) T.pinned hit.2.2

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
