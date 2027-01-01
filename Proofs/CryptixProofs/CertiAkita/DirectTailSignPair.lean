import CryptixProofs.CertiAkita.DirectTailSignSelect
import CryptixProofs.CertiAkita.DirectTailSignProgramsCost

/-!
# Processing a pair of inconsistent partial tables

After refreshing PLane03, both prefix readers and both PFold03
answers still agree with their evaluations on the primary table.
Thus the two-run program only needs one oracle port for classical
processing. A changed PFold03 input must give a physical digest
collision. An unchanged one leaves the common commitment and H
paths subject to the explicit row checks.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open Cryptix.CertiBlake2b (Digest64)
open QuadField (E F K L model)
open LinkDigest (Space blake)
open TraceLine (Hash Claim)
open SignedMask (Problem)
open DigitCheck (shape)
open Qrom (Prover probability xor)
open ExtractRegistry (World Basis Samples Trial born mass marginal born_nonneg)
open Replay (Route Before Done Explained)
open Rows (pathF pathH decodedE decodedT)
open scoped Classical
open Product.Physical
open ExtractMeter (Strategy)
open Meter (Cost)

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (v u : W → Array F)

open OracleSplit (join)

theorem physical_digest {h k : Header} {H : Hash} {a : Profile}
    (one : header? a h.prev h.bytes = some h) (two : header? a k.prev k.bytes = some k)
    (ne : seedMessage h ≠ seedMessage k) (eq : seedFrom H h = seedFrom H k) :
    sameDigest H (some (.digest seedTag (seedMessage h) (seedMessage k))) := by
  have l := parsed_seed_room one
  have t := parsed_seed_room two
  rw [seedFrom_live H h l,seedFrom_live H k t] at eq
  exact ⟨seedAddress h l,seedAddress k t,rfl,rfl,ne,eq,rfl⟩

theorem paired_result (pin : QuadSetup.Receipt x.profile.capacity s)
    {H J : Hash} {w t : W} {h k : Header}
    (left : entry r x s v u w H h) (right : entry r x s v u t (join region J H) k)
    (keys : seedFrom H h = seedFrom (join region J H) k)
    (diff : problem h (v w) (u w) ≠ problem k (v t) (u t)) :
    combined x.profile s (Pair.joint H J) ((two r x s v u w t).run (Pair.joint H J)) := by
  have lookup := (pick_equiv r t (fresh_table H J)).symm.trans right.1
  have primary : Pair.original (Pair.joint H J) = H := rfl
  have first : r.pick (Pair.original (Pair.joint H J)) w = some ⟨h,r.proof w⟩ := left.1
  have second : r.pick (Pair.original (Pair.joint H J)) t = some ⟨k,r.proof t⟩ := lookup
  rw [two_run r x s v u first second]
  split
  · next ne =>
    right
    rw [twoDigest,primary]
    exact physical_digest left.2.canonical right.2.canonical ne
      (keys.trans (seed_primary k (fresh_table H J)))
  · next eq =>
    left
    exact found pin (paired_rows pin left.2 right.2 (not_not.mp eq) diff)

theorem paired_win (pin : QuadSetup.Receipt x.profile.capacity s)
    (a : World W) (J : Hash) (i : Basis W) :
    let b : World W := (join region J a.1,i)
    let S := select r x s v u
    S.key b = S.key a → S.D a b →
      combined x.profile s (Pair.joint a.1 J)
        ((two r x s v u a.2.2.2 i.2.2).run (Pair.joint a.1 J)) := by
  intro b S same hit
  obtain ⟨⟨h,l⟩,⟨k,t⟩,diff⟩ := hit
  have lkey : (S.key a).2 = seedFrom a.1 h := parsed_seed r l.1
  have tkey : (S.key b).2 = seedFrom b.1 k := parsed_seed r t.1
  have left : S.read a = problem h (v a.2.2.2) (u a.2.2.2) := parsed_problem r v u l.1
  have right : S.read b = problem k (v b.2.2.2) (u b.2.2.2) := parsed_problem r v u t.1
  rw [left,right] at diff
  exact paired_result r x s v u pin l t
    (lkey.symm.trans ((congrArg Prod.snd same.symm).trans tkey)) diff

variable [Fintype W] (C : Strategy W)

theorem fresh_le (pin : QuadSetup.Receipt x.profile.capacity s) :
    (select r x s v u).fresh C.prover C.calls ≤
      Pair.pairRun router C (fun w t G => combined x.profile s G ((two r x s v u w t).run G)) := by
  apply Pair.covered
  · intro a
    simp only [Selection.samples]
    split <;> first | exact le_rfl | exact born_nonneg ..
  · exact paired_win r x s v u pin

end Cryptix.CertiAkita.Direct.Tail.Sign
