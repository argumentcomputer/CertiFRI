import Cryptix.CertiAkita.FoldRows

/-!
# Four scalar checks per row on a common table

An incorrect high coefficient in a quotient survives the check at zero.
Other controls change digits without changing their decoded values.
-/

namespace CryptixTest.CertiAkita.FoldRows

open Cryptix.CertiAkita Cryptix.CertiAkita.FoldExtract
open Cryptix.CertiAkita.FoldRows (Checked Canonical honest read paths)

private abbrev p : Params 13 := ⟨fun i => Fin.ofNat 13 (i*i+2*i+3), 1, 2, 4, 6⟩
private def f (i : Nat) := Fin.ofNat 13 (i+1)
private def r : Point 13 := ⟨2,3,[4]⟩
private def st : Statement 13 := ⟨⟨0,2⟩,⟨0,3⟩,r,12,4⟩

private def cs (k : Fin (p.count + 1)) (i : Fin p.count) : Sign :=
  let s := if i.val = 0 then Sign.one else Sign.x
  if i.val < k.val then s.flip else s

private theorem chain : ∀ i : Fin p.count, cs i.succ = change p (cs i.castSucc) i := by
  intro i
  funext j
  revert i j
  decide

private theorem reachable :
    WeakOpening p (statement p f r 4) (pathsOf p f r)
      (extract p 7 cs (fun k => FoldRows.response p (honest p f r (cs k)))) := by
  exact FoldRows.extract_rows p _ _ 7 9 (by decide) (by decide) _ _ chain
    (fun k => FoldRows.honest_paths p f r (cs k) (by decide))
    (fun k => FoldRows.honest_checked p f r 4 (cs k) (by decide) (by decide) rfl (by decide))

private def check : Bool :=
  let c := cs 0
  let cells := Vector.ofFn (honest p f r c)
  let w : FoldRows.Table p := cells.get
  -- Each base-four value occupies four coordinates. The first quotient
  -- follows four response values, two partials and two inner images.
  let badQ : FoldRows.Table p := fun i => if i.val = 33 then w i + 1 else w i
  let badT : FoldRows.Table p := fun i =>
    if i.val = 24 then w i + 4 else if i.val = 26 then w i - 1 else w i
  -- Twelve base-four values precede the first negative-binary segment.
  let badF : FoldRows.Table p := fun i =>
    if i.val = 48 then w i + 2 else if i.val = 50 then w i - 1 else w i
  decide (Checked p st c w) &&
    decide (Canonical p badQ) &&
    p.row r (coeff p c) 0 0 (read p badQ) == 0 &&
    p.row r (coeff p c) 1 0 (read p badQ) != 0 &&
    !decide (Checked p st c badQ) &&
    (paths p badT).t ⟨0,by decide⟩ == (paths p w).t ⟨0,by decide⟩ &&
    !decide (Canonical p badT) &&
    p.readBits (read p badF) 4 == p.readBits (read p w) 4 &&
    !decide (Canonical p badF) &&
    !decide (Checked p {st with v := 11} c w) &&
    !decide (Checked p st (cs 1) w)

#guard check

end CryptixTest.CertiAkita.FoldRows
