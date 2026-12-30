import Cryptix.CertiAkita.FoldExtract

/-!
# Two sign flips at distinct coordinates in the reference ring

The numerical branches and paths below were computed separately using
signed integer coefficient pairs. The setup row is (3+6X, 11+5X, 1-X, X-1).
The three branches follow (1,X), (-1,X), (-1,-X).
-/

namespace CryptixTest.CertiAkita.FoldExtract

open Cryptix.CertiAkita Cryptix.CertiAkita.FoldExtract

private abbrev p : Params 13 := ⟨fun i => Fin.ofNat 13 (i*i+2*i+3), 1, 2, 4, 6⟩
private def f (i : Nat) := Fin.ofNat 13 (i+1)
private def r : Point 13 := ⟨2,3,[4]⟩
private def st : Statement 13 := ⟨⟨0,2⟩,⟨0,3⟩,r,12,4⟩
private def paths : Paths p :=
  ⟨(#v[⟨7,12⟩, ⟨4,6⟩] : Vector (R 13) 2).get,
   (#v[⟨7,8⟩, ⟨11,12⟩] : Vector (R 13) 2).get⟩

private def cs (k : Fin (p.count + 1)) (i : Fin p.count) : Sign :=
  let s := if i.val = 0 then Sign.one else Sign.x
  if i.val < k.val then s.flip else s

private def zs (k : Fin (p.count + 1)) : Response p :=
  let rows : Vector (Vector (R 13) 4) 3 :=
    #v[#v[⟨0,12⟩, ⟨2,2⟩, ⟨0,11⟩, ⟨2,0⟩],
       #v[⟨11,3⟩, ⟨2,0⟩, ⟨2,11⟩, ⟨0,11⟩],
       #v[⟨0,1⟩, ⟨11,11⟩, ⟨0,2⟩, ⟨11,0⟩]]
  (rows.get k).get

private theorem chain : ∀ i : Fin p.count, cs i.succ = change p (cs i.castSucc) i := by
  intro i
  funext j
  revert i j
  decide

private theorem honest (k : Fin (p.count+1)) :
    Branch p (statement p f r 4) (pathsOf p f r) (cs k) (response p f (cs k)) :=
  honest_branch p f r _ _ (by decide) (by decide) rfl (by decide)

private theorem reachable :
    WeakOpening p (statement p f r 4) (pathsOf p f r)
      (extract p 7 cs (fun k => response p f (cs k))) :=
  extract_correct p _ _ _ (by decide) _ _ chain honest

private def check : Bool :=
  let out := extract p 7 cs zs
  let changed := fun j : Fin p.width => if j.val = 0 then (zs 1 j) + ⟨1,0⟩ else zs 1 j
  let other := { paths with t := fun i => paths.t i + ⟨1,0⟩ }
  decide (∀ k, Branch p st paths (cs k) (zs k)) &&
    decide (∀ i j, out.source i j = Source.block p.n f i.val j.val) &&
    decide (∀ k j, response p f (cs k) j = zs k j) &&
    (List.range 8).all (fun i => out.table i == f i) &&
    Params.value out.table r == st.v &&
    !decide (Branch p st paths (cs 1) changed) &&
    !decide (Branch p st other (cs 1) (zs 1)) &&
    !decide (Branch p st paths (cs 0) (zs 1)) &&
    !decide (Branch p { st with cm := ⟨1,2⟩ } paths (cs 1) (zs 1)) &&
    !decide (Branch p { st with op := ⟨0,4⟩ } paths (cs 1) (zs 1)) &&
    !decide (Branch p { st with v := 11 } paths (cs 1) (zs 1)) &&
    !decide (Branch p { st with cap := 2 } paths (cs 1) (zs 1)) &&
    decide (Branch p { st with cap := 3 } paths (cs 1) (zs 1))

#guard check

end CryptixTest.CertiAkita.FoldExtract
