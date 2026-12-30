import Cryptix.CertiAkita.TerminalExtract

/-!
# Two terminal blocks and three consecutive challenges

The source entries are 1 through 8 modulo 13. The two matrix entries are
1 + 2X and 3 + 4X. Store the expected images, partials and responses
explicitly so the fixture is independent of the proof generator.
-/

namespace CryptixTest.CertiAkita.TerminalExtract

open Cryptix.CertiAkita.TerminalExtract
open Cryptix.CertiAkita.FoldExtract (Challenge change)

private def st : Statement 13 :=
  ⟨fun i => Fin.ofNat 13 (i+1), [⟨3,2⟩, ⟨8,3⟩], [⟨7,8⟩, ⟨11,12⟩], ⟨2,3,[4]⟩, 12, 6⟩

example : (⟨12,3⟩ : Cryptix.CertiAkita.R 13) * determinant st = ⟨1,0⟩ := by decide +kernel

private def c (k : Fin (st.params.count+1)) : Challenge st.params :=
  fun i =>
    if i.val = 0 then (if k.val = 0 then .one else .negOne)
    else (if k.val < 2 then .x else .negX)

private def z (k : Fin (st.params.count+1)) : Response 13 :=
  match k.val with
  | 0 => (⟨8,7⟩, ⟨8,11⟩)
  | 1 => (⟨6,3⟩, ⟨2,3⟩)
  | _ => (⟨5,6⟩, ⟨5,2⟩)

private theorem chain : ∀ i : Fin st.params.count,
    c i.succ = change st.params (c i.castSucc) i := by
  intro i
  funext j
  revert i j
  decide +kernel

private theorem all_accept : ∀ k, check st (c k) (z k) = true := by decide +kernel

example : WeakOpening st (extract st 7 c z) :=
  extract_correct st 7 (by decide) c z chain all_accept

#guard
  let out := extract st 7 c z
  (List.range 12).map (fun j => (out.table j).val) == [1,2,3,4,5,6,7,8,0,0,0,0]

#guard !(check { st with cap := 5 } (c 0) (z 0))
#guard !(check { st with images := st.images.tail } (c 0) (z 0))
#guard !(check { st with partials := [⟨7,9⟩, ⟨11,12⟩] } (c 0) (z 0))
#guard !(check { st with v := 11 } (c 0) (z 0))
#guard !(check st (c 0) (z 1))
#guard !(check st (c 2) (⟨5,7⟩, (z 2).2))

end CryptixTest.CertiAkita.TerminalExtract
