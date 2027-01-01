import CryptixProofs.CertiAkita.DirectControlDigestTrace

/-!
# Soundness and wire coverage of the returned evidence

The two PFold03 frames are the exact messages of the recorded
queries. The finite address bound implies the wire size bound
for both messages, even when no observation predicate is supplied.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control.Digest

open LinkDigest (Space)
open TraceLine (Hash)
open Direct.Tail.Replay (Route)
open Direct.Tail.Sign (sameDigest)
open Product.Physical
open Fork.Tail (Output)
open OracleReplay (trace)

variable {W : Type} (r : Route W) (a : Profile) (v : Output W a) (H : Hash)

theorem sound {out : Pair.Output} (yes : (program r a v).run H = some out) :
    sameDigest H ((program r a v).run H) := by
  obtain ⟨l,t,left,right,ne,eq,result,_⟩ := logged r a v H yes
  exact ⟨l,t,left,right,ne,eq,yes.trans (congrArg some result)⟩

theorem trace_witness (hit : sameDigest H ((program r a v).run H)) :
    ∃ l t : Space, l ≠ t ∧ H l = H t ∧ (l,H l) ∈ trace H (program r a v) ∧
      (t,H t) ∈ trace H (program r a v) := by
  obtain ⟨_,_,_,_,_,_,yes⟩ := hit
  obtain ⟨l,t,_,_,diff,eq,_,one,two⟩ := logged r a v H yes
  exact ⟨l,t,fun same => diff (congrArg Space.message same),eq,one,two⟩

theorem fits : Pair.Wire.Fits ((program r a v).run H) := by
  cases found : (program r a v).run H with
  | none => trivial
  | some out =>
    obtain ⟨l,t,_,_,_,_,result,_⟩ := logged r a v H found
    rw [result]
    have room : DigitCheck.limit ≤ Pair.Wire.message := by decide
    exact ⟨rfl,l.messageBound.trans room,t.messageBound.trans room⟩

theorem code : ∃ bits, Pair.witnessFormat.code ((program r a v).run H) = some bits :=
  (Pair.witness_representable _).mpr (fits r a v H)

theorem complete {x y : Entry} {w : W}
    (head : (fetch r v.1).run H = some x) (inside : w ∈ retained a v.2.1)
    (item : (fetch r w).run H = some y)
    (diff : x.site.message ≠ y.site.message) (same : x.answer = y.answer) :
    sameDigest H ((program r a v).run H) := by
  have mem : some y ∈ (retained a v.2.1).map (fun t => (fetch r t).run H) :=
    List.mem_map.mpr ⟨w,inside,item⟩
  obtain ⟨out,yes⟩ := report_complete mem diff same
  apply sound r a v H (out:=out)
  rw [program_run,head]
  exact yes

end Cryptix.CertiAkita.Direct.Control.Digest
