import CryptixProofs.CertiAkita.DirectSignedPairs

/-!
# Raw correlated hash events for two observed headers

Each branch exhibits two distinct byte messages under the same
16-byte personalization and an equality of the full BLAKE2b-512
outputs. In the commitment-root branch the context is shared. We
strip that identical prefix before applying frame injectivity, so
only the final 256-byte row must fit the frame lemma.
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

open DigitCheck (frame_cons frame_inj frame_size frame_nil)

def HashHit (tag left right : ByteArray) : Prop :=
  tag.size = 16 ∧ left ≠ right ∧ hashWithPersonal tag left = hashWithPersonal tag right

def rootMessage (x : Input) (cm : Image) :=
  framed [x.profile.descriptor,x.preamble,x.context,encodeRow cm]

private theorem strip {a : ByteArray} {l r : List ByteArray}
    (eq : framed (a::l) = framed (a::r)) : framed l = framed r := by
  rw [frame_cons,frame_cons,ByteArray.append_right_inj,ByteArray.append_right_inj] at eq
  exact eq

theorem rootMessage_injective (x : Input) : Function.Injective (rootMessage x) := by
  intro a b eq
  have last : framed [encodeRow a] = framed [encodeRow b] := strip (strip (strip eq))
  have small : (framed [encodeRow a]).size ≤ DigitCheck.limit := by
    rw [frame_size,frame_nil,encodeRow_size]
    decide
  exact QuadMatrixCommit.encodeRow_injective (List.cons.inj (frame_inj small last)).1

def initialHash (x : Input) (h k : Header) :=
  HashHit foldTag (sourceMessage h) (sourceMessage k) ∨
    HashHit rootTag (rootMessage x h.cm) (rootMessage x k.cm)

def childHash (h k : Second.Header) :=
  HashHit "IX.Akita.PFold02".toUTF8 (childMessage h) (childMessage k)

theorem initial_hash {x : Input} (a b : SourcePair x) (hit : SourceHash a b) :
    initialHash x a.h b.h := by
  rcases hit with ⟨ne,same⟩|⟨ne,same⟩
  · exact .inl ⟨rfl,ne,same⟩
  · exact .inr ⟨rfl,fun he => ne (rootMessage_injective x he),same⟩

theorem child_hash {x : Input} (a b : CarriedPair x) (hit : CarriedHash a b) :
    childHash a.h b.h := ⟨rfl,hit.1,hit.2⟩

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
