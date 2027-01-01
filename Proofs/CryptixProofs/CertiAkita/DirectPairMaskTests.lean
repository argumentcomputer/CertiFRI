import CryptixProofs.CertiAkita.DirectPairMaskProgram
import CryptixProofs.CertiAkita.DirectPairMask

/-!
# The digit and signed-lane address tests

Product challenges inspect the second 16-byte message window. Range
and sum challenges inspect the 16 bytes after the first length word.
The trace and lane tests inspect only the personalization. The four
digit personalizations are disjoint, so XOR agrees with their union.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open LinkDigest (Space)
open DigitCheck (Edge)
open ExtractMeter (encode)

def digitTest (e : Edge) (z : Space) :=
  (z.personal = Product.tag ∧ z.message.extract 16 32 = e.tag) ∨
    DigitCheck.localTo e z ∨ z.personal = TraceLine.tag

namespace Mask

def rangeTag := "IX.Akita.QRng016".toUTF8
def sumTag := "IX.Akita.QSum016".toUTF8

def productPattern (e : Edge) :=
  Pattern.both (Pattern.personal Product.tag) (Pattern.message 16 (by decide) e.tag)

def rangePattern (tag : ByteArray) (e : Edge) :=
  Pattern.both (Pattern.personal tag) (Pattern.message 8 (by decide) e.tag)

def digits (e : Edge) : Program 289 :=
  [⟨288,by decide,productPattern e⟩,⟨288,by decide,rangePattern rangeTag e⟩,
   ⟨288,by decide,rangePattern sumTag e⟩,⟨144,by decide,Pattern.personal TraceLine.tag⟩]

def lanes (e : Edge) : Program 145 :=
  [⟨144,by decide,Pattern.personal (Extract.label e)⟩]

theorem product_match (e : Edge) (z : Space) :
    (productPattern e).matchBit (encode z) = true ↔
      z.personal = Product.tag ∧ z.message.extract 16 32 = e.tag := by
  rw [Pattern.match_iff,productPattern,Pattern.both_hit,
    Pattern.personal_hit (show Product.tag.size = 16 by rfl),
    Pattern.message_hit _ _ e.length_tag]

theorem range_match {tag : ByteArray} (len : tag.size = 16) (e : Edge) (z : Space) :
    (rangePattern tag e).matchBit (encode z) = true ↔
      z.personal = tag ∧ z.message.extract 8 24 = e.tag := by
  rw [Pattern.match_iff,rangePattern,Pattern.both_hit,Pattern.personal_hit len,
    Pattern.message_hit _ _ e.length_tag]

theorem trace_match (z : Space) :
    (Pattern.personal TraceLine.tag).matchBit (encode z) = true ↔
      z.personal = TraceLine.tag := by
  rw [Pattern.match_iff,Pattern.personal_hit (show TraceLine.tag.size = 16 by rfl)]

private theorem xor_union {a b : Bool} {p q : Prop} (left : a = true ↔ p)
    (right : b = true ↔ q) (exclusive : p → q → False) :
    (a ^^ b) = true ↔ p ∨ q := by
  have disjoint : a = true → b = true → False := fun x y => exclusive (left.mp x) (right.mp y)
  rw [← left,← right]
  clear left right exclusive
  cases a <;> cases b <;> simp_all

private theorem separate {p q r : ByteArray} (ne : q ≠ r) (h : p = q) (k : p = r) : False :=
  ne (h.symm.trans k)

theorem digits_correct (e : Edge) (z : Space) :
    Program.bit (encode z) (digits e) = true ↔ digitTest e z := by
  have sum_trace := xor_union (range_match (tag:=sumTag) rfl e z) (trace_match z)
    (fun x y => separate (by decide +kernel : sumTag ≠ TraceLine.tag) x.1 y)
  have rest := xor_union (range_match (tag:=rangeTag) rfl e z) sum_trace (by
    rintro x (y|y)
    · exact separate (by decide +kernel : rangeTag ≠ sumTag) x.1 y.1
    · exact separate (by decide +kernel : rangeTag ≠ TraceLine.tag) x.1 y)
  have all := xor_union (product_match e z) rest (by
    rintro x (y|y|y)
    · exact separate (by decide +kernel : Product.tag ≠ rangeTag) x.1 y.1
    · exact separate (by decide +kernel : Product.tag ≠ sumTag) x.1 y.1
    · exact separate (by decide +kernel : Product.tag ≠ TraceLine.tag) x.1 y)
  simp only [digits,Program.bit,Bool.xor_false]
  rw [all,digitTest,DigitCheck.localTo,or_and_right,or_assoc]
  rfl

theorem lanes_correct (e : Edge) (z : Space) :
    Program.bit (encode z) (lanes e) = true ↔ SignedMask.lanes e z := by
  have len : (Extract.label e).size = 16 := by cases e <;> rfl
  simp only [lanes,Program.bit,Bool.xor_false]
  exact (Pattern.match_iff _ _).trans (Pattern.personal_hit len z)

theorem digits_steps (e : Edge) : Program.ticks (digits e) = 2028 := by
  simp only [Program.ticks,digits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Stage.ticks_eq]
  rfl

theorem lanes_steps (e : Edge) : Program.ticks (lanes e) = 291 := by
  simp only [Program.ticks,lanes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Stage.ticks_eq]
  rfl

end Mask
end Cryptix.CertiAkita.Direct.Product.Physical.Pair
