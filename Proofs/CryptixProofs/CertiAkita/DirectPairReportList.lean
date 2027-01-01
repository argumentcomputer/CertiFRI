import CryptixProofs.CertiAkita.DirectPairReportListRows

/-!
# Finite signed pair evidence from observed fields

The source list contains the two digest checks, each predecessor
block, and both three-row paths. The carried list contains one
digest check and the corresponding blocks and paths. Neither list
uses the proof of a disagreement to select its entries.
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
open ExtractRegistry (blocks positions)

def initialOutputs (x : Input) (s : Array F) (h k : Header) (cells u cells' u' : Array F) :
    List Output :=
  let a := x.profile
  let w := (shape .first a).wide
  [Output.digest foldTag (sourceMessage h) (sourceMessage k),
   Output.digest rootTag (rootMessage x h.cm) (rootMessage x k.cm)] ++
    (blockOutputs w 65535 (initialBlock a cells) (initialBlock a cells') ++
      (pathOutputs w 65535 (initialF a s cells) (initialF a s cells') ++
       pathOutputs w 65535 (sourceH a u) (sourceH a u')))

def childOutputs (x : Input) (s : Array F) (h k : Second.Header) (u v u' v' : Array F) :
    List Output :=
  let a := x.profile
  let t := shape .first a
  [Output.digest "IX.Akita.PFold02".toUTF8 (childMessage h) (childMessage k)] ++
    (blockOutputs t.wide 16 (ExtractRegistry.block t u) (ExtractRegistry.block t u') ++
      (pathOutputs t.wide 15 (previousF a s u) (previousF a s u') ++
       pathOutputs t.wide 15 (childH a v) (childH a v')))

theorem initial_wins {x : Input} {s cells u cells' u' : Array F} {h k : Header}
    (bad : initialBad x s h k cells u cells' u') :
    Wins s 8 (initialOutputs x s h k cells u cells' u') := by
  have pin := profile_pin (a:=x.profile) bad.1
  have w : width (shape .first x.profile).wide = x.profile.width := by cases x.profile <;> rfl
  dsimp only [initialOutputs]
  rcases initial_report bad with (fold|root)|block|previous|opening
  · apply Wins.left
    exact ⟨_,List.Mem.head _,.inl rfl,fold⟩
  · apply Wins.left
    exact ⟨_,List.Mem.tail _ (.head _),.inr (.inl rfl),root⟩
  · apply Wins.right
    apply Wins.left
    exact block_wins pin (by rw [← w]; exact .source) block
  · apply Wins.right
    apply Wins.right
    apply Wins.left
    exact path_wins pin (by rw [← w]; exact .image) previous
  · apply Wins.right
    apply Wins.right
    apply Wins.right
    exact path_wins pin (by rw [← w]; exact .opening) opening

theorem child_wins {x : Input} {s u v u' v' : Array F} {h k : Second.Header}
    (bad : childBad x s h k u v u' v') :
    Wins s 8 (childOutputs x s h k u v u' v') := by
  have pin := profile_pin (a:=x.profile) bad.1
  have half : Second.blocks x.profile / 2 = blocks (shape .second x.profile) := by
    cases x.profile <;> rfl
  dsimp only [childOutputs]
  rcases child_report bad with hash|block|previous|opening
  · apply Wins.left
    exact ⟨_,List.Mem.head _,.inr (.inr rfl),hash⟩
  · apply Wins.right
    apply Wins.left
    exact block_wins pin (.digit .first) block
  · apply Wins.right
    apply Wins.right
    apply Wins.left
    exact path_wins pin (.narrow .first) previous
  · apply Wins.right
    apply Wins.right
    apply Wins.right
    exact path_wins pin (by rw [half]; exact .narrow .second) opening

theorem initial_length (x : Input) (s : Array F) (h k : Header) (cells u cells' u' : Array F) :
    (initialOutputs x s h k cells u cells' u').length = x.profile.width + 8 := by
  simp only [initialOutputs,blockOutputs,pathOutputs,List.length_append,List.length_ofFn,
    List.length_cons,List.length_nil]
  omega

theorem child_length (x : Input) (s : Array F) (h k : Second.Header) (u v u' v' : Array F) :
    (childOutputs x s h k u v u' v').length = blocks (shape .first x.profile) + 7 := by
  simp only [childOutputs,blockOutputs,pathOutputs,List.length_append,List.length_ofFn,
    List.length_cons,List.length_nil]
  omega

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
