import CryptixProofs.CertiAkita.DirectPairWire
import CryptixProofs.CertiAkita.DirectPairReportList

/-!
# Every bounded comparison entry fits the fixed output wires

The proof handles both digest and matrix entries, whether or not
they win. The root message bound allows the entire context accepted
by Input.allowed together with its descriptor, preamble and row.
-/

namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (p F)
open Meter (Word)
open QuadSuccessor (Columns)

open Reduction (Header Pending)
open DigitCheck (Shape shape frame_size frame_nil)
open ExtractRegistry (blocks)
open QuadProduct (encodeRow_size)
open Cryptix.CertiBlake2b (Digest64)
open Fp128 (le_size)

namespace Wire

def Covered (xs : List Output) := ∀ o ∈ xs, Fits (some o)

theorem Covered.append {xs ys : List Output} (x : Covered xs) (y : Covered ys) :
    Covered (xs ++ ys) := by
  intro out h
  exact (List.mem_append.mp h).elim (x out) (y out)

theorem Covered.cons {out : Output} {xs : List Output} (h : Fits (some out))
    (tail : Covered xs) : Covered (out :: xs) := by
  intro o mem
  rcases List.mem_cons.mp mem with rfl|rest
  · exact h
  · exact tail o rest

theorem empty : Covered [] := by simp [Covered]

theorem shapeFits {wide : Bool} {d n b : ℕ} (ok : ShapeOK wide 8 d n b) : RowFits d n b := by
  cases ok with
  | digit e | narrow e => cases wide <;> cases e <;> decide +kernel
  | _ => cases wide <;> decide +kernel

theorem block {wide : Bool} {m d n b : ℕ} (x y : Fin m → Columns d n)
    (ok : ShapeOK wide 8 d n b) : Covered (blockOutputs wide b x y) := by
  intro o mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact shapeFits ok

theorem path {wide : Bool} {w b : ℕ} (x y : QuadSuccessor.Path w)
    (ok : ShapeOK wide 8 256 (8*w) b) : Covered (pathOutputs wide b x y) := by
  unfold pathOutputs
  refine Covered.cons ?_ (Covered.cons ?_ (Covered.cons ?_ empty))
  · exact shapeFits ok
  · exact shapeFits (wide:=wide) .firstBits
  · exact shapeFits (wide:=wide) .secondBits

theorem digits (t : Shape) (s u v : Array F) : Covered (digitOutputs t s u v 8) := by
  obtain ⟨e,w⟩ := t
  exact Covered.append (block _ _ (.digit e)) (path _ _ (.narrow e))

theorem root_length (x : Input) (room : x.context.size ≤ 2^20) (cm : Image) :
    (rootMessage x cm).size ≤ message := by
  have size (a : Profile) : a.descriptor.size = 144 := by cases a <;> decide +kernel
  simp only [rootMessage,frame_size,frame_nil,size,Direct.header_size,encodeRow_size,message]
  omega

theorem source_length (h : Header) (len : h.q.point.length = h.x.profile.nv) :
    (sourceMessage h).size ≤ message := by
  rw [sourceMessage,frame_size,frame_size,frame_size,frame_nil,le_size,encodeRow_size,
    request_size len]
  have room := (geometry h.x.profile).2.2.2.2.2
  unfold message
  omega

theorem child_length (h : Second.Header) (len : h.previous.point.length = Reduction.axes h.a) :
    (childMessage h).size ≤ message := by
  have room : Reduction.axes h.a ≤ 28 := by cases h.a <;> decide +kernel
  simp only [childMessage,frame_size,frame_nil,le_size,encodeRow_size,Pending.bytes,
    ByteArray.size_append,fields_size,len,QuadField.encode_size,Digest64.toBytes_size,message]
  omega

theorem initial (x : Input) (s : Array F) (h k : Header) (cells u cells' u' : Array F)
    (room : x.context.size ≤ 2^20) (first : h.q.point.length = h.x.profile.nv)
    (second : k.q.point.length = k.x.profile.nv) :
    Covered (initialOutputs x s h k cells u cells' u') := by
  have w : width (shape .first x.profile).wide = x.profile.width := by cases x.profile <;> rfl
  dsimp only [initialOutputs]
  refine Covered.append ?_ (Covered.append (block _ _ ?_) (Covered.append (path _ _ ?_) (path _ _ ?_)))
  · exact Covered.cons ⟨rfl,source_length h first,source_length k second⟩
      (Covered.cons ⟨rfl,root_length x room _,root_length x room _⟩ empty)
  · rw [← w]
    exact .source
  · rw [← w]
    exact .image
  · rw [← w]
    exact .opening

theorem child (x : Input) (s : Array F) (h k : Second.Header) (u v u' v' : Array F)
    (first : h.previous.point.length = Reduction.axes h.a)
    (second : k.previous.point.length = Reduction.axes k.a) :
    Covered (childOutputs x s h k u v u' v') := by
  have half : Second.blocks x.profile / 2 = blocks (shape .second x.profile) := by
    cases x.profile <;> rfl
  dsimp only [childOutputs]
  refine Covered.append ?_ (Covered.append (block _ _ (.digit .first))
    (Covered.append (path _ _ (.narrow .first)) (path _ _ ?_)))
  · exact Covered.cons ⟨rfl,child_length h first,child_length k second⟩ empty
  · rw [half]
    exact .narrow .second

end Wire
end Cryptix.CertiAkita.Direct.Product.Physical.Pair
