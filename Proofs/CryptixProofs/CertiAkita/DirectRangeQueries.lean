import CryptixProofs.CertiAkita.DirectRangeFrame
import CryptixProofs.CertiAkita.DirectRangeShape

/-!
# The physical queries of both direct range arguments

The two tags separate point draws from sum-check draws. Within each
tag the initial 16-byte domain distinguishes the two folds. No
oracle values or auxiliary proof identifiers determine this split.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.DigitCheck

open QuadField (p F K L E scalar model)
open Cryptix.CertiBlake2b (Digest64)
open Fp128 (le le_size)
open QuadProduct (encodeRow encodeRow_size)
open LinkDigest (Space blake)
open Reduction (RangeContext Stage Cursor Phase Claims)
open scoped Classical

inductive Draw where
  | point (xs : List E)
  | sum (previous : ByteArray) (stage : Stage) (beta : E) (c : Cursor) (terms : List E)

def Draw.tag : Draw → String
  | .point _ => "IX.Akita.QRng016"
  | .sum .. => "IX.Akita.QSum016"

def Draw.parts (h : RangeContext) : Draw → List ByteArray
  | .point xs =>
    [Reduction.version,le 8 h.nv,encodeRow h.next,points xs,le 8 xs.length]
  | .sum prev s b c terms =>
    [h.bytes,prev,encodeRow h.next,points s.target,points (Reduction.asList s.initial),
      QuadField.encode b,QuadField.encode c.claim,points c.point,points terms,
      le 8 (s.phase.code (!terms.isEmpty)),le 8 c.point.length,le 8 h.nv]

def Draw.Fits (n : Nat) : Draw → Prop
  | .point xs => xs.length < n
  | .sum prev s _ c ts => prev.size ≤ 10520 ∧ s.target.length = n ∧
      c.point.length < n ∧ (ts.length = 0 ∨ ts.length = s.phase.degree)

structure Query where
  h : RangeContext
  draw : Draw
  nonce : ByteArray

def Query.Live (s : Shape) (q : Query) :=
  Ready s q.h ∧ q.nonce.size = 4 ∧ q.draw.Fits s.n

def Query.input (q : Query) := framed ((q.h.prior ++ q.draw.parts q.h) ++ [q.nonce])

theorem Query.size_bound {s : Shape} {q : Query} (ok : q.Live s) : q.input.size ≤ limit := by
  obtain ⟨ready,nonce,fit⟩ := ok
  have hsize := header_size ready
  obtain ⟨_,_,_,cm,b,op,prior,sc,sb,so⟩ := ready
  have width := s.fits.2.2.2.1
  have len := s.fits.2.2.2.2.2.1
  simp only [input,prior,List.cons_append,List.nil_append,frame_size,Edge.length_tag,sc,sb,so]
  cases h : q.draw with
  | point xs =>
    rw [h,Draw.Fits] at fit
    simp only [Draw.parts,List.cons_append,List.nil_append,frame_size,frame_nil,le_size,
      encodeRow_size,fields_size,nonce,show Reduction.version.size = 8 by rfl]
    clear * - width len fit
    unfold limit
    omega
  | sum prev stage beta c terms =>
    rw [h,Draw.Fits] at fit
    have deg : stage.phase.degree ≤ 9 := by cases stage.phase <;> decide
    simp only [Draw.parts,List.cons_append,List.nil_append,frame_size,frame_nil,le_size,
      encodeRow_size,fields_size,nonce,hsize,QuadField.encode_size,Reduction.asList,
      List.length_cons,List.length_nil]
    clear * - width len fit deg
    simp only [← Nat.add_assoc]
    unfold limit
    omega

def addr (s : Shape) (q : Query) (ok : q.Live s) : Space :=
  ⟨q.draw.tag.toUTF8,q.input,by cases q.draw <;> rfl,Query.size_bound ok⟩

def localTo (edge : Edge) (addr : Space) : Prop :=
  (addr.personal = "IX.Akita.QRng016".toUTF8 ∨ addr.personal = "IX.Akita.QSum016".toUTF8) ∧
    addr.message.extract 8 24 = edge.tag

theorem belongs {s : Shape} {q : Query} (ok : q.Live s) : localTo s.edge (addr s q ok) := by
  constructor
  · change q.draw.tag.toUTF8 = _ ∨ q.draw.tag.toUTF8 = _
    cases q.draw
    · exact .inl rfl
    · exact .inr rfl
  · change q.input.extract 8 24 = _
    obtain ⟨_,_,_,_,_,_,prior,_⟩ := ok.1
    simp only [Query.input,prior,List.cons_append]
    exact first_part s.edge.length_tag

theorem disjoint {e f : Edge} {z : Space} (he : localTo e z) (hf : localTo f z) : e = f :=
  Edge.unique (he.2.symm.trans hf.2)

private theorem values_inj {x y : Reduction.Values}
    (h : points (Reduction.asList x) = points (Reduction.asList y)) : x = y := by
  have eq := TraceLine.points_injective h
  simp only [Reduction.asList,List.cons.injEq,and_true] at eq
  funext j
  fin_cases j
  · exact eq.1
  · exact eq.2.1
  · exact eq.2.2.1
  · exact eq.2.2.2.1
  · exact eq.2.2.2.2

private theorem phase_inj {x y : Phase} {a b : Bool} (eq : le 8 (x.code a) = le 8 (y.code b)) :
    x = y := by
  have small (s : Phase) (c : Bool) : s.code c ≤ limit := by cases s <;> cases c <;> decide
  have same := le8_injective (small ..) (small ..) eq
  cases x <;> cases y <;> cases a <;> cases b <;> first | rfl | contradiction

private theorem image_inj {x y : Image} (e : encodeRow x = encodeRow y) : x = y :=
  Option.some.inj (((image_iff ..).mpr rfl).symm.trans ((image_iff ..).mpr e))

private theorem restore {h k : RangeContext} {d e : Draw}
    (tags : d.tag.toUTF8 = e.tag.toUTF8)
    (parts : d.parts h = e.parts k) (hn : h.nv ≤ limit) (kn : k.nv ≤ limit) :
    h.nv = k.nv ∧ h.next = k.next ∧ d = e := by
  cases d <;> cases e
  · simp only [Draw.parts,List.cons.injEq] at parts
    exact ⟨le8_injective hn kn parts.2.1,image_inj parts.2.2.1,
      congrArg Draw.point (TraceLine.points_injective parts.2.2.2.1)⟩
  · exact False.elim ((by decide +kernel :
      "IX.Akita.QRng016".toUTF8 ≠ "IX.Akita.QSum016".toUTF8) tags)
  · exact False.elim ((by decide +kernel :
      "IX.Akita.QSum016".toUTF8 ≠ "IX.Akita.QRng016".toUTF8) tags)
  · simp only [Draw.parts,List.cons.injEq] at parts
    obtain ⟨_,prev,row,xs,ys,b,c,p,t,ph,_,nv,_⟩ := parts
    refine ⟨le8_injective hn kn nv,image_inj row,?_⟩
    rw [Draw.sum.injEq,Stage.mk.injEq]
    exact ⟨prev,⟨phase_inj ph,TraceLine.points_injective xs,values_inj ys⟩,
      QuadField.encode_injective b,Cursor.mk.injEq .. |>.mpr
        ⟨TraceLine.points_injective p,QuadField.encode_injective c⟩,TraceLine.points_injective t⟩

theorem addr_inj {s t : Shape} {q r : Query} {ok : q.Live s} {hr : r.Live t}
    (eq : addr s q ok = addr t r hr) :
    s = t ∧ q.h.next = r.h.next ∧ q.draw = r.draw := by
  have edge := disjoint (belongs ok) (eq.symm ▸ belongs hr)
  have msg := frame_inj (Query.size_bound ok) (congrArg Space.message eq)
  rw [List.append_assoc,List.append_assoc] at msg
  have tail := List.append_inj_right msg (by rw [prior_length ok.1,prior_length hr.1])
  have bound (a : Shape) (h : RangeContext) (ready : Ready a h) : h.nv ≤ limit :=
    ready.2.1.trans_le (a.fits.2.2.2.2.1.trans (by decide))
  obtain ⟨nv,row,d⟩ := restore (congrArg Space.personal eq) (List.append_inj_left' tail rfl)
      (bound _ _ ok.1) (bound _ _ hr.1)
  exact ⟨Shape.determined edge (ok.1.2.1.symm.trans (nv.trans hr.1.2.1)),row,d⟩

end Cryptix.CertiAkita.Direct.DigitCheck
