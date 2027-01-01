import Cryptix.CertiAkita.LinkCheck
import Cryptix.CertiAkita.Fp128Codec

/-!
# The sixteen canonical commitment scalars in a linked frame

The actual parser pushes one decoded scalar per 16-byte window. The
loop succeeds exactly when each window matches the canonical field
encoding at that index. Concatenating those windows reproduces the
wire bytes absorbed into the group commitment.
-/

namespace Cryptix.CertiAkita.LinkCheck

open Fp128 (F le readScalar?)

def Windows (bs : ByteArray) (xs : Array F) : Prop :=
  ∀ i (hi : i < xs.size),
    bs.extract (300+16*i) (300+16*i+16) = le 16 (xs[i]'hi).val

theorem windows_push (bs : ByteArray) (xs : Array F) (x : F) :
    Windows bs (xs.push x) ↔ Windows bs xs ∧
      bs.extract (300+16*xs.size) (300+16*xs.size+16) = le 16 x.val := by
  constructor
  · intro h
    constructor
    · intro i hi
      have e := h i (by rw [Array.size_push]; omega)
      rw [Array.getElem_push_lt hi] at e
      exact e
    · have e := h xs.size (by rw [Array.size_push]; omega)
      rw [Array.getElem_push_eq] at e
      exact e
  · rintro ⟨h,last⟩ i hi
    by_cases prev : i < xs.size
    · rw [Array.getElem_push_lt prev]
      exact h i prev
    · have eq : i = xs.size := by rw [Array.size_push] at hi; omega
      subst i
      rw [Array.getElem_push_eq]
      exact last

theorem Windows.bytes {bs : ByteArray} {xs : Array F} (h : Windows bs xs)
    {n : Nat} (len : xs.size = n) :
    bs.extract 300 (300+16*n) = Book.encode xs := by
  induction n generalizing xs with
  | zero =>
    obtain rfl := Array.eq_empty_of_size_eq_zero len
    exact ByteArray.extract_eq_empty_iff.mpr (by omega)
  | succ n ih =>
    obtain ⟨ys,x,rfl⟩ := Array.exists_push_of_size_eq_add_one len
    have size : ys.size = n := by rw [Array.size_push] at len; exact Nat.succ.inj len
    obtain ⟨prev,last⟩ := (windows_push ..).mp h
    rw [size] at last
    rw [show 300+16*(n+1) = 300+16*n+16 by omega,
      ByteArray.extract_eq_extract_append_extract (300+16*n) (by omega) (by omega),
      ih prev size,last]
    simp only [Book.encode,Array.foldl_push]

def groupLoop (bs : ByteArray) (n : Nat) : Option (Array F) :=
  forIn (m := Option) [:n] (#[] : Array F) (fun i xs => do
    let x ← readScalar? bs (300+16*i)
    pure (.yield (xs.push x)))

private theorem group_fold (bs : ByteArray) (n : Nat) :
    groupLoop bs n = (List.range n).foldlM
      (fun xs i => (fun x => xs.push x) <$> readScalar? bs (300+16*i)) #[] := by
  have len : ([:n] : Std.Legacy.Range).size = n := by
    change (n - 0 + 1 - 1) / 1 = n
    omega
  simp only [groupLoop,Std.Legacy.Range.forIn_eq_forIn_range',bind_pure_comp]
  rw [List.forIn_yield_eq_foldlM (fun i (_ : Array F) => readScalar? bs (300+16*i))
    (fun _ a x => a.push x) #[],List.range_eq_range',len]

private theorem group_step (bs : ByteArray) (n : Nat) :
    groupLoop bs (n+1) = (groupLoop bs n).bind fun xs =>
      (fun x => xs.push x) <$> readScalar? bs (300+16*n) := by
  simp only [group_fold,List.range_succ,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,
    bind_pure,Option.bind_eq_bind]

theorem group_iff (bs : ByteArray) (n : Nat) (xs : Array F) :
    groupLoop bs n = some xs ↔ xs.size = n ∧ Windows bs xs := by
  induction n generalizing xs with
  | zero =>
    rw [group_fold,List.range_zero,List.foldlM_nil]
    constructor
    · intro h
      obtain rfl := Option.some.inj h
      exact ⟨rfl,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    · rintro ⟨size,_⟩
      rw [Array.eq_empty_of_size_eq_zero size]
      rfl
  | succ n ih =>
    rw [group_step,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨prev,read,step⟩
      obtain ⟨x,scalar,rfl⟩ := Option.map_eq_some_iff.mp step
      obtain ⟨size,rows⟩ := (ih prev).mp read
      refine ⟨by rw [Array.size_push,size],(windows_push ..).mpr ⟨rows,?_⟩⟩
      rw [size]
      exact (Fp128.readScalar?_iff ..).mp scalar
    · rintro ⟨len,rows⟩
      obtain ⟨prev,x,rfl⟩ := Array.exists_push_of_size_eq_add_one len
      have size : prev.size = n := by rw [Array.size_push] at len; exact Nat.succ.inj len
      obtain ⟨front,last⟩ := (windows_push ..).mp rows
      rw [size] at last
      exact ⟨prev,(ih prev).mpr ⟨size,front⟩,
        Option.map_eq_some_iff.mpr ⟨x,(Fp128.readScalar?_iff ..).mpr last,rfl⟩⟩

end Cryptix.CertiAkita.LinkCheck
