import Cryptix.CertiAkita.QuadSuccessorLayout

/-!
# Exact acceptance condition for the private successor reader

The common alphabet applies to all three main segments. Each
compression digit must be zero or minus one, independently of the
matrix equations that will be evaluated on these digits.
-/

set_option autoImplicit false
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F)
open QuadRoot (Profile)

variable {d n : Nat} {a : Profile}

def Each (f : F → Bool) (c : Columns d n) := ∀ j k, f (c j k) = true

structure Path.Ranged (r : Path n) : Prop where
  main : Each balanced r.main
  first : Each negativeBit r.first
  second : Each negativeBit r.second

structure Ranged (x : Witness a) : Prop where
  response : Each balanced x.response
  opening : x.opening.Ranged
  source : x.source.Ranged

theorem all_flat (f : F → Bool) (c : Columns d n) :
    (flatten c).all f = true ↔ Each f c := by
  rw [Array.all_eq_true]
  constructor
  · intro h j k
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp (flatten_at c j k)
    rw [← eq]
    exact h _ lt
  · intro h i hi
    have lt := hi
    rw [flatten_size] at lt
    have pos : 0 < d := by cases d <;> simp_all
    let u : Fin n := ⟨i/d,(Nat.div_lt_iff_lt_mul pos).mpr lt⟩
    let k : Fin d := ⟨i%d,Nat.mod_lt _ pos⟩
    have idx : u.val*d+k.val = i := by
      change i/d*d+i%d = i
      rw [Nat.mul_comm,Nat.div_add_mod]
    have eq := flatten_at c u k
    rw [idx,Array.getElem?_eq_getElem hi] at eq
    rw [Option.some.inj eq]
    exact h u k

private theorem left (f : F → Bool) (v w : Array F) :
    (v ++ w).all f 0 v.size = true ↔ v.all f = true := by
  rw [Array.all_iff_forall,Array.all_eq_true]
  constructor
  · intro h i hi
    have t : i < (v ++ w).size := by rw [Array.size_append];omega
    have := h i t ⟨Nat.zero_le _,hi⟩
    rwa [Array.getElem_append_left hi] at this
  · rintro h i _ ⟨_,hi⟩
    rw [Array.getElem_append_left hi]
    exact h i hi

private theorem right (f : F → Bool) (v w : Array F) :
    (v ++ w).all f v.size (v ++ w).size = true ↔ w.all f = true := by
  rw [Array.all_iff_forall,Array.all_eq_true]
  constructor
  · intro h i hi
    have t : v.size + i < (v ++ w).size := by rw [Array.size_append];omega
    have := h _ t ⟨by omega,t⟩
    rw [Array.getElem_append_right (by omega)] at this
    simpa using this
  · rintro h i hi ⟨t,_⟩
    rw [Array.getElem_append_right t]
    exact h _ (by rw [Array.size_append] at hi;omega)

theorem packed_range (x : Witness a) :
    ((pack x).all balanced 0 (binaryStart a) &&
      (pack x).all negativeBit (binaryStart a) (pack x).size) = true ↔ Ranged x := by
  let pre := flatten x.response ++ flatten x.opening.main ++ flatten x.source.main
  let post := flatten x.source.first ++ flatten x.opening.first ++
    flatten x.source.second ++ flatten x.opening.second
  have e : pack x = pre ++ post := by simp only [pack,pre,post,Array.append_assoc]
  have b : binaryStart a = pre.size := by
    simp only [pre,Array.size_append,flatten_size,binaryStart,tStart,eStart]
  rw [Bool.and_eq_true,e,b,left,right]
  simp only [pre,post,Array.all_append,Bool.and_eq_true,all_flat]
  constructor
  · rintro ⟨⟨⟨z,op⟩,src⟩,⟨⟨⟨f,g⟩,h⟩,k⟩⟩
    exact ⟨z,⟨op,g,k⟩,⟨src,f,h⟩⟩
  · rintro ⟨z,⟨op,g,k⟩,⟨src,f,h⟩⟩
    exact ⟨⟨⟨z,op⟩,src⟩,⟨⟨⟨f,g⟩,h⟩,k⟩⟩

theorem read_iff (v : Array F) (x : Witness a) :
    read? a v = some x ↔ v = pack x ∧ Ranged x := by
  by_cases fit : v.size = active a
  · have roundTrip := pack_unpack a v fit
    have valid := packed_range (unpack a v)
    rw [roundTrip] at valid
    rw [read?,show (v.size == active a) = true from beq_iff_eq.mpr fit,Bool.true_and]
    split
    · next ok =>
      constructor
      · intro h
        cases Option.some.inj h
        exact ⟨roundTrip.symm,valid.mp ok⟩
      · rintro ⟨rfl,_⟩
        rw [unpack_pack]
    · next fail =>
      rw [valid] at fail
      constructor
      · intro h;contradiction
      · rintro ⟨rfl,ok⟩
        rw [unpack_pack] at fail
        contradiction
  · have ne : v ≠ pack x := fun eq => fit (eq ▸ pack_size x)
    simp [read?,fit,ne]

theorem read_padded {v : Array F} {x : Witness a} (h : read? a v = some x)
    (i : Fin (2^dimension a)) : pad a v i = (pack x).getD i.val 0 := by
  rw [(read_iff ..).mp h |>.1,pad]
  split
  · rfl
  · next hi =>
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by rw [pack_size];omega)]
    rfl

end Cryptix.CertiAkita.QuadSuccessor
