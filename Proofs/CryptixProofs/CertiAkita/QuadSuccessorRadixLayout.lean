import CryptixProofs.CertiAkita.QuadSuccessorRadixDigit

/-!
# One vector determines every range test

The private read and the range residuals use the same four slots.
The binary tail is a disjoint contiguous suffix. Both round trips
hold over the accepted domains.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor.Radix16

open QuadField (p F K L scalar model)
open QuadRoot (Profile Row Packet Key)

variable {a : Profile} {v u : Array F}

theorem expand_size (a : Profile) (v : Array F) : (expand a v).size = length a := Array.size_ofFn

theorem compact_size (a : Profile) (u : Array F) : (compact a u).size = active a := Array.size_ofFn

theorem compact_at (a : Profile) (u : Array F) {i : ℕ} (hi : i < active a) :
    (compact a u).getD i 0 = if i < binaryStart a then project (part u i)
      else u.getD (3*binaryStart a + i) 0 := by
  simp only [compact,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left hi,Option.getD_some]

theorem expand_at (a : Profile) (v : Array F) {i : ℕ} (hi : i < length a) :
    (expand a v).getD i 0 = if i < start a then digit (v.getD (i/4) 0) (i%4)
      else v.getD (i - 3*binaryStart a) 0 := by
  simp only [expand,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left hi,Option.getD_some]

theorem part_expand (a : Profile) (v : Array F) {i : ℕ} (hi : i < binaryStart a) :
    part (expand a v) i = fun j => digit (v.getD i 0) j.val := by
  funext j
  have live : 4*i+j.val < start a := by unfold start;omega
  rw [part,expand_at a v (by unfold length;omega),ite_eq_left live,
    show (4*i+j.val)/4 = i by omega,show (4*i+j.val)%4 = j.val by omega]

theorem valid_iff (a : Profile) (u : Array F) :
    valid a u = true ↔ u.size = length a ∧
      (∀ i : Fin (binaryStart a), ∀ j, small (part u i.val j) = true) ∧
      (compact a u).all negativeBit (binaryStart a) (compact a u).size = true := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,Array.all_iff_forall]
  have len := (shape a).1
  have sz := compact_size a u
  have st : start a = 4*binaryStart a := rfl
  constructor
  · rintro ⟨⟨size,main⟩,tail⟩
    refine ⟨size,?_,?_⟩
    · intro i j
      have lt : 4*i.val+j.val < start a := by omega
      rw [part,← Array.getElem_eq_getD (h:=by unfold length at size;omega)]
      exact main _ _ ⟨Nat.zero_le _,lt⟩
    · rintro i hi ⟨lo,_⟩
      rw [Array.getElem_eq_getD 0,compact_at a u (by omega),ite_eq_right (by omega),
        ← Array.getElem_eq_getD (h:=by omega)]
      exact tail _ _ ⟨by omega,by omega⟩
  · rintro ⟨size,main,tail⟩
    refine ⟨⟨size,?_⟩,?_⟩
    · rintro j hj ⟨_,hi⟩
      have hit := main ⟨j/4,by omega⟩ ⟨j%4,by omega⟩
      change small (u.getD (4*(j/4)+j%4) 0) = true at hit
      rwa [Nat.div_add_mod,← Array.getElem_eq_getD (h:=hj)] at hit
    · rintro j hj ⟨lo,_⟩
      let i := j-3*binaryStart a
      have late : binaryStart a ≤ i := by dsimp [i];omega
      have lt : i < active a := by dsimp [i];omega
      have eq : 3*binaryStart a+i = j := by dsimp [i];omega
      have hit := tail i (by omega) ⟨late,by omega⟩
      rwa [Array.getElem_eq_getD 0,compact_at a u lt,ite_eq_right (by omega),eq,
        ← Array.getElem_eq_getD (h:=hj)] at hit

def aux (a : Profile) (u : Array F) : Nibble.Aux a :=
  fun i j => scalar (part u i.val j)

def errors (a : Profile) (u : Array F) :=
  Nibble.residual a (compact a u) (aux a u)

theorem valid_clear (a : Profile) (u : Array F) :
    valid a u = true ↔ u.size = length a ∧ Nibble.Clear (errors a u) := by
  rw [valid_iff,errors,Nibble.clear_iff _ _ (compact_size ..)]
  have eq (i : Fin (binaryStart a)) :
      scalar ((compact a u).getD i.val 0) = Nibble.project (aux a u i) := by
    rw [compact_at _ _ (i.isLt.trans (Nibble.main_lt a)),ite_eq_left i.isLt,scalar_project]
    rfl
  simp only [eq,true_and,small_predicate,aux]

theorem read_compact (ok : valid a u = true) :
    ∃ x, read? a (compact a u) = some x :=
  (Nibble.admits_iff ..).mpr ⟨compact_size ..,aux a u,((valid_clear ..).mp ok).2⟩

theorem expand_compact (ok : valid a u = true) : expand a (compact a u) = u := by
  obtain ⟨size,main,_⟩ := (valid_iff ..).mp ok
  have len := (shape a).1
  have st : start a = 4*binaryStart a := rfl
  have live := Nibble.main_lt a
  apply Array.ext ((expand_size ..).trans size.symm)
  intro i h k
  rw [Array.getElem_eq_getD 0,expand_at _ _ (by omega)]
  split
  · next hi =>
    have lo : i/4 < binaryStart a := by omega
    rw [compact_at _ _ (by omega),ite_eq_left lo]
    have e := digit_project (main ⟨i/4,lo⟩) ⟨i%4,by omega⟩
    change digit (project (part u (i/4))) (i%4) = u.getD (4*(i/4)+i%4) 0 at e
    rwa [Nat.div_add_mod,← Array.getElem_eq_getD (h:=k)] at e
  · rw [compact_at _ _ (by omega),ite_eq_right (by omega),show
      3*binaryStart a+(i-3*binaryStart a) = i by omega,← Array.getElem_eq_getD (h:=k)]

theorem compact_expand {x : Witness a} (h : read? a v = some x) :
    compact a (expand a v) = v := by
  have size : v.size = active a := ((read_iff ..).mp h).1 ▸ pack_size x
  have len := (shape a).1
  have st : start a = 4*binaryStart a := rfl
  apply Array.ext ((compact_size ..).trans size.symm)
  intro i _ live
  rw [Array.getElem_eq_getD 0,compact_at _ _ (by omega)]
  split
  · next hi =>
    rw [part_expand _ _ hi,project_digit (Next.balanced_at h i),← Array.getElem_eq_getD (h:=live)]
  · rw [expand_at _ _ (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left,
      ← Array.getElem_eq_getD (h:=live)]

theorem valid_expand {x : Witness a} (h : read? a v = some x) : valid a (expand a v) = true := by
  rw [valid_iff,compact_expand h]
  refine ⟨expand_size ..,fun i j => ?_,?_⟩
  · rw [part_expand _ _ i.isLt]
    exact small_digit ..
  · unfold read? at h
    split at h
    · next yes => exact (Bool.and_eq_true .. |>.mp yes).2
    · contradiction

end Cryptix.CertiAkita.QuadSuccessor.Radix16
