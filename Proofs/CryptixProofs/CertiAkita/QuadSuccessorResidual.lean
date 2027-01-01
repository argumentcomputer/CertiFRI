import CryptixProofs.CertiAkita.QuadSuccessorNibble

/-!
# Five residuals over the original Boolean domain

The four small values are auxiliary. On the entire active main
prefix check their paired predicates and the affine projection. On
the binary suffix check x(x+1). Addresses beyond the active length
read zero. No new auxiliary commitment is assumed here.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)

namespace Nibble

variable {a : Profile}

abbrev Aux (a : Profile) := Fin (binaryStart a) → Fin 4 → K
abbrev Table (n : ℕ) := Fin (2^n) → Fin 5 → K

def residual (a : Profile) (v : Array F) (u : Aux a) : Table (dimension a) :=
  fun i =>
    let x := scalar (v.getD i.val 0)
    if h : i.val < binaryStart a then
      let c := u ⟨i.val,h⟩
      Fin.cases (x - project c) (fun j => predicate (pair (c j)))
    else fun _ => pair x

def Clear {n : ℕ} (e : Table n) := ∀ i j, e i j = 0

theorem main_lt (a : Profile) : binaryStart a < active a := by unfold active;omega

theorem clear_iff (v : Array F) (u : Aux a) (size : v.size = active a) :
    Clear (residual a v u) ↔
      (∀ i : Fin (binaryStart a), scalar (v.getD i.val 0) = project (u i) ∧
        ∀ j, predicate (pair (u i j)) = 0) ∧
      v.all negativeBit (binaryStart a) v.size = true := by
  rw [Array.all_iff_forall]
  have domain := (geometry a).2.2.1
  have main := main_lt a
  constructor
  · intro h
    constructor
    · intro i
      have hi : i.val < 2^dimension a := by omega
      have ok := h ⟨i.val,hi⟩
      simp only [residual,dite_eq_left i.isLt,Fin.eta] at ok
      exact ⟨sub_eq_zero.mp (ok 0),fun j => ok j.succ⟩
    · rintro i hi ⟨lo,_⟩
      have ok := h ⟨i,by omega⟩ 0
      simpa only [residual,dite_eq_right (Nat.not_lt.mpr lo),binary,
        ← Array.getElem_eq_getD (h:=hi)] using ok
  · rintro ⟨left,right⟩ i
    by_cases h : i.val < binaryStart a
    · obtain ⟨eq,small⟩ := left ⟨i,h⟩
      simp only [residual,dite_eq_left h]
      exact Fin.cases (sub_eq_zero.mpr eq) (fun j => small j)
    · intro j
      simp only [residual,dite_eq_right h,binary]
      by_cases live : i.val < v.size
      · rw [← Array.getElem_eq_getD (h:=live)]
        exact right i.val live ⟨by omega,live⟩
      · rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (by omega),Option.getD_none]
        decide +kernel

theorem admits_iff (a : Profile) (v : Array F) :
    (∃ x, read? a v = some x) ↔ v.size = active a ∧ ∃ u, Clear (residual a v u) := by
  unfold read?
  by_cases size : v.size = active a
  case neg => simp [size]
  simp only [size,beq_self_eq_true,Bool.true_and,Bool.and_eq_true,true_and]
  constructor
  · intro ok
    obtain ⟨x,hx⟩ := ok
    split at hx
    · next checks =>
      have facts (i : Fin (binaryStart a)) : balanced (v.getD i.val 0) = true := by
        have hi : i.val < v.size := i.isLt.trans_le ((main_lt a).le.trans_eq size.symm)
        rw [← Array.getElem_eq_getD (h:=hi)]
        exact (Array.all_iff_forall.mp checks.1) i.val hi ⟨Nat.zero_le _,i.isLt⟩
      choose u hu using fun i => (balanced_project _).mp (facts i)
      exact ⟨u,(clear_iff v u size).mpr ⟨hu,by rw [size];exact checks.2⟩⟩
    · contradiction
  · rintro ⟨u,h⟩
    obtain ⟨hu,bits⟩ := (clear_iff v u size).mp h
    have good : v.all balanced 0 (binaryStart a) = true := by
      rw [Array.all_iff_forall]
      rintro i hi ⟨_,lt⟩
      rw [Array.getElem_eq_getD 0]
      exact (balanced_project _).mpr ⟨u ⟨i,lt⟩,hu ⟨i,lt⟩⟩
    rw [size] at bits
    exact ⟨unpack a v,ite_eq_left ⟨good,bits⟩⟩

end Nibble
end Cryptix.CertiAkita.QuadSuccessor
