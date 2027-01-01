import CryptixProofs.CertiAkita.QuadSuccessorBound
import Cryptix.CertiAkita.QuadSuccessorPlan

/-!
# A base-16 range predicate for an existing signed coefficient

Section 6.1 pairs opposite roots via x(x+1). Four such small
coefficients project affinely onto a signed 16-bit coefficient.
This file proves the local equivalence. In a protocol, an argument
must still bind the four values to the same committed coefficient.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadSuccessor

open QuadField (p F K L scalar model)
open QuadRoot (Profile Key Row Packet)
open QuadPartial (Response Partial)

namespace Nibble

def pair (x : K) := x*(x+1)

def predicate (y : K) := ∏ i : Fin 8, (y - pair (i.val : K))

theorem roots (x : K) :
    predicate (pair x) = 0 ↔ ∃ n : Fin 16, x = (n.val : K)-8 := by
  have factor (i : Fin 8) : pair x - pair (i.val : K) =
      (x-(i.val : K))*(x+(i.val : K)+1) := by unfold pair;ring
  simp only [predicate,factor,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,mul_eq_zero]
  constructor
  · rintro ⟨i,h|h⟩
    · refine ⟨⟨i.val+8,by omega⟩,?_⟩
      rw [sub_eq_zero.mp h]
      simp
    · refine ⟨⟨7-i.val,by omega⟩,?_⟩
      dsimp
      rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
      linear_combination h
  · rintro ⟨n,rfl⟩
    by_cases hn : n.val < 8
    · refine ⟨⟨7-n.val,by omega⟩,.inr ?_⟩
      dsimp
      rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
      ring
    · refine ⟨⟨n.val-8,by omega⟩,.inl ?_⟩
      dsimp
      rw [Nat.cast_sub (by omega),Nat.cast_ofNat,sub_self]

theorem binary (x : F) : pair (scalar x) = 0 ↔ negativeBit x = true := by
  rw [pair,mul_eq_zero,add_eq_zero_iff_eq_neg,negativeBit_iff]
  rfl

def project (c : Fin 4 → K) := c 0 + 16*c 1 + 256*c 2 + 4096*c 3 + 2184

def word (u : Fin 4 → Fin 16) : Fin 65536 :=
  ⟨(u 0).val + 16*(u 1).val + 256*(u 2).val + 4096*(u 3).val,by omega⟩

def splitWord (n : Fin 65536) : Fin 4 → Fin 16 :=
  fun i => ⟨n.val / 16^i.val % 16,by omega⟩

theorem word_split (n : Fin 65536) : word (splitWord n) = n := by
  apply Fin.ext
  change n.val / 1 % 16 + 16*(n.val / 16 % 16) + 256*(n.val / 256 % 16) +
    4096*(n.val / 4096 % 16) = n.val
  omega

def lift (u : Fin 4 → Fin 16) (i : Fin 4) : K := ((u i).val : K)-8

theorem project_lift (u : Fin 4 → Fin 16) :
    project (lift u) = ((word u).val : K)-32768 := by
  simp only [project,lift,word,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem word_iff (x : F) :
    balanced x = true ↔ ∃ n : Fin 65536, scalar x = (n.val : K)-32768 := by
  rw [balanced_iff]
  constructor
  · intro h
    let n : Fin 65536 := ⟨((scalar x).valMinAbs+32768).toNat,by omega⟩
    have eq : (scalar x).valMinAbs = (n.val : ℤ)-32768 := by dsimp [n];omega
    have hx := congrArg (fun z : ℤ => (z : K)) eq
    exact ⟨n,by simpa only [ZMod.coe_valMinAbs,Int.cast_sub,Int.cast_natCast,
      Int.cast_ofNat] using hx⟩
  · rintro ⟨n,eq⟩
    have wide : 65536 < p := by decide +kernel
    have val : (scalar x).valMinAbs = (n.val : ℤ)-32768 := by
      apply (ZMod.valMinAbs_spec _ _).mpr
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
      exact ⟨eq,by constructor <;> omega⟩
    omega

theorem balanced_project (x : F) :
    balanced x = true ↔
      ∃ c, scalar x = project c ∧ ∀ i, predicate (pair (c i)) = 0 := by
  rw [word_iff]
  constructor
  · rintro ⟨n,eq⟩
    refine ⟨lift (splitWord n),?_,fun i => (roots _).mpr ⟨splitWord n i,rfl⟩⟩
    rwa [project_lift,word_split]
  · rintro ⟨c,eq,valid⟩
    have h (i : Fin 4) := (roots _).mp (valid i)
    choose u hu using h
    have same : c = lift u := funext hu
    exact ⟨word u,by rw [eq,same,project_lift]⟩

end Nibble
end Cryptix.CertiAkita.QuadSuccessor
