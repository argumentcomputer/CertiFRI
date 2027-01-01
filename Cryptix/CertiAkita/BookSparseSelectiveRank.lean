import Cryptix.CertiAkita.BookSparseBits
import Cryptix.CertiAkita.BookSparseLevelSpec

/-!
# Recover a selected D64 slot from its row

The selective-L2 family uses 11 doubles, so both the sign split and
the rank offset differ from the unfiltered D64 family. This inverse
recovers an admitted slot only. Rejected slots, slots after the last
accepted row, and final word padding need not be recoverable.
-/

namespace Cryptix.CertiAkita.BookSparse

open Fp128

namespace Selective

private structure Parts where
  units : List Bool
  doubles : List Bool
  sign1 : Nat
  sign2 : Nat

private def negative (x : F) := if x == -1 || x == -2 then 1 else 0

private theorem unit_sign (s : Nat) :
    Sparse.isUnit (Sparse.sign s 1) = true ∧ negative (Sparse.sign s 1) = s%2 := by
  rcases show s%2 = 0 ∨ s%2 = 1 by omega with h | h <;> simp only [Sparse.sign,h] <;> decide

private theorem double_sign (s : Nat) :
    Sparse.isUnit (Sparse.sign s 2) = false ∧ Sparse.isDouble (Sparse.sign s 2) = true ∧
    negative (Sparse.sign s 2) = s%2 := by
  rcases show s%2 = 0 ∨ s%2 = 1 by omega with h | h <;> simp only [Sparse.sign,h] <;> decide

private def parts : List F → Parts
  | [] => ⟨[],[],0,0⟩
  | x :: xs =>
    let p := parts xs
    if Sparse.isUnit x then
      ⟨true :: p.units,p.doubles,negative x + 2*p.sign1,p.sign2⟩
    else if Sparse.isDouble x then
      ⟨false :: p.units,true :: p.doubles,p.sign1,negative x + 2*p.sign2⟩
    else
      ⟨false :: p.units,false :: p.doubles,p.sign1,p.sign2⟩

private theorem parts_expand (ys zs : List Bool) (a b : Nat)
    (h : ys.count true + zs.length = ys.length) :
    parts (Sparse.expand ys zs a b) =
      ⟨ys,zs,a % 2^(ys.count true),b % 2^(zs.count true)⟩ := by
  induction ys generalizing zs a b with
  | nil => cases zs <;> simp_all [Sparse.expand,parts,Nat.mod_one]
  | cons y ys ih =>
    cases y with
    | true =>
      simp at h
      rw [Sparse.expand,parts,ih zs (a/2) b (by omega)]
      simp [(unit_sign a).1,(unit_sign a).2,Nat.pow_succ',Nat.mod_mul]
    | false =>
      cases zs with
      | nil =>
        simp at h
        have := List.count_le_length (a := true) (l := ys)
        omega
      | cons z zs =>
        simp at h
        cases z with
        | true =>
          rw [Sparse.expand,parts,ih zs a (b/2) (by omega)]
          simp [(double_sign b).1,(double_sign b).2.1,(double_sign b).2.2,
            Nat.pow_succ',Nat.mod_mul]
        | false =>
          rw [Sparse.expand,parts,ih zs a b (by omega)]
          simp [show Sparse.isUnit 0 = false by decide,show Sparse.isDouble 0 = false by decide]

def rank131 (c : Challenge) : Nat :=
  let p := parts c.row.toList
  let rank := Sparse.rank p.units.reverse + Sparse.choose 64 31 * Sparse.rank p.doubles.reverse
  (p.sign1 + 2^31*p.sign2) + 2^42*rank

theorem rank131_inverse (x : Nat) (hx : x / 2^42 < Mixed.rankSpace 11) :
    rank131 (candidate131 x) = x := by
  rw [Mixed.rankSpace,Mixed.binomial_eq,Mixed.binomial_eq] at hx
  have pos : 0 < Sparse.choose 64 31 := by rw [Sparse.spaces.1]; decide
  have hr : x / 2^42 / Sparse.choose 64 31 < Sparse.choose 33 11 := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
    exact hx
  have hu := Sparse.unrank_spec _ _ _ (Nat.mod_lt (x / 2^42) pos)
  have hd := Sparse.unrank_spec _ _ _ hr
  let ys := (Sparse.unrank 64 31 (x / 2^42 % Sparse.choose 64 31)).reverse
  let zs := (Sparse.unrank 33 11 (x / 2^42 / Sparse.choose 64 31)).reverse
  have len : ys.count true + zs.length = ys.length := by
    simp [ys,zs,Sparse.unrank_length,hu.1]
  have expand : (candidate131 x).row.toList = Sparse.expand ys zs x (x / 2^31) :=
    Mixed.entries_eq 11 x
  simp only [rank131,expand,parts_expand ys zs x (x/2^31) len]
  simp only [ys,zs,List.reverse_reverse,List.count_reverse,hu.1,hd.1,hu.2,hd.2]
  rw [Nat.mod_add_div (x/2^42),← Nat.mod_mul,show 2^31 * 2^11 = 2^42 by decide,
    Nat.mod_add_div]

theorem accepted_injective {x y : Nat} {c : Challenge}
    (hx : accept131? x = some c) (hy : accept131? y = some c) : x = y := by
  obtain ⟨ux,ex,_⟩ := (accept131_iff x c).mp hx
  obtain ⟨uy,ey,_⟩ := (accept131_iff y c).mp hy
  exact (rank131_inverse x ux).symm.trans
    ((congrArg rank131 (ex.trans ey.symm)).trans (rank131_inverse y uy))

theorem filtered_bits {bs : ByteArray} {pool count : Nat} {cs : Array Challenge}
    (ok : filtered? bs pool count = some cs) {c : Challenge} (hc : c ∈ cs) :
    ∃ i, i < pool ∧ strict64 c = true ∧
      ∀ b, b < 131 → (rank131 c).testBit b = bitAt bs (131*i+b) := by
  obtain ⟨h,i,hi,hr,he⟩ := (filtered_valid ok).2.2 c hc
  refine ⟨i,hi,h,?_⟩
  intro b hb
  rw [← he,rank131_inverse _ hr,slot131_bit _ _ _ hb]

end Selective
end Cryptix.CertiAkita.BookSparse
