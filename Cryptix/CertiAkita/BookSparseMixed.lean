import Cryptix.CertiAkita.UnitShell

/-!
# Mixed weight challenge rows at D = 64

Both mixed shells put the 31 unit signs before the double signs.
Use the short binomial recurrence from UnitShell to scan the colex
positions. Its equivalence to the Pascal decoder is proved below.
-/

namespace Cryptix.CertiAkita.BookSparse.Mixed

open Fp128

def binomial (n k : Nat) := UnitShell.capacity n k / 2^k

theorem binomial_eq (n k : Nat) : binomial n k = Sparse.choose n k := by
  rw [binomial,UnitShell.capacity_eq,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

private def unrank : Nat → Nat → Nat → List Bool
  | 0, _, _ => []
  | n+1, 0, _ => false :: unrank n 0 0
  | n+1, k+1, r =>
    let bound := binomial n (k+1)
    if r < bound then false :: unrank n (k+1) r
    else true :: unrank n k (r - bound)

private theorem unrank_eq (n k r : Nat) : unrank n k r = Sparse.unrank n k r := by
  induction n generalizing k r with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rw [unrank,Sparse.unrank,ih]
    | succ k =>
      rw [unrank,Sparse.unrank]
      dsimp only
      rw [binomial_eq,ih,ih]

def entries (b x : Nat) : List F :=
  let rank := x / 2^(31+b)
  let first := binomial 64 31
  let ys := (unrank 64 31 (rank % first)).reverse
  let zs := (unrank 33 b (rank / first)).reverse
  Sparse.expand ys zs x (x / 2^31)

theorem entries_eq (b x : Nat) :
    entries b x =
      Sparse.expand (Sparse.unrank 64 31 (x / 2^(31+b) % Sparse.choose 64 31)).reverse
        (Sparse.unrank 33 b (x / 2^(31+b) / Sparse.choose 64 31)).reverse x (x / 2^31) := by
  simp only [entries,binomial_eq,unrank_eq]

theorem entries_length (b x : Nat) : (entries b x).length = 64 := by
  rw [entries_eq,Sparse.expand_length,List.length_reverse,Sparse.unrank_length]

def row (b x : Nat) : Vector F 64 :=
  ⟨(entries b x).toArray,by rw [List.size_toArray,entries_length]⟩

theorem row10_eq (x : Nat) : row 10 x = Sparse.candidate x := by
  apply Vector.toArray_inj.mp
  exact congrArg List.toArray (entries_eq 10 x)

def rankSpace (b : Nat) := binomial 64 31 * binomial 33 b

theorem selective_bits : 2^88 < rankSpace 11 ∧ rankSpace 11 < 2^89 := by decide +kernel

theorem entries_valid (b x : Nat) (hx : x / 2^(31+b) < rankSpace b) :
    ((entries b x).filter Sparse.isUnit).length = 31 ∧
      ((entries b x).filter Sparse.isDouble).length = b ∧
      (entries b x).all Sparse.allowed = true := by
  rw [rankSpace,binomial_eq,binomial_eq] at hx
  have pos : 0 < Sparse.choose 64 31 := by rw [Sparse.spaces.1]; decide
  let rank := x / 2^(31+b)
  let ys := (Sparse.unrank 64 31 (rank % Sparse.choose 64 31)).reverse
  let zs := (Sparse.unrank 33 b (rank / Sparse.choose 64 31)).reverse
  have hr : rank / Sparse.choose 64 31 < Sparse.choose 33 b := by
    rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm]
    exact hx
  have hy : ys.count true = 31 := by
    simp only [ys,List.count_reverse]
    exact (Sparse.unrank_spec _ _ _ (Nat.mod_lt _ pos)).1
  have hz : zs.count true = b := by
    simp only [zs,List.count_reverse]
    exact (Sparse.unrank_spec _ _ _ hr).1
  have hv := Sparse.expand_spec ys zs x (x / 2^31) (by
    rw [hy]
    simp [ys,zs,Sparse.unrank_length])
  rw [hy,hz] at hv
  rw [entries_eq]
  exact hv

end Cryptix.CertiAkita.BookSparse.Mixed
