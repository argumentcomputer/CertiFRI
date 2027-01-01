import CryptixProofs.CertiAkita.LinkBitsState

/-!
# Incremental construction of one byte lookup table

At bit b the lower 2^b entries are complete. The routine appends the
same entries with r^(8j+b) added, preserving every existing slot.
-/

noncomputable section
namespace Cryptix.CertiAkita.LinkKernel

open Fp128 (F)
open Fp128.Ext (scalar)
open BookSum (K scalar_zero scalar_add scalar_mul)

def bytePoly (r : K) (j n x : ℕ) : K :=
  ∑ b ∈ Finset.range n, if x.testBit b then r^(j*8+b) else 0

theorem byte_low (r : K) (j n x : ℕ) (small : x < 2^n) :
    bytePoly r j (n+1) x = bytePoly r j n x := by
  rw [bytePoly,Finset.sum_range_succ,Nat.testBit_lt_two_pow small]
  simp [bytePoly]

theorem byte_high (r : K) (j n x : ℕ) (small : x < 2^n) :
    bytePoly r j (n+1) (2^n + x) = bytePoly r j n x + r^(j*8+n) := by
  rw [bytePoly,Finset.sum_range_succ,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow small]
  simp only [Bool.not_false,↓reduceIte,bytePoly,add_left_inj]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hb)]

private theorem push (xs : Array F) (v : F) (i : ℕ) :
    (xs.push v).getD i 0 = if i = xs.size then v else xs.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_push]
  split <;> simp [Array.getD_eq_getD_getElem?]

def grow (base : ℕ) (p : F) (xs : Array F) (n : ℕ) : Array F :=
  (List.range n).foldl (fun a i => a.push (a.getD (base+i) 0 + p)) xs

theorem grow_spec (base : ℕ) (p : F) (xs : Array F) (n : ℕ) (live : base+n ≤ xs.size) :
    (grow base p xs n).size = xs.size+n ∧
    (∀ i, i < xs.size → (grow base p xs n).getD i 0 = xs.getD i 0) ∧
    ∀ i, i < n → (grow base p xs n).getD (xs.size+i) 0 = xs.getD (base+i) 0 + p := by
  induction n with
  | zero => simp [grow]
  | succ n ih =>
    obtain ⟨len,keep,upper⟩ := ih (by omega)
    have step : grow base p xs (n+1) =
        (grow base p xs n).push ((grow base p xs n).getD (base+n) 0 + p) := by
      rw [grow,List.range_succ,List.foldl_append]
      rfl
    rw [step,Array.size_push,len]
    refine ⟨rfl,?_,?_⟩
    · intro i hi
      rw [push,len,ite_eq_right (by omega : i ≠ xs.size+n),keep i hi]
    · intro i hi
      rw [push,len]
      by_cases eq : i = n
      · subst i
        rw [ite_eq_left rfl,keep _ (by omega)]
      · rw [ite_eq_right (by omega : xs.size+i ≠ xs.size+n),upper _ (by omega)]

abbrev ByteState := Array F × F

def byteStep (r : F) (j : ℕ) (s : ByteState) (b : ℕ) : ByteState :=
  (grow (j*256) s.2 s.1 (2^b),s.2*r)

def byte (r : F) (j : ℕ) (s : ByteState) (n : ℕ) : ByteState :=
  (List.range n).foldl (byteStep r j) (s.1.push 0,s.2)

theorem byte_spec (r : F) (j : ℕ) (s : ByteState) (size : s.1.size = j*256)
    (pow : scalar s.2 = scalar r ^ (j*8)) (n : ℕ) :
    (byte r j s n).1.size = j*256 + 2^n ∧
    scalar (byte r j s n).2 = scalar r ^ (j*8+n) ∧
    (∀ i, i < j*256 → (byte r j s n).1.getD i 0 = s.1.getD i 0) ∧
    ∀ x, x < 2^n → scalar ((byte r j s n).1.getD (j*256+x) 0) = bytePoly (scalar r) j n x := by
  induction n with
  | zero =>
    change (s.1.push 0).size = _ ∧ scalar s.2 = _ ∧
      (∀ i, i < j*256 → (s.1.push 0).getD i 0 = s.1.getD i 0) ∧
      ∀ x, x < 2^0 → scalar ((s.1.push 0).getD (j*256+x) 0) = _
    refine ⟨by rw [Array.size_push,size,pow_zero],pow,?_,?_⟩
    · intro i hi
      rw [push,size,ite_eq_right (Nat.ne_of_lt hi)]
    · intro x hx
      obtain rfl : x = 0 := by omega
      rw [push,size,Nat.add_zero,ite_eq_left rfl]
      simp [scalar_zero,bytePoly]
  | succ n ih =>
    obtain ⟨len,power,keep,entries⟩ := ih
    have step : byte r j s (n+1) = byteStep r j (byte r j s n) n := by
      rw [byte,List.range_succ,List.foldl_append]
      rfl
    obtain ⟨expanded,saved,inserted⟩ :=
      grow_spec (j*256) (byte r j s n).2 (byte r j s n).1 (2^n) (Nat.le_of_eq len.symm)
    rw [step]
    simp only [byteStep]
    refine ⟨?_,?_,?_,?_⟩
    · rw [expanded,len,Nat.pow_succ]
      omega
    · rw [scalar_mul,power,← pow_succ,Nat.add_assoc]
    · intro i hi
      have live : i < (byte r j s n).1.size := by
        rw [len]
        exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
      exact (saved i live).trans (keep i hi)
    · intro x hx
      by_cases small : x < 2^n
      · rw [saved _ (by omega),entries _ small,byte_low _ _ _ _ small]
      · let y := x - 2^n
        rw [Nat.pow_succ] at hx
        have hy : y < 2^n := by dsimp only [y]; omega
        have splitAt : x = 2^n + y := by dsimp only [y]; omega
        rw [len] at inserted
        rw [splitAt,← Nat.add_assoc (j*256) (2^n) y,inserted _ hy,
          scalar_add,power,entries _ hy,byte_high _ _ _ _ hy]

end Cryptix.CertiAkita.LinkKernel
