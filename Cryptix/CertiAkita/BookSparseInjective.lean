import Cryptix.CertiAkita.BookSparseBits
import Cryptix.CertiAkita.BookSparseLevel

/-!
# Lossless unfiltered challenge messages

Equality of the rows implies equality of every tape bit, including
the bits shared across bytes at a D128 slot boundary. This result
is restricted to the unfiltered layouts.
-/

namespace Cryptix.CertiAkita.BookSparse

private theorem rows_eq {n : Nat} {f g : Fin n → Challenge} {cs : Array Challenge}
    (hx : some (Array.ofFn f) = some cs) (hy : some (Array.ofFn g) = some cs)
    (i : Fin n) : (f i).row = (g i).row := by
  have eq := (Option.some.inj hx).trans (Option.some.inj hy).symm
  have h := congrArg (fun arr : Array Challenge => arr[i.val]?) eq
  apply congrArg Challenge.row
  simpa [Array.getElem?_ofFn,i.isLt] using h

theorem candidate28_injective {xs ys : ByteArray} {i : Nat}
    (h : (candidate28 xs i).row = (candidate28 ys i).row) :
    slot28 xs i = slot28 ys i := by
  rw [candidate28_row,candidate28_row] at h
  have he := Vector.toArray_inj.mp h
  rw [← row28_rank xs i,← row28_rank ys i,he]

theorem candidate30_injective {xs ys : ByteArray} {i : Nat}
    (h : (candidate30 xs i).row = (candidate30 ys i).row) :
    slot30 xs i = slot30 ys i := by
  have he : row30 xs i = row30 ys i := Vector.toArray_inj.mp h
  apply Fin.ext
  rw [← row30_rank xs i,← row30_rank ys i,he]

private theorem mixed_injective {k : Nat} {xs ys : ByteArray} {cs : Array Challenge}
    (sx : xs.size = k*16) (sy : ys.size = k*16)
    (hx : some (Array.ofFn (n := k) fun i => candidate28 xs i.val) = some cs)
    (hy : some (Array.ofFn (n := k) fun i => candidate28 ys i.val) = some cs) :
    xs = ys := by
  apply tape_ext (sx.trans sy.symm)
  intro j hj
  have e : slot28 xs (j/128) = slot28 ys (j/128) :=
    candidate28_injective (rows_eq hx hy ⟨j/128,by omega⟩)
  have hj' : j%128 < 128 := Nat.mod_lt _ (by decide)
  rw [← Nat.div_add_mod j 128,← slot28_bit xs (j/128) _ hj',← slot28_bit ys (j/128) _ hj',e]

private theorem units_injective {xs ys : ByteArray} {cs : Array Challenge} {k len : Nat}
    (sx : xs.size = len) (sy : ys.size = len) (aligned : k*129 = 8*len)
    (hx : some (Array.ofFn (n := k) fun i => candidate30 xs i.val) = some cs)
    (hy : some (Array.ofFn (n := k) fun i => candidate30 ys i.val) = some cs) :
    xs = ys := by
  apply tape_ext (sx.trans sy.symm)
  intro j hj
  have e : slot30 xs (j/129) = slot30 ys (j/129) :=
    candidate30_injective (rows_eq hx hy ⟨j/129,by omega⟩)
  have hj' : j%129 < 129 := Nat.mod_lt _ (by decide)
  rw [← Nat.div_add_mod j 129,← slot30_bit xs (j/129) _ hj',← slot30_bit ys (j/129) _ hj',e]

theorem decode_injective {n : Nat} {xs ys : ByteArray} {cs : Array Challenge}
    (hx : decode? n xs = some cs) (hy : decode? n ys = some cs) :
    xs = ys := by
  have sx := (accepted n xs).mp (by rw [hx]; rfl)
  have sy := (accepted n ys).mp (by rw [hy]; rfl)
  rcases sx with a | a | a
  · have b : n = 30 ∧ ys.size = 16512 := by omega
    rw [decode?,ite_eq_left a] at hx
    rw [decode?,ite_eq_left b] at hy
    exact units_injective (k := 1024) a.2 b.2 sizes.2.2.2.2.2 hx hy
  · have b : n = 28 ∧ ys.size = 8192 := by omega
    have na : ¬ (n = 30 ∧ xs.size = 16512) := by omega
    have nb : ¬ (n = 30 ∧ ys.size = 16512) := by omega
    rw [decode?,ite_eq_right na,ite_eq_left a] at hx
    rw [decode?,ite_eq_right nb,ite_eq_left b] at hy
    exact mixed_injective (k := 512) a.2 b.2 hx hy
  · have b : n = 32 ∧ ys.size = 33024 := by omega
    have ax : ¬ (n = 30 ∧ xs.size = 16512) := by omega
    have ay : ¬ (n = 30 ∧ ys.size = 16512) := by omega
    have bx : ¬ (n = 28 ∧ xs.size = 8192) := by omega
    have by' : ¬ (n = 28 ∧ ys.size = 8192) := by omega
    rw [decode?,ite_eq_right ax,ite_eq_right bx,ite_eq_left a] at hx
    rw [decode?,ite_eq_right ay,ite_eq_right by',ite_eq_left b] at hy
    exact units_injective (k := 2048) a.2 b.2 sizes32.2.2 hx hy

theorem Layout.mixed64_injective {k : Nat} {xs ys : ByteArray} {cs : Array Challenge}
    (hx : (Layout.mixed64 k).read? xs = some cs)
    (hy : (Layout.mixed64 k).read? ys = some cs) : xs = ys := by
  simp only [Layout.read?] at hx hy
  split at hx
  · next sx =>
    split at hy
    · next sy => exact mixed_injective sx sy hx hy
    · contradiction
  · contradiction

end Cryptix.CertiAkita.BookSparse
