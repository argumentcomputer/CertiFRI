import CryptixProofs.CertiAkita.QuadSetupCut

/-!
# Canonical coordinates and arbitrary-length prefixes

The page and local acceptance rank of a coefficient are its
quotient and remainder modulo 4096. Successful derivation at one
length implies success at every shorter length with exactly the
corresponding output prefix.
-/

namespace Cryptix.CertiAkita.QuadSetup

open QuadField (p F)


variable {xof : Xof} {m n k : Nat} {out xs : Array F}

theorem coordinate (live : k < n) :
    k / pageSize < pages n ∧ k % pageSize < width n (k / pageSize) := by
  unfold width pages pageSize
  omega

theorem deriveWith_get (hit : deriveWith? xof n = some out) (live : k < n) :
    out[k]? = (chunk xof n (k / pageSize))[k % pageSize]? := by
  let i := k / pageSize
  let j := k % pageSize
  have addr : i * pageSize + j = k := by unfold i j pageSize; omega
  have page : i < pages n := (coordinate live).1
  have within : j < width n i := (coordinate live).2
  have read := deriveWith_page hit page
  have values := ((pageWith_iff ..).mp read).2
  have size := deriveWith_size hit
  have bound : j < min (i*pageSize+width n i) out.size - i*pageSize := by omega
  change out[k]? = (words xof i (width n i))[j]?
  rw [← values,Array.getElem?_toList,Array.getElem?_extract,ite_eq_left bound,addr]

theorem shared (coherent : Coherent xof) (le : m ≤ n)
    (short : deriveWith? xof m = some xs) (long : deriveWith? xof n = some out)
    (live : k < m) : xs[k]? = out[k]? := by
  have valid := Nat.lt_of_lt_of_le live le
  have ok := ((deriveWith_iff ..).mp long).1.2 _ (coordinate valid).1
  have cut := (ok.prefix coherent (width_mono _ le)).2
  rw [deriveWith_get short live,deriveWith_get long valid,chunk,chunk,← cut,
    List.getElem?_take_of_lt (coordinate live).2]

theorem common_prefix (coherent : Coherent xof) (le : m ≤ n)
    (short : deriveWith? xof m = some xs) (long : deriveWith? xof n = some out) :
    out.extract 0 m = xs := by
  have shortLen := deriveWith_size short
  have longLen := deriveWith_size long
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_extract,Nat.zero_add,Nat.sub_zero,longLen,Nat.min_eq_left le]
  split
  · exact (shared coherent le short long (by assumption)).symm
  · exact (Array.getElem?_eq_none (by omega)).symm

theorem deriveWith_prefix (coherent : Coherent xof) (long : deriveWith? xof n = some out)
    (le : m ≤ n) : deriveWith? xof m = some (out.extract 0 m) := by
  have valid := ((deriveWith_iff ..).mp long).1.prefix coherent le
  have short : deriveWith? xof m = some (fields xof m (pages m)).toArray :=
    (deriveWith_iff ..).mpr ⟨valid,List.toList_toArray⟩
  rw [common_prefix coherent le short long]
  exact short

theorem derive_prefix (long : derive? n = some out) (le : m ≤ n) :
    derive? m = some (out.extract 0 m) :=
  deriveWith_prefix shake_coherent long le

theorem prefix_eq (short : derive? m = some xs) (long : derive? n = some out) (le : m ≤ n) :
    out.extract 0 m = xs :=
  common_prefix shake_coherent le short long

theorem derive_unique (h : deriveWith? xof n = some xs)
    (g : deriveWith? xof n = some out) : xs = out :=
  Option.some.inj (h.symm.trans g)

end Cryptix.CertiAkita.QuadSetup
