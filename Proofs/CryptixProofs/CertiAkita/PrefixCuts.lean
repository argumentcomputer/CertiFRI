import CryptixProofs.CertiAkita.LinkedBound
import CryptixProofs.CertiAkita.PrefixTests

/-!
# Splitting a tagged log at each of the four test sites

The ordinal fixes which test is run. These helpers use the list
geometry alone and permit repeated messages.
-/

namespace Cryptix.CertiAkita.OracleReplay.Tagged

variable {q : ℕ}

structure Parts (p : Params q) (tries : ℕ) where
  root : Entry p tries
  img : Entry p tries
  mix : Entry p tries
  last : Entry p tries
  ranges : List (Entry p tries)
  fused : List (Entry p tries)

namespace Parts

variable {p : Params q} {tries : ℕ} (s : Parts p tries)

def log := [s.root,s.img] ++ s.ranges ++ [s.mix] ++ s.fused ++ [s.last]

variable [NeZero q]

def rs := s.ranges.map (fun e => digit q e.2 0)

def table (resolve : Resolver p) := resolve (imagesView p tries s.img)

def clean (resolve : Resolver p) := ¬ occurs (prefixTest p tries resolve) s.log

variable {resolve : Resolver p} (hc : s.clean resolve)
  (len : s.ranges.length = p.tail+2)

include hc in
theorem images_clean :
    ¬imageHit p (cmView p tries s.root) (openingView p tries s.root)
      (pointView p tries s.root) (valueView p tries s.root) (rootView p tries s.root)
      (s.table resolve) s.img.2 := by
  intro hit
  apply hc
  exact ⟨[s.root],s.img.1,s.img.2,s.ranges ++ s.mix :: (s.fused ++ [s.last]),
    by simp [log,List.append_assoc],hit⟩

include hc len

theorem range_clean {pre post : List (Entry p tries)} {e : Entry p tries}
    (cut : s.ranges = pre ++ e :: post) :
    ¬ rangeTest p tries s.img (s.table resolve) pre e.1 e.2 := by
  intro hit
  have lt : pre.length < p.tail+2 := by rw [cut,List.length_append,List.length_cons] at len; omega
  apply hc
  refine ⟨s.root::s.img::pre,e.1,e.2,post ++ s.mix :: (s.fused ++ [s.last]),
    by simp [log,cut,List.append_assoc],?_⟩
  rw [prefixTest]
  dsimp only
  rw [ite_eq_left lt]
  exact hit

theorem mix_clean :
    ¬ mixingTest p tries s.root s.img (s.table resolve) s.rs s.mix.1 s.mix.2 := by
  intro hit
  apply hc
  refine ⟨s.root::s.img::s.ranges,s.mix.1,s.mix.2,s.fused ++ [s.last],
    by simp [log,List.append_assoc],?_⟩
  rw [prefixTest]
  simp only [← len, lt_self_iff_false, ↓reduceIte, List.take_length, List.drop_length]
  exact hit

theorem fused_clean {pre post : List (Entry p tries)} {e : Entry p tries}
    (cut : s.fused = pre ++ e :: post) :
    ¬ fusedTest p tries s.root s.img s.mix (s.table resolve) s.rs pre e.1 e.2 := by
  intro hit
  apply hc
  refine ⟨s.root::s.img::(s.ranges ++ s.mix :: pre),e.1,e.2,post ++ [s.last],
    by simp [log,cut,List.append_assoc],?_⟩
  have le : p.tail+2 ≤ (s.ranges ++ s.mix :: pre).length := by
    rw [List.length_append, len]
    exact Nat.le_add_right _ _
  rw [prefixTest]
  dsimp only
  rw [ite_eq_right (not_lt.mpr le), ← len, List.take_left, List.drop_left]
  exact hit

end Parts
end Cryptix.CertiAkita.OracleReplay.Tagged
