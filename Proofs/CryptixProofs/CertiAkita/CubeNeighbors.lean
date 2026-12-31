import CryptixProofs.CertiAkita.Cube

/-!
# The anchor and its eight resampled neighbors

Follow the first subtree at each level. The next subtree starts
with a seed that differs from the anchor only at that level's
coordinate, unless the new draw repeats the original word.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

/-- The resampled words along the first path, with the first occurrence
taking precedence if an axis appears more than once. -/
def replacement : (ds : List Axis) → Coins ds → Seed
  | [], _ => fun _ => 0
  | i :: ds, u =>
    let v : Qrom.Word × Coins ds × Coins ds := u
    Pair.replace i (replacement ds v.2.1) v.1

theorem replacement_avg (ds : List Axis) (i : Axis) (mem : i ∈ ds) (g : Qrom.Word → ℝ) :
    avg (fun u : Coins ds => g (replacement ds u i)) = avg g := by
  induction ds with
  | nil => contradiction
  | cons j ds ih =>
    simp only [coins_avg,replacement,Pair.replace]
    by_cases eq : i = j
    · subst j
      simp only [Function.update_self,avg_const]
    · have rest := ih ((List.mem_cons.mp mem).resolve_left eq)
      simp only [Function.update_of_ne eq,avg_const,rest]

theorem starts (ds : List Axis) (c : Seed) (u : Coins ds) :
    (∃ cs, word ds c u = c :: cs) ∧ (∃ cs, half ds c u = c :: cs) := by
  induction ds generalizing c with
  | nil => exact ⟨⟨[],rfl⟩,⟨[],rfl⟩⟩
  | cons i ds ih =>
    obtain ⟨a,l,r⟩ := u
    obtain ⟨cs,h⟩ := (ih c l).1
    simp only [word,half,h,List.cons_append]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

theorem direct (ds : List Axis) (c : Seed) (u : Coins ds) (i : Axis) (mem : i ∈ ds) :
    let d := Pair.replace i c (replacement ds u i)
    d ∈ word ds c u ∧ d ∈ half ds c u := by
  induction ds generalizing c with
  | nil => contradiction
  | cons j ds ih =>
    obtain ⟨a,l,r⟩ := u
    simp only [replacement,word,half,List.mem_append]
    by_cases eq : i = j
    · subst j
      let d := Pair.replace i c a
      obtain ⟨⟨ys,hy⟩,⟨zs,hz⟩⟩ := starts ds d r
      have same : Pair.replace i (replacement ds l) a i = a := Function.update_self ..
      rw [same]
      exact ⟨.inl (.inr (hy.symm ▸ List.Mem.head ys)),.inr (hz.symm ▸ List.Mem.head zs)⟩
    · have same : Pair.replace j (replacement ds l) a i = replacement ds l i :=
        Function.update_of_ne eq ..
      rw [same]
      have sub := (ih c l ((List.mem_cons.mp mem).resolve_left eq)).1
      exact ⟨.inr sub,.inl sub⟩

def Fresh (ds : List Axis) (c : Seed) (u : Coins ds) :=
  ∀ i : Axis, c i ≠ replacement ds u i

theorem neighbors (c : Seed) (u : Coins axes) (fresh : Fresh axes c u) (i : Axis) :
    ∃ d ∈ half axes c u, ∀ j : Axis, (sample c).get j ≠ (sample d).get j ↔ j = i := by
  refine ⟨_,(direct axes c u i (by simp [axes,Axis])).2,?_⟩
  intro j
  rw [sample,sample,Fp128.get_ofFn,Fp128.get_ofFn,distinct,Pair.replace]
  by_cases eq : j = i
  · subst j
    rw [Function.update_self]
    exact iff_of_true (fresh i) rfl
  · rw [Function.update_of_ne eq]
    simp [eq]

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
