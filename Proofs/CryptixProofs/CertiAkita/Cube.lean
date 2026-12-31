import CryptixProofs.CertiAkita.CoordinatePair

/-!
# A recursively sampled word of acceptance measurements

The root seed is sampled separately. Each internal node draws one
fresh coordinate and independent coins for two subtrees. The final
subtree repeats the first subtree's challenge labels. No quantum
state is copied or reset. The half word ends at the central test.
-/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

abbrev Axis := Fin 8

def Coins : List Axis → Type
  | [] => Unit
  | _ :: ds => Qrom.Word × Coins ds × Coins ds

instance finiteCoins : (ds : List Axis) → Fintype (Coins ds)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: ds =>
    let _ := finiteCoins ds
    inferInstanceAs (Fintype (Qrom.Word × Coins ds × Coins ds))

instance nonemptyCoins : (ds : List Axis) → Nonempty (Coins ds)
  | [] => ⟨()⟩
  | _ :: ds =>
    let _ := nonemptyCoins ds
    inferInstanceAs (Nonempty (Qrom.Word × Coins ds × Coins ds))

/-- The product average uses a new independent word and independent
coins at both lower nodes, conditional on the current seed. -/
theorem coins_avg (i : Axis) (ds : List Axis) (f : Coins (i :: ds) → ℝ) :
    avg f = avg fun a : Qrom.Word => avg fun l : Coins ds => avg fun r : Coins ds =>
      f (a,l,r) := by
  exact (avg_prod (fun v : Qrom.Word × Coins ds × Coins ds => f v)).trans
    (congrArg avg (funext fun a => avg_prod (fun p : Coins ds × Coins ds => f (a,p))))

def word : (ds : List Axis) → Seed → Coins ds → List Seed
  | [], c, _ => [c]
  | i :: ds, c, u =>
    let v : Qrom.Word × Coins ds × Coins ds := u
    let first := word ds c v.2.1
    first ++ word ds (Pair.replace i c v.1) v.2.2 ++ first

def half : (ds : List Axis) → Seed → Coins ds → List Seed
  | [], c, _ => [c]
  | i :: ds, c, u =>
    let v : Qrom.Word × Coins ds × Coins ds := u
    word ds c v.2.1 ++ half ds (Pair.replace i c v.1) v.2.2

theorem palindrome (ds : List Axis) (c : Seed) (u : Coins ds) :
    (word ds c u).reverse = word ds c u := by
  induction ds generalizing c with
  | nil => simp [word]
  | cons i ds ih =>
    simp only [word,List.reverse_append,ih,List.append_assoc]

theorem word_length (ds : List Axis) (c : Seed) (u : Coins ds) :
    (word ds c u).length = 3^ds.length := by
  induction ds generalizing c with
  | nil => simp [word]
  | cons i ds ih =>
    simp only [word,List.length_append,ih,List.length_cons,pow_succ]
    omega

theorem half_length (ds : List Axis) (c : Seed) (u : Coins ds) :
    2 * (half ds c u).length = 3^ds.length + 1 := by
  induction ds generalizing c with
  | nil => simp [half]
  | cons i ds ih =>
    let v : Qrom.Word × Coins ds × Coins ds := u
    have h := ih (Pair.replace i c v.1) v.2.2
    dsimp only [v] at h
    simp only [half,List.length_append,word_length,List.length_cons,pow_succ]
    omega

def axes : List Axis := List.finRange 8

theorem costs (c : Seed) (u : Coins axes) :
    (word axes c u).length = 6561 ∧ (half axes c u).length = 3281 := by
  have h := half_length axes c u
  rw [show axes.length = 8 by simp [axes]] at h
  exact ⟨by rw [word_length]; rfl,by omega⟩

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
