import CryptixProofs.CertiAkita.CubeNeighbors
import Mathlib.Data.List.OfFn

/-! # The 3,281 positions visited before and including the central projection -/

noncomputable section
namespace Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.Program
open scoped InnerProductSpace Classical

private def tabulate {n : ℕ} (cs : List Seed) (h : cs.length = n) : Fin n → Seed :=
  fun j => cs.get (j.cast h.symm)

private theorem tabulate_eq {n : ℕ} (cs : List Seed) (h : cs.length = n) :
    List.ofFn (tabulate cs h) = cs := by
  subst n
  exact List.ofFn_get cs

def tape (c : Seed) (u : Coins axes) : Fin (3280+1) → Seed :=
  tabulate (half axes c u) (costs c u).2

theorem tape_eq (c : Seed) (u : Coins axes) : List.ofFn (tape c u) = half axes c u :=
  tabulate_eq _ _

attribute [local irreducible] tape

theorem anchor (c : Seed) (u : Coins axes) : tape c u 0 = c := by
  obtain ⟨cs,first⟩ := (starts axes c u).2
  have same := (tape_eq c u).trans first
  rw [List.ofFn_succ] at same
  exact (List.cons.inj same).1

theorem neighbor (c : Seed) (u : Coins axes) (fresh : Fresh axes c u) (i : Axis) :
    ∃ j : Fin (3280+1), ∀ k : Axis, (sample c).get k ≠ (sample (tape c u j)).get k ↔ k = i := by
  obtain ⟨d,mem,varies⟩ := neighbors c u fresh i
  rw [←tape_eq,List.mem_ofFn] at mem
  obtain ⟨j,rfl⟩ := mem
  exact ⟨j,varies⟩

end Cryptix.CertiAkita.Quantum.Track.Adaptive.Cube
