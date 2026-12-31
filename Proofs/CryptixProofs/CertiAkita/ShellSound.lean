import CryptixProofs.CertiAkita.ShellRowNative
import CryptixProofs.CertiAkita.ShellTrace

/-!
# Query bound for the packed folding rows of a shallow schedule

The verifier may choose the next level, link and lane after every
response. A hit is equality of packed row outputs on unequal inputs
at any site whose challenges the verifier requests. This is a folding
lemma for a fixed assignment of two rows per address. A full argument
must bind its actual inputs to that assignment.
-/

noncomputable section
namespace Cryptix.CertiAkita.Shallow

open Fp128 Fp128.UnitShell Cryptix.CertiBlake2b
open OracleReplay (trace)
open Separation.Shell (Blocks)
open scoped Classical

structure Comparison (p : Profile) where
  width : ℕ
  fits : width ≤ 2^64
  lhs : Blocks p width
  rhs : Blocks p width

variable {α W : Type} (p : Plan) (cmp : ∀ x : Site p, Comparison (atSite p x))

def claim (x : Site p) : Test (atSite p x) :=
  ShellRow.test _ (cmp x).fits (cmp x).lhs (cmp x).rhs

def sameRow (x : Site p) (H : Lane p → Digest64) :=
  let a := cmp x
  let ds := fun i : Fin a.width => H (x,Fin.castLE a.fits i)
  ShellRow.fold (atSite p x) ds a.lhs = ShellRow.fold (atSite p x) ds a.rhs ∧ a.lhs ≠ a.rhs

theorem row_iff (x : Site p) (H : Lane p → Digest64) :
    sameRow p cmp x H ↔ (claim p cmp x).holds (fun i => H (x,i)) :=
  (ShellRow.site_iff p x (cmp x).fits (cmp x).lhs (cmp x).rhs H).symm

attribute [local irreducible] blake ShellRow.fold ShellRow.collision Test.holds

theorem native_row (x : Site p) :
    sameRow p cmp x (blake p ∘ address p) ↔
      ShellRow.collision p x.1 x.2 (cmp x).fits (cmp x).lhs (cmp x).rhs = true :=
  (row_iff p cmp x _).trans (ShellRow.native_collision p x _ _ _).symm

variable (verifier : W → ScalarProgram p α)

def hitRow (w : W) (H : Lane p → Digest64) :=
  ∃ k d, (k,d) ∈ trace (H ∘ (address p).symm) (verifier w) ∧ sameRow p cmp (site p k) H

theorem hit_iff (w : W) (H : Lane p → Digest64) :
    hitRow p cmp verifier w H ↔ badTrace p (claim p cmp) verifier w H := by
  unfold hitRow badTrace
  exact exists_congr fun k => exists_congr fun _ => and_congr_right fun _ =>
    row_iff p cmp (site p k) H

theorem native_hit (w : W) :
    hitRow p cmp verifier w (blake p ∘ address p) ↔
      ∃ k d, (k,d) ∈ trace (blake p) (verifier w) ∧
        let a := cmp (site p k)
        ShellRow.collision p (site p k).1 (site p k).2 a.fits a.lhs a.rhs = true := by
  have e : (blake p ∘ address p) ∘ (address p).symm = blake p := by
    funext k
    exact congrArg (blake p) ((address p).apply_symm_apply k)
  rw [hitRow,e]
  exact exists_congr fun k => exists_congr fun _ => and_congr_right fun _ =>
    native_row p cmp (site p k)

variable [Fintype W] (A : Qrom.Prover (Lane p) Digest64 W) (Q Nv : ℕ)
  (budget : ∀ w, (verifier w).QueryBound Nv)
include budget

theorem row_bound :
    Qrom.probability A Qrom.xor Q (hitRow p cmp verifier) ≤
      33/256 * (((Q+Nv+1:ℕ):ℝ) / 2^128)^2 := by
  have e : hitRow p cmp verifier = badTrace p (claim p cmp) verifier :=
    funext fun w => funext fun H => propext (hit_iff p cmp verifier w H)
  rw [e]
  exact trace_bound p _ verifier A Q Nv budget

theorem row_at_64 (limit : Q+Nv+1 ≤ 2^64) :
    Qrom.probability A Qrom.xor Q (hitRow p cmp verifier) ≤ 1/2^130 := by
  have h : ((Q+Nv+1:ℕ):ℝ) ≤ 2^64 := by exact_mod_cast limit
  refine (row_bound p cmp verifier A Q Nv budget).trans ?_
  calc
    _ ≤ 33/256 * ((2:ℝ)^64/2^128)^2 := by gcongr
    _ ≤ _ := by norm_num

end Cryptix.CertiAkita.Shallow
