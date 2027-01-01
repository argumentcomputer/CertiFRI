import CryptixProofs.CertiAkita.DirectExtractAttemptsHistory

/-!
# Resolving the hidden failure histories in the shared law

Each geometric failure factor expands as a sum over the actual fresh
digest and measured work word. As a result, the cost of a particular
history can depend on every failed callback, even if its success
record and stopping time coincide with another history's.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Attempts

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Strategy keyWidth refreshTicks)
open Extract (Site Draw Replies)
open Shallow.ShellAdvantage.Shared (Delays count)
open scoped Classical

open Cryptix.CertiFRI.Oracle.Program (avg)

variable {W : Type} [Fintype W] (v : Site) (A : Strategy W) (C : Callback W) (H : Hash)

def passes (i : Fin v.width) (z : Draw W) :=
  changed v (fill v H) i z.1 = true ∧
  C.result z.2 (adjusted v H (fill v H) i z.1) = true

def atom (i : Fin v.width) (z : Draw W) :=
  Extract.anchor A.prover A.calls (fun _ _ => True)
    (Function.update H (v.addr i) z.1) z.2 / Fintype.card Digest64

theorem atom_sum (i : Fin v.width) : (∑ z, atom v A H i z) = 1 := by
  have unit (G : Hash) : Extract.acceptAt A.prover A.calls (fun _ _ => True) G = 1 := by
    simp only [Extract.acceptAt,measProb,sqNorm,proj,ite_true]
    exact Qrom.Reprogram.before_unit A.prover Qrom.xor G A.calls
  rw [Fintype.sum_prod_type]
  simp only [atom,←Finset.sum_div,Extract.anchor_sum,unit,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem accepted (i : Fin v.width) (z : Draw W) :
    attemptMass v A C H (fill v H) i z =
      if passes v C H i z then atom v A H i z else 0 := by
  rw [attempt_eq]
  have choose : passes v C H i z ↔
      QuadShell.draw z.1 ≠ QuadShell.draw (H (v.addr i)) ∧
      C.pass z.2 (Function.update H (v.addr i) z.1) := by
    rw [passes,changed_iff,adjusted_eq,C.result_eq,Callback.pass]
  by_cases same : QuadShell.draw z.1 = QuadShell.draw (H (v.addr i))
  · have no : ¬ passes v C H i z := fun h => (choose.mp h).1 same
    rw [ite_eq_right no,Extract.fresh,ite_eq_left same]
  rw [Extract.fresh,ite_eq_right same]
  by_cases good : C.pass z.2 (Function.update H (v.addr i) z.1)
  · rw [ite_eq_left (choose.mpr ⟨same,good⟩)]
    simp only [atom,Extract.anchor,proj,ite_eq_left good,ite_true]
  · rw [ite_eq_right (fun h => good (choose.mp h).2)]
    simp only [Extract.anchor,proj,ite_eq_right good,norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero,zero_div]

def failed (i : Fin v.width) (z : Draw W) :=
  if passes v C H i z then 0 else atom v A H i z

theorem failed_sum (i : Fin v.width) :
    (∑ z, failed v A C H i z) = 1 - chance v A C H i := by
  rw [eq_sub_iff_add_eq,chance,←Finset.sum_add_distrib,←atom_sum v A H i]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [failed,accepted]
  split <;> simp

variable {R : ℕ} (d : Delays v.width R) (w : W) (zs : Replies W v)

/-- One actual digest and measured word for each unsuccessful restart. -/
abbrev Misses (W : Type) (v : Site) {R : ℕ} (d : Delays v.width R) :=
  ∀ i, Fin (d i).val → Draw W

def paths (bad : Misses W v d) :=
  if count d ≤ R then initialMass A C H w *
    ∏ i, ((∏ j, failed v A C H i (bad i j)) *
      attemptMass v A C H (fill v H) i (zs i)) else 0

theorem marginal :
    (∑ bad : Misses W v d, paths v A C H d w zs bad) =
      Extract.weight A.prover A.calls v C.pass H d w zs := by
  unfold paths Extract.weight
  by_cases cap : count d ≤ R
  · simp only [ite_eq_left cap,←Finset.mul_sum,initial_eq,attempt_eq]
    have row (i : Fin v.width) :
        (1-Extract.chance A.prover A.calls v C.pass H i)^(d i).val *
            Extract.fresh A.prover A.calls v C.pass H i (zs i) =
          ∑ f : Fin (d i).val → Draw W, (∏ j, failed v A C H i (f j)) *
            Extract.fresh A.prover A.calls v C.pass H i (zs i) := by
      rw [←Finset.sum_mul,← Fintype.prod_sum (κ := fun _ : Fin (d i).val => Draw W)
        (fun _ z => failed v A C H i z)]
      simp only [failed_sum,chance_eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    simp_rw [row]
    rw [Fintype.prod_sum]
  · simp only [ite_eq_right cap,Finset.sum_const_zero]

theorem expanded (R : ℕ) : collected v A C R =
    avg fun G => ∑ d : Delays v.width R, ∑ w, ∑ zs, ∑ bad : Misses W v d,
      paths v A C G d w zs bad := by
  simp only [marginal,retained]

end Cryptix.CertiAkita.Direct.Attempts
