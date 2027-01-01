import CryptixProofs.CertiAkita.QuadLaneSpace
import CryptixProofs.CertiAkita.DatabaseProgress

/-!
# One adversarially selected signed-unit lane

A prescribed vector is fixed for each seed and index before sampling
the oracle. Only the lane selector is chosen by measuring the quantum
prover. One classical read records that selected answer. This estimate
does not assert correctness of an opening or of a parent response.
-/

noncomputable section
namespace Cryptix.CertiAkita.QuadLane

open Cryptix.CertiBlake2b (Digest64)
open Cryptix.CertiFRI
open LinkDigest (Space blake payload put put_inj put_size toDigest)
open LinkPath (Hash)
open Fp128 (le le_size)
open QuadShell (Challenge)
open QuadRoot (Profile)


open Cryptix.CertiFRI.Oracle (FractionLE OracleComp)
open Qrom (Prover xor probability)
open scoped Classical

set_option exponentiation.threshold 512

abbrev Target := P3.Digest64 → Fin 2048 → Challenge

def mark (target : Target) (z : Space) (d : Digest64) : Prop :=
  ∃ seed i, addr seed i = z ∧ QuadShell.draw d = target seed i

theorem draw_rate (target : Target) (z : Space) :
    FractionLE (mark target z) (1/2^267) := by
  by_cases found : ∃ seed i, addr seed i = z
  · obtain ⟨seed,i,rfl⟩ := found
    apply (QuadShell.draw_rate (target seed i)).mono_left
    rintro d ⟨other,j,eq,hit⟩
    obtain ⟨rfl,rfl⟩ := addr_injective eq
    exact hit
  · apply (FractionLE.false.mono_right (by positivity : (0 : ℝ) ≤ 1/2^267)).mono_left
    rintro d ⟨seed,i,eq,_⟩
    exact found ⟨seed,i,eq⟩

private theorem progress (target : Target) (n : ℕ) :
    Qrom.Progress (Qrom.contains (mark target)) n (1/2^267) where
  nonneg := by positivity
  empty := by
    rintro ⟨z,d,read,_⟩
    cases read
  mono := by
    rintro D D' grow ⟨z,d,read,hit⟩
    exact ⟨z,d,grow z d read,hit⟩
  step := by
    intro D z _ _ clean
    apply (draw_rate target z).mono_left
    rintro d ⟨key,value,read,hit⟩
    by_cases eq : key = z
    · subst key
      rw [Function.update_self,Option.some.injEq] at read
      subst value
      exact hit
    · rw [Function.update_of_ne eq] at read
      exact (clean ⟨key,value,read,hit⟩).elim

def price (Q : ℕ) : ℝ := 8 * ((Q+2 : ℕ) : ℝ)^2 * (1/2^267) + 2/2^512

theorem price_le (Q : ℕ) : price Q ≤ Qrom.Chain.price Q 1 (1/2^267) := by
  unfold price Qrom.Chain.price
  dsimp only
  rw [Nat.cast_one,mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)) le_rfl

variable {W : Type} [Fintype W]

theorem selected_bound (target : Target) (seed : W → P3.Digest64) (index : W → Fin 2048)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H => draw H (seed w) (index w) = target (seed w) (index w)) ≤
      price Q := by
  let f := fun w => addr (seed w) (index w)
  let check : W → OracleComp (fun _ : Space => Digest64) Digest64 :=
    fun w => OracleComp.query (f w)
  let P := fun w H => draw H (seed w) (index w) = target (seed w) (index w)
  have witness : Qrom.witnesses check P (Qrom.contains (mark target)) := by
    intro w H hit D seen
    exact ⟨f w,H (f w),seen _ _ (List.mem_cons_self ..),seed w,index w,rfl,hit⟩
  have small (w : W) : (check w).QueryBound 1 := OracleComp.queryBound_query _
  have bound := Qrom.database_bound check P C xor (addr default 0) Digest64.zero
    Qrom.xor_blank Q 1 small witness (progress target _)
  rw [Qrom.digest_card,Nat.cast_pow,Nat.cast_one,mul_one,Nat.cast_ofNat] at bound
  exact bound

theorem chain_bound (target : Target) (seed : W → P3.Digest64) (index : W → Fin 2048)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H => draw H (seed w) (index w) = target (seed w) (index w)) ≤
      Qrom.Chain.price Q 1 (1/2^267) :=
  (selected_bound target seed index C Q).trans (price_le Q)

theorem profile_bound (p : Profile) (target : P3.Digest64 → Fin p.width → Challenge)
    (seed : W → P3.Digest64) (pick : W → Fin p.width)
    (C : Prover Space Digest64 W) (Q : ℕ) :
    probability C xor Q (fun w H =>
      draw H (seed w) (index p (pick w)) = target (seed w) (pick w)) ≤ price Q := by
  let extend : Target := fun d i =>
    if h : i.val < p.width then target d ⟨i.val,h⟩ else Vector.replicate 256 0
  have same (d : P3.Digest64) (i : Fin p.width) : extend d (index p i) = target d i := by
    unfold extend
    rw [dite_eq_left (show (index p i).val < p.width from i.isLt)]
    exact congrArg (target d) (Fin.ext rfl)
  simpa only [Function.comp_apply,same] using selected_bound extend seed (index p ∘ pick) C Q

end Cryptix.CertiAkita.QuadLane
