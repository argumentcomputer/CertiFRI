import CryptixProofs.CertiAkita.DirectControlAssemble

/-!
# Total mass of all valid records and the empty result

The admission check only issues the original lane answers.
For any fixed oracle the successful packed labels are disjoint.
Together with the empty result they account for all probability.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Control

open Cryptix.CertiFRI.Qrom (QState IsUnitary permUnitary stdOraclePerm)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Strategy)
open Qrom (xor Prover probability)
open Fork.Tail (observed)
open scoped Classical
open Fork.Tail (Index width Output Replies Cache Calls Selector Accepted cacheOf cache_lane
  controllerMass pack atSeed chance fresh addr replace)
open Direct.Tail.Replay (Route)
open Fork.Tail.Budget (atom failed accepted)
open QuadField (F)

open Cryptix.CertiFRI.Oracle.Program (avg avg_add avg_mono avg_const avg_prod)

variable {W : Type} [Fintype W] {a : Profile} {seed : Selector W}
    {P : W → Hash → Prop} {q : ℕ} (j : Judge a seed P q) (C : Strategy W)

def accounted (a : Profile) (seed : Selector W) (H : Hash) (v : Option (Output W a)) :=
  indicator none v + ∑ w, ∑ zs, indicator (some (pack a (seed w H) H w zs)) v

theorem count_record (H : Hash) (w : W) (zs : Replies W a) :
    accounted a seed H (some (pack a (seed w H) H w zs)) = 1 := by
  rw [accounted,Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · simp [indicator,pack]
  · intro x _ off
    exact Finset.sum_eq_zero fun _ _ =>
      ite_eq_right fun e => off (congrArg Prod.fst (Option.some.inj e)).symm

theorem count_none (H : Hash) : accounted a seed H none = 1 := by
  simp [accounted,indicator]

theorem count_release (H : Hash) (w : W) (z : Option (Replies W a)) :
    accounted a seed H (release (w,j.out w H) z) = 1 := by
  rw [Judge.out_eq]
  by_cases ok : P w H
  · rw [ite_eq_left ok]
    cases z with
    | none => exact count_none H
    | some zs => exact count_record H w zs
  · rw [ite_eq_right ok]
    exact count_none H

theorem assemble_total {n : ℕ} {T : Law (Ticket a) (Option (Replies W a))}
    (has : Can n T) (H : Hash) : assemble j C T () H (accounted a seed H) = 1 := by
  rw [assemble,issued]
  refine Eq.trans ?_ (expect_const C H 1)
  apply congrArg (expect C H)
  funext w
  refine Eq.trans ?_ (has.constant (useTicket (w,j.out w H)) H 1)
  exact congrArg (T _ H) (funext (count_release j H w))

theorem total_mass {Z : Type} [Fintype Z] (B : Strategy Z) (out : Z → Option (Output W a))
    (R : ℕ) (law : Exact C seed P R Z B out) (H : Hash)
    (all : expect B H (accounted a seed H ∘ out) = 1) :
    expect B H (indicator none ∘ out) +
      (∑ w, ∑ zs, controllerMass C.prover C.calls a seed P R H w zs) = 1 := by
  simp_rw [← law H]
  simp only [expect_eq,Function.comp_apply,accounted,mul_add,Finset.mul_sum,
    Finset.sum_add_distrib] at all ⊢
  refine Eq.trans ?_ all
  congr 1
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Cryptix.CertiAkita.Direct.Control
