import CryptixProofs.CertiAkita.V7ChainMark

/-!
# Bounds for arbitrary rare sets at the β and γ positions

Freeze only the complement for the round being analyzed. The prover
still acts on the whole scalar oracle and can choose both the header
and pinned values after its last query. Both events refer to the
actual reached fields of this same prover.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.PrefixChain

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiWHIR.Hop3Air
open WireHash (Reply Right Table span)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash
open Cryptix.CertiAkita.Qrom
open PinDraw (World Pre Valid)
open Qrom.Chain (Address Row)
open Physical (Key)

open Cryptix.CertiFRI.Oracle (FractionLE)

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
  (outside : Table) {W : Type} (attempt : W → Option Sponge.Attempt)

def input (w : W) := (attempt w).getD Checked.empty

def incident₂ (P : Side sys extra 2 → Context → Fp5Model → Prop) (w : W) (T : World sys extra) :=
  ∃ a, attempt w = some a ∧ Ready sys extra b vk outside a T ∧
    P (Restriction.outside (embed sys extra 2) T) (data sys extra vk outside a T)
      (beta sys extra vk outside a T)

def incident₃ (P : Side sys extra 3 → Context × Fp5Model → Fp5Model → Prop)
    (w : W) (T : World sys extra) :=
  ∃ a, attempt w = some a ∧ Ready sys extra b vk outside a T ∧
    P (Restriction.outside (embed sys extra 3) T)
      (data sys extra vk outside a T,beta sys extra vk outside a T)
      (gamma sys extra vk outside a T)

variable [Fintype W] (A : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ)
  (fixed : FixedKey.check (Profile.capped sys) b = true) {ε : ℝ} (positive : 0 ≤ ε)
attribute [local irreducible] Qrom.probability Chain.price Chain.book OpeningDraw.read41
include fixed positive

theorem second_bound (P : Side sys extra 2 → Context → Fp5Model → Prop)
    (small : ∀ G c, FractionLE (P G c) ε) :
    Qrom.probability A Qrom.xor Q (incident₂ sys extra b vk outside attempt P) ≤
      Chain.price Q 3 ε := by
  let x : Keys sys extra := .inr (((),Cryptix.CertiBlake2b.Digest64.zero),0)
  refine Restriction.conditioned (embed sys extra 2) A Qrom.xor Q _ _ x (seed ..) ?_
  intro G U _ read M
  let fs := fun u => steps₂ sys extra vk (input attempt (read u))
  let test := fun ms => marked (P G) (parse₂ sys extra vk outside G ms)
  have bound := Chain.estimate (prev sys extra) 2 test fs (G (seed sys extra 2)) M Q
    positive (fun _ _ => rate _ _ positive (small G))
    (fun u => copied₂ sys extra vk (input attempt (read u))) (fun _ => rfl)
  refine le_trans ?_ bound
  unfold Qrom.probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => ?_) (by positivity)
  apply measProb_mono
  rintro u ⟨a,selected,ok,bad⟩
  rw [Restriction.outside_merge] at bad
  have same : input attempt (read u.2.2) = a := by rw [input,selected,Option.getD_some]
  unfold Chain.hit fs
  rw [same]
  exact second_hit sys extra vk outside b F a fixed G (P G) ok bad

theorem third_bound (P : Side sys extra 3 → Context × Fp5Model → Fp5Model → Prop)
    (small : ∀ G c, FractionLE (P G c) ε) :
    Qrom.probability A Qrom.xor Q (incident₃ sys extra b vk outside attempt P) ≤
      Chain.price Q 4 ε := by
  let x : Keys sys extra := .inr (((),Cryptix.CertiBlake2b.Digest64.zero),0)
  refine Restriction.conditioned (embed sys extra 3) A Qrom.xor Q _ _ x (seed ..) ?_
  intro G U _ read M
  let fs := fun u => steps₃ sys extra vk outside (input attempt (read u)) G
  let test := fun ms => marked (P G) (parse₃ sys extra vk outside G ms)
  have bound := Chain.estimate (prev sys extra) 3 test fs (G (seed sys extra 3)) M Q
    positive (fun _ _ => rate _ _ positive (small G))
    (fun u => copied₃ sys extra vk outside (input attempt (read u)) G) (fun _ => rfl)
  refine le_trans ?_ bound
  unfold Qrom.probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => ?_) (by positivity)
  apply measProb_mono
  rintro u ⟨a,selected,ok,bad⟩
  rw [Restriction.outside_merge] at bad
  have same : input attempt (read u.2.2) = a := by rw [input,selected,Option.getD_some]
  unfold Chain.hit fs
  rw [same]
  exact third_hit sys extra vk outside b F a fixed G (P G) ok bad

end Cryptix.CertiAkita.V7.PrefixChain
