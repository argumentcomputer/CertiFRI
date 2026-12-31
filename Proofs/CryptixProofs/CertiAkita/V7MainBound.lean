import CryptixProofs.CertiAkita.V7MainMark

/-!
# Conditional recording estimates for the fourth and fifth draws

Both bounds apply to an adaptive output of the original scalar prover.
Their side information uses the complement of the selected oracle keys
for precisely the challenge being analyzed.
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

def incident₄ (P : Side sys extra 4 → BeforeAlpha → Fp5Model → Prop)
    (w : W) (T : World sys extra) :=
  ∃ a hdr π, attempt w = some a ∧ Loaded sys extra vk outside a b T hdr π ∧
    P (Restriction.outside (embed sys extra 4) T)
      (info sys extra vk outside a T hdr π) (alpha sys extra vk outside a T π)

def incident₅ (P : Side sys extra 5 → BeforeZeta → Fp5Model → Prop)
    (w : W) (T : World sys extra) :=
  ∃ a hdr π, attempt w = some a ∧ Loaded sys extra vk outside a b T hdr π ∧
    P (Restriction.outside (embed sys extra 5) T)
      (info sys extra vk outside a T hdr π,π.quotientCommit,alpha sys extra vk outside a T π)
      (zeta sys extra vk outside a T π)

variable [Fintype W] (A : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ)
  (fixed : FixedKey.check (Profile.capped sys) b = true) {ε : ℝ} (positive : 0 ≤ ε)
attribute [local irreducible] Qrom.probability Chain.price Chain.book OpeningDraw.read41
include fixed positive

theorem fourth_bound (P : Side sys extra 4 → BeforeAlpha → Fp5Model → Prop)
    (small : ∀ G c, FractionLE (P G c) ε) :
    Qrom.probability A Qrom.xor Q (incident₄ sys extra b vk outside attempt P) ≤
      Chain.price Q 5 ε := by
  let x : Keys sys extra := .inr (((),Cryptix.CertiBlake2b.Digest64.zero),0)
  refine Restriction.conditioned (embed sys extra 4) A Qrom.xor Q _ _ x (seed ..) ?_
  intro G U _ read M
  let fs := fun u => steps₄ sys extra vk outside (input attempt (read u)) G
  let test := fun ms => marked (P G) (parse₄ sys extra vk outside G ms)
  have bound := Chain.estimate (prev sys extra) 4 test fs (G (seed sys extra 4)) M Q
    positive (fun _ _ => rate _ _ positive (small G))
    (fun u => copied₄ sys extra vk outside (input attempt (read u)) G) (fun _ => rfl)
  refine le_trans ?_ bound
  unfold Qrom.probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => ?_) (by positivity)
  apply measProb_mono
  rintro u ⟨a,hdr,π,selected,ok,bad⟩
  rw [Restriction.outside_merge] at bad
  have same : input attempt (read u.2.2) = a := by rw [input,selected,Option.getD_some]
  unfold Chain.hit fs
  rw [same]
  exact fourth_hit sys extra vk outside b F a fixed G (P G) ok bad

theorem fifth_bound (P : Side sys extra 5 → BeforeZeta → Fp5Model → Prop)
    (small : ∀ G c, FractionLE (P G c) ε) :
    Qrom.probability A Qrom.xor Q (incident₅ sys extra b vk outside attempt P) ≤
      Chain.price Q 6 ε := by
  let x : Keys sys extra := .inr (((),Cryptix.CertiBlake2b.Digest64.zero),0)
  refine Restriction.conditioned (embed sys extra 5) A Qrom.xor Q _ _ x (seed ..) ?_
  intro G U _ read M
  let fs := fun u => steps₅ sys extra vk outside (input attempt (read u)) G
  let test := fun ms => marked (P G) (parse₅ sys extra vk outside G ms)
  have bound := Chain.estimate (prev sys extra) 5 test fs (G (seed sys extra 5)) M Q
    positive (fun _ _ => rate _ _ positive (small G))
    (fun u => copied₅ sys extra vk outside (input attempt (read u)) G) (fun _ => rfl)
  refine le_trans ?_ bound
  unfold Qrom.probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun F _ => ?_) (by positivity)
  apply measProb_mono
  rintro u ⟨a,hdr,π,selected,ok,bad⟩
  rw [Restriction.outside_merge] at bad
  have same : input attempt (read u.2.2) = a := by rw [input,selected,Option.getD_some]
  unfold Chain.hit fs
  rw [same]
  exact fifth_hit sys extra vk outside b F a fixed G (P G) ok bad

end Cryptix.CertiAkita.V7.PrefixChain
