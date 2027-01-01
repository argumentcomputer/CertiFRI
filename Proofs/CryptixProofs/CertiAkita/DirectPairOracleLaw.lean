import CryptixProofs.CertiAkita.DirectPairOracleMeasure

/-!
# Joint probability for the remeasured pair

A uniform oracle on the extended port is equivalent to independent
uniform tables H and J. Both circuit instances start from their own
basis initialization. They see H and the masked table respectively.
The winning predicate can inspect both measured work words and the
single joint table. Its implementation is a separate charge.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Gate Cost)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Reg Tape Strategy keyWidth)
open OracleSplit (join)
open scoped Classical

variable {W : Type} {mask : Space → Prop}

open ExtractRegistry (state Basis World born)

def jointEquiv : (Hash × Hash) ≃ ((Bool × Space) → Digest64) where
  toFun tables := joint tables.1 tables.2
  invFun oracle := (fun z => oracle (false,z),fun z => oracle (true,z))
  left_inv _ := rfl
  right_inv oracle := by
    funext ⟨b,z⟩
    cases b <;> rfl

private theorem uniform_split {X Y : Type} [Fintype X] [Fintype Y] (e : (X × X) ≃ Y)
    (f : Y → ℝ) :
    (1 / (Fintype.card Y : ℝ)) * ∑ y, f y =
    ∑ x, ∑ z, (1 / (Fintype.card X : ℝ)) * ((1 / (Fintype.card X : ℝ)) * f (e (x,z))) := by
  rw [← Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,← Equiv.sum_comp e,
    Fintype.sum_prod_type]
  simp only [one_div,mul_inv_rev,Finset.mul_sum,mul_assoc]

private theorem collect_words {X B : Type} [Fintype X] [Fintype B]
    (m : ℝ) (v : B → ℝ) (w : X → B → ℝ) (P : X → B → B → Prop) :
    (∑ z, m * (m * (∑ a, v a * ∑ b, if P z a b then w z b else 0))) =
    ∑ a, m * v a * ∑ z, ∑ b, if P z a b then m * w z b else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun b _ => ?_
  split <;> ring

variable [Fintype W]

def pairRun (R : Selector mask) (C : Strategy W)
    (win : W → W → ((Bool × Space) → Digest64) → Prop) : ℝ :=
  (1 / (Fintype.card ((Bool × Space) → Digest64) : ℝ)) *
    ∑ oracle : (Bool × Space) → Digest64,
      measurePair R C (fun z => oracle (false,z)) (fun z => oracle (true,z))
        (fun u v => win u v oracle)

theorem pairRun_eq (R : Selector mask) (C : Strategy W)
    (win : W → W → ((Bool × Space) → Digest64) → Prop) :
    pairRun R C win =
    ∑ a : World W, born C.prover C.calls a * ∑ J : Hash, ∑ i : Basis W,
      if win a.2.2.2 i.2.2 (joint a.1 J) then
        born C.prover C.calls (OracleSplit.join mask J a.1,i) else 0 := by
  rw [pairRun,uniform_split jointEquiv]
  conv => rhs; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  simp only [measurePair_eq]
  exact collect_words (1 / (Fintype.card Hash : ℝ))
    (fun i : Basis W => ‖state C.prover C.calls H i‖^2)
    (fun J i => ‖state C.prover C.calls (OracleSplit.join mask J H) i‖^2)
    (fun J a i => win a.2.2 i.2.2 (joint H J))

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
