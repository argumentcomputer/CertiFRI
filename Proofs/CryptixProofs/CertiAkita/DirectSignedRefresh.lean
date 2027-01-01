import CryptixProofs.CertiAkita.DirectSignedCounts

/-!
# Independent completion of a shared outside oracle

Fix one outside view. Replacing all hidden entries by an
independent table samples the entire fiber uniformly. The proof
uses an involution on two tables. It requires neither a positive
acceptance probability nor sampling a prescribed output key.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open ExtractRegistry.Observation (Plan forget)
open SignedMask (Problem rest)

namespace Refresh

variable (mask : Space → Prop)

def swap (a : Hash × Hash) :=
  (join mask a.2 a.1,join mask a.1 a.2)

theorem swap_twice (v : Hash × Hash) : swap mask (swap mask v) = v := by
  apply Prod.ext <;> funext z
  · by_cases ok : mask z <;> simp [swap,join,ok]
  · by_cases ok : mask z <;> simp [swap,join,ok]

def perm : Equiv.Perm (Hash × Hash) :=
  ⟨swap mask,swap mask,swap_twice mask,swap_twice mask⟩

theorem same_view {G H : Hash} (eq : hide mask G = hide mask H) (F : Hash) :
    join mask F G = join mask F H := by
  funext z
  by_cases localKey : mask z
  · simp only [join,ite_eq_left localKey]
  · have atZ := congrFun eq z
    simpa only [join,hide,ite_eq_right localKey] using atZ

def outsideMass (k : Hash) :=
  ∑ H : Hash, if hide mask H = k then (1:ℝ)/(Fintype.card Hash:ℝ) else 0

theorem outside_nonneg (k : Hash) : 0 ≤ outsideMass mask k := by
  apply Finset.sum_nonneg
  intro i _
  split <;> positivity

theorem outside_pos (H : Hash) : 0 < outsideMass mask (hide mask H) := by
  refine Finset.sum_pos' (fun i _ => ?_) ⟨H,Finset.mem_univ _,?_⟩
  · split <;> positivity
  · rw [ite_eq_left rfl];positivity

theorem unconditioned (f : Hash → ℝ) :
    (∑ G : Hash, ∑ J : Hash, f (join mask J G)) =
      (Fintype.card Hash:ℝ) * ∑ G, f G := by
  have eq := Equiv.sum_comp (perm mask) (fun p => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  change (∑ G : Hash, ∑ J : Hash, f (join mask J G)) = ∑ G : Hash, ∑ _ : Hash, f G at eq
  rw [eq,Finset.sum_comm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem complete (H : Hash) (f : Hash → ℝ) :
    (∑ J, f (join mask J H)) * outsideMass mask (hide mask H) =
      ∑ G, if hide mask G = hide mask H then f G else 0 := by
  let g := fun G => if hide mask G = hide mask H then f G else 0
  have paired (G : Hash) :
      (∑ J, f (join mask J H)) *
        (if hide mask G = hide mask H then (1:ℝ)/Fintype.card Hash else 0) =
      (1/(Fintype.card Hash:ℝ)) * ∑ J, g (join mask J G) := by
    by_cases eq : hide mask G = hide mask H
    · simp only [g,OracleSplit.fixed_view,ite_eq_left eq]
      rw [mul_comm]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun J _ => congrArg f (same_view mask eq J).symm)
    · simp only [g,OracleSplit.fixed_view,ite_eq_right eq,mul_zero,Finset.sum_const_zero]
  rw [outsideMass,Finset.mul_sum]
  simp only [paired,← Finset.mul_sum]
  rw [unconditioned,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]

open ExtractRegistry (Basis)
variable {W : Type}

theorem complete_world [Fintype W] (H : Hash) (f : World W → ℝ) :
    (∑ J, ∑ i : Basis W, f (join mask J H,i)) * outsideMass mask (hide mask H) =
      ∑ z : World W, if hide mask z.1 = hide mask H then f z else 0 := by
  rw [complete mask H (fun G => ∑ i, f (G,i)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases eq : hide mask G = hide mask H
  · simp only [ite_eq_left eq]
  · simp only [ite_eq_right eq,Finset.sum_const_zero]

end Refresh

end Cryptix.CertiAkita.Direct.Product.Physical
