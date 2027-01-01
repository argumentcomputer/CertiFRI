import CryptixProofs.CertiAkita.DirectPairKinds

/-!
# Distinguishing the short-vector and fixed-hash hypotheses

The score for the matrix game requires the explicit difference
vector, the full shared setup, a supported shape and the proved
coefficient and norm bounds. The digest game requires two distinct
inputs. Only a signed comparison is allowed to claim the digest
term. Neither game limit is asserted by the selector theorems.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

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

open ExtractRegistry (Basis)
open Meter (Cost Circuit)

open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)

open ExtractMeter (Strategy keyWidth)
open Meter (Word bits Format)
open Refresh (Threshold)
open OracleReplay (trace trace_length_le)

namespace Games

def oneGame {W : Type} [Fintype W] (s : Array F) (C : Strategy W) (E : Solo W) :=
  C.probability xor (E.cpu.success (kernelResult s))

def pairGame {W : Type} [Fintype W] (j : Job) (C : Strategy W) (E : Engine W)
    (score : Option Output → Prop) :=
  pairRun j.router C (fun a b => E.cpu.success score (E.input a b))

structure KernelLimit (s : Array F) (rate : Cost → ℝ) : Prop where
  single : ∀ {W : Type} [Fintype W] (C : Strategy W) (E : Solo W) (cap : Cost),
    E.BoundedRun C cap → oneGame s C E ≤ rate cap
  pair : ∀ {W : Type} [Fintype W] (j : Job) (C : Strategy W) (E : Engine W) (cap : Cost),
    E.BoundedRun j C cap → pairGame j C E (kernelResult s) ≤ rate cap

def DigestLimit (rate : Cost → ℝ) :=
  ∀ {W : Type} [Fintype W] (e : Edge) (C : Strategy W) (E : Engine W) (cap : Cost),
    E.BoundedRun (.signed e) C cap → pairGame (.signed e) C E hashResult ≤ rate cap

variable {W : Type} [Fintype W] (C : Strategy W)

theorem union {mask : Space → Prop} (R : Selector mask)
    (u v w : W → W → Joint → Prop)
    (cover : ∀ a b G, u a b G → v a b G ∨ w a b G) :
    pairRun R C u ≤ pairRun R C v + pairRun R C w := by
  rw [pairRun_eq,pairRun_eq,pairRun_eq,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (born_nonneg ..)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := born_nonneg C.prover C.calls (join mask J a.1,i)
  split
  · next hit =>
    rcases cover _ _ _ hit with yes|yes
    · rw [ite_eq_left yes]
      split <;> linarith only [h]
    · rw [ite_eq_left yes]
      split <;> linarith only [h]
  · split_ifs <;> linarith only [h]

variable {front : Front} {s : Array F} {x : Input} {data : W → Observation}

theorem one {n : ℕ} (pin : QuadSetup.Receipt n s) (E : Solo W)
    (ok : E.Computed front s data) : single C s front data ≤ oneGame s C E := by
  unfold single oneGame Meter.Circuit.probability probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ =>
    Cryptix.CertiFRI.Qrom.measProb_mono ?_ _) (by positivity)
  intro i good
  obtain ⟨tr,run,_,value⟩ := ok i.2.2 H
  exact ⟨tr,_,run,value,audit_kernel pin front (data i.2.2) H good⟩

theorem digit {n : ℕ} (pin : QuadSetup.Receipt n s) (e : Edge)
    (E : Engine W) (ok : E.Computed front x s data (.digit e)) :
    award C front x s data (.digit e) ≤ pairGame (.digit e) C E (kernelResult s) := by
  apply pair_mono
  intro a b G hit
  obtain ⟨tr,run,_,value⟩ := ok a b G
  exact ⟨tr,_,run,value,digit_kernel pin front x e (data a) (data b) G hit⟩

theorem signed (e : Edge) (E : Engine W) (ok : E.Computed front x s data (.signed e)) :
    award C front x s data (.signed e) ≤
      pairGame (.signed e) C E (kernelResult s) + pairGame (.signed e) C E hashResult := by
  rw [← ok.probability C]
  apply union
  rintro a b G ⟨tr,out,run,returning,solved⟩
  rcases solved with kernel|digest
  · exact .inl ⟨tr,out,run,returning,kernel⟩
  · exact .inr ⟨tr,out,run,returning,digest⟩

end Games

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
