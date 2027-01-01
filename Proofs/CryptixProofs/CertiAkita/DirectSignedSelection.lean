import CryptixProofs.CertiAkita.DirectSignedPairs

/-!
# Selecting a signed table from measured transcripts

Keys retain every answer outside one signed domain and the actual
64-byte seed. The table is a conditional mode of admitted outcomes
at that key. It never sees a lane in its own domain. Any disagreement
is charged by the mass of actual conditional pairs with a concrete
hash or matrix event. This is a probability identity and makes no
efficiency assumption for conditional sampling.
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

namespace Selection

local instance : Inhabited Problem := ⟨empty⟩

variable {W : Type} [Fintype W] (T : Trial W) (x : Input) (front : Front)
    (cells : W → Array F) (e : Edge)

def key (ω : World W) :=
  (rest e ω.1,seedAt front (T.input ω.2.2.2) ω.1 e)

def read (ω : World W) :=
  label front (T.input ω.2.2.2) ω.1 (cells ω.2.2.2) (T.read .first ω) (T.read .second ω) e

def eligible (ω : World W) :=
  (T.input ω.2.2.2).x = x ∧
  Live front (T.input ω.2.2.2) ω.1 (cells ω.2.2.2) (T.read .first ω) (T.read .second ω) e

def data : Samples (World W) (Hash × Digest64) Problem where
  key := key T front e
  read := read T front cells e
  mass ω := if eligible T x front cells e ω then born T.prover T.queries ω else 0
  nonneg ω := by split <;> first | exact born_nonneg .. | exact le_rfl

def registry : SignedMask.Register :=
  fun G d => (data T x front cells e).mode (G,d)

def dispute (ω τ : World W) :=
  eligible T x front cells e ω ∧ eligible T x front cells e τ ∧
  read T front cells e τ ≠ read T front cells e ω ∧
  Clash x e (key T front e ω).2 (read T front cells e τ) (read T front cells e ω)

def pairs (k : Hash × Digest64) :=
  let S := data T x front cells e
  ∑ ω ∈ S.fiber k, ∑ τ ∈ S.fiber k,
    if dispute T x front cells e ω τ then
      born T.prover T.queries ω * born T.prover T.queries τ else 0

def bill :=
  let S := data T x front cells e
  ∑ k ∈ S.keys, pairs T x front cells e k / S.total k

theorem attested {ω : World W} (hit : eligible T x front cells e ω) :
    Attested front (T.input ω.2.2.2) ω.1 (cells ω.2.2.2) (T.read .first ω) (T.read .second ω)
      x e (key T front e ω).2 (read T front cells e ω) := by
  rw [← hit.1]
  exact hit.2.1

theorem valid {ω : World W} (hit : eligible T x front cells e ω) :
    Admitted x e (key T front e ω).2 (read T front cells e ω) :=
  (attested T x front cells e hit).admitted

theorem pair_eq (k : Hash × Digest64) :
    (data T x front cells e).disagree k = pairs T x front cells e k := by
  let S := data T x front cells e
  unfold Samples.disagree
  refine Finset.sum_congr rfl fun ω hw => ?_
  rw [Samples.miss,Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ ht => ?_
  have left : S.key ω = k := by simpa only [Samples.fiber,Finset.mem_filter,Finset.mem_univ,true_and] using hw
  have right : S.key τ = k := by simpa only [Samples.fiber,Finset.mem_filter,Finset.mem_univ,true_and] using ht
  have same : (key T front e τ).2 = (key T front e ω).2 :=
    congrArg Prod.snd (right.trans left.symm)
  by_cases a : eligible T x front cells e ω
  · by_cases b : eligible T x front cells e τ
    · have h : read T front cells e τ ≠ read T front cells e ω →
          Clash x e (key T front e ω).2 (read T front cells e τ) (read T front cells e ω) :=
        clash (same ▸ valid T x front cells e b) (valid T x front cells e a)
      simp only [data,dispute,a,b,ite_true,true_and]
      split
      · next ne => rw [ite_eq_left ⟨ne,h ne⟩]
      · next eq => rw [mul_zero,ite_eq_right (fun ne => eq ne.1)]
    · simp only [data,dispute,b,ite_false,ite_self,false_and,and_false,mul_zero]
  · simp only [data,dispute,a,ite_false,false_and,zero_mul]

theorem bill_bound : (data T x front cells e).loss ≤ bill T x front cells e := by
  apply (data T x front cells e).loss_le.trans
  refine Finset.sum_le_sum fun k _ => ?_
  exact div_le_div_of_nonneg_right (pair_eq T x front cells e k).le
    ((data T x front cells e).total_nonneg k)

def predicted (w : W) (H : Hash) :=
  SignedMask.Bad e (registry T x front cells e) (seedAt front (T.input w) H e) H

theorem predicted_bound :
    probability T.prover xor T.queries (predicted T x front cells e) ≤ QuadLane.price T.queries := by
  have h := SignedMask.bad_bound e (registry T x front cells e)
    (fun w G => seedAt front (T.input w) G e) T.prover T.queries
  simp only [seed_stable] at h
  exact h

theorem charged (ω : World W) :
    (if eligible T x front cells e ω then born T.prover T.queries ω else 0) ≤
      (data T x front cells e).charge ω +
        if predicted T x front cells e ω.2.2.2 ω.1 then born T.prover T.queries ω else 0 := by
  let S := data T x front cells e
  have l := S.charge_nonneg ω
  have p := born_nonneg T.prover T.queries ω
  have nn : 0 ≤ (if predicted T x front cells e ω.2.2.2 ω.1 then
      born T.prover T.queries ω else 0) := by split <;> first | exact p | exact le_rfl
  split
  · next ok =>
    by_cases same : S.read ω = S.mode (S.key ω)
    · have hit : predicted T x front cells e ω.2.2.2 ω.1 := by
        change (S.mode (S.key ω)).saved ≠ (S.mode (S.key ω)).actual ∧
          (S.mode (S.key ω)).Folded e (key T front e ω).2 ω.1
        rw [← same]
        exact ok.2.2
      rw [ite_eq_left hit]
      exact le_add_of_nonneg_left l
    · rw [Samples.charge_ne _ _ same]
      exact (show born T.prover T.queries ω = S.mass ω from (ite_eq_left ok).symm).le.trans
        (le_add_of_nonneg_right nn)
  · exact add_nonneg l nn

theorem bound :
    mass T.prover T.queries (eligible T x front cells e) ≤
      bill T x front cells e + QuadLane.price T.queries := by
  refine le_trans ?_ (add_le_add (bill_bound T x front cells e) (predicted_bound T x front cells e))
  rw [marginal,Samples.loss,mass,mass,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ => charged T x front cells e ω

end Selection

end Cryptix.CertiAkita.Direct.Product.Physical
