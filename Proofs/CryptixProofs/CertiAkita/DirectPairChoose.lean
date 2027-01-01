import CryptixProofs.CertiAkita.DirectPairNative
import CryptixProofs.CertiAkita.DirectPairWireCoverage
import CryptixProofs.CertiAkita.DirectPairCheck

/-!
# Extracting one checkable record from a fresh pair

The computation uses a deterministic scan of a bounded list.
The scan reuses the proved setup and tests the complete digest
or actual matrix columns. Its time is charged to the classical
program implementing it. No correctness premise on an arbitrary
conversion from the proof event to a score is needed.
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

open ExtractMeter (Strategy)
open Meter (bits Word)

def valid (s : Array F) (v : Option Output) := ∃ o, v = some o ∧ Score s 8 o

theorem winner {s : Array F} {n : ℕ} {xs : List Output}
    (pin : QuadSetup.Receipt n s) (ok : Wins s 8 xs) : valid s (pickPinned s xs) :=
  (pickPinned_iff pin xs).mpr ok

theorem chosen_code {s : Array F} {n : ℕ} {xs : List Output}
    (pin : QuadSetup.Receipt n s) (covered : Wire.Covered xs) :
    ∃ w, witnessFormat.code (pickPinned s xs) = some w := by
  rw [pickPinned_eq pin]
  cases eq : pick s xs with
  | none => exact ⟨_,witness_none⟩
  | some o => exact (witness_representable _).mpr (covered o (pick_some eq).1)

def submit (front : Front) (x : Input) (s : Array F) (j : Job)
    (a b : Observation) : JointProgram (Option Output) :=
  (primary (compare front b a j)).bind fun out => .pure (pickPinned s (outputs x s out))

theorem submit_exact (front : Front) (x : Input) (s : Array F) (j : Job)
    (a b : Observation) (G : Joint) :
    (submit front x s j a b).run G =
      pickPinned s (outputs x s ((compare front b a j).run (original G))) := by
  rw [submit,OracleComp.run_bind,OracleComp.run_pure,primary_run]

theorem submit_bound (front : Front) (x : Input) (s : Array F) (j : Job) (a b : Observation) :
    (submit front x s j a b).QueryBound j.calls :=
  (primary_bound _ _ (compare_bound front b a j)).bind (m:=0) (fun _ => by trivial)

theorem submit_fits (front : Front) (x : Input) (s : Array F) (j : Job)
    (a b : Observation) (G : Joint) (pin : QuadSetup.derive? x.profile.capacity = some s)
    (allowed : x.allowed) : ∃ w, witnessFormat.code ((submit front x s j a b).run G) = some w := by
  rw [submit_exact]
  exact chosen_code (QuadSetup.derive_receipt pin)
    (Wire.covered_compare x s front b a j (original G) allowed.2.2.2.2.2)

variable {W : Type} [Fintype W] (C : Strategy W) (front : Front) (x : Input)
    (s : Array F) (data : W → Observation) (j : Job)

def success (a b : W) (G : Joint) :=
  valid s ((submit front x s j (data a) (data b)).run G)

omit [Fintype W] in
theorem score_obtained (pin : QuadSetup.derive? x.profile.capacity = some s)
    {a b : W} {G : Joint} (hit : win front x s data j a b G) :
    success front x s data j a b G := by
  rw [success,submit_exact]
  exact winner (QuadSetup.derive_receipt pin) (outputs_score pin hit)

theorem pair_mono {mask : Space → Prop} (R : Selector mask)
    (p q : W → W → Joint → Prop) (h : ∀ a b G, p a b G → q a b G) :
    pairRun R C p ≤ pairRun R C q := by
  rw [pairRun_eq,pairRun_eq]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (born_nonneg ..)
  refine Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun i _ => ?_
  split
  · next ok => rw [ite_eq_left (h _ _ _ ok)]
  · split <;> first | exact le_rfl | exact born_nonneg ..

def award := pairRun j.router C (success front x s data j)

theorem experiment_le (pin : QuadSetup.derive? x.profile.capacity = some s) :
    experiment C front x s data j ≤ award C front x s data j :=
  pair_mono C j.router _ _ fun _ _ _ => score_obtained front x s data j pin

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
