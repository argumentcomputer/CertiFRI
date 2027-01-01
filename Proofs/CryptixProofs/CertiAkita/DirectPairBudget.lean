import CryptixProofs.CertiAkita.DirectPairSingleMeter

/-!
# Accounting for the five computed evidence programs

All five comparisons use the same recorded circuit, the same
encoding of measured words and the same fixed evidence port.
Each hypothesis is evaluated at that program's time, width and
scalar query reservation.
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

variable {W : Type} [Fintype W]

structure Programs (W : Type) [Fintype W] where
  one : Solo W
  two : Job → Engine W
  shared : ∀ j, (two j).labels = one.labels

namespace Programs

variable (p : Programs W) (C : Strategy W) (front : Front) (x : Input) (s : Array F)
    (data : W → Observation) (t : Threshold)

structure Implements : Prop where
  single : p.one.Computed front s data
  pair : ∀ j, (p.two j).Computed front x s data j

def pairBill (j : Job) := (p.two j).cost j C

theorem pair_queries (j : Job) : (p.pairBill C j).calls = 2*C.calls+j.calls :=
  Engine.calls ..

theorem single_queries : (p.one.cost C).calls = C.calls+1389 := Solo.calls ..

theorem reservations :
    (p.one.cost C).calls = C.calls+1389 ∧
    (p.pairBill C (.digit .first)).calls = 2*C.calls ∧
    (p.pairBill C (.digit .second)).calls = 2*C.calls ∧
    (p.pairBill C (.signed .first)).calls = 2*C.calls ∧
    (p.pairBill C (.signed .second)).calls = 2*C.calls+2266 := by
  simp only [single_queries,pair_queries,Job.calls,Nat.add_zero,and_self]

def price (one two : Cost → ℝ) :=
  one (p.one.cost C) + paid t (fun j => two (p.pairBill C j))

theorem evidence_le (ok : p.Implements front x s data) (one two : Cost → ℝ)
    (oneLimit : SingleLimit s one) (twoLimit : PairLimit s two) :
    single C s front data + paid t (award C front x s data) ≤ p.price C t one two := by
  apply add_le_add (single_bound C p.one ok.single one oneLimit)
  apply paid_mono
  intro j
  rw [← (ok.pair j).probability C]
  exact twoLimit W C j (p.two j) _ ((ok.pair j).bounded C)

end Programs

variable {U V : Type} [Fintype U] [Fintype V]
    (pin : Sequential.Public) {front : Front} {input : W → Packet}
    {later : W → Hash → TraceLine.Claim → Prop} {P : Plan W U V}
    (live : U → V → Array F) {A : Prover Space Digest64 W} {Q : ℕ}
    (t : Threshold) {C : Strategy ((W × U) × V)} {x : Input}

def openCost (T : Trial ((W × U) × V)) (front : Front) (x : Input) :=
  mass T.prover T.queries (unfinished T front x (recover live)) +
    rareKeys T front x (recover live) t

private theorem combine (a b c d e f g : ℝ) (h : b+d ≤ g) :
    a+b+(c+d)+e+f ≤ a+c+g+e+f := by linarith

theorem pinned_metered (ok : pin.input = some x)
    (aligned : Aligned front input later P A Q C x)
    (programs : Programs ((W × U) × V))
    (verified : programs.Implements front x P.setup (work input P live))
    (one two : Cost → ℝ) (singleGame : SingleLimit P.setup one) (pairedGame : PairLimit P.setup two) :
    let T := recorded front input later P A Q
    probability A xor Q (failed pin front input later) ≤
      openCost live t T front x + programs.price C t one two +
      allowance Q + disturbance A Q T.prover Q forget := by
  intro T
  have proof := programs.evidence_le C front x P.setup (work input P live) t verified
    one two singleGame pairedGame
  exact (pinned_outputs pin live t ok aligned).trans (combine _ _ _ _ _ _ _ proof)

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
