import CryptixProofs.CertiAkita.DirectExtractDisturbanceJoint

/-!
# Native recovery for an explicit two-record QROM prover

The procedure records two computational-basis labels on a chosen
trajectory. Its answer and public projection use no extra oracle
queries. The time and space to implement the controlled copies and
decode witnesses remain unpriced. No successful extraction claim
is implicit in the existence of such a procedure.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
open scoped Classical
open Cryptix.CertiFRI.Qrom (QState sqNorm normQ proj measProb IsUnitState IsUnitary
  permUnitary stdOraclePerm isUnitary_permUnitary)
open QuadField (F)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)

open Cryptix.CertiAkita.Direct.Sequential (Public Packet concrete execute)
open QuadField (p)

/-- Both readouts and both decoders are fixed for the experiment.
The second label and decoder can use the exact first result. -/
structure Plan (W L K : Type) where
  first : Read W L
  second : Read (W × L) K
  order : first.round ≤ second.round
  left : L → Array F
  right : L → K → Array F
  wide : Bool
  setup : Array F
  pinned : QuadSetup.Receipt (if wide then 8388608 else 4194304) setup
  radius : ℕ

namespace Plan

variable {W L K : Type} [Fintype W] [Fintype L] [Fintype K] (P : Plan W L K)
    (A : Prover Space Digest64 W) (Q : ℕ) (pin : Public) (front : Front)
    (input : W → Packet) (later : W → Hash → TraceLine.Claim → Prop)

def trial : Trial ((W × L) × K) where
  verifier := concrete front
  input w := input (forget w)
  later w H c := pin.input = some (input (forget w)).x ∧ later (forget w) H c
  decode e i :=
    let w := i.2.2
    match e with
    | .first => P.left w.1.2
    | .second => P.right w.1.2 w.2
  wide := P.wide
  setup := P.setup
  pinned := P.pinned
  radius := P.radius
  prover := record P.second (record P.first A)
  queries := Q

/-- This bound prices readout explicitly in terms of pre-suffix
prediction failures. The predictors are analysis data and are
never supplied to the recovery circuit. -/
theorem native_recovery (after : P.second.round ≤ Q) (room : 2*(2*P.radius) < p)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (g : Hash → L) (k : Hash → L → K) {ε₁ ε₂ : ℝ}
    (firstTail : omission (fun H => miss A P.first H (g H)) ≤ ε₁)
    (secondTail : omission (fun H => conditionalMiss A P.first P.second H (k H)) ≤ ε₂) :
    let T := P.trial A Q pin front input later
    probability A xor Q (fun w H => ∃ c, execute (concrete front) (input w) H = some c ∧
      pin.input = some (input w).x ∧ later w H c) ≤
      mass T.prover T.queries T.recovered + T.overhead a b +
        (2 * Real.sqrt ε₁ + 2 * Real.sqrt ε₂) := by
  let T := P.trial A Q pin front input later
  have bound := T.native_recovery pin front A Q forget input later rfl
    (fun _ => rfl) (fun _ => rfl) room a b ha hb
  exact bound.trans (add_le_add le_rfl
    (two_tail_bound A P.first P.second Q g k P.order after firstTail secondTail))

end Plan
end Cryptix.CertiAkita.Direct.ExtractRegistry.Observation
