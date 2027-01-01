import CryptixProofs.CertiAkita.DirectExtractRegistryRows
import CryptixProofs.CertiAkita.QuadSetup
import CryptixProofs.CertiAkita.DirectExtractRegistryFibers

/-!
# The actual final Born state as a source of two shadow registries

A world includes the oracle and the complete measured computational
basis, even when the accepted packet depends only on part of the
work register. The two readouts belong to the same world. An extractor
must supply their recovery procedure and account for intermediate
measurements. The modal selection itself is noncomputable.
-/
noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractRegistry
open scoped Classical

open DigitCheck (Edge Shape Ticket)
open QuadField (p F scalar)
open Cryptix.CertiAkita.Direct.Sequential (Record Book Packet Ran Owed Conclusions Surround)
open TraceLine (Hash)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover probability xor)

open Cryptix.CertiFRI.Qrom (measProb sqNorm proj runWithOracle permOracleV)
open Cryptix.CertiAkita.Direct.Sequential (select omitEdge)

abbrev Basis (W : Type) := Space × Digest64 × W
abbrev World (W : Type) := Hash × Basis W

variable {W : Type} [Fintype W]

def state (A : Prover Space Digest64 W) (Q : ℕ) (H : Hash) :=
  A.step Q (runWithOracle H A.step (permOracleV xor) A.init Q)

def born (A : Prover Space Digest64 W) (Q : ℕ) (ω : World W) :=
  (1 / (Fintype.card Hash : ℝ)) * ‖state A Q ω.1 ω.2‖ ^ 2

theorem born_nonneg (A : Prover Space Digest64 W) (Q : ℕ) (ω : World W) :
    0 ≤ born A Q ω := by unfold born;positivity

def mass (A : Prover Space Digest64 W) (Q : ℕ) (P : World W → Prop) : ℝ :=
  ∑ ω, if P ω then born A Q ω else 0

theorem marginal (A : Prover Space Digest64 W) (Q : ℕ) (P : W → Hash → Prop) :
    probability A xor Q P = mass A Q (fun ω => P ω.2.2.2 ω.1) := by
  rw [mass,Fintype.sum_prod_type,probability,Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [measProb,sqNorm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : P i.2.2 H
  · rw [ite_eq_left h,proj,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,proj,ite_eq_right h,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]

structure Trial (W : Type) [Fintype W] where
  verifier : Surround
  input : W → Packet
  later : W → Hash → TraceLine.Claim → Prop
  decode : Edge → Basis W → Array F
  wide : Bool
  setup : Array F
  pinned : QuadSetup.Receipt (if wide then 8388608 else 4194304) setup
  radius : ℕ
  prover : Prover Space Digest64 W
  queries : ℕ

namespace Trial

variable (T : Trial W)

/-- A decoder sees only the measured basis. It cannot use unmetered
oracle calls or the full oracle table in postprocessing. -/
def read (e : Edge) (ω : World W) := T.decode e ω.2

def image (e : Edge) (ω : World W) : Image :=
  ((select T.verifier (T.input ω.2.2.2) ω.1 e).map (fun z => z.header.next)).getD default

def visible (e : Edge) (ω : World W) :=
  (omitEdge e (TraceLine.view ω.1),T.image e ω)

/-- Acceptance at the verifier and the same final continuation used
by the direct QROM reduction. -/
def takes (ω : World W) (r : Record) :=
  Ran T.verifier (T.input ω.2.2.2) ω.1 r ∧ T.later ω.2.2.2 ω.1 r.output

def held (e : Edge) (ω : World W) :=
  Matches ⟨e,T.wide⟩ T.setup T.radius (T.image e ω) (T.read e ω)

/-- One-shot checks on actual measured output vectors. The weak
bound here can be wider than the final signed alphabet. -/
def explains (ω : World W) (r : Record) :=
  r.left.wide = T.wide ∧ r.right.wide = T.wide ∧
  T.held .first ω ∧ T.held .second ω ∧
  DigitCheck.Opened r.left.schema (T.read .first ω) r.firstValues ∧
  DigitCheck.Opened r.right.schema (T.read .second ω) r.secondValues ∧
  TraceLine.Correct (T.read .second ω) r.output

def active (ω : World W) := ∃ r, T.takes ω r ∧ T.explains ω r

def samples (e : Edge) : Samples (World W) (Hash × Image) (Array F) where
  key := T.visible e
  read := T.read e
  mass ω := if T.active ω then born T.prover T.queries ω else 0
  nonneg ω := by
    split
    · exact born_nonneg ..
    · exact le_rfl

def registry : Book := fun e G row => (T.samples e).mode (G,row)

/-- The book can only use the masked oracle and public commitment.
In particular, it has no access to the measured sample identifier. -/
theorem registered (e : Edge) (ω : World W) :
    Sequential.lookup T.registry e ω.1 (T.image e ω) =
      (T.samples e).mode ((T.samples e).key ω) := rfl

theorem same_view (e : Edge) {x y : World W}
    (eq : (T.samples e).key x = (T.samples e).key y) :
    omitEdge e (TraceLine.view x.1) = omitEdge e (TraceLine.view y.1) ∧
    T.image e x = T.image e y := Prod.mk.inj eq

theorem conflict (e : Edge) (room : 2*(2*T.radius) < p) {x y : World W}
    (first : T.active x) (second : T.active y)
    (same : (T.samples e).key x = (T.samples e).key y) (diff : T.read e x ≠ T.read e y) :
    Conflict ⟨e,T.wide⟩ T.setup T.radius (T.read e x) (T.read e y) := by
  have held (w : World W) (ok : T.active w) : T.held e w := by
    obtain ⟨r,_,_,_,a,b,_⟩ := ok
    cases e
    · exact a
    · exact b
  have a := held x first
  have b := held y second
  unfold Trial.held at a b
  rw [(T.same_view e same).2] at a
  exact binding room a b diff

end Trial

end Cryptix.CertiAkita.Direct.ExtractRegistry
