import CryptixProofs.CertiAkita.V7WireReduction
import CryptixProofs.CertiAkita.OracleLocal

/-!
# One v7-only prover for the residual left by APQ2

The selected left table is fixed before the v7 experiment. There is
no acceptance premise for this prover. Its event checks a covered
v7 attempt using the physical transcript, with no APQ2 acceptance
or APQ2 opening supplied. Only the information bound uses the change
of basis. The matrix witness remains on the original tagged circuit.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

open OuterAir
variable (sys : System5) (b : BatchBounds) (vk : Digest64)
  (permit : Public.Statement → Bool) (s : FirstFold.Setup)
  (ctx : Reply → OuterGkr.Context) (table : Public.Resolver)
  {W : Type} (packet : W → ByteArray) (attempt : W → Option Sponge.Attempt)

variable [Fintype W] (extra : ℕ) (outside : Table) (Q : ℕ)

def spare : Right sys extra :=
  rest (Profile.capped sys) extra (.inl (.node default default))
    (tree_size _ _ (.node default default) trivial)

def initial : Public.Domain := .inl (Public.fallback,OuterAir.Key.blank 9)

abbrev Register (W : Type) :=
  Qrom.Local.Register Public.Domain (Right sys extra) Reply W

variable (A : Qrom.Prover (Domain sys extra) Reply W)

def pureInner (H : Public.Hash) :=
  Qrom.Local.isolate A Qrom.xor Q initial (spare sys extra) H

def innerScore (H : Public.Hash) :=
  Qrom.probability (pureInner sys extra Q A H) Qrom.xor Q
    (fun u G => inner sys b vk attempt extra outside (Qrom.Local.output u) G)

attribute [local irreducible] Qrom.probability Qrom.Local.isolate

theorem average :
    Qrom.probability A Qrom.xor Q (fun w H => inner sys b vk attempt extra outside w (H ∘ Sum.inr)) =
      (1/(Fintype.card Public.Hash:ℝ)) * ∑ H, innerScore sys b vk attempt extra outside Q A H := by
  unfold innerScore pureInner
  exact Qrom.Local.average A Qrom.xor Q initial (spare sys extra) (inner sys b vk attempt extra outside)

theorem isolated (assigned : Public.Assigned permit s table) :
    ∃ h : Public.Hash,
    Qrom.probability A Qrom.xor Q (attemptBad sys b vk permit s ctx packet attempt extra outside) ≤
      Qrom.probability A Qrom.xor Q (fun w H => Public.found s ctx table packet w (H ∘ Sum.inl)) +
        21/256 * Pinned.target Q + innerScore sys b vk attempt extra outside Q A h := by
  obtain ⟨h,upper⟩ := Qrom.Local.exists_table A Qrom.xor Q initial (spare sys extra)
    (inner sys b vk attempt extra outside)
  unfold innerScore pureInner
  exact ⟨h,(actual sys b vk permit s ctx table packet attempt extra outside Q A assigned).trans
    (add_le_add le_rfl upper)⟩

/-- This is the open inner-only estimate. It quantifies over all
adaptive outputs, hence also over the particular pure prover above. -/
def InnerLimit (ε : ℝ) :=
  ∀ (U : Type) [Fintype U] (body : U → Option Sponge.Attempt)
    (adv : Qrom.Prover (Right sys extra) Reply U),
    Qrom.probability adv Qrom.xor Q (inner sys b vk body extra outside) ≤ ε

theorem apply_limit {ε : ℝ} (bound : InnerLimit sys b vk extra outside Q ε)
    (h : Public.Hash) :
    innerScore sys b vk attempt extra outside Q A h ≤ ε :=
  bound _ (attempt ∘ Qrom.Local.output) (pureInner sys extra Q A h)

end Cryptix.CertiAkita.V7.WireHash
