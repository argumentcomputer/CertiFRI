import CryptixProofs.CertiAkita.V7Scalar
import CryptixProofs.CertiAkita.ResponseEquivDigest

/-!
# The key-selected witness game with single 512-bit queries

The schedule and numerical checks use only the decoded key and
public limits. A measured packet may fail to decode. Malformed
outputs never contribute to acceptance. An accepted attempt is
covered by the actual batch and trace-row checks, so the cost for
the logical verifier is fixed before the quantum experiment.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Checked

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.PcsRbr Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Exec Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Qrom.ResponseEquiv
open scoped Classical Cryptix.CertiAkita.V7.Sponge

abbrev D := Cryptix.CertiBlake2b.Digest64

variable (sys : System5) (b : BatchBounds)

abbrev Index := Sponge.Scalar (Profile.capped sys) b

def usage := Sponge.calls (Profile.capped sys) b

def blank : Index sys b := (⟨.other (.node default default),trivial⟩,0)

def empty : Sponge.Attempt := ⟨⟨⟨#[],#[]⟩,#[]⟩,#[]⟩

def oracle (H : Index sys b → D) :=
  Sponge.oracle (Profile.capped sys) b (Sponge.blocks (Profile.capped sys) b (toP3Digest ∘ H))

def Good (bdy : Sponge.Attempt) :=
  BatchHasWitness starkModel (Profile.capped sys) bdy

variable (init : Digest64)

def Accepted (a : Sponge.Attempt) (H : Index sys b → D) :=
  Profile.covered sys b a = true ∧
  batchPinnedPrunedSpongeAccepts init starkModel (Profile.capped sys) true (oracle sys b H) a = true

theorem coverage (a : Sponge.Attempt) (fit : Profile.covered sys b a = true) :
    BatchCoveredPinned (Profile.capped sys) b.toBounds a := by
  obtain ⟨h,r⟩ := (Profile.covered_iff ..).mp fit
  exact ⟨Admissible.batchCoveredOk_sound h,Admissible.rowBudgetOk_sound r⟩

variable {W : Type} (attempt : W → Option Sponge.Attempt)

def bad (w : W) (H : Index sys b → D) :=
  ∃ a, attempt w = some a ∧ Accepted sys b init a H ∧ ¬ Good sys a

theorem to_forged (w : W) (H : Index sys b → D) (h : bad sys b init attempt w H) :
    Sponge.forged (Profile.capped sys) b init ((attempt w).getD empty)
      (Sponge.blocks (Profile.capped sys) b (toP3Digest ∘ H)) := by
  obtain ⟨a,read,⟨fit,yes⟩,missing⟩ := h
  rw [read,Option.getD_some]
  exact ⟨yes,coverage sys b a fit,missing⟩

variable [Fintype W] (A : Qrom.Prover (Index sys b) D W) (Q : ℕ)

theorem witness (prepared : Profile.prepared sys b = true)
    (key : FixedKey.check (Profile.capped sys) b = true)
    (limit : Q+1+usage sys b ≤ 2^128) :
    Qrom.probability A Qrom.xor Q (bad sys b init attempt) ≤
      194/256 * (((Q+usage sys b+1:ℕ):ℝ)/2^128)^2 := by
  obtain ⟨ad,_,budget⟩ := (Profile.prepared_iff ..).mp prepared
  let read := fun w => (attempt w).getD empty
  let trial := fun w G => Sponge.forged (Profile.capped sys) b init (read w)
    (Sponge.blocks (Profile.capped sys) b G)
  have transfer := digest_eq A Q trial
  have bound := Sponge.scalar_bound (sys := Profile.capped sys) (s := Profile.schedule sys)
    init read Q (usage sys b) ad le_rfl budget key le_rfl limit
    (simulator digest A) p3Xor _ v7_blank
  refine le_trans ?_ (transfer.trans_le bound)
  unfold Qrom.probability
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => ?_) (by positivity)
  exact measProb_mono (fun a h => to_forged sys b init attempt a.2.2 H h) _

end Cryptix.CertiAkita.V7.Checked
