import CryptixProofs.CertiAkita.V7WireWindow
import CryptixProofs.CertiAkita.V7WireIsolate
import CryptixProofs.CertiAkita.V7PhysicalWindowBatch

/-!
# Simultaneous no-abort estimate on the real v7 address space

The right-hand domain contains every counter-mode address. Its uniform
table gives independent digests at distinct counter inputs. This is
enough to price all sampler failures, including those on arbitrarily
many different adaptive transcript branches.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiBlake2b.P3Bridge
open OuterAir.Paired
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

set_option exponentiation.threshold 2048

variable (sys : System5) (extra : ℕ) (outside : Table)

def squeeze (r : UInt64) (d : Digest64) : UInt64 ↪ Right sys extra where
  toFun i := rest (Profile.capped sys) extra (.inr (.squeeze r d i)) (squeeze_size _ _ r d i)
  inj' := by
    intro i j eq
    have same : label (.inr (.inr (.squeeze r d i))) =
        label (.inr (.inr (.squeeze r d j))) :=
      congrArg (fun x : Right sys extra => x.val.val) eq
    exact (Physical.Key.squeeze.inj (Sum.inr.inj (Sum.inr.inj (injective same)))).2.2

def feed (G : Right sys extra → Reply) :=
  transcriptPart (only (Profile.capped sys) extra outside G)

theorem reads (G : Right sys extra → Reply) (r : UInt64) (d : Digest64) (i : UInt64) :
    feed sys extra outside G (.squeeze r d i) = toP3Digest (G (squeeze sys extra r d i)) := by
  let q := squeeze sys extra r d i
  let f := (Sum.elim (fun _ : Public.Domain => (default : Reply)) G) ∘
    (reorder (Profile.capped sys) extra).symm
  change toP3Digest (extend outside f q.val.val) = _
  rw [extend_at]
  change toP3Digest (f (reorder (Profile.capped sys) extra (.inr q))) = _
  rw [show f (reorder (Profile.capped sys) extra (.inr q)) = G q by
    simp only [f,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]]

variable {U : Type} [Fintype U] (A : Qrom.Prover (Right sys extra) Reply U) (Q : ℕ)

def abort (_ : U) (G : Right sys extra → Reply) := Physical.Aborted (feed sys extra outside G)

theorem abort_bound :
    Qrom.probability A Qrom.xor Q (abort sys extra outside) ≤ 1/2^1402 :=
  Window.adaptive (squeeze sys extra) (feed sys extra outside) (reads sys extra outside)
    A Q _ (fun _ _ h => Physical.Aborted.exhausted h)

variable (b : BatchBounds) (vk : Digest64) (attempt : U → Option Sponge.Attempt)

def live_missing (u : U) (G : Right sys extra → Reply) :=
  inner sys b vk attempt extra outside u G ∧ ¬ Physical.Aborted (feed sys extra outside G)

theorem live_split :
    Qrom.probability A Qrom.xor Q (inner sys b vk attempt extra outside) ≤
      Qrom.probability A Qrom.xor Q (live_missing sys extra outside b vk attempt) + 1/2^1402 := by
  refine (Qrom.probability_split A Qrom.xor Q _ _ (abort sys extra outside) ?_).trans
    (add_le_add le_rfl (abort_bound sys extra outside A Q))
  intro u G h
  by_cases fail : Physical.Aborted (feed sys extra outside G)
  · exact .inr fail
  · exact .inl ⟨h,fail⟩

end Cryptix.CertiAkita.V7.WireHash
