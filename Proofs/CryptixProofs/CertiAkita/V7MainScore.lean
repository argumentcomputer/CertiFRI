import CryptixProofs.CertiAkita.V7MainResidual

/-!
# Price the five field draws and isolate the physical PCS event

The APQ2 table is fixed before the remaining v7 experiment. Its value
may depend on the original circuit. The residual still quantifies
over outputs selected by that circuit with its original query count.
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

set_option exponentiation.threshold 2048

variable (A : Qrom.Prover (Domain sys extra) Reply W) (policy : PrefixPrice.Interpret)

def pcsScore (H : Public.Hash) :=
  Qrom.probability (pureInner sys extra Q A H) Qrom.xor Q
    (PrefixPrice.pcsOnly sys extra b vk outside policy (attempt ∘ Qrom.Local.output))

variable (one : b.shards = 1) (prepared : Profile.prepared sys b = true)
  (fixed : FixedKey.check (Profile.capped sys) b = true)
  (room : PrefixChain.cap sys b ≤ span sys extra)
include one prepared fixed room

attribute [local irreducible] Qrom.probability Qrom.Local.isolate

theorem compare (h : Public.Hash) :
    innerScore sys b vk attempt extra outside Q A h ≤
      MainPrice.total sys b Q + pcsScore sys b vk attempt extra outside Q A policy h + 1/2^1402 := by
  let pure := pureInner sys extra Q A h
  let body := attempt ∘ @Qrom.Local.output Public.Domain (Right sys extra) Reply W
  exact (live_split sys extra outside pure Q b vk body).trans
    (add_le_add (PrefixPrice.through_zeta sys extra b vk outside policy body
      one prepared fixed room pure Q) le_rfl)

theorem isolate_pcs (assigned : Public.Assigned permit s table) :
    ∃ h : Public.Hash,
    Qrom.probability A Qrom.xor Q (attemptBad sys b vk permit s ctx packet attempt extra outside) ≤
      Qrom.probability A Qrom.xor Q (fun w H => Public.found s ctx table packet w (H ∘ Sum.inl)) +
        21/256 * Pinned.target Q +
        (MainPrice.total sys b Q + pcsScore sys b vk attempt extra outside Q A policy h + 1/2^1402) := by
  obtain ⟨h,price⟩ := isolated sys b vk permit s ctx table packet attempt extra outside Q A assigned
  exact ⟨h,price.trans (add_le_add le_rfl (compare sys b vk attempt extra outside Q A policy
    one prepared fixed room h))⟩

end Cryptix.CertiAkita.V7.WireHash
