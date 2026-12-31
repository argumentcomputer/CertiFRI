import CryptixProofs.CertiAkita.V7RecordQueries
import CryptixProofs.CertiAkita.V7RecordFold
import CryptixProofs.CertiAkita.V7RecordTensor

/-!
# What remains after all physical challenge tests

The two row faults are kept together on the original attempt, with
the same commitment interpretation. Tensor cancellation, transition
loss in any of 32 folds, and the terminal event at any of 33 possible
depths are each charged on the same isolated prover. This result
requires no assumption about the probabilities of either row fault.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Recovery

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.PcsRbr
open GoldilocksExt5 (starkModel)
open PcsStep (Run Frame frame)
open DrawPins (Header Shard Rows)
open Cryptix.CertiBlake2b.P3Bridge
open WireHash (Right Reply Table span)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript Loaded)
open PrefixPrice (physical rows Interpret)
open PinDraw (World)
open Cryptix.CertiAkita.Qrom
open Chain (Row)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open PrefixChain (put put_prev put_parent x₁ x₂ x₃ x₄ parent)
open PcsPart (part)
open OuterAir.Paired.Public (Hash)

variable (sys : System5) (extra : ℕ) (b : BatchBounds) (vk : Digest64)
    (outside : Table) (policy : Interpret)
    {W : Type} (read : W → Option Sponge.Attempt)

def rowFault (w : W) (T : World sys extra) :=
  part sys extra b vk outside policy read .input w T ∨
    part sys extra b vk outside policy read .fri w T

def challenge (w : W) (T : World sys extra) :=
  (part sys extra b vk outside policy read .tensor w T ∨
   part sys extra b vk outside policy read .fold w T) ∨
    part sys extra b vk outside policy read .queries w T

variable (c : Conditions sys extra b) (count : sys.fri.numQueries = 187)
  [Fintype W] (M : Qrom.Prover (Right sys extra) Reply W) (Q : ℕ)
include c

omit [Fintype W] in
theorem cases (w : W) (T : World sys extra)
    (hit : PrefixPrice.pcsOnly sys extra b vk outside policy read w T) :
    rowFault sys extra b vk outside policy read w T ∨
      challenge sys extra b vk outside policy read w T := by
  obtain ⟨site,h⟩ := (PcsPart.complete sys extra b vk outside policy read c.fixed c.one w T).mp hit
  cases site with
  | input => exact .inl (.inl h)
  | fri => exact .inl (.inr h)
  | tensor => exact .inr (.inl (.inl h))
  | fold => exact .inr (.inl (.inr h))
  | queries => exact .inr (.inr h)

include count
attribute [local irreducible] Qrom.probability Chain.price

theorem turns :
    Qrom.probability M Qrom.xor Q (challenge sys extra b vk outside policy read) ≤
      RecoverPrice.priced (Profile.schedule sys) Q := by
  have t := tensor_raw sys extra b vk outside policy read c M Q
  have f := (RecoverPrice.union (M := M) (Q := Q)
    (fold_cover sys extra b vk outside policy read c)).trans
    (Finset.sum_le_sum fun i _ => fold_branch sys extra b vk outside policy read c i M Q)
  have q := (RecoverPrice.union (M := M) (Q := Q)
    (partition sys extra b vk outside policy read c)).trans
    (Finset.sum_le_sum fun k _ => query_branch sys extra b vk outside policy read c count k M Q)
  let p := part sys extra b vk outside policy read
  have tf := Qrom.probability_split M Qrom.xor Q
    (fun w T => p .tensor w T ∨ p .fold w T) (p .tensor) (p .fold) (fun _ _ h => h)
  exact (Qrom.probability_split M Qrom.xor Q _
    (fun w T => p .tensor w T ∨ p .fold w T) (p .queries) (fun _ _ h => h)).trans
      (add_le_add (tf.trans (add_le_add t f)) q)

theorem residual :
    Qrom.probability M Qrom.xor Q (PrefixPrice.pcsOnly sys extra b vk outside policy read) ≤
      Qrom.probability M Qrom.xor Q (rowFault sys extra b vk outside policy read) +
        RecoverPrice.priced (Profile.schedule sys) Q :=
  (Qrom.probability_split M Qrom.xor Q _ _ _
    (cases sys extra b vk outside policy read c)).trans
      (add_le_add le_rfl (turns sys extra b vk outside policy read c count M Q))

theorem live :
    Qrom.probability M Qrom.xor Q (WireHash.live_missing sys extra outside b vk read) ≤
      MainPrice.total sys b Q +
      (Qrom.probability M Qrom.xor Q (rowFault sys extra b vk outside policy read) +
        RecoverPrice.priced (Profile.schedule sys) Q) :=
  (PrefixPrice.through_zeta sys extra b vk outside policy read c.one c.prepared c.fixed
    (max_le_iff.mp c.room).1 M Q).trans
    (add_le_add le_rfl (residual sys extra b vk outside policy read c count M Q))

variable (A : Qrom.Prover (WireHash.Domain sys extra) Reply W) (h : Hash)

def rowScore := Qrom.probability (WireHash.pureInner sys extra Q A h) Qrom.xor Q
  (rowFault sys extra b vk outside policy (read ∘ Qrom.Local.output))

theorem score :
    WireHash.pcsScore sys b vk read extra outside Q A policy h ≤
      rowScore sys extra b vk outside policy read Q A h + RecoverPrice.priced (Profile.schedule sys) Q :=
  residual sys extra b vk outside policy (read ∘ Qrom.Local.output) c count
    (WireHash.pureInner sys extra Q A h) Q

end Cryptix.CertiAkita.V7.Recovery
