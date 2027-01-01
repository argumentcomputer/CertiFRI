import CryptixProofs.CertiAkita.DirectExtractRegistryRecovery
import CryptixProofs.CertiAkita.DirectSequenceNative

/-!
# Pricing the native continuation with a measured extraction experiment

The source event runs the direct verifier on the pinned public input.
The extraction term uses actual jointly observed arrays. A source
prover and a recovery prover may use different query counts. This
does not supply the latter prover, a runtime bound, or any numerical
bound on its readout disturbance, local errors or matrix conflicts.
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

open Cryptix.CertiAkita.Direct.Sequential (Public concrete execute ran_iff)

namespace Trial

variable {W V : Type} [Fintype W] [Fintype V] (T : Trial W)

def overhead (a b : ℝ) :=
  mass T.prover T.queries T.localFailure +
  (T.rare .first a + T.disputeCost .first / a) +
  (T.rare .second b + T.disputeCost .second / b) + Sequential.price T.queries

theorem overhead_bound (room : 2*(2*T.radius) < p) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) : T.cost ≤ T.overhead a b :=
  add_le_add (add_le_add (add_le_add le_rfl (T.threshold .first room a ha))
    (T.threshold .second room b hb)) le_rfl

theorem native_recovery (pin : Public) (front : Front) (A : Prover Space Digest64 V) (Q : ℕ)
    (project : W → V) (input : V → Packet) (later : V → Hash → TraceLine.Claim → Prop)
    (verifier : T.verifier = concrete front)
    (inputEq : ∀ w, T.input w = input (project w))
    (laterEq : ∀ w, T.later w = fun H c =>
      pin.input = some (input (project w)).x ∧ later (project w) H c)
    (room : 2*(2*T.radius) < p) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    probability A xor Q (fun v H => ∃ c, execute (concrete front) (input v) H = some c ∧
      pin.input = some (input v).x ∧ later v H c) ≤
      mass T.prover T.queries T.recovered + T.overhead a b +
        disturbance A Q T.prover T.queries project := by
  let cont := fun v H c => pin.input = some (input v).x ∧ later v H c
  have event : (fun v H => ∃ c, execute (concrete front) (input v) H = some c ∧
      pin.input = some (input v).x ∧ later v H c) =
      (fun v H => ∃ r, Ran T.verifier (input v) H r ∧ cont v H r.output) := by
    funext v H
    rw [verifier]
    apply propext
    constructor
    · rintro ⟨c,run,ok⟩
      obtain ⟨r,actual,rfl⟩ := ran_iff.mp run
      exact ⟨r,actual,ok⟩
    · rintro ⟨r,run,ok⟩
      exact ⟨r.output,ran_iff.mpr ⟨r,run,rfl⟩,ok⟩
  rw [event]
  exact (T.source_recovery A Q project input cont inputEq laterEq).trans
    (add_le_add (add_le_add le_rfl (T.overhead_bound room a b ha hb)) le_rfl)

end Trial
end Cryptix.CertiAkita.Direct.ExtractRegistry
