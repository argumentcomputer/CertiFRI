import CryptixProofs.CertiAkita.Individual
import CryptixProofs.CertiAkita.Schedule
import Cryptix.CertiAkita.Wire

/-!
# One-fold extraction from the interactive byte verifier

Each challenge fixes the verifier coins for one call to `Wire.verifyBytes`.
The prover returns a fixed-length byte vector. The opening payload must
equal the one fixed in the public prefix. The experiment can be run in
any order covering all probes once. We instantiate the explicit order
from `Schedule`. It does not sample a Fiat–Shamir transcript.
-/

noncomputable section

namespace Cryptix.CertiAkita.Quantum.Transcript

open FoldExtract

variable {q : ℕ} [NeZero q] (p : Params q)

abbrev Packet := Fin (Wire.byteSize p) → Fin UInt8.size

def bytes (a : Packet p) : ByteArray := ⟨Array.ofFn (fun i => UInt8.ofFin (a i))⟩

omit [NeZero q] in
theorem packet_card : Fintype.card (Packet p) = 256 ^ Wire.byteSize p := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private def invalid (q : ℕ) [NeZero q] : Proof q := ⟨0,[],[],0,[],0,⟨[],0,0⟩⟩

/-- The dummy has no images and can never pass the typed verifier. -/
def parse (a : Packet p) : Proof q := (Wire.decode p (bytes p a)).getD (invalid q)

theorem parse_iff (cm : R q) (r : Point q) (v : Fin q) (d : Coins q) (a : Packet p) :
    p.verify cm r v d (parse p a) = true ↔ Wire.verifyBytes p cm r v d (bytes p a) = true := by
  unfold parse Wire.verifyBytes
  cases Wire.decode p (bytes p a) with
  | some => rfl
  | none =>
    have no : p.verify cm r v d (invalid q) ≠ true := by
      intro h
      have he : 0 = 2^p.tail := (p.accepted_shape cm r v d (invalid q) h).2.2.2.1
      exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))).symm he
    simpa only [Option.getD_none, Option.any_none, Bool.false_eq_true, iff_false] using no

variable (seed : Challenge p) (st : Statement q)

def wireTest (d : Coins q) (a : Packet p) : Prop :=
  (parse p a).opening = st.op ∧ Wire.verifyBytes p st.cm st.r st.v d (bytes p a) = true

theorem check_eq_wire : check p st (parse p) = wireTest p st := by
  funext d a
  exact propext (and_congr_right fun _ => parse_iff p _ _ _ _ a)

/-- Canonicality on every positive history follows from the actual parser. -/
theorem wire_canonical (d : Coins q) (a : Packet p) (h : wireTest p st d a) :
    Wire.encode p (parse p a) = some (bytes p a) := by
  obtain ⟨π, hπ, _⟩ := (Wire.verifyBytes_iff ..).mp h.2
  rw [parse, Wire.decode_encode p π _ hπ]
  exact hπ

variable {S : Type} [Fintype S] (U : Strategy S (Coins q) (Packet p)) (x : State S)
  (half third : Fin q)

def probes := queries p seed (schedule p)

def opens := U.event (wireTest p st) (probes p seed) x
  (recovered p seed st (schedule p) (parse p) half)

def incompatible := U.event (wireTest p st) (probes p seed) x
  (issue p st (schedule p) (parse p) half)

/-- Main interactive bound, with the actual byte predicate on all
measurements. Each measurement uses a forward response operation and
its inverse. The event on the right includes the recovered scalar. -/
theorem wire_extraction (hx : ‖x‖ ^ 2 = 1) (hq : 2 < q)
    (hhalf : half + half = 1) (hthird : third + third + third = 1) :
    1 - 4 * ∑ i, (1 - ‖U.accept (wireTest p st) (probes p seed i) x‖ ^ 2)
      - (∑ k ∈ Finset.range (N p), U.tapeGap (wireTest p st) (probes p seed) x k)
      - incompatible p seed st U x half ≤ opens p seed st U x half := by
  have h := extraction p seed st (schedule p) (parse p) U x half third hx hq hhalf hthird
  unfold probeBase recordingCost issueMass recoveredMass at h
  rw [check_eq_wire] at h
  exact h

/-- A coarse bound that charges for the entire alphabet. This can be
very small even when every single query succeeds with high probability. -/
theorem wire_count (hx : ‖x‖ ^ 2 = 1) (hq : 2 < q)
    (hhalf : half + half = 1) (hthird : third + third + third = 1) :
    U.tapeBase (wireTest p st) (probes p seed) x /
      ((256 : ℝ)^Wire.byteSize p)^N p - incompatible p seed st U x half ≤
      opens p seed st U x half := by
  have h := extraction_count p seed st (schedule p) (parse p) U x half third hx hq hhalf hthird
  unfold probeBase issueMass recoveredMass at h
  rw [check_eq_wire, packet_card, Nat.cast_pow] at h
  push_cast at h
  exact h

end Cryptix.CertiAkita.Quantum.Transcript
