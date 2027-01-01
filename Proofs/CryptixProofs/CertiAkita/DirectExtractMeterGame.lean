import CryptixProofs.CertiAkita.DirectExtractMeterCost
import CryptixProofs.CertiAkita.DirectSequenceNative

/-!
# A measured reduction at the direct two-fold verifier boundary

The event is the existing outstanding obligation on successful
native replays. The measured branch uses an explicit result reader
and the physical refreshed circuit. This theorem prices one
measurement and refresh. Both registration and conversion of a
successful trial into a lattice witness remain separate.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.ExtractMeter

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Circuit Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open scoped Classical

open Cryptix.CertiFRI.Oracle.Program (avg avg_mono)
open Qrom.Reprogram (Slot)
open Cryptix.CertiAkita.Direct.Sequential (Book Packet Public Ran concrete Owed Conclusions price)
open TraceLine (Claim)

variable {W : Type} [Fintype W]

def matchesKey (R : Reader W) (w : W) (x : Space) :=
  Compare.forward (R.read w) (encode x) (Compare.ladder keyWidth)
    (Compare.blank keyWidth) (Fin.last keyWidth) = true

theorem matchesKey_iff (R : Reader W) (w : W) (x : Space) :
    matchesKey R w x ↔ R.key w = x :=
  (Compare.test (R.read w) (encode x)).trans (R.correct w x)

def observe (R : Reader W) (P : W → Hash → Prop) (x : Space) (G : Hash) (t : Reg W) :=
  matchesKey R t.2.2 x ∧ P t.2.2 G

theorem observe_eq (R : Reader W) (P : W → Hash → Prop) (x : Space) (G : Hash) :
    observe R P x G = Qrom.Reprogram.accept R.key P x G := by
  funext t
  simp only [observe,Qrom.Reprogram.accept,matchesKey_iff]

def success (R : Reader W) (A : Strategy W) (P : W → Hash → Prop) :=
  avg fun H : Hash => avg fun d : Digest64 => avg fun z : Slot A.calls =>
    ∑ x : Space, measProb (observe R P x (Function.update H x d)) (trial A H x d z)

theorem success_eq (R : Reader W) (A : Strategy W) (P : W → Hash → Prop) :
    success R A P = Qrom.Reprogram.game A.prover Qrom.xor A.calls R.key P := by
  simp only [success,Qrom.Reprogram.game,observe_eq,trial_eq]
  rfl

theorem success_mono (R : Reader W) (A : Strategy W) {P S : W → Hash → Prop}
    (h : ∀ w G, P w G → S w G) : success R A P ≤ success R A S := by
  unfold success
  apply avg_mono
  intro H
  apply avg_mono
  intro d
  apply avg_mono
  intro z
  refine Finset.sum_le_sum fun x _ => measProb_mono ?_ _
  exact fun t ht => ⟨ht.1,h _ _ ht.2⟩

def loss (A : Strategy W) := ((2*A.calls+1:ℕ):ℝ)^2

theorem reduce (R : Reader W) (A : Strategy W) (P : W → Hash → Prop) :
    A.probability Qrom.xor P ≤ loss A * success R A P := by
  rw [success_eq]
  exact Qrom.Reprogram.bound A.prover Qrom.xor A.calls R.key P

variable (v : Public) (f : Front) (B : Book) (input : W → Packet)
    (later : W → Hash → Claim → Prop)

def wrong (w : W) (H : Hash) :=
  ∃ r, Ran (concrete f) (input w) H r ∧
    (v.input = some (input w).x ∧ later w H r.output) ∧ ¬Conclusions B H r

def pending (w : W) (H : Hash) :=
  ∃ r, Ran (concrete f) (input w) H r ∧
    (v.input = some (input w).x ∧ later w H r.output) ∧ ¬Owed B H r

/-- The information-theoretic range and line term is paid once.
Only the residual event incurs the one-slot loss. -/
theorem native (R : Reader W) (A : Strategy W) :
    A.probability Qrom.xor (wrong v f B input later) ≤
      loss A * success R A (pending v f B input later) + price A.calls :=
  (Sequential.native_reduction v f B input A.prover A.calls later).trans
    (add_le_add (reduce R A _) le_rfl)

end Cryptix.CertiAkita.Direct.ExtractMeter
