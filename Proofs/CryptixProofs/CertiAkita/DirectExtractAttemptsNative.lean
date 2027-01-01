import CryptixProofs.CertiAkita.DirectExtractAttemptsSelection

/-!
# Adaptive direct-neighbor mass with the branch budget enforced

Insert the actual measured selection, successful and failed callbacks
and the instruction budget into every summand. The resulting probability
is exactly the shared stopping law. Converting an outstanding obligation
of the direct verifier into the selector's acceptance remains an explicit
hypothesis, as does any bound on the resulting extraction event.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Attempts

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Strategy keyWidth refreshTicks)
open Extract (Site Draw Replies)
open Shallow.ShellAdvantage.Shared (Delays count)
open scoped Classical

open Cryptix.CertiFRI.Oracle.Program (avg)
open Cryptix.CertiAkita.Direct.Sequential (Public Book Packet)
open TraceLine (Claim)

namespace Selector

variable {W J : Type} [Fintype W] [Fintype J] (S : Selector W J)
    (A : Strategy W) (sites : J → Site) (tests : J → Callback W)

/-- A scored history actually selects j, passes on the last draw
at each coordinate, fails on all previous draws and respects the
one maximum resource bill. -/
def Valid (j : J) (G : Hash) {R : ℕ} (d : Delays (sites j).width R)
    (w : W) (zs : Replies W (sites j)) (bad : Misses W (sites j) d) :=
  S.compiled.plan.success (· = some j) w G ∧
  (∀ i, passes (sites j) (tests j) G i (zs i) ∧
    ∀ k, ¬passes (sites j) (tests j) G i (bad i k)) ∧
  (S.chosen A sites tests G w j (attempts (sites j) d zs bad)).Fits
    (S.reserve A sites tests R)

theorem support (agree : S.Agrees tests) (j : J) (G : Hash)
    {R : ℕ} (d : Delays (sites j).width R) (w : W)
    (zs : Replies W (sites j)) (bad : Misses W (sites j) d)
    (nz : paths (sites j) A (tests j) G d w zs bad ≠ 0) :
    S.Valid A sites tests j G d w zs bad := by
  obtain ⟨cap,accept,last⟩ := stopped (sites j) A (tests j) G d w zs bad nz
  refine ⟨(S.emitted w G j).mpr ?_,last,?_⟩
  · have yes : (tests j).pass w G := by rwa [(tests j).result_eq] at accept
    rw [(agree j).2] at yes
    exact yes
  · exact (S.chosen_fits A sites tests G w j _ cap).trans (S.cap_fits A sites tests j R)

def total (R : ℕ) :=
  ∑ j, avg fun G : Hash => ∑ d : Delays (sites j).width R, ∑ w, ∑ zs,
    ∑ bad : Misses W (sites j) d, if S.Valid A sites tests j G d w zs bad then
      paths (sites j) A (tests j) G d w zs bad else 0

theorem total_eq (agree : S.Agrees tests) (R : ℕ) :
    S.total A sites tests R = Extract.collected A.prover A.calls sites S.pick R := by
  unfold total Extract.collected
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←(agree j).2,←collected_eq,expanded]
  apply congrArg avg
  funext G
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun zs _ => Finset.sum_congr rfl fun bad _ => ?_
  split
  · rfl
  · next no =>
    exact Eq.symm (Classical.byContradiction fun nz =>
      no (S.support A sites tests agree j G d w zs bad nz))

theorem selected (agree : S.Agrees tests) {R : ℕ} (pos : 0 < R) :
    A.probability Qrom.xor (Extract.accepted S.pick) ≤
      S.total A sites tests R +
        (Extract.loss + 1/(R:ℝ))*Extract.charge A.prover A.calls sites S.pick := by
  rw [S.total_eq A sites tests agree]
  exact Extract.selected A.prover A.calls sites S.pick R pos

variable (v : Public) (f : Front) (B : Book) (input : W → Packet)
    (later : W → Hash → Claim → Prop)

/-- Direct alternative to a fresh measured-slot argument. The selector
receives a complete independently prepared work word. In particular
the single-slot loss is not silently inserted or cancelled. -/
theorem native (agree : S.Agrees tests) {R : ℕ} (pos : 0 < R)
    (cover : ∀ w H, ExtractMeter.pending v f B input later w H → Extract.accepted S.pick w H) :
    A.probability Qrom.xor (ExtractMeter.wrong v f B input later) ≤
      S.total A sites tests R +
        (Extract.loss + 1/(R:ℝ))*Extract.charge A.prover A.calls sites S.pick +
          Sequential.price A.calls := by
  have fromPending : A.probability Qrom.xor (ExtractMeter.pending v f B input later) ≤
      A.probability Qrom.xor (Extract.accepted S.pick) := by
    unfold Meter.Circuit.probability Qrom.probability
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ => measProb_mono ?_ _) (by positivity)
    exact fun _ h => cover _ H h
  exact (Sequential.native_reduction v f B input A.prover A.calls later).trans
    (add_le_add (fromPending.trans (S.selected A sites tests agree pos)) le_rfl)

end Selector
end Cryptix.CertiAkita.Direct.Attempts
