import CryptixProofs.CertiAkita.DirectForkBadDiagnostic
import CryptixProofs.CertiAkita.DirectTailCharge
import CryptixProofs.CertiAkita.DirectTailGame

/-!
# A metered bound for an accepted fork without a third observation

An issued packet that passes the private diagnostic has a matching
third vector and a true endpoint. If that vector agrees with the
mode at its visible commitment key, the physical product bound
suffices to recover all its equations and integer energy. Otherwise
the charge is covered by comparing two measured work words.

This result uses no live or predecessor readout. The private failure
probability and the computational limit at the billed cost remain
explicit.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (F)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Reduction (Pending)
open TraceLine (Hash)
open Direct.Tail (Header tape header_exact)
open Direct.Tail.Check (third third_iff)
open Direct.Tail.Replay (Route Before Done Explained Matches Opened done_shape selected)
open Direct.Tail.Replay.Route (fromWork)
open ExtractRegistry (World Samples born mass marginal born_nonneg)
open scoped Classical

open Qrom (Prover probability xor)
open Direct.Tail.Replay (region price)
open Direct.Tail.Replay.Comparison (Decoder RowLimit)
open ExtractMeter (Strategy)
open Meter (Cost)
open OracleSplit (hide)

variable {W : Type} [Fintype W] (r : Route W) (x : Input) (s : Array F)
    (read : W → Array F) (A : Prover Space Digest64 W) (Q : ℕ)

theorem observed_of_clean {ω : World W}
    (seen : r.Seen x s (fromWork read) ω)
    (same : read ω.2.2.2 = (r.samples x s (fromWork read) A Q).mode (r.key ω))
    (clean : ¬r.hit x s (fromWork read) A Q ω.2.2.2 ω.1) :
    ∃ h, Observed r x s read ω.2.2.2 ω.1 h := by
  obtain ⟨input,c,h,p,prev,done,later,matched,opened⟩ := seen
  have issued : Issued r x s ω.2.2.2 ω.1 h p := (issued_iff prev done).mpr ⟨input,later⟩
  have picked := selected prev done
  have key : r.key ω = (hide region ω.1,h.next) := by
    simp only [Route.key,Route.pick,picked,Option.map_some,Option.getD_some]
  rw [key] at same
  have reg : read ω.2.2.2 = r.book x s (fromWork read) A Q (hide region ω.1) h.next := same
  have lanes : tape (hide region ω.1) h = tape ω.1 h := Direct.Tail.tape_hide ω.1 h
  have ok : Direct.Tail.Sum.Holds h s (tape ω.1 h) (read ω.2.2.2) := by
    by_contra fail
    apply clean
    refine ⟨⟨h,r.proof ω.2.2.2⟩,p,picked,issued.header,?_,?_,?_⟩
    · rw [lanes]
      exact done.2.2.2
    · rw [(done_shape done).1,← reg]
      exact opened
    · dsimp only
      rw [lanes,← reg]
      exact fail
  have cap : h.energy ≤ Direct.Tail.maxEnergy h.a := by
    rw [issued.shape.1]
    exact (header_exact issued.header).2.2.2.1
  have energy := Direct.Tail.Sum.weak_recovery h (read ω.2.2.2)
    (matched.1.trans_le (Direct.Tail.Sum.cube_room h.a).1) matched.2.1 cap ok.2
  exact ⟨h,p,issued,matched,opened,ok.1,energy⟩

theorem bad_cases (ω : World W) (miss : bad r x s read ω.2.2.2 ω.1) :
    diagnostic r x s read ω.2.2.2 ω.1 ∨
      (r.samples x s (fromWork read) A Q).charge ω = born A Q ω ∨
        r.hit x s (fromWork read) A Q ω.2.2.2 ω.1 := by
  by_cases seen : r.Seen x s (fromWork read) ω
  · right
    by_cases same : read ω.2.2.2 = (r.samples x s (fromWork read) A Q).mode (r.key ω)
    · right
      by_contra clean
      exact miss.2 (observed_of_clean r x s read A Q seen same clean)
    · left
      rw [Samples.charge_ne _ _ same]
      exact ite_eq_left seen
  · exact .inl ((not_seen_iff ω miss.1).mp seen)

private theorem split_charge (a b : ℝ) (p q t : Prop) (na : 0 ≤ a) (nb : 0 ≤ b)
    (cover : p → q ∨ b = a ∨ t) :
    (if p then a else 0) ≤ (if q then a else 0) + b + (if t then a else 0) := by
  have l : 0 ≤ (if q then a else 0) := ite_nonneg na le_rfl
  have r : 0 ≤ (if t then a else 0) := ite_nonneg na le_rfl
  by_cases h : p
  · rw [ite_eq_left h]
    rcases cover h with x|x|x
    · rw [ite_eq_left x]
      exact (le_add_of_nonneg_right nb).trans (le_add_of_nonneg_right r)
    · rw [x]
      exact (le_add_of_nonneg_left l).trans (le_add_of_nonneg_right r)
    · rw [ite_eq_left x]
      exact le_add_of_nonneg_left (add_nonneg l nb)
  · rw [ite_eq_right h]
    exact add_nonneg (add_nonneg l nb) r

theorem bad_mass :
    probability A xor Q (bad r x s read) ≤
      probability A xor Q (diagnostic r x s read) +
      (r.samples x s (fromWork read) A Q).loss +
      probability A xor Q (r.hit x s (fromWork read) A Q) := by
  rw [marginal,marginal,marginal]
  unfold mass Samples.loss
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ =>
    split_charge _ _ _ _ _ (born_nonneg A Q ω) (Samples.charge_nonneg _ ω)
      (bad_cases r x s read A Q ω)

theorem bad_overlap {upper : ℝ} (fresh : r.fresh x s (fromWork read) A Q ≤ upper) :
    probability A xor Q (bad r x s read) ≤
      probability A xor Q (diagnostic r x s read) +
      Real.sqrt (r.overlap x s (fromWork read) A Q * upper) + price Q := by
  have paid := (r.samples x s (fromWork read) A Q).loss_le.trans
    (r.overlap_bound x s (fromWork read) A Q fresh)
  exact (bad_mass r x s read A Q).trans
    (add_le_add (add_le_add le_rfl paid) (r.hit_bound x s (fromWork read) A Q))

theorem bad_bound (C : Strategy W) (D : Decoder x.profile W) (rate : Cost → ℝ)
    (pin : QuadSetup.Receipt x.profile.capacity s)
    (cpu : D.Computed read) (limit : RowLimit x.profile s rate) :
    probability C.prover xor C.calls (bad r x s read) ≤
      probability C.prover xor C.calls (diagnostic r x s read) +
      Real.sqrt (r.overlap x s (fromWork read) C.prover C.calls * rate (D.cost C)) +
      price C.calls :=
  bad_overlap r x s read C.prover C.calls
    ((r.trial x s read C D cpu).trans
      (Direct.Tail.Replay.Comparison.limit pin limit C D _ (D.bounded C cpu)))

end Cryptix.CertiAkita.Direct.Fork.Tail
