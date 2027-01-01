import CryptixProofs.CertiAkita.DirectPairSingle

/-!
# A deterministic output for the single-outcome disagreement mass

The candidate scan shares the actual setup, starting header and
carried claim of each accepted execution. Successful conversion
needs no separate reprogramming step or guessed alternative.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open QuadField (E F K L model)
open Reduction.Projection (eqTable powers sum scale Grid grid rowDot rotate)
open QuadSuccessor.Radix16.Fusion (transpose geometric)

open Reduction (Header Claims Pending)
open DigitCheck (Shape shape Edge Ticket Ranged Opened)
open Cryptix.CertiAkita.Direct.Sequential (Packet Book Record Ran start firstTicket secondTicket)
open TraceLine (Hash)
open LinkDigest (Space blake)
open Cryptix.CertiBlake2b (Digest64)
open Qrom (Prover xor probability)
open scoped Classical

open OracleSplit (hide join)
open Cryptix.CertiAkita.Direct.Sequential (Surround reserved outside select last)

open Fold
open QuadTrace (convolution)
open QuadPartial (liftCarrier)
open ExtractRegistry (Bounded)

open ExtractRegistry (World Trial Samples born mass marginal born_nonneg disturbance)
open ExtractRegistry.Observation (Plan forget)
open SignedMask (Problem rest)

open ExtractRegistry (Basis)
open Meter (Cost Circuit)

open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)

open ExtractMeter (Strategy keyWidth)
open Meter (Word bits Format)
open Refresh (Threshold)
open OracleReplay (trace trace_length_le)

variable {W : Type} [Fintype W] {T : Trial W} {x : Input} {cells : W → Array F}
    {C : Strategy W} {data : W → Observation}

theorem Run.winner (run : Run T x cells C data) (front : Front)
    (ω : World W) (event : evidence T front x cells ω) :
    valid T.setup ((auditOne front T.setup (data ω.2.2.2)).run ω.1) := by
  let inst : ShellTape Space := tape ω.1
  obtain ⟨fixed,r,_,_,_,_,g,right,branch⟩ := event
  have setup := g.setup
  rw [fixed] at setup
  have same := Option.some.inj (setup.symm.trans (setup_ok T x run.width))
  have head : head? front (T.input ω.2.2.2) = some g.parent := by
    rw [read_head _ _ ω.1]
    exact g.entered
  have next : Sequential.middle (frozen front ω.1) (T.input ω.2.2.2) ω.1 = some g.child :=
    g.joined
  rw [auditOne,OracleComp.run_bind,OracleComp.run_pure,scan,run.read ω]
  apply Pair.winner T.pinned
  simp only [observed,head,next]
  rw [← same]
  rcases branch with ⟨_,bad⟩|⟨_,_,_,_,bad⟩
  · exact Wins.right _ (carried_score g _ _ bad)
  · exact Wins.left _ (source_score g _ _ bad)

def single (C : Strategy W) (s : Array F) (front : Front) (data : W → Observation) :=
  C.probability xor fun w H => valid s ((auditOne front s (data w)).run H)

theorem Run.single_le (run : Run T x cells C data) (front : Front) :
    mass T.prover T.queries (evidence T front x cells) ≤ single C T.setup front data := by
  unfold single Meter.Circuit.probability
  rw [run.state,run.calls,marginal]
  unfold mass
  refine Finset.sum_le_sum fun ω _ => ?_
  split
  · next hit => rw [ite_eq_left (run.winner front ω hit)]
  · split <;> first | exact le_rfl | exact born_nonneg ..

variable {U V : Type} [Fintype U] [Fintype V]
    (pin : Sequential.Public) {front : Front} {input : W → Packet}
    {later : W → Hash → TraceLine.Claim → Prop} {P : Plan W U V}
    (live : U → V → Array F) {A : Prover Space Digest64 W} {Q : ℕ}
    (t : Threshold) {strategy : Strategy ((W × U) × V)}

theorem pinned_outputs (ok : pin.input = some x)
    (aligned : Aligned front input later P A Q strategy x) :
    let trial := recorded front input later P A Q
    let inspect := work input P live
    probability A xor Q (failed pin front input later) ≤
      mass trial.prover Q (unfinished trial front x (recover live)) +
      single strategy P.setup front inspect +
      (rareKeys trial front x (recover live) t + paid t (award strategy front x P.setup inspect)) +
      allowance Q + disturbance A Q trial.prover Q forget := by
  intro trial inspect
  refine (pinned_runs pin live t ok aligned).trans ?_
  have pair := paid_mono t (fun j => experiment_le strategy front x P.setup inspect j aligned.setup)
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl ((aligned.run live).single_le front))
    (add_le_add le_rfl pair)) le_rfl) le_rfl

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
