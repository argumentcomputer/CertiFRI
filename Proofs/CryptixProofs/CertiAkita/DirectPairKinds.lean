import CryptixProofs.CertiAkita.DirectPairPinned

/-!
# Which computational game can each verified program enter?

The single observation and the two digit comparisons only inspect
matrix columns. The signed pairs may also report a disagreement on
a root or fold digest. Normalization preserves the success relation
and writes the actual short vector to the fixed output port.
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

def RowsOnly (xs : List Output) := ∀ tag left right, Output.digest tag left right ∉ xs

theorem paths_only (wide : Bool) (bound : ℕ) {w : ℕ}
    (a b : QuadSuccessor.Path w) : RowsOnly (pathOutputs wide bound a b) := by
  intro tag l r
  simp [pathOutputs]

theorem RowsOnly.append {x y : List Output} (a : RowsOnly x) (b : RowsOnly y) :
    RowsOnly (x ++ y) := by
  intro tag l r h
  exact (List.mem_append.mp h).elim (a tag l r) (b tag l r)

theorem blocks_only {m d n : ℕ} (wide : Bool) (bound : ℕ)
    (a b : Fin m → QuadSuccessor.Columns d n) :
    RowsOnly (blockOutputs wide bound a b) := by
  intro tag l r h
  rw [blockOutputs,List.mem_ofFn] at h
  obtain ⟨i,eq⟩ := h
  cases eq

theorem digits_only (t : Shape) (s u v : Array F) :
    RowsOnly (digitOutputs t s u v 8) :=
  (blocks_only _ _ _ _).append (paths_only _ _ _ _)

theorem audit_only (front : Front) (s : Array F) (a : Observation) (H : Hash) :
    RowsOnly ((auditRows front s a).run H) := by
  rw [scan]
  split
  · apply RowsOnly.append
    · unfold sourceOutputs
      apply RowsOnly.append (paths_only _ _ _ _)
      apply RowsOnly.append (paths_only _ _ _ _)
      intro tag l r
      simp
    · unfold carriedOutputs
      apply RowsOnly.append (paths_only _ _ _ _)
      apply RowsOnly.append (paths_only _ _ _ _)
      intro tag l r
      simp
  · intro tag l r
    exact List.not_mem_nil

theorem picked_kernel {s : Array F} {n : ℕ} (pin : QuadSetup.Receipt n s) (xs : List Output)
    (only : RowsOnly xs) (hit : valid s (pickPinned s xs)) :
    kernelResult s (normalize (pickPinned s xs)) := by
  rw [pickPinned_eq pin] at hit ⊢
  obtain ⟨o,found,ok⟩ := hit
  rw [found]
  cases o with
  | digest tag l r => exact (only tag l r (pick_some found).1).elim
  | row => exact ⟨rfl,kernel_of_row ok⟩

theorem audit_kernel {n : ℕ} {s : Array F} (pin : QuadSetup.Receipt n s)
    (front : Front) (a : Observation) (H : Hash)
    (hit : valid s ((auditOne front s a).run H)) :
    kernelResult s (normalize ((auditOne front s a).run H)) := by
  rw [auditOne,OracleComp.run_bind,OracleComp.run_pure] at hit ⊢
  exact picked_kernel pin _ (audit_only front s a H) hit

theorem digit_kernel {n : ℕ} {s : Array F} (pin : QuadSetup.Receipt n s)
    (front : Front) (x : Input) (e : Edge) (a b : Observation) (G : Joint)
    (hit : valid s ((submit front x s (.digit e) a b).run G)) :
    kernelResult s (normalize ((submit front x s (.digit e) a b).run G)) := by
  rw [submit_exact,compare,OracleComp.run_pure,outputs] at hit ⊢
  exact picked_kernel pin _ (digits_only _ _ _ _) hit

theorem wire_of_chosen {v : Option Output} (ok : ∃ w, witnessFormat.code v = some w) :
    ∃ w, witnessFormat.code (normalize v) = some w :=
  (witness_representable _).mpr ((normalize_fits v).mpr ((witness_representable _).mp ok))

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
