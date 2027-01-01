import CryptixProofs.CertiAkita.DirectSignedSound

/-!
# Reading a first signed tape for a paired child check

Read only the first fold's lane addresses at the derived seed.
The program returns a finite update of the blank oracle. All other
addresses are irrelevant to the first public coefficient table.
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

abbrev Calls (Y : Type) := OracleComp (fun _ : Space => Digest64) Y

def bankReads (d : Digest64) : ℕ → Calls Hash
  | 0 => .pure (fun _ => Digest64.zero)
  | n+1 => .queryBind (laneAddress .first d n) fun y =>
      (bankReads d n).bind fun tab => .pure (Function.update tab (laneAddress .first d n) y)

theorem bank_bound (d : Digest64) (n : ℕ) : (bankReads d n).QueryBound n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [bankReads,OracleComp.queryBound_queryBind_succ]
    intro y
    exact ih.bind (m:=0) (fun _ => trivial)

theorem bank_hit (H : Hash) (d : Digest64) (n : ℕ) {i : ℕ} (hi : i < n) :
    (bankReads d n).run H (laneAddress .first d i) = H (laneAddress .first d i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bankReads,OracleComp.run_queryBind,OracleComp.run_bind,OracleComp.run_pure]
    by_cases same : laneAddress .first d i = laneAddress .first d n
    · rw [same,Function.update_self]
    · rw [Function.update_of_ne same]
      exact ih (by have : i ≠ n := fun eq => same (eq ▸ rfl);omega)

def sourceTape (h : Header) (H : Hash) :=
  (bankReads (parentSeed h) h.x.profile.width).run H

theorem lane_read (h : Header) (H : Hash) (i : ℕ) (hi : i < h.x.profile.width) :
    @readLane _ (ShellTape.ofHash (sourceTape h H)) .first (parentSeed h) i =
      @readLane _ (tape H) .first (parentSeed h) i := by
  rw [actual_lane,sourceTape,bank_hit _ _ _ hi,draw]

theorem array_read (h : Header) (H : Hash) :
    (Array.range h.x.profile.width).map
        (@readLane _ (ShellTape.ofHash (sourceTape h H)) .first (parentSeed h)) =
      (Array.range h.x.profile.width).map (@readLane _ (tape H) .first (parentSeed h)) := by
  apply Array.ext
  · rw [Array.size_map,Array.size_map]
  intro i hi _
  have fit : i < h.x.profile.width := by simpa only [Array.size_map,Array.size_range] using hi
  rw [Array.getElem_map,Array.getElem_map,Array.getElem_range,lane_read _ _ i fit]

theorem first_cache (h : Header) (c : Claims) (s : Array F) (H : Hash) :
    @Product.first _ (ShellTape.ofHash (sourceTape h H)) h c s = @Product.first _ (tape H) h c s := by
  funext a
  unfold Product.first
  have eq := array_read h H
  unfold parentSeed at eq
  rw [eq]

theorem verify_cache (h : Header) (c : Claims) (s : Array F) (H : Hash) (sc raw : ByteArray) :
    let p := Instance.source h c s
    @Instance.verify _ (ShellTape.ofHash (sourceTape h H)) p sc raw =
      @Instance.verify _ (tape H) p sc raw := by
  intro p
  have e1 : @Instance.initial _ (ShellTape.ofHash (sourceTape h H)) p =
      @Instance.initial _ (tape H) p := by
    funext a
    simp only [p,Instance.initial]
    rw [first_cache]
  have e2 : @Instance.publicWeight _ (ShellTape.ofHash (sourceTape h H)) p =
      @Instance.publicWeight _ (tape H) p := by
    funext a
    simp only [p,Instance.publicWeight]
    rw [first_cache]
  unfold Instance.verify
  rw [e1,e2]

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
