import CryptixProofs.CertiAkita.DirectTailLanesWire
import CryptixProofs.CertiAkita.DirectProductLoops

/-!
# One physical seed read and exactly one read per live lane

The oracle computation visits the lane indices in descending order.
Unwinding the query continuations stores the answers in ascending
array order. The exact trace counts repeated calls individually
and identifies the hash address and answer at every step.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail

open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space blake)
open TraceLine (Hash)
open QuadProduct (encodeRow encodeRow_size)
open Fp128 (le le_size)
open DigitCheck (frame_size frame_nil frame_inj limit)
open OracleSplit (hide join)

open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace trace_bind)
open QuadShell (Challenge)
open QuadField (E F)

abbrev TapeReader := OracleComp (fun _ : Space => Digest64) (Array Challenge)

def laneReads (d : Digest64) : ℕ → TapeReader
  | 0 => .pure #[]
  | n+1 => .queryBind (laneAddress d n) fun y =>
      (laneReads d n).bind fun tab => .pure (tab.push (QuadShell.draw y))

def readTape (h : Header) : TapeReader :=
  if room : (seedMessage h).size ≤ limit then
    .queryBind (seedAddress h room) fun d => laneReads d (blocks h.a)
  else laneReads (seed h) (blocks h.a)

def cachedTape (G : Hash) (h : Header) (i : ℕ) : Challenge := ((readTape h).run G)[i]!

theorem laneReads_bound (d : Digest64) (n : ℕ) : (laneReads d n).QueryBound n := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [laneReads,OracleComp.queryBound_queryBind_succ]
    exact fun _ => ih.bind (m:=0) (fun _ => trivial)

theorem readTape_bound (h : Header) : (readTape h).QueryBound (blocks h.a+1) := by
  unfold readTape
  split
  · rw [OracleComp.queryBound_queryBind_succ]
    exact fun d => laneReads_bound d _
  · exact (laneReads_bound _ _).mono (Nat.le_succ _)

theorem laneReads_run (G : Hash) (d : Digest64) (n : ℕ) :
    let out := (laneReads d n).run G
    out.size = n ∧ ∀ i, i < n → out[i]! = QuadShell.draw (G (laneAddress d i)) := by
  induction n with
  | zero => exact ⟨rfl,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨size,old⟩ := ih
    rw [laneReads,OracleComp.run_queryBind,OracleComp.run_bind,OracleComp.run_pure]
    dsimp only
    refine ⟨by rw [Array.size_push,size],?_⟩
    intro i hi
    rw [Product.pushed,size]
    split
    · next eq => rw [eq]
    · exact old i (by omega)

theorem readTape_run (G : Hash) (h : Header) :
    (readTape h).run G = (laneReads (seedFrom G h) (blocks h.a)).run G := by
  unfold readTape seedFrom
  split
  · rw [OracleComp.run_queryBind]
  · rfl

theorem readTape_size (G : Hash) (h : Header) : ((readTape h).run G).size = blocks h.a := by
  rw [readTape_run]
  exact (laneReads_run ..).1

theorem cachedTape_live (G : Hash) (h : Header) (i : ℕ) (hi : i < blocks h.a) :
    cachedTape G h i = tape G h i := by
  rw [cachedTape,readTape_run]
  exact (laneReads_run ..).2 i hi

theorem laneReads_trace (G : Hash) (d : Digest64) (n : ℕ) :
    trace G (laneReads d n) =
      (List.range n).reverse.map (fun i => (laneAddress d i,G (laneAddress d i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [laneReads,trace,trace_bind,trace,List.append_nil,ih,List.range_succ,
      List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons]

theorem readTape_trace (G : Hash) (h : Header) (room : (seedMessage h).size ≤ limit) :
    trace G (readTape h) =
      (seedAddress h room,G (seedAddress h room)) ::
        (List.range (blocks h.a)).reverse.map (fun i =>
          (laneAddress (seedFrom G h) i,G (laneAddress (seedFrom G h) i))) := by
  rw [readTape,dite_eq_left room,trace,laneReads_trace,seedFrom_live G h room]

theorem readTape_exact (G : Hash) {a : Profile} {prev : TraceLine.Claim}
    {raw : ByteArray} {h : Header} (ok : header? a prev raw = some h) :
    (trace G (readTape h)).length = blocks h.a+1 := by
  rw [readTape_trace G h (parsed_seed_room ok),List.length_cons,List.length_map,
    List.length_reverse,List.length_range]

theorem readTape_off (G : Hash) (h : Header) (room : (seedMessage h).size ≤ limit)
    {z : Space} {d : Digest64} (mem : (z,d) ∈ trace G (readTape h)) :
    z.personal ≠ productTag.toUTF8 := by
  rw [readTape_trace G h room,List.mem_cons] at mem
  rcases mem with same|other
  · rw [(Prod.mk.inj same).1]
    exact seed_off _ _
  · obtain ⟨i,_,same⟩ := List.mem_map.mp other
    rw [← (Prod.mk.inj same).1]
    exact lane_off _ _

end Cryptix.CertiAkita.Direct.Tail
