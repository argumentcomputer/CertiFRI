import CryptixProofs.CertiAkita.DirectForkObserved
import CryptixProofs.CertiAkita.DirectTailSignStream
import CryptixProofs.CertiAkita.DirectTailLanesRead

/-!
# Retaining the physical lane answers during admission

Read PFold03 once, then execute the actual laneReads program. Keep
the raw digest of every visited lane alongside its decoded challenge.
The query order descends, so the recorded replies are reversed once
to put the live blocks in increasing order.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Fork.Tail

open QuadField (F)
open QuadShell (Challenge)
open LinkDigest (Space)
open Cryptix.CertiBlake2b (Digest64)
open Reduction (Pending)
open TraceLine (Hash)
open Cryptix.CertiFRI.Oracle (OracleComp)
open OracleReplay (trace trace_bind)
open DigitCheck (Program andThen? run_next bound_next)
open Direct.Tail (Header blocks seedAddress seedFrom seedFrom_live seedMessage tape
  laneReads laneReads_bound laneReads_trace laneAddress readTape readTape_run cachedTape
  header? headerBytes header_fields parsed_seed_room evaluate_cached)
open Direct.Tail.Replay (Route Before Done program program_run finish)
open Direct.Tail.Sign (selectHeader selectHeader_bound atSeed)

abbrev Calls (Y : Type) := OracleComp (fun _ : Space => Digest64) Y

structure Cache where
  seed : Digest64
  lanes : Array Digest64

def cacheOf (a : Profile) (H : Hash) (d : Digest64) : Cache :=
  ⟨d,((List.range (blocks a)).map fun i => H (laneAddress d i)).toArray⟩

theorem cache_size (a : Profile) (H : Hash) (d : Digest64) :
    (cacheOf a H d).lanes.size = blocks a := by simp [cacheOf]

theorem cache_lane (a : Profile) (H : Hash) (d : Digest64) (i : Index a) :
    (cacheOf a H d).lanes[i.val]! = H (addr d i) := by
  rw [getElem!_pos _ _ (by rw [cache_size];exact i.isLt)]
  simp only [cacheOf,List.getElem_toArray,List.getElem_map,List.getElem_range,addr]

private def logged {Y : Type} : Calls Y → Calls (Y × List Digest64)
  | .pure value => .pure (value,[])
  | .queryBind z next => .queryBind z fun d =>
    (logged (next d)).bind fun result => .pure (result.1,d :: result.2)

private theorem logged_bound {Y : Type} (p : Calls Y) {n : ℕ} (ok : p.QueryBound n) :
    (logged p).QueryBound n := by
  induction p generalizing n with
  | pure => trivial
  | queryBind z next ih =>
    cases n with
    | zero => exact False.elim ok
    | succ n =>
      rw [logged,OracleComp.queryBound_queryBind_succ]
      exact fun d => (ih d (ok d)).bind (m:=0) (fun _ => trivial)

private theorem logged_run {Y : Type} (p : Calls Y) (H : Hash) :
    (logged p).run H = (p.run H,(trace H p).map Prod.snd) := by
  induction p with
  | pure => rfl
  | queryBind z next ih =>
    rw [logged,OracleComp.run_queryBind,OracleComp.run_bind,OracleComp.run_pure,ih,
      OracleComp.run_queryBind,trace,List.map_cons]

def prefetch (h : Header) : Program (Cache × Array Challenge) :=
  if room : (seedMessage h).size ≤ DigitCheck.limit then
    .queryBind (seedAddress h room) fun d =>
      (logged (laneReads d (blocks h.a))).bind fun v =>
        .pure (some (⟨d,v.2.reverse.toArray⟩,v.1))
  else .pure none

theorem prefetch_bound (h : Header) : (prefetch h).QueryBound 70 := by
  unfold prefetch
  split
  · rw [OracleComp.queryBound_queryBind_succ]
    intro d
    have fit : blocks h.a ≤ 69 := (live_width h.a).2
    exact (logged_bound _ ((laneReads_bound d (blocks h.a)).mono fit)).bind (m:=0)
      (fun _ => trivial)
  · trivial

theorem prefetch_run (h : Header) (H : Hash) (room : (seedMessage h).size ≤ DigitCheck.limit) :
    (prefetch h).run H = some (cacheOf h.a H (seedFrom H h),(readTape h).run H) := by
  rw [prefetch,dite_eq_left room,OracleComp.run_queryBind,OracleComp.run_bind,
    OracleComp.run_pure,logged_run,readTape_run,seedFrom_live H h room,laneReads_trace]
  simp only [List.map_map,Function.comp_def,List.map_reverse,List.reverse_reverse,cacheOf]

theorem cached_program (h : Header) (s : Array F) (proof : ByteArray) (H : Hash) :
    (program h s (cachedTape H h) proof).run H = (program h s (tape H h) proof).run H := by
  rw [program_run,program_run]
  simp only [finish,evaluate_cached]

private theorem logged_trace {Y : Type} (p : Calls Y) (H : Hash) :
    trace H (logged p) = trace H p := by
  induction p with
  | pure => rfl
  | queryBind z next ih => simp only [logged,trace,trace_bind,ih,List.append_nil]

theorem prefetch_trace (h : Header) (H : Hash) (room : (seedMessage h).size ≤ DigitCheck.limit) :
    trace H (prefetch h) = trace H (readTape h) := by
  simp only [prefetch,readTape,dite_eq_left room,trace,trace_bind,logged_trace,List.append_nil]

theorem cached_script (h : Header) (s : Array F) (proof : ByteArray) (H : Hash) :
    program h s (cachedTape H h) proof = program h s (tape H h) proof := by
  have same : finish h s (cachedTape H h) proof = finish h s (tape H h) proof := by
    funext alpha last
    simp only [finish,evaluate_cached]
  unfold program
  rw [same]

end Cryptix.CertiAkita.Direct.Fork.Tail
