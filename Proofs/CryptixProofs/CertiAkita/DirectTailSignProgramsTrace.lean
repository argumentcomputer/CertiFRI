import CryptixProofs.CertiAkita.DirectTailSignPrograms

/-!
# Ordered oracle calls of the signed checks

A single observation appends the seed and lane queries to its
prefix trace. A pair appends the second prefix once the first
header parses. The joint trace consists entirely of primary-table
queries, even if a later step rejects. All multiplicities are kept.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open QuadField (F)
open TraceLine (Hash)
open Product.Physical
open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)
open Replay (Route)
open OracleReplay (trace)

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (v u : W → Array F)

open OracleReplay (trace_bind)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)

variable {H : Hash} {G : Pair.Joint} {w t : W} {h k : Header}

theorem selected_data {z : Replay.Request} (ok : r.pick H w = some z) :
    r.pick H w = some ⟨z.h,r.proof w⟩ ∧ z.h.a = (r.input w).x.profile ∧
      (seedMessage z.h).size ≤ DigitCheck.limit := by
  have copy := ok
  obtain ⟨c,_,endAt⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨a,read,last⟩ := Option.bind_eq_some_iff.mp endAt
  obtain rfl := Option.some.inj last
  exact ⟨copy,(header_fields read).2.1,parsed_seed_room read⟩

theorem select_trace (w : W) (H : Hash) :
    trace H (selectHeader r.front (r.input w) (r.proof w)) =
      trace H (stream r.front (r.input w)) := by
  rw [selectHeader,andThen?,trace_bind]
  cases (stream r.front (r.input w)).run H <;> simp only [trace,List.append_nil]

theorem one_trace (ok : r.pick H w = some ⟨h,r.proof w⟩) :
    trace H (one r x s v u w) = trace H (stream r.front (r.input w)) ++ trace H (readTape h) := by
  rw [one,andThen?,trace_bind,select_trace,select_hit r ok]
  simp only [trace_bind,trace,List.append_nil]

theorem one_count (ok : r.pick H w = some ⟨h,r.proof w⟩) :
    (trace H (one r x s v u w)).length =
      (trace H (stream r.front (r.input w))).length + (blocks h.a + 1) := by
  have room : (seedMessage h).size ≤ DigitCheck.limit := (selected_data r ok).2.2
  rw [one_trace r x s v u ok,List.length_append,readTape_trace _ _ room,List.length_cons,
    List.length_map,List.length_reverse,List.length_range]

theorem one_miss (miss : r.pick H w = none) :
    (one r x s v u w).run H = none ∧
      trace H (one r x s v u w) = trace H (stream r.front (r.input w)) := by
  have no : (selectHeader r.front (r.input w) (r.proof w)).run H = none := by
    rw [selectHeader_exact,← Route.pick,miss]
    rfl
  constructor
  · rw [one,run_next,no]
    rfl
  · rw [one,andThen?,trace_bind,select_trace,no]
    simp only [trace,List.append_nil]

def primaryEntry (x : Space × Digest64) := ((false,x.1),x.2)

theorem primary_trace {Z : Type} (G : Pair.Joint) (p : Pair.Calls Z) :
    trace G (Pair.primary p) = (trace (Pair.original G) p).map primaryEntry := by
  induction p with
  | pure => rfl
  | queryBind z next ih =>
    rw [Pair.primary,trace,trace,ih,List.map_cons]
    rfl

theorem two_primary (w t : W) (G : Pair.Joint) {z : Bool × Space} {d : Digest64}
    (mem : (z,d) ∈ trace G (two r x s v u w t)) : z.1 = false := by
  rw [two,primary_trace] at mem
  obtain ⟨a,_,eq⟩ := List.mem_map.mp mem
  exact (congrArg (fun y => y.1.1) eq).symm

theorem two_trace (left : r.pick (Pair.original G) w = some ⟨h,r.proof w⟩) (t : W) :
    trace G (two r x s v u w t) =
      (trace (Pair.original G) (stream r.front (r.input w)) ++
       trace (Pair.original G) (stream r.front (r.input t))).map primaryEntry := by
  rw [two,primary_trace,onPrimary,andThen?,trace_bind,select_trace,select_hit r left]
  dsimp only
  rw [andThen?,trace_bind,select_trace]
  cases (selectHeader r.front (r.input t) (r.proof t)).run (Pair.original G) <;>
    simp only [trace,List.append_nil]

theorem two_count (left : r.pick (Pair.original G) w = some ⟨h,r.proof w⟩) (t : W) :
    (trace G (two r x s v u w t)).length =
      (trace (Pair.original G) (stream r.front (r.input w))).length +
      (trace (Pair.original G) (stream r.front (r.input t))).length := by
  rw [two_trace r x s v u left t,List.length_map,List.length_append]

theorem two_miss (miss : r.pick (Pair.original G) w = none) (t : W) :
    (two r x s v u w t).run G = none ∧
      trace G (two r x s v u w t) =
        (trace (Pair.original G) (stream r.front (r.input w))).map primaryEntry := by
  have no : (selectHeader r.front (r.input w) (r.proof w)).run (Pair.original G) = none := by
    rw [selectHeader_exact,← Route.pick,miss]
    rfl
  constructor
  · rw [two,Pair.primary_run,onPrimary,run_next,no]
    rfl
  · rw [two,primary_trace,onPrimary,andThen?,trace_bind,select_trace,no]
    simp only [trace,List.append_nil]

end Cryptix.CertiAkita.Direct.Tail.Sign
