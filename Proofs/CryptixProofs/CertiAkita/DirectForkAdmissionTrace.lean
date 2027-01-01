import CryptixProofs.CertiAkita.DirectForkAdmission

/-!
# Ordered cost of admission on a continued packet

The program visits the original header queries, one PFold03 seed,
the live PLane03 bank, the energy product, and the continuation in
that order. Projecting the result to the selected seed adds no calls.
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

private theorem trace_next {Y Z : Type} {H : Hash} {p : Program Y} {y : Y}
    (ok : p.run H = some y) (next : Y → Program Z) :
    trace H (andThen? p next) = trace H p ++ trace H (next y) := by
  rw [andThen?,trace_bind,ok]

theorem afterHeader_trace (h : Header) (s : Array F) (raw : ByteArray)
    (check : Pending → Calls Bool) (H : Hash) (p : Pending)
    (room : (seedMessage h).size ≤ DigitCheck.limit)
    (done : (program h s (tape H h) raw).run H = some p) :
    trace H (afterHeader s raw check h) =
      trace H (readTape h) ++ trace H (program h s (tape H h) raw) ++ trace H (check p) := by
  have agree : program h s (fun i => ((readTape h).run H)[i]!) raw =
      program h s (tape H h) raw := cached_script h s raw H
  rw [afterHeader,trace_next (prefetch_run h H room),prefetch_trace h H room]
  dsimp only
  rw [agree,trace_next done,trace_bind,trace,List.append_nil,List.append_assoc]

variable {W : Type} (r : Route W) (x : Input) (s : Array F) (later : Later W)

theorem admission_trace_cache (w : W) (H : Hash) :
    trace H (admission r x s later w) = trace H (admissionCache r x s later w) := by
  rw [admission,andThen?,trace_bind]
  cases (admissionCache r x s later w).run H <;> simp only [trace,List.append_nil]

theorem admission_trace {w : W} {H : Hash} {h : Header} {q : Pending}
    (ok : Issued r x s w H h q) :
    trace H (admission r x s later w) =
      trace H (selectHeader r.front (r.input w) (r.proof w)) ++
      trace H (readTape h) ++ trace H (program h s (tape H h) (r.proof w)) ++
      trace H (later w q) := by
  obtain ⟨fit,read,setup,run⟩ := ok.2.2.1
  have gate : precheck r x s w := ⟨ok.1,fit,by rwa [← ok.1]⟩
  have selected := (select_iff r w H h).mpr ⟨ok.2.1,read⟩
  rw [admission_trace_cache,admissionCache,ite_eq_left gate,trace_next selected,
    afterHeader_trace _ _ _ _ _ _ (parsed_seed_room read) run]
  simp only [List.append_assoc]

theorem admission_length {w : W} {H : Hash} {h : Header} {q : Pending}
    (ok : Issued r x s w H h q) :
    (trace H (admission r x s later w)).length =
      (trace H (selectHeader r.front (r.input w) (r.proof w))).length +
        (blocks h.a + 1) + (trace H (program h s (tape H h) (r.proof w))).length +
        (trace H (later w q)).length := by
  rw [admission_trace r x s later ok,List.length_append,List.length_append,List.length_append,
    Direct.Tail.readTape_exact H ok.header]

end Cryptix.CertiAkita.Direct.Fork.Tail
