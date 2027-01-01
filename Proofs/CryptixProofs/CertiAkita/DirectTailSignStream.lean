import CryptixProofs.CertiAkita.DirectTailSignStreamCache

/-!
# A bounded oracle program for the full prefix and packed-tail header

The first 1,133 queries suffice through the carried header. The
second range check, lane bank and product use at most 80, 256 and
29 more. One last query supplies the trace-line digest. The budget
also applies when parsing fails or an oracle draw is rejected.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open QuadField (E F)
open Reduction (Claims Pending)
open TraceLine (Hash Claim)
open Product (Instance Request ShellTape)
open Product.Physical (frozen reader)
open Product.Physical.Pair (replay replay_bound replay_exact childReads child_bound child_lane)
open Cryptix.CertiAkita.Direct.Sequential (Packet Evaluation secondTicket afterSecond lineTicket outside)
open Cryptix.CertiFRI.Oracle (OracleComp)
open DigitCheck (Program andThen? run_next bound_next)

def childStep (b : Packet) (h : Second.Header) : Program Pending :=
  andThen? (secondTicket b h).verify fun c =>
    andThen? (childRequest b h c) fun z => .pure (some (z.pending h.next))

theorem childStep_bound (b : Packet) (h : Second.Header) : (childStep b h).QueryBound 365 :=
  bound_next (DigitCheck.upper ..) fun c =>
    bound_next (m:=0) (childRequest_bound b h c) fun _ => by trivial

theorem childStep_exact (front : Front) (b : Packet) (h : Second.Header) (H : Hash) :
    (childStep b h).run H = afterSecond (frozen front H) b H h := by
  simp only [childStep,run_next,OracleComp.run_pure,childRequest_exact,
    afterSecond,frozen,Product.pipeline,Option.bind_eq_bind,Option.pure_def]

def traceStep (b : Packet) (p : Pending) : Program Claim :=
  match lineTicket b.x.profile p b.line with
  | none => .pure none
  | some z => .queryBind z.addr fun d => .pure (TraceLine.finish? z.prev z.r z.m d)

theorem traceStep_bound (b : Packet) (p : Pending) : (traceStep b p).QueryBound 1 := by
  unfold traceStep
  split
  · trivial
  · rw [OracleComp.queryBound_queryBind_succ]
    intro d
    trivial

theorem traceStep_exact (b : Packet) (p : Pending) (H : Hash) :
    (traceStep b p).run H =
      (lineTicket b.x.profile p b.line).bind (fun z => z.replay H) := by
  rw [traceStep]
  cases lineTicket b.x.profile p b.line <;> rfl

def stream (front : Front) (b : Packet) : Program Claim :=
  andThen? (replay front b) fun h => andThen? (childStep b h) (traceStep b)

theorem stream_profile_bound (front : Front) (b : Packet) :
    (stream front b).QueryBound (Product.Physical.Pair.cap b.x.profile + 366) :=
  bound_next (replay_bound front b) fun h =>
    bound_next (childStep_bound b h) (traceStep_bound b)

theorem stream_bound (front : Front) (b : Packet) :
    (stream front b).QueryBound 1499 :=
  (stream_profile_bound front b).mono (by cases b.x.profile <;> decide +kernel)

theorem stream_exact (front : Front) (b : Packet) (H : Hash) :
    (stream front b).run H = Replay.Before front b H := by
  rw [Replay.Before,Sequential.execute,Product.Physical.last_eq,Sequential.last,Sequential.second]
  simp only [stream,run_next,replay_exact,childStep_exact front,traceStep_exact,Option.bind_assoc]

def selectHeader (front : Front) (b : Packet) (proof : ByteArray) : Program Header :=
  andThen? (stream front b) fun c => .pure (header? b.x.profile c (proof.extract 0 headerBytes))

theorem selectHeader_bound (front : Front) (b : Packet) (proof : ByteArray) :
    (selectHeader front b proof).QueryBound 1499 :=
  bound_next (m:=0) (stream_bound front b) fun _ => by trivial

theorem selectHeader_exact (front : Front) (b : Packet) (proof : ByteArray) (H : Hash) :
    (selectHeader front b proof).run H = (Replay.choose front b proof H).map (·.h) := by
  rw [selectHeader,run_next,stream_exact,Replay.choose]
  cases Replay.Before front b H with
  | none => rfl
  | some c =>
    simp only [Option.bind_eq_bind,Option.bind_some,OracleComp.run_pure]
    cases header? b.x.profile c (proof.extract 0 headerBytes) <;> rfl

end Cryptix.CertiAkita.Direct.Tail.Sign
