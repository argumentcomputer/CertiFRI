import CryptixProofs.CertiAkita.V7TailWords

/-!
# Recording the physical PoW and index reads

The reader returns every requested index, whether or not the PoW
residue is zero. The trace describes this complete request. There
are no extra calls for padding any single low-bit request.
-/

namespace Cryptix.CertiAkita.V7.Tail.Words

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Oracle OracleComp
open Physical (Hash State word rawWord bytes)
open HonestRunOracle
open OracleReplay (trace)
open V7Sample (Within)

abbrev Response := Bool × List ℕ

def collect (height : ℕ) (ok : Bool) : ℕ → List ℕ → Rd (Option Response)
  | 0,acc => .done (some (ok,acc.reverse))
  | n+1,acc => .read fun x => collect height ok n (x.toNat % 2^height :: acc)

def reader (height n : ℕ) : Rd (Option Response) :=
  .read fun x => collect height (x.toNat % 2^28 == 0) n []

def program (c : V7Challenger) (height n : ℕ) :=
  Physical.scan (reader height n) c

theorem collect_bound (height : ℕ) (ok : Bool) (n : ℕ) (acc : List ℕ) :
    Within n (collect height ok n acc) := by
  induction n generalizing acc with
  | zero => exact .done _
  | succ n ih => exact .read (fun _ => ih _)

theorem reader_bound (height n : ℕ) : Within (n+1) (reader height n) :=
  .read (fun _ => collect_bound ..)

theorem bound (c : V7Challenger) (height n : ℕ) :
    (program c height n).QueryBound ((n+8)/8+1) :=
  (Physical.scan_bound (reader_bound height n) c).mono (Physical.budget_le _ _)

variable (H : Hash)

def after : ℕ → V7Challenger → V7Challenger
  | 0,c => c
  | n+1,c => after n ((word c).run H).1

theorem after_succ (n : ℕ) (c : V7Challenger) :
    after H (n+1) c = ((word (after H n c)).run H).1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih _

theorem after_flush (n : ℕ) (c : V7Challenger) :
    after H (n+1) ((Physical.flush c).run H) = after H (n+1) c := by
  rw [after,after,Physical.read_flushed]

theorem advance {c : V7Challenger} {r : UInt64} {d : Digest64} {i : ℕ}
    (cur : Physical.Cursor H r d 0 i c) (n : ℕ) :
    Physical.Cursor H r d 0 (i+n) (after H n c) := by
  induction n with
  | zero => exact cur
  | succ n ih =>
    rw [after_succ]
    exact ih.next

theorem collect_run (height : ℕ) (ok : Bool) (n : ℕ) (acc : List ℕ) (c : V7Challenger) :
    (Physical.scan (collect height ok n acc) c).run H =
      (after H n c,some (ok,acc.reverse ++
        List.ofFn fun j : Fin n => (rawWord H j.val c).toNat % 2^height)) := by
  induction n generalizing c acc with
  | zero =>
    rw [List.ofFn_zero,List.append_nil]
    rfl
  | succ n ih =>
    rw [collect,Physical.scan,run_bind,ih,List.reverse_cons,List.ofFn_succ,
      List.append_assoc,List.singleton_append]
    rfl

theorem collect_consumed (height : ℕ) (ok : Bool) (n : ℕ) (acc : List ℕ) (c : V7Challenger) :
    Physical.consumed H (collect height ok n acc) c = n := by
  induction n generalizing c acc with
  | zero => rfl
  | succ n ih =>
    rw [collect,Physical.consumed]
    exact congrArg Nat.succ (ih _ _)

theorem consumed (c : V7Challenger) (height n : ℕ) :
    Physical.consumed H (reader height n) c = n+1 := by
  rw [reader,Physical.consumed]
  exact congrArg Nat.succ (collect_consumed ..)

theorem run (c : V7Challenger) (height n : ℕ) :
    (program c height n).run H =
      (after H (n+1) c,some ((rawWord H 0 c).toNat % 2^28 == 0,
        List.ofFn fun j : Fin n => (rawWord H (j.val+1) c).toNat % 2^height)) := by
  rw [program,reader,Physical.scan,run_bind,collect_run]
  rfl

theorem trace_eq (c : V7Challenger) (height n : ℕ) :
    let u := (Physical.flush c).run H
    trace H (program c height n) =
      trace H (Physical.flush c) ++ Physical.sequence H u (Physical.needed u (n+1)) := by
  rw [program,reader,Physical.scan_trace H (fun x => collect_bound height (x.toNat % 2^28 == 0) n [])]
  dsimp only
  rw [←consumed H c height n]
  rfl

theorem after_data {c : V7Challenger} {r : UInt64} {d : Digest64}
    (cur : Physical.Cursor H r d 0 0 ((Physical.flush c).run H)) (n : ℕ) :
    let out := after H (n+1) c
    out.pending.size = 0 ∧ out.round = r ∧ out.state = d ∧
      out.outWords = digest64Words (H (.squeeze r d (n/8).toUInt64)) ∧
      out.outPos = n%8+1 ∧ out.squeezeCtr = (n/8).toUInt64+1 := by
  have data := (advance H cur n).read.2
  rw [←after_succ,after_flush] at data
  simpa only [Physical.chunk,Nat.zero_add,UInt64.zero_add] using data

end Cryptix.CertiAkita.V7.Tail.Words
