import CryptixProofs.CertiAkita.DirectExtractMeterJoint
import CryptixProofs.CertiAkita.DirectExtractRepeatTranscript

/-!
# Preparing independent direct shell neighbors

Each candidate starts with a fresh basis preparation of the entire
prover. Only the physical site labels and their original answers
are shared. The application supplies the already chosen site.
No unknown quantum state is copied or reset between challenges.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Attempts

open Cryptix.CertiFRI.Qrom
open Cryptix.CertiBlake2b (Digest64)
open Meter (Step Cost Word)
open LinkDigest (Space)
open TraceLine (Hash)
open ExtractMeter (Strategy keyWidth refreshTicks)
open Extract (Site Draw Replies)
open Shallow.ShellAdvantage.Shared (Delays count)
open scoped Classical


def slotBits (d : Digest64) : Word 267 :=
  fun i => (BitVec.ofFin (QuadShell.slot d)).getLsbD i.val

def same (d e : Digest64) :=
  ExtractMeter.Compare.forward (slotBits d) (slotBits e)
    (ExtractMeter.Compare.ladder 267) (ExtractMeter.Compare.blank 267) (Fin.last 267)

set_option exponentiation.threshold 512 in
theorem same_iff (d e : Digest64) :
    same d e = true ↔ QuadShell.draw d = QuadShell.draw e := by
  rw [same,ExtractMeter.Compare.test,QuadShell.draw_eq_iff]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have eq : BitVec.ofFin (QuadShell.slot d) = BitVec.ofFin (QuadShell.slot e) :=
      BitVec.eq_of_getLsbD_eq fun i hi => congrFun h ⟨i,hi⟩
    exact congrArg BitVec.toFin eq
  · funext i
    exact congrArg (fun w : QuadShell.Slot => (BitVec.ofFin w).getLsbD i.val) h

/-- One physical fetch and one cached word per selected coordinate.
Later reads index this table. -/
abbrev Window (v : Site) := Fin v.width → Space × Digest64

variable (v : Site)

def fill (H : Hash) : Window v :=
  fun i => (v.addr i,Qrom.xor (H (v.addr i)) Digest64.zero)

def program (cache : Window v) (i : Fin v.width) (d : Digest64) : ExtractMeter.Refresh :=
  ⟨(cache i).1,(cache i).2,d⟩

def changed (cache : Window v) (i : Fin v.width) (d : Digest64) :=
  !(same d (cache i).2)

def adjusted (H : Hash) (cache : Window v) (i : Fin v.width) (d : Digest64) : Hash :=
  fun x => (ExtractMeter.query H (program v cache i d) x Digest64.zero).1

theorem changed_iff (H : Hash) (i : Fin v.width) (d : Digest64) :
    changed v (fill v H) i d = true ↔
      QuadShell.draw d ≠ QuadShell.draw (H (v.addr i)) := by
  simp only [changed,fill,Qrom.xor_blank]
  rw [ne_eq,←same_iff]
  cases same d (H (v.addr i)) <;> decide

theorem adjusted_eq (H : Hash) (i : Fin v.width) (d : Digest64) :
    adjusted v H (fill v H) i d = Function.update H (v.addr i) d :=
  ExtractMeter.response_eq ..

variable {W : Type} [Fintype W] (A : Strategy W)

def original (H : Hash) := Step.exec Qrom.xor H A.tape A.init

def fresh (H : Hash) (cache : Window v) (i : Fin v.width) (d : Digest64) :=
  ExtractMeter.run H (program v cache i d) A.tape A.init

theorem original_eq (H : Hash) :
    original A H = A.prover.step A.calls (Qrom.Reprogram.before A.prover Qrom.xor H A.calls) :=
  A.tape_run ..

omit [Fintype W] in
theorem fresh_eq (H : Hash) (i : Fin v.width) (d : Digest64) :
    fresh v A H (fill v H) i d = original A (Function.update H (v.addr i) d) :=
  ExtractMeter.run_eq H (v.addr i) d A.tape A.init

/-- A callback consists of a complete measured packet builder and
logged bit program. Its one-bit return is the acceptance flag. -/
structure Callback (W : Type) [Fintype W] where
  format : Meter.Format Space Digest64 W Bool
  packet : W → ByteArray
  script : Meter.Script Space Digest64 Bool
  cap : ℕ
  compiled : Meter.Realization format packet script cap
  reader : ExtractMeter.Reader W
  compatible : ExtractMeter.Compatible reader format
  output : format.result.width = 1
  code : ∀ b, format.result.code b = some (fun _ => b)

namespace Callback

variable (C : Callback W)

def pass (w : W) (G : Hash) :=
  (C.script (C.packet w)).run G = true

def trail (w : W) (G : Hash) :=
  (C.compiled.plan.run w G).getD ⟨fun _ => false,[],0⟩

theorem actual (w : W) (G : Hash) : C.compiled.plan.run w G = some (C.trail w G) := by
  obtain ⟨t,h,_⟩ := C.compiled.executes w G
  rw [trail,h,Option.getD_some]

theorem records (w : W) (G : Hash) :
    let t := C.trail w G
    t.log = OracleReplay.trace G (C.script (C.packet w)) ∧
    t.ticks = C.compiled.plan.code.length +
      t.log.length * Meter.ioTicks C.format.keyWidth Digest64 ∧ t.log.length ≤ C.cap := by
  obtain ⟨t,h,log,_⟩ := C.compiled.executes w G
  have eq := Option.some.inj ((C.actual w G).symm.trans h)
  have cost := (Meter.Command.timing C.format _ G h).1
  have limit : t.log.length ≤ C.cap := log ▸ OracleReplay.trace_length_le _ _ (C.compiled.bounded _)
  exact eq.symm ▸ ⟨log,cost,limit⟩

def result (w : W) (G : Hash) :=
  (C.trail w G).memory (C.compiled.plan.output ⟨0,by rw [C.output]; decide⟩)

theorem result_eq (w : W) (G : Hash) : C.result w G = (C.script (C.packet w)).run G := by
  obtain ⟨t,h,_,ret⟩ := C.compiled.executes w G
  have eq := Option.some.inj ((C.actual w G).symm.trans h)
  unfold Meter.Plan.returns at ret
  rw [C.code] at ret
  rw [result,eq]
  exact congrFun (Option.some.inj ret).symm _

end Callback

end Cryptix.CertiAkita.Direct.Attempts
