import CryptixProofs.CertiAkita.DirectTailSignRouter
import CryptixProofs.CertiAkita.DirectPairSound

/-!
# Exact CPU semantics for signed comparison programs

Both machines use the fixed optional pair witness output. A
successful implementation must return the program's exact output
and record its ordered query trace. The score may depend on the
oracle used for this run. It is applied after decoding the output.
-/

noncomputable section
namespace Cryptix.CertiAkita.Direct.Tail.Sign

open Product.Physical
open ExtractMeter (Strategy keyWidth)
open Meter (Cost Format Plan bits ioTicks)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiBlake2b (Digest64)
open LinkDigest (Space)
open TraceLine (Hash)
open Qrom (probability xor)
open OracleReplay (trace trace_length_le)

abbrev OneProgram (W : Type) := W → DigitCheck.Program Pair.Output

abbrev TwoProgram (W : Type) :=
  W → W → OracleComp (fun _ : Bool × Space => Digest64) (Option Pair.Output)

namespace CPU

variable {X V : Type} [Fintype X] [Fintype V]
    {fmt : Format X Digest64 V (Option Pair.Output)}

def Executes (cpu : Plan fmt) (v : V) (H : X → Digest64)
    (p : OracleComp (fun _ : X => Digest64) (Option Pair.Output)) :=
  ∃ tr, cpu.run v H = some tr ∧ tr.log = trace H p ∧ cpu.returns tr (p.run H)

def Within (cpu : Plan fmt) (v : V) (H : X → Digest64) (before : Cost) (m : ℕ) (cap : Cost) :=
  ∃ tr, cpu.run v H = some tr ∧ tr.log.length ≤ m ∧ (before.seq (cpu.actual m tr)).Fits cap

variable {cpu : Plan fmt} {v : V} {H : X → Digest64}
    {p : OracleComp (fun _ : X => Digest64) (Option Pair.Output)} {m : ℕ}

theorem Executes.exact (exec : Executes cpu v H p) (event : Option Pair.Output → Prop) :
    cpu.success event v H ↔ event (p.run H) := by
  obtain ⟨tr,run,_,returned⟩ := exec
  constructor
  · rintro ⟨t,y,ok,out,hit⟩
    cases Option.some.inj (ok.symm.trans run)
    exact fmt.result.unique out returned ▸ hit
  · exact fun hit => ⟨tr,_,run,returned,hit⟩

theorem Executes.charged (exec : Executes cpu v H p) (before : Cost) (bound : p.QueryBound m) :
    ∃ tr, cpu.run v H = some tr ∧ tr.log = trace H p ∧ cpu.returns tr (p.run H) ∧
      tr.log.length ≤ m ∧
      tr.ticks = cpu.code.length + tr.log.length * ioTicks fmt.keyWidth Digest64 ∧
      (before.seq (cpu.actual m tr)).calls = before.calls + tr.log.length ∧
      (before.seq (cpu.actual m tr)).Fits (before.seq (cpu.reserve m)) := by
  obtain ⟨tr,run,log,returned⟩ := exec
  have small : tr.log.length ≤ m := by
    rw [log]
    exact trace_length_le H p bound
  refine ⟨tr,run,log,returned,small,(Meter.Command.timing fmt _ _ run).1,?_,
    Cost.Fits.seq ⟨le_rfl,le_rfl,le_rfl⟩ (cpu.fits run small)⟩
  change before.calls+(0+tr.log.length) = _
  rw [Nat.zero_add]

theorem Executes.within (exec : Executes cpu v H p) (before : Cost) (bound : p.QueryBound m) :
    Within cpu v H before m (before.seq (cpu.reserve m)) := by
  obtain ⟨tr,run,_,_,small,_,_,fits⟩ := exec.charged before bound
  exact ⟨tr,run,small,fits⟩

theorem reserve_time (cpu : Plan fmt) (m : ℕ) :
    (cpu.reserve m).time =
      (cpu.width + bits V + cpu.prepare.length) +
      (cpu.width + 9*cpu.capacity + m*Meter.logWidth fmt.keyWidth Digest64 +
       (cpu.code.length + m*ioTicks fmt.keyWidth Digest64) + fmt.result.width) := rfl

theorem reserve_width (cpu : Plan fmt) (m : ℕ) :
    (cpu.reserve m).width = max (bits V + cpu.width)
      (2*cpu.width + fmt.keyWidth + bits Digest64 +
       m*Meter.logWidth fmt.keyWidth Digest64 + fmt.result.width) := rfl

end CPU

end Cryptix.CertiAkita.Direct.Tail.Sign
