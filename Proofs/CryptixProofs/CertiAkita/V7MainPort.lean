import CryptixProofs.CertiAkita.V7ChainReplay
import CryptixProofs.CertiAkita.V7WireDynamic

/-!
# Physical port sized for the dynamic pin message

The first preamble requires a smaller cap than the worst-case
pin absorption. Use the maximum of the two in the finite physical
oracle and charge every address bit in the existing port model.
A span one byte shorter fails this capacity condition. This does
not imply that an individual proof needs the entire cap, or that
the remaining verifier messages all fit.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.MainPort

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Qrom (pinnedMsgMax)
open Cryptix.CertiBlake2b (Digest64)
open Meter (Cost logWidth ioTicks)
open Meter.Compile.APQ2 (Processor)
open Index (dynamicBounds)
open PrefixChain (cap)
open WireHash (span width format Strategy port)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined
open scoped Cryptix.CertiAkita.V7.WireHash

variable (sys : System5) (nc : sys.circuits.size = 62) (nw : maxWidthBound sys 5 = 1264)
  (arity : sys.fri.maxLogArity ≤ 4)

include nc nw

theorem sizes :
    Physical.firstCap (Profile.capped sys) dynamicBounds = 4944 ∧
    pinnedMsgMax (Profile.capped sys) dynamicBounds.toBounds 5 = 156736 := by
  refine ⟨(Physical.dynamic_size (sys := Profile.capped sys) nc).2.2,?_⟩
  have count : (Profile.capped sys).circuits.size = 62 := nc
  have wide : maxWidthBound (Profile.capped sys) 5 = 1264 := nw
  rw [pinnedMsgMax,count,wide]
  rfl

theorem dynamic_cap : cap sys dynamicBounds = 6269512 := by
  obtain ⟨a,b⟩ := sizes sys nc nw
  rw [cap,a,b]
  decide

include arity

theorem fits_iff (extra : ℕ) :
    cap sys dynamicBounds ≤ span sys extra ↔ cap sys dynamicBounds ≤ extra := by
  rw [WireHash.dynamic_span sys extra nc nw arity,dynamic_cap sys nc nw]
  omega

theorem dynamic_span : span sys (cap sys dynamicBounds) = 6269512 := by
  rw [WireHash.dynamic_span sys _ nc nw arity,dynamic_cap sys nc nw]
  rfl

theorem one_short :
    span sys (cap sys dynamicBounds - 1) = 6269511 ∧
    ¬ cap sys dynamicBounds ≤ span sys (cap sys dynamicBounds - 1) := by
  rw [WireHash.dynamic_span sys _ nc nw arity,dynamic_cap sys nc nw]
  decide

theorem dynamic_width : width sys (cap sys dynamicBounds) = 50156631 := by
  rw [width,dynamic_span sys nc nw arity]
  decide +kernel

theorem short_width :
    width sys (cap sys dynamicBounds - 1) + 8 = width sys (cap sys dynamicBounds) := by
  rw [dynamic_width sys nc nw arity,width,(one_short sys nc nw arity).1]
  decide +kernel

theorem dynamic_port :
    width sys (cap sys dynamicBounds) + 1 = 50156632 ∧
    (format sys (cap sys dynamicBounds)).keyWidth = 50318965 ∧
    logWidth (format sys (cap sys dynamicBounds)).keyWidth Digest64 = 50319478 ∧
    ioTicks (format sys (cap sys dynamicBounds)).keyWidth Digest64 = 100638955 ∧
    (format sys (cap sys dynamicBounds)).result.width = 532483 ∧
    Meter.bits (Port.OutputWord (width sys (cap sys dynamicBounds) + 1)) = 51056623 := by
  obtain ⟨key,log,io,result⟩ := Port.lengths (port sys (cap sys dynamicBounds))
  unfold WireHash.format Port.OutputWord
  rw [log,io,key,result,Meter.Matrix.word_width,dynamic_width sys nc nw arity]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem dynamic_cost (B : Processor) (A : Strategy sys (cap sys dynamicBounds)) :
    Port.cost B A =
      ⟨A.tape.length + B.code.length + 2*B.width + 15402878366,
       2*B.width + 5183113024,A.calls + 100⟩ := by
  have priced := dynamic_width sys nc nw arity
  unfold Port.cost
  apply congrArg₂ (fun t w => Cost.mk t w (A.calls+100)) <;> omega

end Cryptix.CertiAkita.V7.MainPort
