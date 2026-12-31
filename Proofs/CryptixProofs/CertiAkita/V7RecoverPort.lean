import CryptixProofs.CertiAkita.V7RecordHead
import CryptixProofs.CertiAkita.V7MainPort

/-!
# Physical port for the public v7 recovery bound

The opening-value term of the public capacity dominates the prefix
terms at the dynamic aggregation dimensions. The port prices every
address bit, including the tag and the encoded message length.
One less byte fails this uniform capacity test. The same smaller
span still fits the prefix and all individual value vectors strictly
below the maximum permitted by the count bound.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.RecoverPort

open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiBlake2b (Digest64)
open Meter (Cost logWidth ioTicks)
open Meter.Compile.APQ2 (Processor)
open Index (dynamicBounds)
open Recovery (cap)
open WireHash (span width format Strategy port)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined
open scoped Cryptix.CertiAkita.V7.WireHash

variable (sys : System5) (nc : sys.circuits.size = 62) (nw : maxWidthBound sys 5 = 1264)
    (arity : sys.fri.maxLogArity ≤ 4)

include nc nw

theorem sizes :
    PrefixChain.cap sys dynamicBounds = 6269512 ∧
    RecoverLayout.countCap (Profile.capped sys) = 705312 ∧
    RecoverLayout.cap (Profile.capped sys) = 28212552 := by
  have n : RecoverLayout.countCap (Profile.capped sys) = 705312 := by
    change 9 * sys.circuits.size * maxWidthBound sys 5 = _
    rw [nc,nw]
  exact ⟨MainPort.dynamic_cap sys nc nw,n,by rw [RecoverLayout.cap,n]⟩

theorem dynamic_cap : cap sys dynamicBounds = 28212552 := by
  obtain ⟨prefixSize,_,values⟩ := sizes sys nc nw
  rw [cap,prefixSize,values]
  rfl

include arity

theorem fits_iff (extra : ℕ) :
    cap sys dynamicBounds ≤ span sys extra ↔ cap sys dynamicBounds ≤ extra := by
  rw [WireHash.dynamic_span sys extra nc nw arity,dynamic_cap sys nc nw]
  omega

theorem dynamic_span : span sys (cap sys dynamicBounds) = 28212552 := by
  rw [WireHash.dynamic_span sys _ nc nw arity,dynamic_cap sys nc nw]
  rfl

theorem one_short :
    span sys (cap sys dynamicBounds - 1) = 28212551 ∧
      ¬ cap sys dynamicBounds ≤ span sys (cap sys dynamicBounds - 1) := by
  rw [WireHash.dynamic_span sys _ nc nw arity,dynamic_cap sys nc nw]
  decide

theorem short_prefix :
    PrefixChain.cap sys dynamicBounds ≤ span sys (cap sys dynamicBounds - 1) := by
  rw [MainPort.dynamic_cap sys nc nw,(one_short sys nc nw arity).1]
  decide

theorem short_values_iff (f : PcsStep.Frame) :
    72 + (RecoverLayout.valueBytes f).size ≤ span sys (cap sys dynamicBounds - 1) ↔
      f.values.size < RecoverLayout.countCap (Profile.capped sys) := by
  rw [(one_short sys nc nw arity).1,(sizes sys nc nw).2.1,RecoverLayout.bytes_size]
  omega

theorem dynamic_width : width sys (cap sys dynamicBounds) = 225700953 := by
  rw [width,dynamic_span sys nc nw arity]
  decide +kernel

theorem short_width :
    width sys (cap sys dynamicBounds - 1) + 8 = width sys (cap sys dynamicBounds) := by
  rw [dynamic_width sys nc nw arity,width,(one_short sys nc nw arity).1]
  decide +kernel

theorem dynamic_port :
    width sys (cap sys dynamicBounds) + 1 = 225700954 ∧
    (format sys (cap sys dynamicBounds)).keyWidth = 225863287 ∧
    logWidth (format sys (cap sys dynamicBounds)).keyWidth Digest64 = 225863800 ∧
    ioTicks (format sys (cap sys dynamicBounds)).keyWidth Digest64 = 451727599 ∧
    (format sys (cap sys dynamicBounds)).result.width = 532483 ∧
    Meter.bits (Port.OutputWord (width sys (cap sys dynamicBounds) + 1)) = 226600945 := by
  obtain ⟨key,log,io,result⟩ := Port.lengths (port sys (cap sys dynamicBounds))
  unfold WireHash.format Port.OutputWord
  rw [log,io,key,result,Meter.Matrix.word_width,dynamic_width sys nc nw arity]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem dynamic_cost (B : Processor) (A : Strategy sys (cap sys dynamicBounds)) :
    Port.cost B A =
      ⟨A.tape.length + B.code.length + 2*B.width + 69119440898,
       2*B.width + 23264178190,A.calls + 100⟩ := by
  have priced := dynamic_width sys nc nw arity
  unfold Port.cost
  apply congrArg₂ (fun t w => Cost.mk t w (A.calls+100)) <;> omega

end Cryptix.CertiAkita.V7.RecoverPort
