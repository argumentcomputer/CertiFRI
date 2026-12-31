import CheckV7Wire

/-!
# The measured physical reduction and its open live-batch term

The remaining pure prover has only the v7 side of the table. Its
gate cost is not used for the matrix assumption. That assumption
applies to the original circuit with the full measured port.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Wire

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiFRI.Exec.Stark (batchPinnedPrunedSpongeAccepts)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)
open QromBridge (Issue)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined
open scoped Cryptix.CertiAkita.V7.WireHash

variable (p : Policy) (r : Root) (f : Form) (k : DecodedV7Key) (b : BatchBounds)
  (s : FirstFold.Setup)
  (extra : ℕ) (outside : WireHash.Table)

open Meter (Cost)
open Meter.Compile.APQ2 (Processor)

variable (issue : WireHash.Output k.sys extra → Issue) (table : Public.Resolver)
  (B : Processor) (A : WireHash.Strategy k.sys extra)

def fails := tagged p r f k b s extra outside (Metered.output issue)

def original := fun w => Game.body? f (issue w)

theorem upper :
    A.probability Qrom.xor (fails p r f k b s extra outside issue) ≤
      A.probability Qrom.xor (WireHash.attemptBad k.sys b k.vkDigest64 (allow p) s p.context
        Port.frame (original f k extra issue) extra outside) :=
  Public.mono A.prover Qrom.xor A.calls
    (fun w H => subset p r f k b s (Metered.output issue) w
      (WireHash.oracle (Profile.capped k.sys) extra outside H))

variable (body : B.Realizes (Public.extract s p.context table))
  (assigned : p.cm = Fp128.commit s (table (scope p))) {cap : Cost}
  (fit : (Port.cost B A).Fits cap)
include body assigned fit

theorem residual {ε : ℝ} (paid : Meter.Matrix.Limit (WireHash.format k.sys extra) s cap ε) :
    ∃ h, A.probability Qrom.xor (fails p r f k b s extra outside issue) ≤
      ε + 21/256 * Pinned.target A.calls +
      WireHash.innerScore k.sys b k.vkDigest64 (original f k extra issue) extra outside
        A.calls A.prover h := by
  obtain ⟨h,bound⟩ := WireHash.residual k.sys extra B body A fit paid b k.vkDigest64
    (allow p) (original f k extra issue) outside ((Workload.assigned_iff ..).mpr assigned)
  exact ⟨h,(upper p r f k b s extra outside issue A).trans bound⟩

theorem conditional {N : ℕ} (cost : A.calls + 101 ≤ N) (bound : N ≤ 2^64)
    (paid : Meter.Matrix.Limit (WireHash.format k.sys extra) s cap (41/256 * WireHash.share N))
    (live : WireHash.LiveLimit k.sys extra b k.vkDigest64 outside A.calls
      (193/256 * WireHash.share N)) :
    A.probability Qrom.xor (fails p r f k b s extra outside issue) ≤ WireHash.share N ∧
      WireHash.share N ≤ 1/2^128 := by
  have h := WireHash.conditional k.sys extra b k.vkDigest64 outside (allow p) B A
    (original f k extra issue) body ((Workload.assigned_iff ..).mpr assigned) fit cost bound paid live
  exact ⟨(upper p r f k b s extra outside issue A).trans h.1,h.2⟩

end Ix.Cert.Akita.Binding.Direct.Wire
