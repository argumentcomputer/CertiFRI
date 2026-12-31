import CheckV7PackedJoint
import CheckV7Port

/-!
# Conditional consecutive-word estimate at the measured processor

The doubled count belongs to the information-theoretic simulation.
The processor still makes at most one hundred calls in the original
tagged experiment. The program-specific computational advantage must
be supplied at the full port cost.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Packed

open Cryptix.CertiAkita Cryptix.CertiAkita.OuterAir
open Cryptix.CertiAkita.OuterAir.Paired Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.P3.GoldilocksExt5 (starkModel)
open Cryptix.CertiFRI.Exec.Stark (batchPinnedPrunedSpongeAccepts)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)
open QromBridge (Issue)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.Combined

variable (p : Policy) (r : Root) (f : Form) (k : DecodedV7Key) (b : BatchBounds)
  (s : FirstFold.Setup) (init : Cryptix.CertiFRI.P3.Digest64)

open Meter (Cost Word)
open Meter.Compile.APQ2 (Processor)

theorem limit_iff {vk : ByteArray} (key : decodeV7Key vk = some k) (one : b.shards = 1)
    (Q : ℕ) :
    Combined.total k.sys b (2*Q) ≤ 2^64 ↔ Q ≤ Workload.available k.sys b / 2 := by
  rw [Workload.one_iff key one]
  omega

theorem inner_187 (one : b.shards = 1) (queries : k.sys.fri.numQueries = 187)
    (Q : ℕ) :
    Combined.total k.sys b (2*Q) ≤ 2^64 ↔ Q ≤ 9223372036854122715 := by
  rw [Workload.one _ one,queries]
  omega

def Bound :=
  ∀ (counts : Layout k b) (z : ℕ) (inner : Checked.Index k.sys b ↪ Word z)
    (issue : Port.OutputWord (z+1) → Issue) (table : Public.Resolver)
    (B : Processor) (A : Port.Strategy (Checked.Index k.sys b) (z+1)) (cap : Cost),
    B.Realizes (Public.extract s p.context table) →
    p.cm = Fp128.commit s (table (scope p)) →
    (Port.cost B A).Fits cap →
    A.calls ≤ Workload.available k.sys b / 2 →
    Meter.Matrix.Limit (Port.format inner) s cap (41/256 * Combined.share k.sys b (2*A.calls)) →
    A.probability Qrom.xor (failure p r f k b s init counts (Metered.output issue)) ≤
      Combined.share k.sys b (2*A.calls) ∧ Combined.share k.sys b (2*A.calls) ≤ 1/2^128

theorem estimate {vk : ByteArray} (key : decodeV7Key vk = some k) (one : b.shards = 1)
    (prepared : Profile.prepared k.sys b = true)
    (fixed : FixedKey.check (Profile.capped k.sys) b = true) :
    Bound p r f k b s init := by
  intro counts z inner issue table B A cap body assigned fits calls paid
  let M := Port.realized inner B body
  have price : (M.cost A).Fits cap := by
    rw [show M.cost A = Port.cost B A from Port.charged_cost inner B body A]
    exact fits
  have limit := (limit_iff k b key one A.calls).mpr calls
  have numeric : Combined.share k.sys b (2*A.calls) ≤ 1/2^128 := by
    have size : (Combined.total k.sys b (2*A.calls) : ℝ) ≤ 2^64 := by exact_mod_cast limit
    change ((Combined.total k.sys b (2*A.calls) : ℝ)/2^128)^2 ≤ _
    calc
      _ ≤ ((2:ℝ)^64/2^128)^2 := by gcongr
      _ = _ := by norm_num
  have adv : Qrom.probability A.prover Qrom.xor A.calls
      (Game.matrix p k b s (Metered.output issue) table) ≤
        41/256 * Combined.share k.sys b (2*A.calls) :=
    Combined.script_limit M A price paid
  have info := reduction p r f k b s init counts (Metered.output issue) table A.calls
    ((Workload.assigned_iff ..).mpr assigned) prepared fixed
    (limit.trans (by decide)) A.prover
  exact ⟨info.trans ((add_le_add adv le_rfl).trans_eq (by ring)),numeric⟩

end Ix.Cert.Akita.Binding.Direct.Packed
