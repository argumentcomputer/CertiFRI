import CheckV7WireCertificate
import CryptixProofs.CertiAkita.V7MainScore

/-!
# Matrix and physical PCS residuals at the Ix admission boundary

No computational premise is used to split the information bound.
The public assignment applies to the same packet and key as before.
A separate numerical implication charges matrix extraction on the
original measured port. The remaining PCS event uses only v7 queries.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Prefix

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

set_option exponentiation.threshold 2048

open Meter (Cost)
open Meter.Compile.APQ2 (Processor)
open PrefixPrice (Interpret PcsLimit)

variable (policy : Interpret)
variable (one : b.shards = 1) (prepared : Profile.prepared k.sys b = true)
    (fixed : FixedKey.check (Profile.capped k.sys) b = true)
    (room : PrefixChain.cap k.sys b ≤ WireHash.span k.sys extra)
include one prepared fixed room

attribute [local irreducible] Qrom.probability Qrom.InputEquiv.simulator

theorem physical (W : Type) [Fintype W] (issue : W → Issue) (table : Public.Resolver) (Q : ℕ)
    (A : Qrom.Prover (WireHash.PhysicalBox k.sys extra) WireHash.Reply W)
    (assigned : p.cm = Fp128.commit s (table (scope p))) :
    ∃ h, Qrom.probability A Qrom.xor Q (fun w H =>
      Wire.failure p r f k b s issue w (WireHash.extend outside H)) ≤
    Qrom.probability A Qrom.xor Q (fun w H => WireHash.witness s p.context table
      (fun u => (issue u).packet) w (WireHash.extend outside H)) +
      21/256 * Pinned.target Q +
      (MainPrice.total k.sys b Q +
        WireHash.pcsScore k.sys b k.vkDigest64 (fun u => Game.body? f (issue u)) extra outside Q
          (Qrom.InputEquiv.simulator (WireHash.reorder (Profile.capped k.sys) extra).symm A)
          policy h + 1/2^1402) := by
  let M := Qrom.InputEquiv.simulator (WireHash.reorder (Profile.capped k.sys) extra).symm A
  obtain ⟨h,price⟩ := WireHash.isolate_pcs k.sys b k.vkDigest64 (allow p) s p.context table
    (fun u => (issue u).packet) (fun u => Game.body? f (issue u)) extra outside Q M policy
    one prepared fixed room ((Workload.assigned_iff ..).mpr assigned)
  refine ⟨h,?_⟩
  rw [Wire.basis p r f k b s extra outside issue A Q,
    WireHash.probability_eq (Profile.capped k.sys) extra outside A Q
      (WireHash.witness s p.context table (fun u => (issue u).packet))]
  simp only [WireHash.witness,WireHash.public_oracle]
  exact (Public.mono M Qrom.xor Q
    (fun w H => Wire.subset p r f k b s issue w
      (WireHash.oracle (Profile.capped k.sys) extra outside H))).trans price

variable (source : WireHash.Output k.sys extra → Issue) (table : Public.Resolver)
  (B : Processor) (A : WireHash.Strategy k.sys extra)
  (body : B.Realizes (Public.extract s p.context table))
  (assigned : p.cm = Fp128.commit s (table (scope p))) {cap : Cost}
  (fit : (Port.cost B A).Fits cap)
include body assigned fit

theorem residual {ε : ℝ} (paid : Meter.Matrix.Limit (WireHash.format k.sys extra) s cap ε) :
    ∃ h, A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤
      ε + 21/256 * Pinned.target A.calls +
      (MainPrice.total k.sys b A.calls + WireHash.pcsScore k.sys b k.vkDigest64
        (Wire.original f k extra source) extra outside A.calls A.prover policy h + 1/2^1402) := by
  obtain ⟨h,price⟩ := Wire.residual p r f k b s extra outside source table B A body assigned fit paid
  exact ⟨h,price.trans (add_le_add le_rfl (WireHash.compare k.sys b k.vkDigest64
    (Wire.original f k extra source) extra outside A.calls A.prover policy one prepared fixed room h))⟩

theorem conditional {N : ℕ} (cost : A.calls + 101 ≤ N) (bound : N ≤ 2^64)
    (paid : Meter.Matrix.Limit (WireHash.format k.sys extra) s cap (41/256 * WireHash.share N))
    {ε : ℝ} (fits : ε ≤ MainPrice.remaining k.sys b A.calls N)
    (pcs : PcsLimit k.sys extra b k.vkDigest64 outside policy A.calls ε) :
    A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤ WireHash.share N ∧
      WireHash.share N ≤ 1/2^128 :=
  Wire.conditional p r f k b s extra outside source table B A body assigned fit cost bound paid
    (PrefixPrice.live_of_pcs k.sys extra b k.vkDigest64 outside policy one prepared fixed room
      A.calls N fits pcs)

end Ix.Cert.Akita.Binding.Direct.Prefix
