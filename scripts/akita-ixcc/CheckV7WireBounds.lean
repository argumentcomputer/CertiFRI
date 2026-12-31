import CheckV7WireMeter
import CheckV7WireStage
import CheckV7Reduced
import CryptixProofs.CertiAkita.V7WireDynamic

/-!
# Whole-table, intermediate and metered estimates at the checked key

These are separate games. The bound for the live physical challenger
is an explicit hypothesis only in the numerical implication. The
physical information inequality is unconditional in that probability.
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
open scoped Cryptix.CertiAkita.V7.Narrow

def PhysicalInfo :=
  ∀ (W : Type) [Fintype W] (issue : W → Issue) (table : Public.Resolver) (Q : ℕ)
    (A : Qrom.Prover (WireHash.PhysicalBox k.sys extra) WireHash.Reply W),
    p.cm = Fp128.commit s (table (scope p)) →
    Qrom.probability A Qrom.xor Q (fun w H =>
      failure p r f k b s issue w (WireHash.extend outside H)) ≤
    Qrom.probability A Qrom.xor Q (fun w H => WireHash.witness s p.context table
      (fun u => (issue u).packet) w (WireHash.extend outside H)) +
    21/256 * Pinned.target Q +
    Qrom.probability A Qrom.xor Q (fun w H =>
      WireHash.missing k.sys b k.vkDigest64 (fun u => Game.body? f (issue u)) w
        (WireHash.extend outside H))

def PhysicalCost :=
  ∀ (source : WireHash.Output k.sys extra → Issue) (table : Public.Resolver)
    (B : Processor) (A : WireHash.Strategy k.sys extra) (cap : Cost),
    B.Realizes (Public.extract s p.context table) →
    p.cm = Fp128.commit s (table (scope p)) →
    (Port.cost B A).Fits cap →
    (∀ ε : ℝ, Meter.Matrix.Limit (WireHash.format k.sys extra) s cap ε →
      ∃ h, A.probability Qrom.xor (fails p r f k b s extra outside source) ≤
      ε + 21/256 * Pinned.target A.calls +
      WireHash.innerScore k.sys b k.vkDigest64 (original f k extra source) extra outside
        A.calls A.prover h) ∧
    ∀ N : ℕ, A.calls+101 ≤ N → N ≤ 2^64 →
      Meter.Matrix.Limit (WireHash.format k.sys extra) s cap (41/256 * WireHash.share N) →
      WireHash.LiveLimit k.sys extra b k.vkDigest64 outside A.calls (193/256 * WireHash.share N) →
      A.probability Qrom.xor (fails p r f k b s extra outside source) ≤ WireHash.share N ∧
        WireHash.share N ≤ 1/2^128

def Intermediate (init : Cryptix.CertiFRI.P3.Digest64) :=
  ∀ (counts : Packed.Layout k b) (W : Type) [Fintype W] (issue : W → Issue)
    (table : Public.Resolver) (A : Qrom.Prover (Joint k b extra) WireHash.Reply W) (Q : ℕ),
    p.cm = Fp128.commit s (table (scope p)) → Combined.total k.sys b (2*Q) ≤ 2^128 →
    Qrom.probability A Qrom.xor Q (stageBad p r f k b s extra outside init counts issue) ≤
      Qrom.probability A Qrom.xor Q (fun w H => WireHash.witness s p.context table
        (fun u => (issue u).packet) w (WireHash.bytes k.sys b extra outside H)) +
        215/256 * Combined.share k.sys b (2*Q)

def Compact (init : Cryptix.CertiFRI.P3.Digest64) :=
  ∀ (counts : Packed.Layout k b) (source : Narrow.Output k.sys b → Issue)
    (table : Public.Resolver) (B : Processor) (A : Narrow.Strategy k.sys b) (cap : Cost),
    B.Realizes (Public.extract s p.context table) →
    p.cm = Fp128.commit s (table (scope p)) →
    (Port.cost B A).Fits cap → A.calls ≤ Workload.available k.sys b / 2 →
    Meter.Matrix.Limit (Narrow.format k.sys b) s cap (41/256 * Combined.share k.sys b (2*A.calls)) →
    A.probability Qrom.xor (Reduced.failure p r f k b s init counts (Metered.output source)) ≤
      Combined.share k.sys b (2*A.calls) ∧ Combined.share k.sys b (2*A.calls) ≤ 1/2^128

theorem information : PhysicalInfo p r f k b s extra outside := by
  intro W _ issue table Q A equal
  exact full p r f k b s extra outside issue table Q A ((Workload.assigned_iff ..).mpr equal)

theorem processor : PhysicalCost p r f k b s extra outside := by
  intro source table B A cap body equal fits
  exact ⟨fun _ => residual p r f k b s extra outside source table B A body equal fits,
    fun _ => conditional p r f k b s extra outside source table B A body equal fits⟩

theorem prices {vk : ByteArray} (key : decodeV7Key vk = some k)
    (prepared : Profile.prepared k.sys b = true)
    (fixed : FixedKey.check (Profile.capped k.sys) b = true)
    (init : Cryptix.CertiFRI.P3.Digest64) :
    Intermediate p r f k b s extra outside init ∧
      (b.shards = 1 → Compact p r f k b s init) := by
  constructor
  · intro counts W _ issue table A Q eq limit
    exact staged_bound p r f k b s extra outside init counts issue table A Q
      ((Workload.assigned_iff ..).mpr eq) prepared fixed limit
  · intro one counts source table B A cap body assigned fit calls paid
    exact Reduced.measured p r f k b s init counts table source B A key one prepared fixed
      body assigned fit calls paid

end Ix.Cert.Akita.Binding.Direct.Wire
