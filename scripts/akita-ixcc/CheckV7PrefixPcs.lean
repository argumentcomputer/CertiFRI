import CheckV7PrefixPort
import CryptixProofs.CertiAkita.V7PcsPartPrice

/-!
# Exact opening terms for the original metered comparison

One APQ2 table is selected before choosing the common interpretation
of rows. The remaining probability is exactly the sum of five disjoint
events on one isolated prover. Sufficient uniform estimates for these
events can be proved separately. The theorem does not assume those
estimates in the equality or the additive reduction.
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

open PcsPart (Site)

def Openings :=
  ∀ (source : WireHash.Output k.sys extra → Issue) (table : Public.Resolver)
    (B : Processor) (A : WireHash.Strategy k.sys extra) (cap : Cost),
    B.Realizes (Public.extract s p.context table) →
    p.cm = Fp128.commit s (table (scope p)) →
    (Port.cost B A).Fits cap →
    (∀ (policy : Interpret) h,
      WireHash.pcsScore k.sys b k.vkDigest64 (Wire.original f k extra source) extra outside
        A.calls A.prover policy h =
      ∑ c, PcsPart.charge k.sys extra b k.vkDigest64 outside policy
        (Wire.original f k extra source) A.calls A.prover h c) ∧
    (∀ ε : ℝ, Meter.Matrix.Limit (WireHash.format k.sys extra) s cap ε →
      ∃ h, ∀ policy : Interpret, A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤
        ε + 21/256 * Pinned.target A.calls +
        (MainPrice.total k.sys b A.calls +
          (∑ c, PcsPart.charge k.sys extra b k.vkDigest64 outside policy
            (Wire.original f k extra source) A.calls A.prover h c) + 1/2^1402)) ∧
    (b = Index.dynamicBounds → MainPrice.check k.sys = true →
      ∀ N : ℕ, A.calls+101 ≤ N → N ≤ 2^64 →
      Meter.Matrix.Limit (WireHash.format k.sys extra) s cap (41/256 * WireHash.share N) →
      ∀ (policy : Interpret) (rates : Site → ℝ), ∑ c, rates c ≤ 3/4 * WireHash.share N →
        (∀ c, PcsPart.Limit k.sys extra b k.vkDigest64 outside policy A.calls c (rates c)) →
        A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤ WireHash.share N ∧
          WireHash.share N ≤ 1/2^128)

variable (one : b.shards = 1) (prepared : Profile.prepared k.sys b = true)
    (fixed : FixedKey.check (Profile.capped k.sys) b = true)
    (room : PrefixChain.cap k.sys b ≤ WireHash.span k.sys extra)
include one prepared fixed room

theorem openings : Openings p r f k b s extra outside := by
  intro source table B A cap body assigned fit
  have price := (prices p r f k b s extra outside one prepared fixed room).2
    source table B A cap body assigned fit
  have each := fun policy h => PcsPart.score k.sys extra b k.vkDigest64 outside policy
    (Wire.original f k extra source) A.calls A.prover h fixed one
  refine ⟨each,?_,?_⟩
  · intro ε paid
    obtain ⟨h,bound⟩ := price.1 ε paid
    refine ⟨h,fun policy => ?_⟩
    rw [←each policy h]
    exact bound policy
  · intro equal checked N cost upper paid policy rates share parts
    have live := PcsPart.aggregate k.sys extra b k.vkDigest64 outside policy A.calls
      fixed one rates share parts
    exact (dynamic p r f k b s extra outside one prepared fixed room equal checked
      source table B A cap body assigned fit N cost upper).2.2 ⟨policy,live⟩ paid

end Ix.Cert.Akita.Binding.Direct.Prefix
