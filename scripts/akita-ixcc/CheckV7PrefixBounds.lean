import CheckV7PrefixCost
import CryptixProofs.CertiAkita.V7MainPort

/-!
# Original query and circuit allowances through ζ

The first five fields and the rejection event have explicit prices.
For a checked dynamic key the opening term can take three quarters of
the query curve. Matrix advantage is displayed additively and also
with a sufficient separate allocation. Both estimates apply to the
same source of proof bytes and the same physical circuit.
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

def Information :=
  ∀ (policy : Interpret) (W : Type) [Fintype W] (issue : W → Issue) (table : Public.Resolver) (Q : ℕ)
    (A : Qrom.Prover (WireHash.PhysicalBox k.sys extra) WireHash.Reply W),
    p.cm = Fp128.commit s (table (scope p)) →
    ∃ h, Qrom.probability A Qrom.xor Q (fun w H =>
      Wire.failure p r f k b s issue w (WireHash.extend outside H)) ≤
    Qrom.probability A Qrom.xor Q (fun w H => WireHash.witness s p.context table
      (fun u => (issue u).packet) w (WireHash.extend outside H)) +
      21/256 * Pinned.target Q +
      (MainPrice.total k.sys b Q +
        WireHash.pcsScore k.sys b k.vkDigest64 (fun u => Game.body? f (issue u)) extra outside Q
          (Qrom.InputEquiv.simulator (WireHash.reorder (Profile.capped k.sys) extra).symm A)
          policy h + 1/2^1402)

def Measured :=
  ∀ (source : WireHash.Output k.sys extra → Issue) (table : Public.Resolver)
    (B : Processor) (A : WireHash.Strategy k.sys extra) (cap : Cost),
    B.Realizes (Public.extract s p.context table) →
    p.cm = Fp128.commit s (table (scope p)) →
    (Port.cost B A).Fits cap →
    (∀ ε : ℝ, Meter.Matrix.Limit (WireHash.format k.sys extra) s cap ε →
      ∃ h, ∀ policy : Interpret, A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤
        ε + 21/256 * Pinned.target A.calls +
        (MainPrice.total k.sys b A.calls + WireHash.pcsScore k.sys b k.vkDigest64
          (Wire.original f k extra source) extra outside A.calls A.prover policy h + 1/2^1402)) ∧
    ∀ N : ℕ, A.calls+101 ≤ N → N ≤ 2^64 →
      (∃ policy : Interpret,
        PcsLimit k.sys extra b k.vkDigest64 outside policy A.calls
          (MainPrice.remaining k.sys b A.calls N)) →
      Meter.Matrix.Limit (WireHash.format k.sys extra) s cap (41/256 * WireHash.share N) →
      A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤ WireHash.share N ∧
        WireHash.share N ≤ 1/2^128

def Dynamic :=
  b = Index.dynamicBounds → MainPrice.check k.sys = true →
  ∀ (source : WireHash.Output k.sys extra → Issue) (table : Public.Resolver)
    (B : Processor) (A : WireHash.Strategy k.sys extra) (cap : Cost),
    B.Realizes (Public.extract s p.context table) →
    p.cm = Fp128.commit s (table (scope p)) →
    (Port.cost B A).Fits cap →
    ∀ N : ℕ, A.calls+101 ≤ N → N ≤ 2^64 →
    MainPrice.total k.sys b A.calls ≤ 1220609/2^40 * WireHash.share N ∧
    (∀ ε : ℝ, Meter.Matrix.Limit (WireHash.format k.sys extra) s cap ε →
      ∃ h, (∃ policy : Interpret, WireHash.pcsScore k.sys b k.vkDigest64
        (Wire.original f k extra source) extra outside A.calls A.prover policy h ≤
          3/4 * WireHash.share N) →
        A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤
          ε + 215/256 * WireHash.share N) ∧
    ((∃ policy : Interpret, PcsLimit k.sys extra b k.vkDigest64 outside policy A.calls
        (3/4 * WireHash.share N)) →
      Meter.Matrix.Limit (WireHash.format k.sys extra) s cap (41/256 * WireHash.share N) →
      A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤ WireHash.share N ∧
        WireHash.share N ≤ 1/2^128)

variable (one : b.shards = 1) (prepared : Profile.prepared k.sys b = true)
    (fixed : FixedKey.check (Profile.capped k.sys) b = true)
    (room : PrefixChain.cap k.sys b ≤ WireHash.span k.sys extra)
include one prepared fixed room

theorem prices : Information p r f k b s extra outside ∧ Measured p r f k b s extra outside := by
  refine ⟨fun policy => physical p r f k b s extra outside policy one prepared fixed room,?_⟩
  intro source table B A cap body assigned fit
  constructor
  · intro ε paid
    obtain ⟨h,price⟩ := Wire.residual p r f k b s extra outside source table B A body assigned fit paid
    exact ⟨h,fun policy => price.trans (add_le_add le_rfl (WireHash.compare k.sys b k.vkDigest64
      (Wire.original f k extra source) extra outside A.calls A.prover policy one prepared fixed room h))⟩
  · rintro N cost upper ⟨policy,pcs⟩ paid
    exact conditional p r f k b s extra outside policy one prepared fixed room source table B A
      body assigned fit cost upper paid le_rfl pcs

theorem dynamic : Dynamic p r f k b s extra outside := by
  rintro rfl checked source table B A cap body assigned fit N cost upper
  have enough := MainPrice.three_quarters checked cost upper
  refine ⟨MainPrice.bounded checked cost upper,?_,?_⟩
  · intro ε paid
    obtain ⟨h,price⟩ := ((prices p r f k _ s extra outside one prepared fixed room).2
      source table B A cap body assigned fit).1 ε paid
    refine ⟨h,?_⟩
    rintro ⟨policy,pcs⟩
    have first := mul_le_mul_of_nonneg_left (WireHash.price_outer cost) (by positivity :
      (0:ℝ) ≤ 21/256)
    have second := MainPrice.allocate (pcs.trans enough)
    have last := WireHash.price_abort (N := N) (by omega)
    exact (price policy).trans ((add_le_add (add_le_add le_rfl first)
      (add_le_add second last)).trans_eq (by ring))
  · rintro ⟨policy,pcs⟩ paid
    exact conditional p r f k _ s extra outside policy one prepared fixed room source table B A
      body assigned fit cost upper paid enough pcs

end Ix.Cert.Akita.Binding.Direct.Prefix
