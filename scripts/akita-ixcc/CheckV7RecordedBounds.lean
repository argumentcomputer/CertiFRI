import CheckV7RecordedCost
import CryptixProofs.CertiAkita.V7RecordLog

/-!
# Additive physical curve for a checked 187-query key

The only additional probability premise in the last implication
is a joint bound on disagreements with the two authenticated row
families. The preceding inequality shows the actual remaining mass
for every fixed interpretation at one common auxiliary table.
-/

set_option autoImplicit false
noncomputable section
namespace Ix.Cert.Akita.Binding.Direct.Recorded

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

open WireHash (share)
open Recovery (rowScore)

/-- Covers both the dynamic profile and a larger fixed-C log if the
executable numerator fits. The ceiling is a sufficient arithmetic test. -/
theorem fields {Q N : ℕ} (checked : MainPrice.tally k.sys b ≤ 2^50)
    (cost : Q+101 ≤ N) (upper : N ≤ 2^64) :
    MainPrice.total k.sys b Q ≤ 1/1024 * share N := by
  have m : MainPrice.coefficient (MainPrice.tally k.sys b) ≤ MainPrice.coefficient (2^50) := by
    unfold MainPrice.coefficient
    gcongr
  have small : MainPrice.coefficient (2^50) ≤ 1/1024 := by
    norm_num [MainPrice.coefficient,Cryptix.CertiFRI.P3.Goldilocks.order]
  exact (MainPrice.estimate cost upper).trans
    (mul_le_mul_of_nonneg_right (m.trans small) (sq_nonneg _))

def Curve :=
  MainPrice.tally k.sys b ≤ 2^50 →
  ∀ (source : WireHash.Output k.sys extra → Issue) (table : Public.Resolver)
    (B : Processor) (A : WireHash.Strategy k.sys extra) (cap : Cost),
    B.Realizes (Public.extract s p.context table) →
    p.cm = Fp128.commit s (table (scope p)) →
    (Port.cost B A).Fits cap →
    ∀ N : ℕ, A.calls+101 ≤ N → N ≤ 2^64 →
    (∀ ε : ℝ, Meter.Matrix.Limit (WireHash.format k.sys extra) s cap ε →
      ∃ h, ∀ policy : Interpret,
        A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤
          ε + (201/256 + 1/1024) * share N +
          rowScore k.sys extra b k.vkDigest64 outside policy (Wire.original f k extra source)
            A.calls A.prover h) ∧
    (Meter.Matrix.Limit (WireHash.format k.sys extra) s cap (41/256 * share N) →
      (∀ h, ∃ policy : Interpret,
        rowScore k.sys extra b k.vkDigest64 outside policy (Wire.original f k extra source)
          A.calls A.prover h ≤ 13/256 * share N) →
      A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤ share N ∧
        share N ≤ 1/2^128)

theorem numerical (meter : Measured p r f k b s extra outside) :
    Curve p r f k b s extra outside := by
  intro checked source table B A cap body assigned fit N cost upper
  have applyPrice (ε : ℝ) (paid : Meter.Matrix.Limit (WireHash.format k.sys extra) s cap ε) :
      ∃ h, ∀ policy : Interpret,
      A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤
        ε + (201/256 + 1/1024) * share N +
        rowScore k.sys extra b k.vkDigest64 outside policy
          (Wire.original f k extra source) A.calls A.prover h := by
    obtain ⟨h,price⟩ := meter source table B A cap body assigned fit ε paid
    refine ⟨h,fun policy => (price policy).trans ?_⟩
    have outer := mul_le_mul_of_nonneg_left (WireHash.price_outer cost)
      (by positivity : (0:ℝ) ≤ 21/256)
    have first := fields k b checked cost upper
    have tail := RecoverPrice.combined (Profile.schedule k.sys) cost upper
    have abort := WireHash.price_abort (N := N) (by omega)
    exact (add_le_add (add_le_add le_rfl outer)
      (add_le_add (add_le_add first (add_le_add le_rfl tail)) abort)).trans_eq (by ring)
  refine ⟨applyPrice,?_⟩
  intro paid rows
  obtain ⟨h,estimate⟩ := applyPrice _ paid
  obtain ⟨policy,hit⟩ := rows h
  refine ⟨(estimate policy).trans ((add_le_add le_rfl hit).trans ?_),WireHash.share_small upper⟩
  rw [←add_mul,←add_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num)

/-- A finite record policy need only address a collision among recorded
keys or a missing physical query from a restored path. Each path uses
at most 97 calls. There is no assumption that the full hash is injective. -/
def Logs :=
  MainPrice.tally k.sys b ≤ 2^50 →
  ∀ (source : WireHash.Output k.sys extra → Issue) (table : Public.Resolver)
    (B : Processor) (A : WireHash.Strategy k.sys extra) (cap : Cost),
    B.Realizes (Public.extract s p.context table) →
    p.cm = Fp128.commit s (table (scope p)) →
    (Port.cost B A).Fits cap →
    ∀ N : ℕ, A.calls+101 ≤ N → N ≤ 2^64 →
      ∀ ε : ℝ, Meter.Matrix.Limit (WireHash.format k.sys extra) s cap ε →
        ∃ h, ∀ choose : RowLog.Selector,
          A.probability Qrom.xor (Wire.fails p r f k b s extra outside source) ≤
            ε + (201/256 + 1/1024) * share N +
            Recovery.exposureScore k.sys extra b k.vkDigest64 outside choose
              (Wire.original f k extra source) A.calls A.prover h

theorem logs (curve : Curve p r f k b s extra outside) : Logs p r f k b s extra outside := by
  intro checked source table B A cap body assigned fit N cost upper ε paid
  obtain ⟨h,estimate⟩ :=
    (curve checked source table B A cap body assigned fit N cost upper).1 ε paid
  refine ⟨h,fun choose => (estimate (RowLog.interpret choose)).trans (add_le_add le_rfl ?_)⟩
  exact Recovery.row_price k.sys extra b k.vkDigest64 outside choose (Wire.original f k extra source)
    A.calls A.prover h

def Certificate :=
  Information p r f k b s extra outside ∧ Measured p r f k b s extra outside ∧
    Curve p r f k b s extra outside ∧ Logs p r f k b s extra outside

theorem certificate (c : Recovery.Conditions k.sys extra b) (count : k.sys.fri.numQueries = 187) :
    Certificate p r f k b s extra outside := by
  obtain ⟨info,meter⟩ := prices p r f k b s extra outside c count
  have curve := numerical p r f k b s extra outside meter
  exact ⟨info,meter,curve,logs p r f k b s extra outside curve⟩

end Ix.Cert.Akita.Binding.Direct.Recorded
