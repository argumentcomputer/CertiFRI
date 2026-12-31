import CryptixProofs.CertiAkita.V7PcsPartPrice
import CryptixProofs.CertiAkita.V7TailReplay

/-!
# Sufficient allowance for one recorded query round

This is a single-history estimate. A union over possible terminal
rounds would have to pay for all of them or use a simultaneous
recording argument.
-/

noncomputable section
namespace Cryptix.CertiAkita.V7.Tail

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Exec.Stark
open PcsStep (Run Frame)
open DrawPins (Rows Shard)
open scoped Classical Cryptix.CertiAkita.V7.Sponge Cryptix.CertiAkita.V7.WireHash

open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiAkita.Qrom
open Oracle (FractionLE Balanced)
open Chain (Row)
open WireHash (Right Reply Table)
open PrefixChain (Parent Side Active Keys embed seed prev world transcript)
open PrefixPrice (physical rows Interpret)

set_option exponentiation.threshold 1024

theorem price {Q n N : ℕ} (depth : n+1 ≤ 100)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64) :
    Chain.price Q (n+1) allowance ≤ 49/256 * WireHash.share N := by
  let m : ℝ := ((Q+1+(n+1) : ℕ) : ℝ)
  have fits : m ≤ (N:ℝ) := by unfold m; exact_mod_cast (show Q+1+(n+1) ≤ N by omega)
  have large : (N:ℝ) ≤ 2^64 := by exact_mod_cast cap
  have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have positive : 0 ≤ m := by unfold m; positivity
  have small : 2*m / 2^512 ≤ allowance := by
    refine le_trans (b := 2*(2:ℝ)^64 / 2^512) ?_ (by norm_num [allowance])
    gcongr
    exact fits.trans large
  have reads : ((n+1:ℕ):ℝ) ≤ 100 := by exact_mod_cast depth
  change 8*m^2 * max allowance (2*m/2^512) + _ ≤ _
  rw [max_eq_left small,WireHash.share,allowance]
  linarith only [one_le_pow₀ one (n := 2),pow_le_pow_left₀ positive fits 2,reads]

variable {sys : System5} {extra n : ℕ} {r : UInt64} {b : BatchBounds} {vk : Digest64}
    {outside : Table} {policy : Interpret} (count : sys.fri.numQueries = 187)

theorem limit {Q N : ℕ} (depth : n+1 ≤ 100)
    (cost : Q+101 ≤ N) (cap : N ≤ 2^64)
    (prepared : Profile.prepared sys b = true)
    (recover : ∀ (U : Type) [Fintype U] (read : U → Option Sponge.Attempt),
      ∃ D : History sys extra r n U, ∀ G F w,
        PcsPart.part sys extra b vk outside policy read .queries w (world sys extra r G F) →
          D.covers vk outside policy read count G F w) :
    PcsPart.Limit sys extra b vk outside policy Q .queries (49/256 * WireHash.share N) := by
  intro U _ read M
  obtain ⟨D,ok⟩ := recover U read
  exact (D.queries b vk outside policy read count prepared ok M Q).trans (price depth cost cap)

end Cryptix.CertiAkita.V7.Tail
