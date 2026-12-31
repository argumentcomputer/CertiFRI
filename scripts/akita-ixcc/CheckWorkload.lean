import CheckV7Certificate

/-!
# Logical query budget of a fixed v7 deployment

These equalities unfold the exact 32-level charge, including both
passes over the pruned Merkle queries and the full declared shard
allowance. The v7 contribution counts logical bank queries. It does
not count BLAKE2b compressions, bytes, gates, or elapsed time.
-/

set_option autoImplicit false
namespace Ix.Cert.Akita.Binding.Direct.Workload

open Cryptix.CertiAkita Cryptix.CertiAkita.V7
open Cryptix.CertiFRI.Stark (BatchBounds)
open Cryptix.CertiFRI.Exec.Stark (pinnedSpongeMaxSteps shardQueriesPinnedSponge)
open Ix.Cert.MultiStark.V7PureVerifier (DecodedV7Key decodeV7Key)

theorem steps (b : BatchBounds) : pinnedSpongeMaxSteps b.toBounds 32 = b.shards + 75 := by
  change 0 + (b.shards + 1 + 1) + 73 = b.shards + 75
  omega

theorem usage (sys : System5) (b : BatchBounds) :
    Checked.usage sys b = b.shards * (b.shards + 75 + 6984 * sys.fri.numQueries) := by
  unfold Checked.usage Sponge.calls shardQueriesPinnedSponge
  rw [steps]
  change b.shards * (b.shards + 75 + 2 * (36 * (sys.fri.numQueries * 97))) = _
  ring

theorem total (sys : System5) (b : BatchBounds) (Q : ℕ) :
    Combined.total sys b Q =
      Q + b.shards * (b.shards + 75 + 6984 * sys.fri.numQueries) + 101 := by
  rw [Combined.total,Combined.checks,usage]

theorem one (sys : System5) {b : BatchBounds} (single : b.shards = 1) (Q : ℕ) :
    Combined.total sys b Q = Q + (177 + 6984 * sys.fri.numQueries) := by
  rw [total,single,one_mul]
  omega

/-- Acceptance requires a single actual header, but a loose public
allowance is still charged. At 2^32 declared shards the query ceiling
is impossible even when the prover makes no queries. -/
theorem oversized (sys : System5) {b : BatchBounds} (large : 2^32 ≤ b.shards) (Q : ℕ) :
    2^64 < Combined.total sys b Q := by
  have lower : 2^64 ≤ b.shards * (b.shards + 75 + 6984 * sys.fri.numQueries) := by
    rw [show (2 : ℕ)^64 = 2^32 * 2^32 from rfl]
    exact Nat.mul_le_mul large (by omega)
  rw [total]
  omega

theorem full_prover (sys : System5) (b : BatchBounds) :
    2^64 < Combined.total sys b (2^64) := by
  rw [total]; omega

variable {vk : ByteArray} {k : DecodedV7Key} {b : BatchBounds}

/-- A layout-8 key has a 16-bit query count. Retain the entire
worst-case charge, even when the key exceeds its schedule minimum. -/
theorem one_limit (key : decodeV7Key vk = some k) (single : b.shards = 1) :
    0 < Checked.usage k.sys b ∧ Checked.usage k.sys b ≤ 457696516 := by
  have width := (V7Key.decoded key).numQueries
  rw [usage,single,one_mul]
  omega

def available (sys : System5) (b : BatchBounds) : ℕ :=
  2^64 - (Checked.usage sys b + 101)

theorem limit_iff (sys : System5) (b : BatchBounds) (Q : ℕ) :
    Combined.total sys b Q ≤ 2^64 ↔
      Checked.usage sys b + 101 ≤ 2^64 ∧ Q ≤ available sys b := by
  unfold Combined.total Combined.checks available
  omega

theorem one_iff (key : decodeV7Key vk = some k) (single : b.shards = 1) (Q : ℕ) :
    Combined.total k.sys b Q ≤ 2^64 ↔ Q ≤ available k.sys b := by
  rw [limit_iff,and_iff_right (show Checked.usage k.sys b + 101 ≤ 2^64 by
    have := one_limit key single
    omega)]

theorem one_room (key : decodeV7Key vk = some k) (single : b.shards = 1) :
    2^63 ≤ available k.sys b := by
  unfold available
  have := one_limit key single
  omega

/-- At most 4096 budgeted shards is sufficient independently of the
other batch coordinates. These calls include the extra digest steps. -/
theorem shard_limit (key : decodeV7Key vk = some k) (bound : b.shards ≤ 4096) :
    Checked.usage k.sys b ≤ 1874741702656 := by
  have width := (V7Key.decoded key).numQueries
  rw [usage]
  change _ ≤ 4096 * (4096 + 75 + 6984 * 65535)
  exact Nat.mul_le_mul bound (by omega)

theorem reserve (key : decodeV7Key vk = some k) (bound : b.shards ≤ 4096)
    {Q : ℕ} (calls : Q ≤ 2^63) : Combined.total k.sys b Q ≤ 2^64 := by
  have := shard_limit key bound
  rw [Combined.total,Combined.checks]
  omega

theorem sharp (key : decodeV7Key vk = some k) (single : b.shards = 1) :
    Combined.total k.sys b (available k.sys b) = 2^64 ∧
    Combined.total k.sys b (available k.sys b + 1) = 2^64 + 1 := by
  have := one_limit key single
  unfold Combined.total Combined.checks available
  omega

end Ix.Cert.Akita.Binding.Direct.Workload
