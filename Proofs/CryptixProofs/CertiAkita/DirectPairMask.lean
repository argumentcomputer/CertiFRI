import CryptixProofs.CertiAkita.DirectSignedSound

/-!
# Address selectors for fresh pair preparations

The flag tells the oracle switch which answer to route. The concrete
selectors are accompanied by proofs of their reversible implementation
and its time and scratch requirements.
-/

namespace Cryptix.CertiAkita.Direct.Product.Physical.Pair

open LinkDigest (Space)

structure Selector (mask : Space → Prop) where
  flag : Space → Bool
  correct : ∀ z, flag z = true ↔ mask z
  ticks : ℕ
  scratch : ℕ

end Cryptix.CertiAkita.Direct.Product.Physical.Pair
