import Cryptix.CertiWHIR.Hop3Air

/-!
# Pinned `aggregation-v7{,-a,-c}` & `hop25-tiling2-v7-{a,c}` Verifying Keys (`Hop 3`)

Frozen Option 1A (`Blake2bDomain.v7VkAuth`, `"ix/v7/vk/auth\0\0\0"`) verifying-key pins and
pinned-VK `Hop 3` verifier wrappers, split out of `Cryptix.CertiWHIR.Hop3Air` into the same
`Cryptix.CertiWHIR.Hop3Air` namespace so key rotations do not invalidate pin-free AIR or
ROM proofs.
-/

set_option autoImplicit false

namespace Cryptix.CertiWHIR.Hop3Air

open Cryptix.CertiFRI.P3
open Cryptix.CertiWHIR
open Cryptix.CertiWHIR.Hop4Air

/-! ## 1. Pinned `aggregation-v7{,-a,-c}` Verifying Keys (`whir-d2-interface-spec.md` §3.1) -/

/-- Parse one lowercase/uppercase ASCII hex nibble. -/
def hexNibble (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then 10 + (c.toNat - 'A'.toNat)
  else 0

/-- Decode a 128-char hex string into a canonical little-endian `Digest64`. -/
def digest64OfHex (hex : String) : Digest64 :=
  let cs := hex.toList.toArray
  let bs := ByteArray.mk <| Array.ofFn (n := 64) fun i =>
    let hi := hexNibble (cs.getD (2 * i.val) '0')
    let lo := hexNibble (cs.getD (2 * i.val + 1) '0')
    (16 * hi + lo).toUInt8
  (readDigest64At bs 0).getD default

/-- Pinned Option 1A (`Blake2bDomain.v7VkAuth`) `aggregation-v7` authenticated VK digest
(from `ix-0.6/tools/formal-aiur.keys` `aggregation-v7-vk-auth64`). -/
def pinnedAggregationV7Vk64 : Digest64 :=
  digest64OfHex
    "2c7f02f75e2826c3146373c47b39da7326ba06089075e4c447774f96aa2cce9c3fe0ea35790c7d15ade36f04f342054986a61d0aa37ea17f12a350efc3394502"

/-- Pinned Option 1A (`Blake2bDomain.v7VkAuth`) `aggregation-v7-a` authenticated VK digest
(from `ix-0.6/tools/formal-aiur.keys` `aggregation-v7-a-vk-auth64`). -/
def pinnedAggregationV7AVk64 : Digest64 :=
  digest64OfHex
    "00a0545cb6ce712d067efbc96e26111c7a811b6ec973f192a2c926ea2031a3b9ed7d8136abbed9c396783beeb373f1336c46570f74f178435885b2f9565ceabd"

/-- Pinned Option 1A (`Blake2bDomain.v7VkAuth`) `hop25-tiling2-v7-a` (`FixedHopV7Full`
narrow-tiling shrinker for `aggregation-v7-a`) authenticated VK digest
(from `ix-0.6/tools/formal-aiur.keys` `hop25-tiling2-v7-a-vk64`). -/
def pinnedHop25Tiling2V7AVk64 : Digest64 :=
  digest64OfHex
    "e29c1245a7537e14dbc3ef8315f61074bf2e48a0183620fb2ef5d889ba41345c90ac13dc318bf501686bb36df2603103658ae6a7acbe8698272eda3192a5fcb6"

/-- Pinned Option 1A (`Blake2bDomain.v7VkAuth`) `aggregation-v7-c` authenticated VK digest
(from `ix-0.6/tools/formal-aiur.keys` `aggregation-v7-c-vk-auth64`). -/
def pinnedAggregationV7CVk64 : Digest64 :=
  digest64OfHex
    "40d039f0d30b9ce5eda586e7551edcc78ceb4748cf708857602c2e86d5d34d8891c517162525b0cb9db9a401e0ce8ec0626e98bbef5424d31353de1a90abb88e"

/-- Pinned Option 1A (`Blake2bDomain.v7VkAuth`) `hop25-tiling2-v7-c` (`FixedHopV7Full`
narrow-tiling shrinker for `aggregation-v7-c`) authenticated VK digest
(from `ix-0.6/tools/formal-aiur.keys` `hop25-tiling2-v7-c-vk64`). -/
def pinnedHop25Tiling2V7CVk64 : Digest64 :=
  digest64OfHex
    "2bee9f707b099b568fb936e500ff9258aadd61bafcb44ea124923308387bc34d3d58da8b9d87d952ae2a5bc50ed6ac9ec70fc564d139fdf41dcfd7d5b7dbe65f"

/-- Optional Option 1A (`Blake2bDomain.v7VkAuth`) `aggregation-v7-c` authenticated VK slot. -/
def pinnedAggregationV7CVk64? : Option Digest64 := some pinnedAggregationV7CVk64

/-- Optional Option 1A (`Blake2bDomain.v7VkAuth`) `hop25-tiling2-v7-c` authenticated VK slot. -/
def pinnedHop25Tiling2V7CVk64? : Option Digest64 := some pinnedHop25Tiling2V7CVk64

/-- Pinned Pure `v7` verifying-key descriptor compiled into `Hop 3`. -/
structure FixedV7VkSpec where
  name       : String
  vkDigest64 : Digest64
  maxShards  : Nat := hop3MaxShards
  deriving DecidableEq, Repr, Inhabited

/-- The frozen Option 1A (`DOM_V7_VK_AUTH`) pinned verifying keys admitted by `Hop 3`,
parameterized to admit `aggregation-v7-c` and `hop25-tiling2-v7-c` cleanly once populated. -/
def pinnedAggregationVkSpecs : List FixedV7VkSpec :=
  [ { name := "aggregation-v7",      vkDigest64 := pinnedAggregationV7Vk64 },
    { name := "aggregation-v7-a",    vkDigest64 := pinnedAggregationV7AVk64 },
    { name := "hop25-tiling2-v7-a",  vkDigest64 := pinnedHop25Tiling2V7AVk64, maxShards := 1 } ] ++
  (match pinnedAggregationV7CVk64? with
   | some d => [{ name := "aggregation-v7-c", vkDigest64 := d }]
   | none   => []) ++
  (match pinnedHop25Tiling2V7CVk64? with
   | some d => [{ name := "hop25-tiling2-v7-c", vkDigest64 := d, maxShards := 1 }]
   | none   => [])

/-- Returns `true` iff `vkDigest64` is one of the frozen Option 1A (`DOM_V7_VK_AUTH`) pinned VKs. -/
def isPinnedAggregationVk (vkDigest64 : Digest64) : Bool :=
  vkDigest64 == pinnedAggregationV7Vk64 ||
  vkDigest64 == pinnedAggregationV7AVk64 ||
  vkDigest64 == pinnedHop25Tiling2V7AVk64 ||
  (pinnedAggregationV7CVk64?.map (fun d => vkDigest64 == d)).getD false ||
  (pinnedHop25Tiling2V7CVk64?.map (fun d => vkDigest64 == d)).getD false

/-! ## 2. Pinned-VK Bound `Hop 3` Transparent Verifiers (`F9 04`, `CoreChipAir` v2) -/

/-- Production pinned-VK `Hop 3` verifier for an explicit `CoreProgramConfig` `cfg`. -/
def verifyBoundHop3PinnedForProgWith (H : WhirHashOracle) (cfg : CoreProgramConfig)
    (tier : Hop3Tier) (innerVkDigest64 claimDigest64 : Digest64)
    (innerEnvelope : ByteArray) : Bool :=
  isPinnedAggregationVk innerVkDigest64 &&
  verifyBoundHop3TransparentForProgWith H cfg (hop3TierParams tier)
    innerVkDigest64 claimDigest64 innerEnvelope

/-- Production pinned-VK `Hop 3` verifier: rejects any `innerVkDigest64` outside the 3 frozen
`aggregation-v7{,-a,-c}` verifying keys and verifies against §8.7 `hop3Cdhz25ProdConfig`
under `hop3TierParams tier`. -/
def verifyBoundHop3PinnedWith (H : WhirHashOracle) (tier : Hop3Tier)
    (innerVkDigest64 claimDigest64 : Digest64) (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop3PinnedForProgWith H hop3Cdhz25ProdConfig tier
    innerVkDigest64 claimDigest64 innerEnvelope

/-- Concrete `BLAKE2b-512` production pinned-VK `Hop 3` verifier. -/
def verifyBoundHop3Pinned (tier : Hop3Tier)
    (innerVkDigest64 claimDigest64 : Digest64) (innerEnvelope : ByteArray) : Bool :=
  verifyBoundHop3PinnedWith blake2bWhirOracle tier innerVkDigest64 claimDigest64 innerEnvelope

end Cryptix.CertiWHIR.Hop3Air
