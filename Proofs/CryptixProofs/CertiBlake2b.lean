import Cryptix.CertiBlake2b
import Cryptix.CertiBlake2b.Proofs
import Cryptix.CertiBlake2b.P3Bridge
import Cryptix.B2M16
import Cryptix.B2M16.Proofs
import Cryptix.CertiWHIR.Prover.ZookMsb

/-!
# Formal Axiom Audit: `Cryptix.CertiBlake2b`, `Cryptix.CertiBlake2b.P3Bridge`, `Cryptix.B2M16` & `Pass-4 P2-1`

Mechanically pins (via `#guard_msgs` on `#print axioms`) every capstone theorem across:
1. **`Cryptix.CertiBlake2b.Proofs`** (`Blake3/Pure/Proofs.lean`-parity+ Mathlib-free verification):
   byte/word/`Digest64` codecs, `bytesBlock`/`pair64Block`, `rotR64` bit specs, `sigmaBlock`
   bijection/permutation/periodicity, quarter-round & half-round framing, `addCounter` exact
   128-bit arithmetic, `initState` parameter-block injectivity, `chainBlocks` splitting & counter
   invariants, relational `HashReads` (`BlockChainSpec`) for `hashBlocksFrom`/`hashWithInit`/
   `hashWithSaltPersonal`/`hashKeyedWithSaltPersonal`/`hashChecked`, and universal
   `hashPair64WithSaltPersonal = hashWithSaltPersonal (left.toBytes ++ right.toBytes)`.
2. **`Cryptix.CertiBlake2b.P3Bridge`** (Mathlib-free equivalence to `Cryptix.CertiFRI.P3.Blake2b`):
   full equivalence across `compress`, `initState`, `chainBlocks`, `hashBlocksFrom`,
   `hashWithInit`, `hashWithPersonal`, `hashKeyed`, `hash`, `hashPair64WithPersonal`, plus
   transferred multi-block & personalized RFC 7693 KAT theorems.
3. **`Cryptix.B2M16.Proofs`** (Mathlib-free verification of `B2M16` streaming Merkle tree & `E9 08`):
   general tree geometry (`chunkCount`, `chunkLen`, `sum_chunkLen_eq_byteLen`, general `leftSplit`
   bounds/log2/uniqueness for all `2 ≤ n ≤ 2^64`), inductive `B2M16Tree` relation, unconditional
   streaming binary-stack equivalence (`streamRoot_eq_root`), leaf/node salt & `initState512`
   domain-separation injectivity, exact outboard size, full `E9 08` completeness & soundness,
   and single-chunk streaming verification soundness/completeness.
4. **`Cryptix.CertiWHIR.Prover.ZookMsb` (`Pass-4 P2-1`)**:
   fail-closed rejection theorems for empty, short, all-zero, and missing per-round (`r ≥ 1`)
   ZK salt seeds in `proveZkPrecommittedWith`.

Every audited theorem depends strictly on `⊆ [propext, Classical.choice, Quot.sound]` —
zero `sorry`, zero custom axioms, zero `native_decide`, zero `bv_decide`.
-/

namespace CryptixProofs.CertiBlake2b

/-! ## 1. `Cryptix.CertiBlake2b.Proofs` Axiom Pins -/

/-- info: 'Cryptix.CertiBlake2b.word64_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.word64_toNat

/-- info: 'Cryptix.CertiBlake2b.word64_toNat_eq_littleEndian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.word64_toNat_eq_littleEndian

/-- info: 'Cryptix.CertiBlake2b.word64_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.word64_byte

/-- info: 'Cryptix.CertiBlake2b.word64_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.word64_eq_iff

/-- info: 'Cryptix.CertiBlake2b.pushWord64_toList' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.pushWord64_toList

/-- info: 'Cryptix.CertiBlake2b.pushWord64_size' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.pushWord64_size

/-- info: 'Cryptix.CertiBlake2b.pushWord32_toList' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.pushWord32_toList

/-- info: 'Cryptix.CertiBlake2b.pushWord32_size' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.pushWord32_size

/-- info: 'Cryptix.CertiBlake2b.word64_pushWord64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.word64_pushWord64

/-- info: 'Cryptix.CertiBlake2b.word64_of_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.word64_of_bytes

/-- info: 'Cryptix.CertiBlake2b.Digest64.ofBytes?_toBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.Digest64.ofBytes?_toBytes

/-- info: 'Cryptix.CertiBlake2b.Digest64.toBytes_ofBytes?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.Digest64.toBytes_ofBytes?

/-- info: 'Cryptix.CertiBlake2b.Digest64.toBytes_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.Digest64.toBytes_injective

/-- info: 'Cryptix.CertiBlake2b.Digest64.ofBytes?_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.Digest64.ofBytes?_some_iff

/-- info: 'Cryptix.CertiBlake2b.Digest64.ofBytesAt?_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.Digest64.ofBytesAt?_append

/-- info: 'Cryptix.CertiBlake2b.Digest64.ofBytesAt?_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.Digest64.ofBytesAt?_some_iff

/-- info: 'Cryptix.CertiBlake2b.bytesBlock_eq_of_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.bytesBlock_eq_of_extract

/-- info: 'Cryptix.CertiBlake2b.pair64Block_eq_bytesBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.pair64Block_eq_bytesBlock

/-- info: 'Cryptix.CertiBlake2b.rotR64_toBitVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.rotR64_toBitVec

/-- info: 'Cryptix.CertiBlake2b.rotR64_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.rotR64_bit

/-- info: 'Cryptix.CertiBlake2b.sigmaBlock_periodic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.sigmaBlock_periodic

/-- info: 'Cryptix.CertiBlake2b.sigmaBlock_toList_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.sigmaBlock_toList_perm

/-- info: 'Cryptix.CertiBlake2b.sigmaBlock_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.sigmaBlock_injective

/-- info: 'Cryptix.CertiBlake2b.sigmaBlock_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.sigmaBlock_surjective

/-- info: 'Cryptix.CertiBlake2b.roundCol_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.roundCol_framing

/-- info: 'Cryptix.CertiBlake2b.roundDiag_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.roundDiag_framing

/-- info: 'Cryptix.CertiBlake2b.initCompressState_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.initCompressState_injective

/-- info: 'Cryptix.CertiBlake2b.finalizeCompress_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.finalizeCompress_framing

/-- info: 'Cryptix.CertiBlake2b.addCounter_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.addCounter_toNat

/-- info: 'Cryptix.CertiBlake2b.addCounter_no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.addCounter_no_overflow

/-- info: 'Cryptix.CertiBlake2b.initState_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.initState_injective

/-- info: 'Cryptix.CertiBlake2b.initState_injective_of_size_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.initState_injective_of_size_eq

/-- info: 'Cryptix.CertiBlake2b.chainBlocks_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.chainBlocks_add

/-- info: 'Cryptix.CertiBlake2b.chainBlocks_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.chainBlocks_counter

/-- info: 'Cryptix.CertiBlake2b.hashBlocksFrom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.hashBlocksFrom_iff

/-- info: 'Cryptix.CertiBlake2b.HashReads.framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.HashReads.framing

/-- info: 'Cryptix.CertiBlake2b.hashWithInit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.hashWithInit_iff

/-- info: 'Cryptix.CertiBlake2b.hashWithSaltPersonal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.hashWithSaltPersonal_iff

/-- info: 'Cryptix.CertiBlake2b.hashKeyedWithSaltPersonal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.hashKeyedWithSaltPersonal_iff

/-- info: 'Cryptix.CertiBlake2b.hashChecked_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.hashChecked_ok_iff

/-- info: 'Cryptix.CertiBlake2b.hashChecked_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.hashChecked_size

/--
info: 'Cryptix.CertiBlake2b.hashChecked_outLen64_eq_hashKeyedWithSaltPersonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.hashChecked_outLen64_eq_hashKeyedWithSaltPersonal

/-- info: 'Cryptix.CertiBlake2b.hashPair64WithInit_eq_hashWithInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.hashPair64WithInit_eq_hashWithInit

/--
info: 'Cryptix.CertiBlake2b.hashPair64WithSaltPersonal_eq_hashWithSaltPersonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.hashPair64WithSaltPersonal_eq_hashWithSaltPersonal

/-! ## 2. `Cryptix.CertiBlake2b.P3Bridge` Axiom Pins -/

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.compress_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.compress_eq

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.initState_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.initState_eq

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.chainBlocks_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.chainBlocks_eq

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.hashBlocksFrom_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.hashBlocksFrom_eq

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.hashWithInit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.hashWithInit_eq

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.hashWithPersonal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.hashWithPersonal_eq

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.hashKeyed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.hashKeyed_eq

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.hash_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.hash_eq

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.hashPair64WithPersonal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.hashPair64WithPersonal_eq

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.kat_exact128_transferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.kat_exact128_transferred

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.kat_multi129_transferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.kat_multi129_transferred

/-- info: 'Cryptix.CertiBlake2b.P3Bridge.kat_personal_abc_transferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.kat_personal_abc_transferred

/--
info: 'Cryptix.CertiBlake2b.P3Bridge.kat_hashPair64_exact128_transferred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiBlake2b.P3Bridge.kat_hashPair64_exact128_transferred

/-! ## 3. `Cryptix.B2M16.Proofs` Axiom Pins -/

/-- info: 'Cryptix.B2M16.chunkCount_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.chunkCount_pos

/-- info: 'Cryptix.B2M16.chunkCount_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.chunkCount_le_iff

/-- info: 'Cryptix.B2M16.chunkLen_le_chunkSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.chunkLen_le_chunkSize

/-- info: 'Cryptix.B2M16.sum_chunkLen_eq_byteLen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.sum_chunkLen_eq_byteLen

/-- info: 'Cryptix.B2M16.leftSplit_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.leftSplit_pos

/-- info: 'Cryptix.B2M16.leftSplit_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.leftSplit_lt

/-- info: 'Cryptix.B2M16.leftSplit_isPow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.leftSplit_isPow2

/-- info: 'Cryptix.B2M16.leftSplit_two_mul_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.leftSplit_two_mul_ge

/-- info: 'Cryptix.B2M16.leftSplit_eq_two_pow_log2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.leftSplit_eq_two_pow_log2

/-- info: 'Cryptix.B2M16.leftSplit_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.leftSplit_unique

/-- info: 'Cryptix.B2M16.hashSubtree_fst_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.hashSubtree_fst_iff

/-- info: 'Cryptix.B2M16.B2M16Tree.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.B2M16Tree.unique

/-- info: 'Cryptix.B2M16.root_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.root_iff

/-- info: 'Cryptix.B2M16.streamRoot_eq_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.streamRoot_eq_root

/-- info: 'Cryptix.B2M16.leafSalt_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.leafSalt_injective

/-- info: 'Cryptix.B2M16.nodeSalt_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.nodeSalt_injective

/-- info: 'Cryptix.B2M16.leaf_node_initState_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.leaf_node_initState_ne

/-- info: 'Cryptix.B2M16.leaf_initState_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.leaf_initState_injective

/-- info: 'Cryptix.B2M16.node_initState_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.node_initState_injective

/-- info: 'Cryptix.B2M16.hashAndOutboard_outboard_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.hashAndOutboard_outboard_size

/-- info: 'Cryptix.B2M16.verifyWithOutboard_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.verifyWithOutboard_complete

/-- info: 'Cryptix.B2M16.verifyWithOutboard_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.verifyWithOutboard_sound

/-- info: 'Cryptix.B2M16.verifySingleChunk_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.verifySingleChunk_ok_iff

/-- info: 'Cryptix.B2M16.verifySingleChunk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.verifySingleChunk_sound

/-- info: 'Cryptix.B2M16.verifySingleChunk_of_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cryptix.B2M16.verifySingleChunk_of_extract

/-! ## 4. `Pass-4 P2-1` (`Cryptix.CertiWHIR.Prover.ZookMsb`) Axiom Pins -/

/--
info: 'Cryptix.CertiWHIR.Prover.proveZkPrecommittedWith_invalid_round_salt_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Prover.proveZkPrecommittedWith_invalid_round_salt_none

/--
info: 'Cryptix.CertiWHIR.Prover.proveZkPrecommittedWith_empty_round_salt_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Prover.proveZkPrecommittedWith_empty_round_salt_none

/--
info: 'Cryptix.CertiWHIR.Prover.proveZkPrecommittedWith_all_zero_round_salt_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Prover.proveZkPrecommittedWith_all_zero_round_salt_none

/--
info: 'Cryptix.CertiWHIR.Prover.proveZkPrecommittedWith_none_round_salt_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Cryptix.CertiWHIR.Prover.proveZkPrecommittedWith_none_round_salt_none

end CryptixProofs.CertiBlake2b
