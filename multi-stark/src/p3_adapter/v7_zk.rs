//! Protocol `v7-zk` zero-knowledge post-quantum (128-bit QROM-Q1) primitives
//! and CPU hiding PCS/config.
//!
//! - Leaf salting uses zero salt-matrix storage: each commitment draws a fresh
//!   256-bit OS CSPRNG `salt_seed` (or a deterministic public seed for
//!   preprocessed setup commitments) and derives **256-bit (32-byte)** leaf
//!   salts on the fly via keyed `BLAKE2b-512` (`personal = "ix/v7zk/salt\0\0\0\0"`).
//! - Witness commits interleave uniform CSPRNG rows on the odd coset (`2×`
//!   domain extension), while preprocessed commits evaluate degree-`< N` public
//!   polynomials onto the `2N · B` LDE coset without adding random rows.
//! - Uses `W_R >= 8` base-field randomizer columns in `quotient_chunks` (over
//!   `Goldilocks^5`, 8 columns yield span-failure probability `<= O(p^-4)`),
//!   telescoping half-stride quotient blinding, mandatory `FriBatching::Tensor`,
//!   and Stage-1 out-of-domain pinning (`z_0`).

use core::cmp::Reverse;
use core::marker::PhantomData;

use p3_challenger::{CanObserve, FieldChallenger, GrindingChallenger};
use p3_commit::{
    BatchOpening, BatchOpeningRef, ExtensionMmcs, Mmcs, OpenedValues, Pcs, PeriodicLdeTable,
    PolynomialSpace,
};
use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::{
    BasedVectorSpace, ExtensionField, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField,
    dot_product,
};
use p3_fri::verifier::FriError;
use p3_fri::{
    BatchMultiOpening, CommitmentWithOpeningPoints, FriParameters as InnerFriParameters, FriProof,
    ProverDataWithOpeningPoints, TwoAdicFriFolding, TwoAdicFriFoldingForMmcs,
    build_periodic_lde_table_two_adic, prover,
};
use p3_matrix::bitrev::{BitReversedMatrixView, BitReversibleMatrix};
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixCow};
use p3_matrix::interpolation::{Interpolate, compute_adjusted_weights};
use p3_matrix::{Dimensions, Matrix};
use p3_maybe_rayon::prelude::*;
use p3_merkle_tree::{MerkleTreeError, PrunedMerklePaths, PrunedProofError};
use p3_symmetric::MerkleCap;
use p3_util::linear_map::LinearMap;
use p3_util::{log2_ceil_usize, log2_strict_usize};
use serde::{Deserialize, Serialize};

use crate::config::{BatchRowBudget, ProofConfig, ProtocolVersion, TranscriptMode};
use crate::p3_adapter::cap::{
    CapValidatingMmcs, validate_fri_commitment_caps, verify_merkle_cap_len,
    verify_merkle_cap_len_for_log_height,
};
use crate::p3_adapter::domain::DomainMappedPcs;
use crate::p3_adapter::domain_blake2b::{
    Blake2b512V7Challenger, Blake2bDomain, Commitment64, Digest64, V7_EP1_COMMIT_PARAMS,
    V7_EP1_FRI_PARAMS, V7_INNER_COMMIT_PARAMS, V7_INNER_FRI_PARAMS,
    V7_INNER_LB4_COMMIT_PARAMS, V7_INNER_LB4_FRI_PARAMS, bytes_to_digest64,
};
use crate::p3_adapter::fri_batching::{
    FriBatching, FriBatchingSchedule, pack_ext_weights, verify_fri_with_batching,
};
use crate::p3_adapter::pcs::{FriPcs, lde_from_shifted_coefficients};
use crate::p3_adapter::spill::{build_bitrev_coset, compute_inverse_denominators_from_dims};
use crate::p3_adapter::zk::{
    interleave_random_rows, min_zk_log_degree, random_seed, shifted_quotient_slices_zk,
};
use crate::traits::{EvaluationDomain, ExtensionModulus, ExtensionOf};
use crate::types::{CommitmentParameters, ExtVal5, FriParameters, Val};

/// Per-leaf salt length in bytes (256 bits = 32 bytes) for Protocol `v7-zk`
/// post-quantum hiding Merkle commitments.
pub const V7_ZK_LEAF_SALT_BYTES: usize = 64;

/// Default `fixed_outer_shape` enforcement for Protocol `v7-zk` (`F9 02`).
pub const V7_ZK_FIXED_OUTER_SHAPE: bool = true;

/// Default and minimum number of base-field (`Goldilocks`) columns in the
/// randomizer polynomial `R(X)` merged into `quotient_chunks` under `v7-zk`
/// (`Goldilocks^5`, `FriBatching::Tensor`).
pub const V7_ZK_RANDOMIZER_WIDTH: usize = 8;

/// 16-byte RFC 7693 `personal` tag for keyed `BLAKE2b-512` leaf-salt derivation.
const V7_ZK_SALT_PERSONAL: [u8; 16] = *b"ix/v7zk/salt\0\0\0\0";

/// 16-byte RFC 7693 `personal` tag for deterministic public preprocessed salt seed.
const V7_ZK_PREP_SALT_PERSONAL: [u8; 16] = *b"ix/v7zk/prepsalt";

/// 16-byte RFC 7693 `personal` tag for `BLAKE2b-512` CSPRNG field expansion.
const V7_ZK_CSPRNG_PERSONAL: [u8; 16] = *b"ix/v7zk/csprng\0\0";

/// Deterministic 256-bit salt seed used solely for public preprocessed setup
/// commitments so prover and verifier setups produce identical digests.
pub fn v7_preprocessed_salt_seed() -> [u8; 32] {
    let mut params = blake2b_simd::Params::new();
    params.hash_length(64).personal(&V7_ZK_PREP_SALT_PERSONAL);
    let h = params.hash(b"preprocessed");
    h.as_bytes()[..32]
        .try_into()
        .expect("BLAKE2b-512 output is 64 bytes")
}

/// Derives a 256-bit leaf salt on the fly for `(height, row_index)` via keyed
/// `BLAKE2b-512(key = salt_seed, personal = "ix/v7zk/salt\0\0\0\0", height_le || row_le)[..32]`.
#[inline]
pub fn derive_v7_leaf_salt(
    salt_seed: &[u8; 32],
    height: usize,
    row_index: usize,
) -> [u8; V7_ZK_LEAF_SALT_BYTES] {
    let mut msg = [0u8; 16];
    msg[..8].copy_from_slice(
        &u64::try_from(height)
            .expect("height fits u64")
            .to_le_bytes(),
    );
    msg[8..16].copy_from_slice(
        &u64::try_from(row_index)
            .expect("row_index fits u64")
            .to_le_bytes(),
    );
    let mut params = blake2b_simd::Params::new();
    params
        .hash_length(64)
        .key(salt_seed)
        .personal(&V7_ZK_SALT_PERSONAL);
    let h = params.hash(&msg);
    h.as_bytes()[..V7_ZK_LEAF_SALT_BYTES]
        .try_into()
        .expect("BLAKE2b-512 output is at least V7_ZK_LEAF_SALT_BYTES bytes")
}

/// Samples `count` uniformly distributed canonical Goldilocks field elements
/// from a fresh 256-bit OS CSPRNG seed expanded via keyed `BLAKE2b-512` counter
/// mode with exact rejection sampling (`< Goldilocks::ORDER_U64`).
pub fn v7_csprng_field_vec(count: usize) -> Vec<Val> {
    if count == 0 {
        return Vec::new();
    }
    let seed = random_seed();
    const CHUNK_ELEMS: usize = 2048;
    let mut out = crate::hugepage::alloc_hugepage_p3_zero_vec::<Val>(count);
    let fill_chunk = |chunk_idx: usize, dst: &mut [Val]| {
        let mut ctr = 0u64;
        let mut pos = 64usize;
        let mut block = [0u8; 64];
        let mut params = blake2b_simd::Params::new();
        params
            .hash_length(64)
            .key(&seed)
            .personal(&V7_ZK_CSPRNG_PERSONAL);
        let chunk_le = u64::try_from(chunk_idx)
            .expect("chunk index fits u64")
            .to_le_bytes();
        for slot in dst.iter_mut() {
            loop {
                if pos == 64 {
                    let mut input = [0u8; 16];
                    input[..8].copy_from_slice(&chunk_le);
                    input[8..16].copy_from_slice(&ctr.to_le_bytes());
                    ctr = ctr.wrapping_add(1);
                    let h = params.hash(&input);
                    block.copy_from_slice(h.as_bytes());
                    pos = 0;
                }
                let word = u64::from_le_bytes([
                    block[pos],
                    block[pos + 1],
                    block[pos + 2],
                    block[pos + 3],
                    block[pos + 4],
                    block[pos + 5],
                    block[pos + 6],
                    block[pos + 7],
                ]);
                pos += 8;
                if word < Val::ORDER_U64 {
                    *slot = Val::new(word);
                    break;
                }
            }
        }
    };
    if count >= CHUNK_ELEMS * 2 {
        out.par_chunks_mut(CHUNK_ELEMS)
            .enumerate()
            .for_each(|(i, chunk)| fill_chunk(i, chunk));
    } else {
        fill_chunk(0, &mut out);
    }
    out
}

/// Single-query hiding Merkle proof with 256-bit leaf salts and 512-bit digests.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct V7HidingBatchProof {
    #[serde(with = "crate::p3_adapter::zk::salt64_vec_serde")]
    pub salts: Vec<[u8; V7_ZK_LEAF_SALT_BYTES]>,
    pub siblings: Vec<Digest64>,
}

/// Pruned multi-query hiding Merkle proof with 256-bit leaf salts and 512-bit digests.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct V7HidingMultiProof {
    #[serde(with = "crate::p3_adapter::zk::salt64_vv_serde")]
    pub salts: Vec<Vec<[u8; V7_ZK_LEAF_SALT_BYTES]>>,
    pub pruned: PrunedMerklePaths<u64, 8>,
}

struct HeightGroup {
    height: usize,
    level: usize,
    matrices: Vec<usize>,
}

fn height_groups_tallest_first(
    heights: &[usize],
) -> Result<(usize, Vec<HeightGroup>), MerkleTreeError> {
    if heights.is_empty() {
        return Err(MerkleTreeError::EmptyBatch);
    }
    let max_height = heights.iter().copied().max().unwrap_or(0);
    if max_height == 0 {
        return Err(MerkleTreeError::EmptyBatch);
    }
    let log_max_height = log2_ceil_usize(max_height);
    for &h in heights {
        if h == 0 || !h.is_power_of_two() {
            return Err(MerkleTreeError::EmptyBatch);
        }
    }
    let mut order: Vec<usize> = (0..heights.len()).collect();
    order.sort_by_key(|&idx| Reverse(heights[idx]));

    let mut groups = Vec::new();
    let mut cursor = 0usize;
    while cursor < order.len() {
        let h = heights[order[cursor]];
        let start = cursor;
        while cursor < order.len() && heights[order[cursor]] == h {
            cursor += 1;
        }
        let level = log_max_height - log2_ceil_usize(h);
        groups.push(HeightGroup {
            height: h,
            level,
            matrices: order[start..cursor].to_vec(),
        });
    }
    Ok((max_height, groups))
}

#[inline]
fn hash_salted_leaf_rows<R: AsRef<[Val]>>(
    leaf_domain: Blake2bDomain,
    opened_rows: &[R],
    matrix_indices: &[usize],
    salt: &[u8; V7_ZK_LEAF_SALT_BYTES],
) -> Digest64 {
    let mut st = leaf_domain.state();
    let mut buf = [0u8; 256];
    let mut len = 0usize;
    for &mat_idx in matrix_indices {
        for &elem in opened_rows[mat_idx].as_ref() {
            buf[len..len + 8].copy_from_slice(&elem.as_canonical_u64().to_le_bytes());
            len += 8;
            if len == buf.len() {
                st.update(&buf);
                len = 0;
            }
        }
    }
    if len > 0 {
        st.update(&buf[..len]);
    }
    st.update(salt);
    let h = st.finalize();
    let mut out = [0u8; 64];
    out.copy_from_slice(h.as_bytes());
    bytes_to_digest64(&out)
}

fn hash_salted_matrix_row<M: Matrix<Val>>(
    leaf_domain: Blake2bDomain,
    matrices: &[&M],
    row_idx: usize,
    salt: &[u8; V7_ZK_LEAF_SALT_BYTES],
) -> Digest64 {
    let mut st = leaf_domain.state();
    let mut buf = [0u8; 256];
    let mut len = 0usize;
    for mat in matrices {
        for elem in mat.row(row_idx).unwrap() {
            buf[len..len + 8].copy_from_slice(&elem.as_canonical_u64().to_le_bytes());
            len += 8;
            if len == buf.len() {
                st.update(&buf);
                len = 0;
            }
        }
    }
    if len > 0 {
        st.update(&buf[..len]);
    }
    st.update(salt);
    let h = st.finalize();
    let mut out = [0u8; 64];
    out.copy_from_slice(h.as_bytes());
    bytes_to_digest64(&out)
}

/// Prover data for an in-memory salted `BLAKE2b-512` hiding Merkle tree.
pub struct V7HidingMerkleTree<M> {
    leaves: Vec<M>,
    digest_layers: Vec<Vec<Digest64>>,
    salt_seed: [u8; 32],
}

impl<M: Matrix<Val>> V7HidingMerkleTree<M> {
    fn build(
        leaves: Vec<M>,
        leaf_domain: Blake2bDomain,
        compress_domain: Blake2bDomain,
        salt_seed: [u8; 32],
    ) -> Self {
        assert!(!leaves.is_empty(), "No matrices given?");
        let heights: Vec<usize> = leaves.iter().map(Matrix::height).collect();
        let (max_height, groups) = height_groups_tallest_first(&heights).expect("valid heights");

        let tallest_refs: Vec<&M> = groups[0].matrices.iter().map(|&idx| &leaves[idx]).collect();
        let first_layer: Vec<Digest64> = (0..max_height)
            .into_par_iter()
            .map(|r| {
                let salt = derive_v7_leaf_salt(&salt_seed, max_height, r);
                hash_salted_matrix_row(leaf_domain, &tallest_refs, r, &salt)
            })
            .collect();

        let mut digest_layers = vec![first_layer];
        let mut group_cursor = 1usize;
        let mut level = 0usize;

        while digest_layers.last().unwrap().len() > 1 {
            let prev = digest_layers.last().unwrap();
            let next_len = prev.len() / 2;
            let next_level = level + 1;
            let inject_refs: Option<(usize, Vec<&M>)> =
                if group_cursor < groups.len() && groups[group_cursor].level == next_level {
                    let g = &groups[group_cursor];
                    group_cursor += 1;
                    Some((
                        g.height,
                        g.matrices.iter().map(|&idx| &leaves[idx]).collect(),
                    ))
                } else {
                    None
                };

            let next_layer: Vec<Digest64> = (0..next_len)
                .into_par_iter()
                .map(|p| {
                    let combined = compress_domain.compress_words(&prev[2 * p], &prev[2 * p + 1]);
                    if let Some((h, ref refs)) = inject_refs {
                        let salt = derive_v7_leaf_salt(&salt_seed, h, p);
                        let injected = hash_salted_matrix_row(leaf_domain, refs, p, &salt);
                        compress_domain.compress_words(&combined, &injected)
                    } else {
                        combined
                    }
                })
                .collect();
            digest_layers.push(next_layer);
            level = next_level;
        }

        Self {
            leaves,
            digest_layers,
            salt_seed,
        }
    }

    fn cap(&self, cap_height: usize) -> Commitment64 {
        let log_max_height = self.digest_layers.len() - 1;
        let eff_cap = cap_height.min(log_max_height);
        let layer_idx = log_max_height - eff_cap;
        MerkleCap::new(self.digest_layers[layer_idx].clone())
    }

    fn open_single_siblings(&self, index: usize, cap_height: usize) -> Vec<Digest64> {
        let log_max_height = self.digest_layers.len() - 1;
        let eff_cap = cap_height.min(log_max_height);
        let proof_levels = log_max_height - eff_cap;
        let mut siblings = Vec::with_capacity(proof_levels);
        let mut idx = index;
        for level in 0..proof_levels {
            siblings.push(self.digest_layers[level][idx ^ 1]);
            idx >>= 1;
        }
        siblings
    }

    fn open_multi_pruned(&self, indices: &[usize], cap_height: usize) -> PrunedMerklePaths<u64, 8> {
        if indices.is_empty() {
            return PrunedMerklePaths {
                sibling_hashes: Vec::new(),
            };
        }
        let log_max_height = self.digest_layers.len() - 1;
        let eff_cap = cap_height.min(log_max_height);
        let proof_levels = log_max_height - eff_cap;

        let mut frontier: Vec<usize> = indices.to_vec();
        frontier.sort_unstable();
        frontier.dedup();

        let mut sibling_hashes = Vec::new();
        for level in 0..proof_levels {
            let mut next = Vec::with_capacity(frontier.len());
            let mut i = 0usize;
            while i < frontier.len() {
                let idx = frontier[i];
                let parent = idx >> 1;
                if (idx & 1) == 0 && i + 1 < frontier.len() && (frontier[i + 1] >> 1) == parent {
                    next.push(parent);
                    i += 2;
                } else {
                    sibling_hashes.push(self.digest_layers[level][idx ^ 1]);
                    next.push(parent);
                    i += 1;
                }
            }
            frontier = next;
        }
        PrunedMerklePaths { sibling_hashes }
    }
}

fn open_v7_batch_salts(
    salt_seed: &[u8; 32],
    heights: &[usize],
    index: usize,
    cap_height: usize,
) -> Vec<[u8; V7_ZK_LEAF_SALT_BYTES]> {
    let (max_height, groups) = height_groups_tallest_first(heights).expect("valid heights");
    let log_max_height = log2_ceil_usize(max_height);
    let proof_levels = log_max_height - cap_height.min(log_max_height);
    groups
        .iter()
        .filter(|g| g.level <= proof_levels)
        .map(|g| derive_v7_leaf_salt(salt_seed, g.height, index >> g.level))
        .collect()
}

fn open_v7_multi_salts(
    salt_seed: &[u8; 32],
    heights: &[usize],
    indices: &[usize],
    cap_height: usize,
) -> Vec<Vec<[u8; V7_ZK_LEAF_SALT_BYTES]>> {
    if indices.is_empty() {
        return Vec::new();
    }
    let (max_height, groups) = height_groups_tallest_first(heights).expect("valid heights");
    let log_max_height = log2_ceil_usize(max_height);
    let proof_levels = log_max_height - cap_height.min(log_max_height);
    groups
        .iter()
        .filter(|g| g.level <= proof_levels)
        .map(|g| {
            let mut nodes: Vec<usize> = indices.iter().map(|&idx| idx >> g.level).collect();
            nodes.sort_unstable();
            nodes.dedup();
            nodes
                .into_iter()
                .map(|node_idx| derive_v7_leaf_salt(salt_seed, g.height, node_idx))
                .collect()
        })
        .collect()
}

/// CPU salted `BLAKE2b-512` hiding MMCS (`[u64; 8]` digests, 256-bit leaf salts).
#[derive(Clone, Debug)]
pub struct V7HidingFieldMmcs {
    leaf_domain: Blake2bDomain,
    compress_domain: Blake2bDomain,
    cap_height: usize,
}

impl V7HidingFieldMmcs {
    #[inline]
    pub const fn new(cap_height: usize) -> Self {
        Self {
            leaf_domain: Blake2bDomain::V7ZkMerkleLeaf,
            compress_domain: Blake2bDomain::V7ZkMerkleCompress,
            cap_height,
        }
    }

    pub fn commit_with_seed<M: Matrix<Val>>(
        &self,
        inputs: Vec<M>,
        salt_seed: [u8; 32],
    ) -> (Commitment64, V7HidingMerkleTree<M>) {
        let tree =
            V7HidingMerkleTree::build(inputs, self.leaf_domain, self.compress_domain, salt_seed);
        let cap = tree.cap(self.cap_height);
        (cap, tree)
    }
}

impl Mmcs<Val> for V7HidingFieldMmcs {
    type ProverData<M> = V7HidingMerkleTree<M>;
    type Commitment = Commitment64;
    type Proof = V7HidingBatchProof;
    type MultiProof = V7HidingMultiProof;
    type Error = MerkleTreeError;

    fn commit<M: Matrix<Val>>(&self, inputs: Vec<M>) -> (Self::Commitment, Self::ProverData<M>) {
        self.commit_with_seed(inputs, random_seed())
    }

    fn open_batch<M: Matrix<Val>>(
        &self,
        index: usize,
        prover_data: &Self::ProverData<M>,
    ) -> BatchOpening<Val, Self> {
        let heights: Vec<usize> = prover_data.leaves.iter().map(Matrix::height).collect();
        let max_height = heights.iter().copied().max().expect("non-empty batch");
        let log_max_height = log2_ceil_usize(max_height);
        let opened: Vec<Vec<Val>> = prover_data
            .leaves
            .iter()
            .map(|mat| {
                let shift = log_max_height - log2_ceil_usize(mat.height());
                mat.row(index >> shift).unwrap().into_iter().collect()
            })
            .collect();
        let siblings = prover_data.open_single_siblings(index, self.cap_height);
        let salts = open_v7_batch_salts(&prover_data.salt_seed, &heights, index, self.cap_height);
        BatchOpening::new(opened, V7HidingBatchProof { salts, siblings })
    }

    fn get_matrices<'a, M: Matrix<Val>>(&self, prover_data: &'a Self::ProverData<M>) -> Vec<&'a M> {
        prover_data.leaves.iter().collect()
    }

    fn verify_batch(
        &self,
        commit: &Self::Commitment,
        dimensions: &[Dimensions],
        index: usize,
        batch_opening: BatchOpeningRef<'_, Val, Self>,
    ) -> Result<(), Self::Error> {
        verify_merkle_cap_len(self.cap_height, commit, dimensions)?;
        let opened_values = batch_opening.opened_values;
        let proof = batch_opening.opening_proof;
        if dimensions.len() != opened_values.len() {
            return Err(MerkleTreeError::WrongBatchSize);
        }
        for (matrix, (dim, row)) in dimensions.iter().zip(opened_values).enumerate() {
            if row.len() != dim.width {
                return Err(MerkleTreeError::WrongWidth {
                    matrix,
                    expected: dim.width,
                    got: row.len(),
                });
            }
        }
        let heights: Vec<usize> = dimensions.iter().map(|d| d.height).collect();
        let (max_height, groups) = height_groups_tallest_first(&heights)?;
        if index >= max_height {
            return Err(MerkleTreeError::IndexOutOfBounds { max_height, index });
        }
        let log_max_height = log2_ceil_usize(max_height);
        let proof_levels = log_max_height - self.cap_height.min(log_max_height);
        if proof.siblings.len() != proof_levels {
            return Err(MerkleTreeError::WrongHeight {
                expected_proof_len: proof_levels,
                num_siblings: proof.siblings.len(),
            });
        }
        let expected_salt_groups = groups.iter().filter(|g| g.level <= proof_levels).count();
        if proof.salts.len() != expected_salt_groups {
            return Err(MerkleTreeError::WrongBatchSize);
        }

        let mut digest = hash_salted_leaf_rows(
            self.leaf_domain,
            opened_values,
            &groups[0].matrices,
            &proof.salts[0],
        );
        let mut group_cursor = 1usize;
        let mut salt_cursor = 1usize;
        let mut idx = index;
        for (level, sibling) in proof.siblings.iter().enumerate() {
            digest = if idx & 1 == 0 {
                self.compress_domain.compress_words(&digest, sibling)
            } else {
                self.compress_domain.compress_words(sibling, &digest)
            };
            idx >>= 1;
            let next_level = level + 1;
            if group_cursor < groups.len() && groups[group_cursor].level == next_level {
                let injected = hash_salted_leaf_rows(
                    self.leaf_domain,
                    opened_values,
                    &groups[group_cursor].matrices,
                    &proof.salts[salt_cursor],
                );
                digest = self.compress_domain.compress_words(&digest, &injected);
                group_cursor += 1;
                salt_cursor += 1;
            }
        }
        if idx < commit.num_roots() && commit[idx] == digest {
            Ok(())
        } else {
            Err(MerkleTreeError::CapMismatch)
        }
    }

    fn open_multi_batch<M: Matrix<Val>>(
        &self,
        indices: &[usize],
        prover_data: &Self::ProverData<M>,
    ) -> (Vec<Vec<Vec<Val>>>, Self::MultiProof) {
        let heights: Vec<usize> = prover_data.leaves.iter().map(Matrix::height).collect();
        let max_height = heights.iter().copied().max().expect("non-empty batch");
        let log_max_height = log2_ceil_usize(max_height);
        let opened_values: Vec<Vec<Vec<Val>>> = indices
            .iter()
            .map(|&index| {
                prover_data
                    .leaves
                    .iter()
                    .map(|mat| {
                        let shift = log_max_height - log2_ceil_usize(mat.height());
                        mat.row(index >> shift).unwrap().into_iter().collect()
                    })
                    .collect()
            })
            .collect();
        let pruned = prover_data.open_multi_pruned(indices, self.cap_height);
        let salts = open_v7_multi_salts(&prover_data.salt_seed, &heights, indices, self.cap_height);
        (opened_values, V7HidingMultiProof { salts, pruned })
    }

    fn verify_multi_batch<R: AsRef<[Val]> + PartialEq>(
        &self,
        commit: &Self::Commitment,
        dimensions: &[Dimensions],
        indices: &[usize],
        opened_values: &[Vec<R>],
        proof: &Self::MultiProof,
    ) -> Result<(), Self::Error> {
        verify_merkle_cap_len(self.cap_height, commit, dimensions)?;
        let heights: Vec<usize> = dimensions.iter().map(|d| d.height).collect();
        let (max_height, groups) = height_groups_tallest_first(&heights)?;
        if indices.len() != opened_values.len() {
            return Err(MerkleTreeError::WrongBatchSize);
        }
        if indices.is_empty() {
            if !proof.salts.is_empty() {
                return Err(MerkleTreeError::WrongBatchSize);
            }
            if !proof.pruned.sibling_hashes.is_empty() {
                return Err(MerkleTreeError::MalformedPrunedProof(
                    PrunedProofError::SiblingCountMismatch {
                        expected: 0,
                        got: proof.pruned.sibling_hashes.len(),
                    },
                ));
            }
            return Ok(());
        }
        for (&leaf_idx, query_rows) in indices.iter().zip(opened_values) {
            if leaf_idx >= max_height {
                return Err(MerkleTreeError::IndexOutOfBounds {
                    max_height,
                    index: leaf_idx,
                });
            }
            if query_rows.len() != dimensions.len() {
                return Err(MerkleTreeError::WrongBatchSize);
            }
            for (matrix, (dim, row)) in dimensions.iter().zip(query_rows).enumerate() {
                if row.as_ref().len() != dim.width {
                    return Err(MerkleTreeError::WrongWidth {
                        matrix,
                        expected: dim.width,
                        got: row.as_ref().len(),
                    });
                }
            }
        }

        let log_max_height = log2_ceil_usize(max_height);
        let proof_levels = log_max_height - self.cap_height.min(log_max_height);
        let expected_salt_groups = groups.iter().filter(|g| g.level <= proof_levels).count();
        if proof.salts.len() != expected_salt_groups {
            return Err(MerkleTreeError::WrongBatchSize);
        }

        let mut query_order: Vec<(usize, usize)> = indices
            .iter()
            .enumerate()
            .map(|(q, &idx)| (idx, q))
            .collect();
        query_order.sort_unstable_by_key(|&(idx, _)| idx);

        struct FrontierNode {
            index: usize,
            digest: Digest64,
            queries: Vec<usize>,
        }

        let mut unique_leaves: Vec<(usize, Vec<usize>)> = Vec::new();
        for (leaf_idx, q) in query_order {
            if let Some((last_idx, qs)) = unique_leaves.last_mut()
                && *last_idx == leaf_idx
            {
                let lead = qs[0];
                if opened_values[q] != opened_values[lead] {
                    return Err(MerkleTreeError::MalformedPrunedProof(
                        PrunedProofError::InconsistentDuplicateOpenings {
                            slot: unique_leaves.len() - 1,
                        },
                    ));
                }
                qs.push(q);
            } else {
                unique_leaves.push((leaf_idx, vec![q]));
            }
        }

        if proof.salts[0].len() != unique_leaves.len() {
            return Err(MerkleTreeError::WrongBatchSize);
        }
        let mut frontier: Vec<FrontierNode> = unique_leaves
            .into_iter()
            .zip(&proof.salts[0])
            .map(|((leaf_idx, qs), salt)| {
                let digest = hash_salted_leaf_rows(
                    self.leaf_domain,
                    &opened_values[qs[0]],
                    &groups[0].matrices,
                    salt,
                );
                FrontierNode {
                    index: leaf_idx,
                    digest,
                    queries: qs,
                }
            })
            .collect();

        let siblings = &proof.pruned.sibling_hashes;
        let mut sib_cursor = 0usize;
        let mut group_cursor = 1usize;
        let mut salt_cursor = 1usize;

        for level in 0..proof_levels {
            let mut next_frontier: Vec<FrontierNode> = Vec::with_capacity(frontier.len());
            let mut i = 0usize;
            while i < frontier.len() {
                let parent_idx = frontier[i].index >> 1;
                let is_left = (frontier[i].index & 1) == 0;
                if is_left && i + 1 < frontier.len() && (frontier[i + 1].index >> 1) == parent_idx {
                    let left = &frontier[i];
                    let right = &frontier[i + 1];
                    let digest = self
                        .compress_domain
                        .compress_words(&left.digest, &right.digest);
                    let mut queries = Vec::with_capacity(left.queries.len() + right.queries.len());
                    queries.extend_from_slice(&left.queries);
                    queries.extend_from_slice(&right.queries);
                    next_frontier.push(FrontierNode {
                        index: parent_idx,
                        digest,
                        queries,
                    });
                    i += 2;
                } else {
                    let Some(sibling) = siblings.get(sib_cursor) else {
                        return Err(MerkleTreeError::MalformedPrunedProof(
                            PrunedProofError::SiblingCountMismatch {
                                expected: sib_cursor + 1,
                                got: siblings.len(),
                            },
                        ));
                    };
                    sib_cursor += 1;
                    let node = &frontier[i];
                    let digest = if is_left {
                        self.compress_domain.compress_words(&node.digest, sibling)
                    } else {
                        self.compress_domain.compress_words(sibling, &node.digest)
                    };
                    next_frontier.push(FrontierNode {
                        index: parent_idx,
                        digest,
                        queries: node.queries.clone(),
                    });
                    i += 1;
                }
            }

            let next_level = level + 1;
            if group_cursor < groups.len() && groups[group_cursor].level == next_level {
                let group = &groups[group_cursor];
                let group_salts = &proof.salts[salt_cursor];
                if group_salts.len() != next_frontier.len() {
                    return Err(MerkleTreeError::WrongBatchSize);
                }
                for (slot, (node, salt)) in next_frontier.iter_mut().zip(group_salts).enumerate() {
                    let lead = node.queries[0];
                    for &q in &node.queries[1..] {
                        for &mat_idx in &group.matrices {
                            if opened_values[q][mat_idx] != opened_values[lead][mat_idx] {
                                return Err(MerkleTreeError::MalformedPrunedProof(
                                    PrunedProofError::InconsistentGroupOpening {
                                        slot,
                                        matrix: mat_idx,
                                    },
                                ));
                            }
                        }
                    }
                    let injected = hash_salted_leaf_rows(
                        self.leaf_domain,
                        &opened_values[lead],
                        &group.matrices,
                        salt,
                    );
                    node.digest = self.compress_domain.compress_words(&node.digest, &injected);
                }
                group_cursor += 1;
                salt_cursor += 1;
            }
            frontier = next_frontier;
        }

        if sib_cursor != siblings.len() {
            return Err(MerkleTreeError::MalformedPrunedProof(
                PrunedProofError::SiblingCountMismatch {
                    expected: sib_cursor,
                    got: siblings.len(),
                },
            ));
        }

        for node in frontier {
            if node.index >= commit.num_roots() || commit[node.index] != node.digest {
                return Err(MerkleTreeError::CapMismatch);
            }
        }
        Ok(())
    }
}

impl CapValidatingMmcs<Val> for V7HidingFieldMmcs {
    fn validate_commitment_cap_for_log_height(
        &self,
        commit: &Self::Commitment,
        log_max_height: usize,
    ) -> Result<(), Self::Error> {
        verify_merkle_cap_len_for_log_height(self.cap_height, commit, log_max_height)
    }

    fn empty_multi_proof() -> Self::MultiProof {
        V7HidingMultiProof {
            salts: Vec::new(),
            pruned: PrunedMerklePaths {
                sibling_hashes: Vec::new(),
            },
        }
    }
}

/// Extension-field hiding MMCS over `V7HidingFieldMmcs`.
pub type V7HidingChallengeMmcs<EF> = ExtensionMmcs<Val, EF, V7HidingFieldMmcs>;

/// CPU 2× odd-coset hiding two-adic FRI PCS for Protocol `v7-zk` with
/// `BLAKE2b-512` salted Merkle trees and mandatory `FriBatching::Tensor`.
pub struct V7HidingTensorTwoAdicFriPcs<Dft, FriMmcs> {
    dft: Dft,
    mmcs: V7HidingFieldMmcs,
    fri: InnerFriParameters<FriMmcs>,
}

impl<Dft: TwoAdicSubgroupDft<Val>, FriMmcs> V7HidingTensorTwoAdicFriPcs<Dft, FriMmcs> {
    pub const fn new(dft: Dft, mmcs: V7HidingFieldMmcs, fri: InnerFriParameters<FriMmcs>) -> Self {
        Self { dft, mmcs, fri }
    }

    fn compute_witness_lde(
        &self,
        domain: TwoAdicMultiplicativeCoset<Val>,
        evals: &RowMajorMatrix<Val>,
    ) -> RowMajorMatrix<Val> {
        let interleaved = interleave_random_rows(evals);
        let shift = Val::GENERATOR / domain.shift();
        self.dft
            .coset_lde_batch(interleaved, self.fri.log_blowup, shift)
            .bit_reverse_rows()
            .to_row_major_matrix()
    }

    fn compute_preprocessed_lde(
        &self,
        domain: TwoAdicMultiplicativeCoset<Val>,
        evals: RowMajorMatrix<Val>,
    ) -> RowMajorMatrix<Val> {
        let shift = Val::GENERATOR / domain.shift();
        self.dft
            .coset_lde_batch(evals, self.fri.log_blowup + 1, shift)
            .bit_reverse_rows()
            .to_row_major_matrix()
    }

    fn re_evaluate_from_lde<'a>(
        &self,
        lde_mat: RowMajorMatrix<Val>,
        poly_height: usize,
        domain: TwoAdicMultiplicativeCoset<Val>,
    ) -> BitReversedMatrixView<RowMajorMatrixCow<'a, Val>> {
        let mut coeffs = self.dft.coset_idft_batch(lde_mat, Val::GENERATOR);
        let width = coeffs.width();
        coeffs.values.truncate(poly_height * width);
        let target_size = PolynomialSpace::size(&domain);
        coeffs.values.resize(target_size * width, Val::ZERO);
        let result = self
            .dft
            .coset_dft_batch(coeffs, domain.shift())
            .bit_reverse_rows()
            .to_row_major_matrix();
        let result_width = result.width();
        RowMajorMatrixCow::new(std::borrow::Cow::Owned(result.values), result_width)
            .bit_reverse_rows()
    }
}

impl<EF, Dft, FriMmcs, Challenger> Pcs<EF, Challenger> for V7HidingTensorTwoAdicFriPcs<Dft, FriMmcs>
where
    EF: TwoAdicField + ExtensionField<Val> + ExtensionOf<Val>,
    Dft: TwoAdicSubgroupDft<Val>,
    FriMmcs: CapValidatingMmcs<EF>,
    Challenger:
        FieldChallenger<Val> + CanObserve<FriMmcs::Commitment> + GrindingChallenger<Witness = Val>,
{
    type Domain = TwoAdicMultiplicativeCoset<Val>;
    type Commitment = Commitment64;
    type ProverData = V7HidingMerkleTree<RowMajorMatrix<Val>>;
    type EvaluationsOnDomain<'a> = BitReversedMatrixView<RowMajorMatrixCow<'a, Val>>;
    type Proof = FriProof<EF, FriMmcs, Val, Vec<BatchMultiOpening<Val, V7HidingFieldMmcs>>>;
    type Error = FriError<FriMmcs::Error, MerkleTreeError>;
    const ZK: bool = true;

    fn natural_domain_for_degree(&self, degree: usize) -> Self::Domain {
        TwoAdicMultiplicativeCoset::new(Val::ONE, log2_strict_usize(degree)).unwrap()
    }

    fn log_max_lde_height(&self) -> usize {
        Val::TWO_ADICITY
    }

    fn commit(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
    ) -> (Self::Commitment, Self::ProverData) {
        let ldes: Vec<_> = evaluations
            .into_iter()
            .map(|(domain, evals)| self.compute_witness_lde(domain, &evals))
            .collect();
        self.mmcs.commit(ldes)
    }

    fn commit_preprocessing(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
    ) -> (Self::Commitment, Self::ProverData) {
        let ldes: Vec<_> = evaluations
            .into_iter()
            .map(|(domain, evals)| self.compute_preprocessed_lde(domain, evals))
            .collect();
        self.mmcs
            .commit_with_seed(ldes, v7_preprocessed_salt_seed())
    }

    fn get_quotient_ldes(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
        _num_chunks: usize,
    ) -> Vec<RowMajorMatrix<Val>> {
        evaluations
            .into_iter()
            .map(|(domain, evals)| self.compute_witness_lde(domain, &evals))
            .collect()
    }

    fn commit_ldes(&self, ldes: Vec<RowMajorMatrix<Val>>) -> (Self::Commitment, Self::ProverData) {
        self.mmcs.commit(ldes)
    }

    fn get_evaluations_on_domain<'a>(
        &self,
        prover_data: &'a Self::ProverData,
        idx: usize,
        domain: Self::Domain,
    ) -> Self::EvaluationsOnDomain<'a> {
        let lde = &prover_data.leaves[idx];
        let domain_size = PolynomialSpace::size(&domain);
        if domain.shift() == Val::GENERATOR && lde.height() >= domain_size {
            return lde.split_rows(domain_size).0.as_cow().bit_reverse_rows();
        }
        let poly_height = lde.height() >> self.fri.log_blowup;
        let lde_mat = lde.as_view().bit_reverse_rows().to_row_major_matrix();
        self.re_evaluate_from_lde(lde_mat, poly_height, domain)
    }

    fn open(
        &self,
        commitment_data_with_opening_points: Vec<
            ProverDataWithOpeningPoints<'_, EF, Self::ProverData>,
        >,
        challenger: &mut Challenger,
    ) -> (OpenedValues<EF>, Self::Proof) {
        let dims_and_points: Vec<(Vec<Dimensions>, &Vec<Vec<EF>>)> =
            commitment_data_with_opening_points
                .iter()
                .map(|(data, points)| {
                    let dims = data.leaves.iter().map(Matrix::dimensions).collect();
                    (dims, points)
                })
                .collect();

        let global_max_height = dims_and_points
            .iter()
            .flat_map(|(dims, _)| dims.iter().map(|d| d.height))
            .max()
            .expect("No matrices supplied");
        let mut opened_max_width = 0usize;
        let mut openings_per_height = [0usize; 33];
        for (dims, points) in &dims_and_points {
            for (dim, pts) in dims.iter().zip(*points) {
                if !pts.is_empty() {
                    opened_max_width = opened_max_width.max(dim.width);
                    openings_per_height[log2_strict_usize(dim.height)] += pts.len();
                }
            }
        }
        let max_openings_per_height = openings_per_height.into_iter().max().unwrap_or(0);
        let log_global_max_height = log2_strict_usize(global_max_height);

        let coset = build_bitrev_coset(log_global_max_height);
        let inv_denoms = compute_inverse_denominators_from_dims(&dims_and_points, &coset);
        drop(coset);

        let adjusted_weights: LinearMap<EF, Vec<EF>> = inv_denoms
            .iter()
            .map(|(point, denoms)| (*point, compute_adjusted_weights(*point, denoms)))
            .collect();

        let all_opened_values: OpenedValues<EF> = commitment_data_with_opening_points
            .iter()
            .zip(&dims_and_points)
            .map(|((data, points), (dims, _))| {
                points
                    .iter()
                    .enumerate()
                    .map(|(mat_idx, points_for_mat)| {
                        if points_for_mat.is_empty() {
                            return Vec::new();
                        }
                        let h = dims[mat_idx].height >> self.fri.log_blowup;
                        let mat_view = data.leaves[mat_idx].as_view();
                        let (low_coset, _) = mat_view.split_rows(h);
                        points_for_mat
                            .iter()
                            .map(|&point| {
                                let adj = &adjusted_weights.get(&point).unwrap()[..h];
                                let ys = low_coset.interpolate_coset_with_precomputation(
                                    Val::GENERATOR,
                                    point,
                                    adj,
                                );
                                challenger.observe_algebra_slice(&ys);
                                ys
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();
        drop(adjusted_weights);

        let schedule = FriBatchingSchedule::<EF>::sample(
            FriBatching::Tensor,
            opened_max_width,
            max_openings_per_height,
            challenger,
        );
        let (col_weights, open_weights) = match &schedule {
            FriBatchingSchedule::Tensor {
                col_weights,
                open_weights,
            } => (col_weights.as_slice(), open_weights.as_slice()),
            FriBatchingSchedule::Horner { .. } => unreachable!(),
        };
        let packed_col_weights = pack_ext_weights::<Val, EF>(col_weights);

        let mut opening_idx_by_height = [0usize; 33];
        let mut reduced_openings: [Option<Vec<EF>>; 33] = core::array::from_fn(|_| None);

        for (((data, points), (dims, _)), openings_for_round) in commitment_data_with_opening_points
            .iter()
            .zip(&dims_and_points)
            .zip(&all_opened_values)
        {
            for (mat_idx, (points_for_mat, openings_for_mat)) in
                points.iter().zip(openings_for_round).enumerate()
            {
                if points_for_mat.is_empty() || openings_for_mat.is_empty() {
                    continue;
                }
                let dim = dims[mat_idx];
                let log_height = log2_strict_usize(dim.height);
                let reduced_opening_for_log_height = reduced_openings[log_height]
                    .get_or_insert_with(|| {
                        crate::hugepage::alloc_hugepage_p3_zero_vec::<EF>(dim.height)
                    });

                let mut point_params = Vec::with_capacity(points_for_mat.len());
                for (&point, openings) in points_for_mat.iter().zip(openings_for_mat) {
                    let w_open = open_weights[opening_idx_by_height[log_height]];
                    opening_idx_by_height[log_height] += 1;
                    let rv: EF = dot_product(col_weights.iter().copied(), openings.iter().copied());
                    let inv_denom = inv_denoms.get(&point).unwrap().as_slice();
                    point_params.push((w_open, rv, inv_denom));
                }

                let mat = &data.leaves[mat_idx];
                let mat_compressed: Vec<EF> = mat
                    .as_view()
                    .rowwise_packed_dot_product::<EF>(&packed_col_weights)
                    .collect();
                for &(w_open, rv, inv_denom) in &point_params {
                    mat_compressed
                        .par_iter()
                        .zip(reduced_opening_for_log_height.par_iter_mut())
                        .zip(inv_denom.par_iter())
                        .for_each(|((&reduced_row, ro), &inv_d)| {
                            *ro += w_open * (rv - reduced_row) * inv_d;
                        });
                }
            }
        }
        drop(inv_denoms);
        drop(packed_col_weights);

        let fri_input: Vec<Vec<EF>> = reduced_openings.into_iter().rev().flatten().collect();
        let folding: TwoAdicFriFoldingForMmcs<Val, V7HidingFieldMmcs> =
            TwoAdicFriFolding(PhantomData);
        let fri_proof = prover::prove_fri(
            &folding,
            &self.fri,
            fri_input,
            challenger,
            log_global_max_height,
            &commitment_data_with_opening_points,
            &self.mmcs,
        );
        (all_opened_values, fri_proof)
    }

    fn verify(
        &self,
        rounds: Vec<CommitmentWithOpeningPoints<EF, Self::Commitment, Self::Domain>>,
        proof: &Self::Proof,
        challenger: &mut Challenger,
    ) -> Result<(), Self::Error> {
        let mut rounds_doubled = Vec::with_capacity(rounds.len());
        for (comm, mats) in rounds {
            let mut doubled_mats = Vec::with_capacity(mats.len());
            for (domain, pts_and_vals) in mats {
                let ext_log_size = log2_strict_usize(PolynomialSpace::size(&domain)) + 1;
                let ext_domain = TwoAdicMultiplicativeCoset::new(domain.shift(), ext_log_size)
                    .ok_or(FriError::GlobalMaxHeightTooLarge {
                        log_global_max_height: ext_log_size + self.fri.log_blowup,
                        two_adicity: Val::TWO_ADICITY,
                    })?;
                doubled_mats.push((ext_domain, pts_and_vals));
            }
            rounds_doubled.push((comm, doubled_mats));
        }

        validate_fri_commitment_caps(&self.fri, proof, &rounds_doubled, &self.mmcs)?;
        for (_, round) in &rounds_doubled {
            for (_, mat) in round {
                for (_, point) in mat {
                    challenger.observe_algebra_slice(point);
                }
            }
        }
        let folding: TwoAdicFriFoldingForMmcs<Val, V7HidingFieldMmcs> =
            TwoAdicFriFolding(PhantomData);
        verify_fri_with_batching(
            &folding,
            &self.fri,
            proof,
            challenger,
            &rounds_doubled,
            &self.mmcs,
            FriBatching::Tensor,
        )?;
        Ok(())
    }

    fn build_periodic_lde_table(
        &self,
        periodic_cols: &[Vec<Val>],
        trace_domain: Self::Domain,
        quotient_domain: Self::Domain,
    ) -> PeriodicLdeTable<Val> {
        build_periodic_lde_table_two_adic(&self.dft, periodic_cols, &trace_domain, &quotient_domain)
    }
}

/// CPU Protocol `v7-zk` PCS adapter.
pub type V7ZkPcs<EF> = FriPcs<
    Val,
    EF,
    Blake2b512V7Challenger<EF>,
    Radix2DitParallel<Val>,
    V7HidingFieldMmcs,
    V7HidingChallengeMmcs<EF>,
    DomainMappedPcs<V7HidingTensorTwoAdicFriPcs<Radix2DitParallel<Val>, V7HidingChallengeMmcs<EF>>>,
>;

/// Protocol `v7-zk` (zero-knowledge 128-bit QROM-Q1) STARK configuration over
/// Goldilocks extension field `EF` and RFC 7693 `BLAKE2b-512`.
pub struct GoldilocksV7ZkConfig<EF>
where
    EF: TwoAdicField
        + ExtensionField<Val>
        + ExtensionOf<Val>
        + BasedVectorSpace<Val>
        + Clone
        + Send
        + Sync,
{
    pcs: V7ZkPcs<EF>,
    commitment_params: CommitmentParameters,
    fri_params: FriParameters,
    max_log_degree: usize,
    min_log_degree: usize,
    max_quotient_degree: usize,
    randomizer_width: usize,
    stage_1_pinning: bool,
    batch_row_budget: Option<BatchRowBudget>,
    fixed_outer_shape: bool,
}

/// Canonical Protocol `v7-zk` STARK configuration (`Goldilocks^5 = Fp[X]/(X^5 - 3)`
/// + 256-bit salted `BLAKE2b-512` + `W_R = 8` randomizer + Stage-1 pinning).
pub type GoldilocksBlake2b512V7ZkConfig = GoldilocksV7ZkConfig<ExtVal5>;
/// Protocol `v7-zk` configuration over `Goldilocks^6 = Fp[X]/(X^6 - 7)`.
pub type GoldilocksBlake2b512V7ZkFp6Config = GoldilocksV7ZkConfig<crate::p3_adapter::fp6::ExtVal6>;

impl<EF> GoldilocksV7ZkConfig<EF>
where
    EF: TwoAdicField
        + ExtensionField<Val>
        + ExtensionOf<Val>
        + BasedVectorSpace<Val>
        + Clone
        + Send
        + Sync,
{
    /// Constructs a Protocol `v7-zk` configuration with `W_R = 8` randomizer
    /// columns, 256-bit leaf salts, mandatory `FriBatching::Tensor`, and
    /// Stage-1 pinning enabled by default.
    pub fn new(commitment_params: CommitmentParameters, fri_params: FriParameters) -> Self {
        Self::with_randomizer_width(commitment_params, fri_params, V7_ZK_RANDOMIZER_WIDTH)
    }

    pub fn with_randomizer_width(
        commitment_params: CommitmentParameters,
        fri_params: FriParameters,
        randomizer_width: usize,
    ) -> Self {
        assert!(
            randomizer_width >= V7_ZK_RANDOMIZER_WIDTH,
            "v7-zk randomizer width must be >= {V7_ZK_RANDOMIZER_WIDTH}"
        );
        let val_mmcs = V7HidingFieldMmcs::new(commitment_params.cap_height);
        let challenge_mmcs = V7HidingChallengeMmcs::new(val_mmcs.clone());
        let inner_fri = InnerFriParameters {
            log_blowup: commitment_params.log_blowup,
            log_final_poly_len: fri_params.log_final_poly_len,
            max_log_arity: fri_params.max_log_arity,
            num_queries: fri_params.num_queries,
            commit_proof_of_work_bits: fri_params.commit_proof_of_work_bits,
            query_proof_of_work_bits: fri_params.query_proof_of_work_bits,
            mmcs: challenge_mmcs,
        };
        let inner_pcs = DomainMappedPcs::new(V7HidingTensorTwoAdicFriPcs::new(
            Radix2DitParallel::default(),
            val_mmcs,
            inner_fri,
        ));
        let pcs = V7ZkPcs::new(inner_pcs, commitment_params, fri_params);
        let min_log_degree = min_zk_log_degree(
            fri_params.num_queries,
            <EF as ExtensionOf<Val>>::D,
            fri_params.max_log_arity,
        );
        Self {
            pcs,
            commitment_params,
            fri_params,
            max_log_degree: Val::TWO_ADICITY - commitment_params.log_blowup - 1,
            min_log_degree,
            max_quotient_degree: 1usize << commitment_params.log_blowup,
            randomizer_width,
            stage_1_pinning: true,
            batch_row_budget: None,
            fixed_outer_shape: V7_ZK_FIXED_OUTER_SHAPE,
        }
    }

    /// Canonical Protocol `v7-zk` inner-layer preset: `(lb=3, q=187, qpow=28)`.
    pub fn inner_default() -> Self {
        Self::new(V7_INNER_COMMIT_PARAMS, V7_INNER_FRI_PARAMS)
    }

    pub fn inner_lb4_default() -> Self {
        Self::new(V7_INNER_LB4_COMMIT_PARAMS, V7_INNER_LB4_FRI_PARAMS)
    }

    #[inline]
    pub const fn fixed_outer_shape(&self) -> bool {
        self.fixed_outer_shape
    }

    #[must_use]
    pub const fn with_fixed_outer_shape(mut self, enabled: bool) -> Self {
        self.fixed_outer_shape = enabled;
        self
    }

    /// Canonical Protocol `v7-zk` Endpoint 1 preset: `(lb=4, q=136, qpow=28, 8-ary, lfp=8)`.
    pub fn ep1_default() -> Self {
        Self::new(V7_EP1_COMMIT_PARAMS, V7_EP1_FRI_PARAMS)
    }

    #[must_use]
    pub const fn with_stage_1_pinning(mut self, enabled: bool) -> Self {
        self.stage_1_pinning = enabled;
        self
    }

    #[must_use]
    pub const fn with_batch_row_budget(mut self, budget: BatchRowBudget) -> Self {
        self.batch_row_budget = Some(budget);
        self
    }

    fn challenger_seed(&self) -> Vec<u8> {
        let mut seed = Vec::with_capacity(104);
        seed.extend_from_slice(b"multi-stark/v7-zk");
        seed.extend_from_slice(&[1u8]); // FriBatching::Tensor = 1
        seed.extend_from_slice(
            &u64::try_from(<EF as ExtensionOf<Val>>::D)
                .expect("ext degree fits u64")
                .to_le_bytes(),
        );
        let modulus = <EF as ExtensionOf<Val>>::MODULUS;
        seed.push(modulus.tag());
        if let ExtensionModulus::Binomial { w } = modulus {
            seed.extend_from_slice(&w.as_canonical_u64().to_le_bytes());
        }
        seed.push(u8::from(self.stage_1_pinning));
        seed.push(u8::from(self.fixed_outer_shape));
        for v in [
            self.commitment_params.log_blowup,
            self.commitment_params.cap_height,
            self.fri_params.log_final_poly_len,
            self.fri_params.max_log_arity,
            self.fri_params.num_queries,
            self.fri_params.commit_proof_of_work_bits,
            self.fri_params.query_proof_of_work_bits,
            self.randomizer_width,
            self.min_log_degree,
        ] {
            seed.extend_from_slice(&u64::try_from(v).expect("param fits u64").to_le_bytes());
        }
        seed
    }
}

impl<EF> ProofConfig for GoldilocksV7ZkConfig<EF>
where
    EF: TwoAdicField
        + ExtensionField<Val>
        + ExtensionOf<Val>
        + BasedVectorSpace<Val>
        + Clone
        + Send
        + Sync,
{
    type Pcs = V7ZkPcs<EF>;
    type Challenge = EF;
    type Challenger = Blake2b512V7Challenger<EF>;
    const NEEDS_CANONICALIZATION: bool = false;

    fn pcs(&self) -> &Self::Pcs {
        &self.pcs
    }

    fn protocol_version(&self) -> ProtocolVersion {
        ProtocolVersion::V7Zk
    }

    fn min_log_degree(&self) -> usize {
        self.min_log_degree
    }

    fn zk_randomizer_width(&self) -> usize {
        self.randomizer_width
    }

    fn sample_zk_base_randomness(&self, count: usize) -> Vec<Val> {
        v7_csprng_field_vec(count)
    }

    fn commit_preprocessed(
        &self,
        evaluations: &mut dyn Iterator<
            Item = (crate::config::Domain<Self>, RowMajorMatrix<Val>, bool),
        >,
    ) -> Option<(crate::config::Com<Self>, crate::config::PcsData<Self>)> {
        let items: Vec<_> = evaluations.map(|(d, m, _)| (d, m)).collect();
        if items.is_empty() {
            return None;
        }
        Some(<DomainMappedPcs<
            V7HidingTensorTwoAdicFriPcs<Radix2DitParallel<Val>, V7HidingChallengeMmcs<EF>>,
        > as Pcs<EF, Blake2b512V7Challenger<EF>>>::commit_preprocessing(
            self.pcs.inner(),
            items,
        ))
    }

    fn commit_quotient_zk(
        &self,
        quotients: Vec<(crate::config::Domain<Self>, RowMajorMatrix<Val>, usize)>,
    ) -> (crate::config::Com<Self>, crate::config::PcsData<Self>) {
        let dft = Radix2DitParallel::<Val>::default();
        let mut ldes = Vec::with_capacity(quotients.len() + 1);
        let mut max_ext_height = 0usize;
        for (quotient_domain, evaluations, quotient_degree) in quotients {
            let sliced = shifted_quotient_slices_zk(
                &dft,
                evaluations,
                EvaluationDomain::first_point(&quotient_domain),
                quotient_degree,
            );
            max_ext_height = max_ext_height.max(sliced.height());
            ldes.push(lde_from_shifted_coefficients(
                &dft,
                sliced,
                self.commitment_params.log_blowup,
            ));
        }
        assert!(
            max_ext_height > 0,
            "commit_quotient_zk requires at least one quotient matrix"
        );
        let r_shifted = RowMajorMatrix::new(
            v7_csprng_field_vec(max_ext_height * self.randomizer_width),
            self.randomizer_width,
        );
        ldes.push(lde_from_shifted_coefficients(
            &dft,
            r_shifted,
            self.commitment_params.log_blowup,
        ));
        <DomainMappedPcs<
            V7HidingTensorTwoAdicFriPcs<Radix2DitParallel<Val>, V7HidingChallengeMmcs<EF>>,
        > as Pcs<EF, Blake2b512V7Challenger<EF>>>::commit_ldes(self.pcs.inner(), ldes)
    }

    fn initialise_challenger(&self) -> Self::Challenger {
        self.initialise_challenger_for_mode(TranscriptMode::Single)
    }

    fn initialise_challenger_for_mode(&self, mode: TranscriptMode) -> Self::Challenger {
        let (absorb, squeeze) = match mode {
            TranscriptMode::Single => (
                Blake2bDomain::V7ZkTranscriptAbsorbSingle,
                Blake2bDomain::V7ZkTranscriptSqueezeSingle,
            ),
            TranscriptMode::Batch => (
                Blake2bDomain::V7ZkTranscriptAbsorbBatch,
                Blake2bDomain::V7ZkTranscriptSqueezeBatch,
            ),
        };
        Blake2b512V7Challenger::new(&self.challenger_seed(), absorb, squeeze)
    }

    fn max_log_degree(&self) -> usize {
        self.max_log_degree
    }

    fn max_log_quotient_domain(&self) -> usize {
        Val::TWO_ADICITY
    }

    fn max_quotient_degree(&self) -> usize {
        self.max_quotient_degree
    }

    fn log_blowup(&self) -> usize {
        self.commitment_params.log_blowup
    }

    fn stage_1_pinning(&self) -> bool {
        self.stage_1_pinning
    }

    fn batch_row_budget(&self) -> Option<BatchRowBudget> {
        self.batch_row_budget
    }

    fn validate_commitment_cap(
        &self,
        commit: &crate::config::Com<Self>,
        max_log_lde_height: usize,
    ) -> bool {
        crate::p3_adapter::cap::expected_merkle_cap_roots(
            self.commitment_params.cap_height,
            max_log_lde_height,
        ) == Some(commit.num_roots())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::Expr;
    use crate::lookup::Lookup;
    use crate::system::{CircuitInputs, System, SystemWitness};

    #[test]
    fn v7_zk_single_multishard_hiding_and_tamper() {
        assert_eq!(V7_ZK_LEAF_SALT_BYTES, 64);
        assert!(V7_ZK_FIXED_OUTER_SHAPE);
        let default_zk = GoldilocksBlake2b512V7ZkConfig::ep1_default();
        assert!(default_zk.fixed_outer_shape());
        assert_eq!(default_zk.fri_params.num_queries, 136);
        let inner = GoldilocksBlake2b512V7ZkConfig::inner_default();
        assert_eq!(inner.fri_params.num_queries, 187);
        assert_eq!(inner.fri_params.max_log_arity, 4);
        assert_eq!(inner.fri_params.log_final_poly_len, 8);
        let lb4_zk = GoldilocksBlake2b512V7ZkConfig::inner_lb4_default();
        assert_eq!(lb4_zk.fri_params.max_log_arity, 4);
        assert_eq!(lb4_zk.fri_params.log_final_poly_len, 8);
        assert_eq!(lb4_zk.commitment_params.log_blowup, 4);
        assert_eq!(lb4_zk.fri_params.num_queries, 142);
        let fp6_zk = GoldilocksBlake2b512V7ZkFp6Config::ep1_default();
        assert!(fp6_zk.fixed_outer_shape());
        let c0 = CircuitInputs {
            main_width: 4,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(1) - Expr::main(2)],
            ext_constraints: vec![],
            lookups: vec![Lookup {
                multiplicity: Expr::Const(Val::ONE),
                args: vec![Expr::main(0), Expr::main(2)],
            }],
            lookup_group_size: 2,
        };
        let c1 = CircuitInputs {
            main_width: 2,
            preprocessed: None,
            constraints: vec![],
            ext_constraints: vec![],
            lookups: vec![Lookup {
                multiplicity: Expr::Const(Val::ZERO - Val::ONE),
                args: vec![Expr::main(0), Expr::main(1)],
            }],
            lookup_group_size: 2,
        };

        // q = 16, max_log_arity = 3 => min_rows = next_pow2(16*8 + 10) = 256 (log2 = 8).
        let cfg = GoldilocksBlake2b512V7ZkConfig::new(
            CommitmentParameters {
                log_blowup: 4,
                cap_height: 0,
            },
            FriParameters {
                log_final_poly_len: 2,
                max_log_arity: 3,
                num_queries: 16,
                commit_proof_of_work_bits: 0,
                query_proof_of_work_bits: 8,
            },
        );
        let (sys, pk) = System::new(cfg, vec![c0, c1]);

        let n = 256usize;
        let mut v0 = Vec::with_capacity(n * 4);
        let mut v1 = Vec::with_capacity(n * 2);
        for r in 0..n {
            let a = Val::new((r as u64) + 3);
            let b = Val::new((r as u64) * 5 + 7);
            let ab = a * b;
            v0.extend_from_slice(&[a, b, ab, Val::ZERO]);
            v1.extend_from_slice(&[a, ab]);
        }
        let t0 = RowMajorMatrix::new(v0, 4);
        let t1 = RowMajorMatrix::new(v1, 2);

        // Two independent proofs of identical witnesses must verify AND differ
        // in stage-1 commitments (hiding property).
        let w_a = SystemWitness::from_stage_1(vec![t0.clone(), t1.clone()], &sys);
        let s1_a = sys.prove_stage_1(w_a);
        let p_a = sys.prove_one_shard(&pk, &[], s1_a).expect("v7-zk prove A");
        sys.verify_one_shard(&[], &p_a).expect("v7-zk verify A");

        let w_b = SystemWitness::from_stage_1(vec![t0, t1], &sys);
        let s1_b = sys.prove_stage_1(w_b);
        let p_b = sys.prove_one_shard(&pk, &[], s1_b).expect("v7-zk prove B");
        sys.verify_one_shard(&[], &p_b).expect("v7-zk verify B");

        assert_ne!(
            p_a.proofs[0].commitments.stage_1_trace, p_b.proofs[0].commitments.stage_1_trace,
            "v7-zk hiding commitments must be randomized across proofs"
        );

        // Tampering with pinned value must fail verification.
        let mut bad = p_a;
        bad.pinned[0][0][0] += ExtVal5::ONE;
        assert!(sys.verify_one_shard(&[], &bad).is_err());
    }
}
