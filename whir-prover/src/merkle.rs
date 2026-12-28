//! Pruned binary `BLAKE2b-512` Merkle tree (`cap_height = 0`) with `leanVM`-style
//! `CutTree` prover memory optimization (keeping only levels `>= cut` and
//! recomputing opened leaf groups on the fly, producing byte-identical proofs)
//! and `64 B` keyed `BLAKE2b-512` leaf salts for `v7-zk`.

use std::collections::BTreeMap;

use rayon::prelude::*;

use crate::field_ext5::{DIGEST64_BYTES, Digest64, bytes_to_digest64, digest64_to_bytes};
use crate::transcript::WhirDomain;
use crate::wire::{ProofReader, WireError, ZK_LEAF_SALT_BYTES};

/// Default `CutTree` level cut (`2^4 = 16` leaves per group, ~16× less Merkle RAM).
pub const DEFAULT_CUT_LEVEL: usize = 4;

/// 16-byte RFC 7693 `personal` tag matching `multi_stark::p3_adapter::v7_zk::V7_ZK_SALT_PERSONAL`.
const ZK_SALT_PERSONAL: [u8; 16] = *b"ix/v7zk/salt\0\0\0\0";

/// 16-byte RFC 7693 `personal` tag for deterministic `zk_seed` sub-seed derivation
/// (`whir-d2-interface-spec.md` §6, closes `audit-w3-helium` P2-1).
const ZK_SEED_PERSONAL: [u8; 16] = *b"ix/v7zk/seed0000";

/// Domain kind for deterministic per-column MSB randomizer & mask CSPRNG sub-seeds.
pub const ZK_SUBSEED_KIND_COL: u64 = 0;

/// Domain kind for deterministic per-round Merkle leaf-salt sub-seeds.
pub const ZK_SUBSEED_KIND_ROUND_SALT: u64 = 1;

/// Draws a fresh 256-bit OS CSPRNG salt seed (never stored in proofs).
pub fn random_salt_seed() -> [u8; 32] {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed).expect("OS CSPRNG unavailable for ZK salt seed");
    seed
}

/// Derives a deterministic 256-bit sub-seed from a caller-supplied 32-byte `zk_seed`
/// via keyed `BLAKE2b-512(key = zk_seed, personal = "ix/v7zk/seed0000", kind_le || idx_le)[0..32]`.
#[inline]
pub fn derive_zk_subseed(zk_seed: &[u8; 32], kind: u64, idx: u64) -> [u8; 32] {
    let mut msg = [0u8; 16];
    msg[..8].copy_from_slice(&kind.to_le_bytes());
    msg[8..16].copy_from_slice(&idx.to_le_bytes());
    let mut p = blake2b_simd::Params::new();
    p.hash_length(64).key(zk_seed).personal(&ZK_SEED_PERSONAL);
    let h = p.hash(&msg);
    let mut out = [0u8; 32];
    out.copy_from_slice(&h.as_bytes()[..32]);
    out
}

/// Returns the 256-bit Merkle leaf-salt seed for WHIR round `round_idx`:
/// deterministic via [`derive_zk_subseed`] when `zk_seed` is `Some(seed)`,
/// or fresh OS CSPRNG entropy via [`random_salt_seed`] when `None`.
#[inline]
pub fn salt_seed_for_round(zk_seed: Option<&[u8; 32]>, round_idx: usize) -> [u8; 32] {
    match zk_seed {
        Some(seed) => derive_zk_subseed(seed, ZK_SUBSEED_KIND_ROUND_SALT, round_idx as u64),
        None => random_salt_seed(),
    }
}

/// Derives a 64-byte leaf salt on the fly for `(num_leaves, leaf_idx)` via keyed
/// `BLAKE2b-512(key = salt_seed, personal = "ix/v7zk/salt\0\0\0\0", num_leaves_le || leaf_idx_le)`,
/// matching `multi_stark::p3_adapter::v7_zk::derive_v7_leaf_salt`.
#[inline]
pub fn derive_zk_leaf_salt(
    salt_seed: &[u8; 32],
    num_leaves: usize,
    leaf_idx: usize,
) -> [u8; ZK_LEAF_SALT_BYTES] {
    let mut msg = [0u8; 16];
    msg[..8].copy_from_slice(&(num_leaves as u64).to_le_bytes());
    msg[8..16].copy_from_slice(&(leaf_idx as u64).to_le_bytes());
    let mut p = blake2b_simd::Params::new();
    p.hash_length(64).key(salt_seed).personal(&ZK_SALT_PERSONAL);
    let h = p.hash(&msg);
    let mut out = [0u8; ZK_LEAF_SALT_BYTES];
    out.copy_from_slice(h.as_bytes());
    out
}

/// Hashes a transparent leaf payload under `WHIR_LEAF`.
#[inline]
pub fn hash_leaf_transparent(payload: &[u8]) -> Digest64 {
    WhirDomain::Leaf.hash_digest64(payload)
}

/// Hashes a hiding ZK leaf (`payload || salt_64B`) under `WHIR_ZK_LEAF` (exact #427/#430 order).
#[inline]
pub fn hash_leaf_zk(salt: &[u8; ZK_LEAF_SALT_BYTES], payload: &[u8]) -> Digest64 {
    let mut st = WhirDomain::ZkLeaf.state();
    st.update(payload);
    st.update(salt);
    let h = st.finalize();
    let mut out = [0u8; DIGEST64_BYTES];
    out.copy_from_slice(h.as_bytes());
    bytes_to_digest64(&out)
}

/// Compresses two child digests under `WHIR_NODE`.
#[inline]
pub fn hash_node(left: &Digest64, right: &Digest64) -> Digest64 {
    WhirDomain::Node.compress_pair(left, right)
}

#[inline]
fn level_start(num_leaves: usize, level: usize) -> usize {
    2 * num_leaves - ((2 * num_leaves) >> level)
}

/// Binary `BLAKE2b-512` Merkle tree storing levels `cut..=depth` (`cut = 0` is a
/// full tree; `cut > 0` is a `leanVM`-style `CutTree`).
#[derive(Clone, Debug)]
pub struct MerkleTree {
    num_leaves: usize,
    depth: usize,
    cut: usize,
    /// Flat node array starting at level `cut` up to level `depth` (root last).
    nodes: Vec<Digest64>,
    /// Optional 256-bit salt seed enabling `64 B` keyed `BLAKE2b-512` leaf salts.
    salt_seed: Option<[u8; 32]>,
}

impl MerkleTree {
    /// Builds a `CutTree` (`cut = DEFAULT_CUT_LEVEL` for `depth >= 6`, else `0`).
    pub fn build_cut<F>(
        num_leaves: usize,
        salt_seed: Option<[u8; 32]>,
        payload_at: F,
    ) -> Self
    where
        F: Fn(usize, &mut Vec<u8>) + Sync,
    {
        assert!(num_leaves.is_power_of_two() && num_leaves >= 1);
        let depth = num_leaves.trailing_zeros() as usize;
        let cut = if depth >= DEFAULT_CUT_LEVEL + 2 {
            DEFAULT_CUT_LEVEL
        } else {
            0
        };
        Self::build_with_cut(num_leaves, cut, salt_seed, payload_at)
    }

    /// Builds a full tree (`cut = 0`, useful for `CutTree` byte-parity tests).
    pub fn build_full<F>(
        num_leaves: usize,
        salt_seed: Option<[u8; 32]>,
        payload_at: F,
    ) -> Self
    where
        F: Fn(usize, &mut Vec<u8>) + Sync,
    {
        Self::build_with_cut(num_leaves, 0, salt_seed, payload_at)
    }

    /// Builds a Merkle tree with explicit `cut` level (`0 <= cut <= depth`).
    pub fn build_with_cut<F>(
        num_leaves: usize,
        cut: usize,
        salt_seed: Option<[u8; 32]>,
        payload_at: F,
    ) -> Self
    where
        F: Fn(usize, &mut Vec<u8>) + Sync,
    {
        assert!(num_leaves.is_power_of_two() && num_leaves >= 1);
        let depth = num_leaves.trailing_zeros() as usize;
        assert!(cut <= depth);

        let cut_width = num_leaves >> cut;
        let group_size = 1usize << cut;
        let total_nodes = ((2 * num_leaves) >> cut) - 1;
        let mut nodes = vec![[0u64; 8]; total_nodes];

        // Parallelize leaf hashing + L1-resident climbing up to `cut`.
        nodes[..cut_width]
            .par_iter_mut()
            .enumerate()
            .for_each(|(g, dst)| {
                let mut payload = Vec::new();
                let mut scratch = vec![[0u64; 8]; group_size];
                let base = g << cut;
                for (i, slot) in scratch.iter_mut().enumerate().take(group_size) {
                    let leaf_idx = base + i;
                    payload.clear();
                    payload_at(leaf_idx, &mut payload);
                    *slot = match &salt_seed {
                        None => hash_leaf_transparent(&payload),
                        Some(seed) => {
                            let salt = derive_zk_leaf_salt(seed, num_leaves, leaf_idx);
                            hash_leaf_zk(&salt, &payload)
                        }
                    };
                }
                let mut m = group_size;
                while m > 1 {
                    for i in 0..(m / 2) {
                        scratch[i] = hash_node(&scratch[2 * i], &scratch[2 * i + 1]);
                    }
                    m /= 2;
                }
                *dst = scratch[0];
            });

        // Build internal layers above `cut`.
        let cut_off = level_start(num_leaves, cut);
        for level in cut..depth {
            let src_start = level_start(num_leaves, level) - cut_off;
            let dst_start = level_start(num_leaves, level + 1) - cut_off;
            let parent_len = num_leaves >> (level + 1);
            let (before, after) = nodes.split_at_mut(dst_start);
            let src = &before[src_start..src_start + parent_len * 2];
            let dst = &mut after[..parent_len];
            if parent_len >= 1024 {
                dst.par_iter_mut().enumerate().for_each(|(i, p)| {
                    *p = hash_node(&src[2 * i], &src[2 * i + 1]);
                });
            } else {
                for i in 0..parent_len {
                    dst[i] = hash_node(&src[2 * i], &src[2 * i + 1]);
                }
            }
        }

        Self {
            num_leaves,
            depth,
            cut,
            nodes,
            salt_seed,
        }
    }

    /// Builds the internal Merkle tree layers `cut .. depth` in-place from
    /// pre-populated level-`cut` nodes `nodes[0 .. num_leaves >> cut]`, returning
    /// a complete [`MerkleTree`]. Used by panel-streamed Round-0 commitments.
    pub fn from_cut_level_nodes(
        num_leaves: usize,
        cut: usize,
        mut cut_level_nodes: Vec<Digest64>,
        salt_seed: Option<[u8; 32]>,
    ) -> Self {
        assert!(num_leaves.is_power_of_two() && num_leaves >= 1);
        let depth = num_leaves.trailing_zeros() as usize;
        assert!(cut <= depth);
        let cut_width = num_leaves >> cut;
        assert_eq!(cut_level_nodes.len(), cut_width);
        let total_nodes = ((2 * num_leaves) >> cut) - 1;
        cut_level_nodes.resize(total_nodes, [0u64; 8]);
        let cut_off = level_start(num_leaves, cut);
        for level in cut..depth {
            let src_start = level_start(num_leaves, level) - cut_off;
            let dst_start = level_start(num_leaves, level + 1) - cut_off;
            let parent_len = num_leaves >> (level + 1);
            let (before, after) = cut_level_nodes.split_at_mut(dst_start);
            let src = &before[src_start..src_start + parent_len * 2];
            let dst = &mut after[..parent_len];
            if parent_len >= 1024 {
                dst.par_iter_mut().enumerate().for_each(|(i, p)| {
                    *p = hash_node(&src[2 * i], &src[2 * i + 1]);
                });
            } else {
                for i in 0..parent_len {
                    dst[i] = hash_node(&src[2 * i], &src[2 * i + 1]);
                }
            }
        }
        Self {
            num_leaves,
            depth,
            cut,
            nodes: cut_level_nodes,
            salt_seed,
        }
    }

    /// Constructs a [`MerkleTree`] directly from precomputed flat `CutTree` nodes
    /// (e.g., computed on GPU by the CUDA backend), preserving identical `open_pruned`
    /// and root semantics.
    pub fn from_raw_nodes(
        num_leaves: usize,
        cut: usize,
        nodes: Vec<Digest64>,
        salt_seed: Option<[u8; 32]>,
    ) -> Self {
        assert!(num_leaves.is_power_of_two() && num_leaves >= 1);
        let depth = num_leaves.trailing_zeros() as usize;
        assert!(cut <= depth);
        let expected_nodes = ((2 * num_leaves) >> cut) - 1;
        assert_eq!(
            nodes.len(),
            expected_nodes,
            "MerkleTree::from_raw_nodes length mismatch"
        );
        Self {
            num_leaves,
            depth,
            cut,
            nodes,
            salt_seed,
        }
    }

    /// Returns the sorted, deduplicated list of leaf indices whose payloads will
    /// be requested by [`Self::open_pruned`] for `queries` (including all siblings
    /// in touched `2^cut`-leaf groups when `cut > 0`).
    pub fn touched_leaves(&self, queries: &[usize]) -> Vec<usize> {
        let mut positions = queries.to_vec();
        positions.sort_unstable();
        positions.dedup();
        for &p in &positions {
            assert!(p < self.num_leaves, "query index out of bounds");
        }
        if self.cut == 0 {
            return positions;
        }
        let group_size = 1usize << self.cut;
        let mut groups: Vec<usize> = positions.iter().map(|&p| p >> self.cut).collect();
        groups.sort_unstable();
        groups.dedup();
        let mut leaves = Vec::with_capacity(groups.len() * group_size);
        for g in groups {
            let base = g << self.cut;
            for i in 0..group_size {
                leaves.push(base + i);
            }
        }
        leaves
    }

    /// Returns the default `CutTree` cut level selected for `num_leaves`.
    #[inline]
    pub fn default_cut_for(num_leaves: usize) -> usize {
        assert!(num_leaves.is_power_of_two() && num_leaves >= 1);
        let depth = num_leaves.trailing_zeros() as usize;
        if depth >= DEFAULT_CUT_LEVEL + 2 {
            DEFAULT_CUT_LEVEL
        } else {
            0
        }
    }

    #[inline]
    pub fn root(&self) -> Digest64 {
        *self.nodes.last().expect("non-empty tree")
    }

    #[inline]
    pub fn num_leaves(&self) -> usize {
        self.num_leaves
    }

    #[inline]
    pub fn depth(&self) -> usize {
        self.depth
    }

    #[inline]
    pub fn cut(&self) -> usize {
        self.cut
    }

    #[inline]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn is_zk(&self) -> bool {
        self.salt_seed.is_some()
    }

    #[inline]
    fn stored_node(&self, level: usize, idx: usize) -> Digest64 {
        debug_assert!(level >= self.cut);
        let cut_off = level_start(self.num_leaves, self.cut);
        self.nodes[level_start(self.num_leaves, level) - cut_off + idx]
    }

    /// Generates a pruned multi-opening serialized in **reverse verifier read
    /// order** so [`ProofReader`] consumes it from the back cursor:
    ///
    /// Verifier read order (from back, matching #427/#430):
    /// 1. For each distinct queried index ascending: `salt` (`64 B`, ZK only), then `payload`.
    /// 2. Level by level (`0..depth`), missing siblings ascending (`64 B` each).
    ///
    /// Recomputes any level `< self.cut` strictly from the touched `2^cut`-leaf
    /// groups, so output bytes are **identical** for any `cut` value.
    pub fn open_pruned<F>(&self, queries: &[usize], payload_at: F) -> (Vec<u8>, usize)
    where
        F: Fn(usize, &mut Vec<u8>),
    {
        let mut positions = queries.to_vec();
        positions.sort_unstable();
        positions.dedup();
        for &p in &positions {
            assert!(p < self.num_leaves, "query index out of bounds");
        }

        // Recompute local subtrees below `cut` for touched groups only.
        let mut local_groups: BTreeMap<usize, Vec<Digest64>> = BTreeMap::new();
        if self.cut > 0 {
            let group_size = 1usize << self.cut;
            let mut payload = Vec::new();
            for &p in &positions {
                let g = p >> self.cut;
                if local_groups.contains_key(&g) {
                    continue;
                }
                let mut local = vec![[0u64; 8]; 2 * group_size - 1];
                let base = g << self.cut;
                for (i, slot) in local.iter_mut().enumerate().take(group_size) {
                    let leaf_idx = base + i;
                    payload.clear();
                    payload_at(leaf_idx, &mut payload);
                    *slot = match &self.salt_seed {
                        None => hash_leaf_transparent(&payload),
                        Some(seed) => {
                            let salt = derive_zk_leaf_salt(seed, self.num_leaves, leaf_idx);
                            hash_leaf_zk(&salt, &payload)
                        }
                    };
                }
                for lvl in 0..self.cut {
                    let src_start = level_start(group_size, lvl);
                    let dst_start = level_start(group_size, lvl + 1);
                    let width = group_size >> (lvl + 1);
                    for i in 0..width {
                        local[dst_start + i] =
                            hash_node(&local[src_start + 2 * i], &local[src_start + 2 * i + 1]);
                    }
                }
                local_groups.insert(g, local);
            }
        }

        let node_at = |level: usize, idx: usize| -> Digest64 {
            if level >= self.cut {
                self.stored_node(level, idx)
            } else {
                let group_size = 1usize << self.cut;
                let width = group_size >> level;
                let g = idx / width;
                let off = idx % width;
                local_groups[&g][level_start(group_size, level) + off]
            }
        };

        // Emit tokens in exact verifier read order, then reverse for back cursor.
        let mut tokens: Vec<Vec<u8>> = Vec::new();
        let mut payload = Vec::new();
        for &p in &positions {
            if let Some(seed) = &self.salt_seed {
                let salt = derive_zk_leaf_salt(seed, self.num_leaves, p);
                tokens.push(salt.to_vec());
            }
            payload.clear();
            payload_at(p, &mut payload);
            tokens.push(payload.clone());
        }

        let mut frontier = positions;
        let mut num_siblings = 0usize;
        for level in 0..self.depth {
            let mut next = Vec::with_capacity(frontier.len());
            let mut i = 0usize;
            while i < frontier.len() {
                let idx = frontier[i];
                let parent = idx >> 1;
                if (idx & 1) == 0 && i + 1 < frontier.len() && (frontier[i + 1] >> 1) == parent {
                    next.push(parent);
                    i += 2;
                } else {
                    let sib = node_at(level, idx ^ 1);
                    tokens.push(digest64_to_bytes(&sib).to_vec());
                    num_siblings += 1;
                    next.push(parent);
                    i += 1;
                }
            }
            frontier = next;
        }

        let total_len: usize = tokens.iter().map(Vec::len).sum();
        let mut out = Vec::with_capacity(total_len);
        for tok in tokens.into_iter().rev() {
            out.extend_from_slice(&tok);
        }
        (out, num_siblings)
    }
}

/// One internal `WHIR_NODE` merge step inside a verified pruned Merkle opening.
#[derive(Clone, Debug)]
pub struct PrunedMergeStep {
    pub level: usize,
    pub parent_idx: usize,
    pub left_idx: usize,
    pub left_digest: Digest64,
    pub left_computed: bool,
    pub right_idx: usize,
    pub right_digest: Digest64,
    pub right_computed: bool,
    pub parent_digest: Digest64,
}

/// Complete trace of a verified pruned Merkle opening (consumed by `Hop4WhirVerAir`
/// to replay the real `WHIR_LEAF` + `WHIR_NODE` hash DAG inside `Blake2b512Chip`).
#[derive(Clone, Debug)]
pub struct PrunedOpeningTrace {
    pub payloads: Vec<Vec<u8>>,
    pub unique_leaves: Vec<(usize, Vec<u8>, Digest64)>,
    pub merges: Vec<PrunedMergeStep>,
}

/// Verifies a pruned Merkle opening from the back cursor of `reader` and returns
/// the full leaf + internal-merge trace in bottom-up order.
pub fn verify_pruned_opening_traced(
    reader: &mut ProofReader<'_>,
    root: &Digest64,
    depth: usize,
    queries: &[usize],
    payload_bytes: usize,
    zk_salted: bool,
) -> Result<PrunedOpeningTrace, WireError> {
    if queries.is_empty() {
        return Ok(PrunedOpeningTrace {
            payloads: Vec::new(),
            unique_leaves: Vec::new(),
            merges: Vec::new(),
        });
    }
    let num_leaves = 1usize << depth;
    let mut positions = queries.to_vec();
    positions.sort_unstable();
    positions.dedup();
    if *positions.last().unwrap() >= num_leaves {
        return Err(WireError::MerkleMismatch);
    }

    let mut opened_map: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
    let mut unique_leaves = Vec::with_capacity(positions.len());
    let mut frontier: Vec<(usize, Digest64)> = Vec::with_capacity(positions.len());

    for &pos in &positions {
        let salt_opt = if zk_salted {
            let salt_slice = reader.read_back_bytes(ZK_LEAF_SALT_BYTES)?;
            let salt: [u8; ZK_LEAF_SALT_BYTES] = salt_slice.try_into().unwrap();
            Some(salt)
        } else {
            None
        };
        let payload = reader.read_back_bytes(payload_bytes)?.to_vec();
        let digest = match salt_opt {
            Some(salt) => hash_leaf_zk(&salt, &payload),
            None => hash_leaf_transparent(&payload),
        };
        opened_map.insert(pos, payload.clone());
        unique_leaves.push((pos, payload, digest));
        frontier.push((pos, digest));
    }

    let mut merges = Vec::new();
    for level in 0..depth {
        let mut next: Vec<(usize, Digest64)> = Vec::with_capacity(frontier.len());
        let mut i = 0usize;
        while i < frontier.len() {
            let (idx, node) = frontier[i];
            let parent = idx >> 1;
            if (idx & 1) == 0 && i + 1 < frontier.len() && (frontier[i + 1].0 >> 1) == parent {
                let (r_idx, right) = frontier[i + 1];
                let combined = hash_node(&node, &right);
                merges.push(PrunedMergeStep {
                    level,
                    parent_idx: parent,
                    left_idx: idx,
                    left_digest: node,
                    left_computed: true,
                    right_idx: r_idx,
                    right_digest: right,
                    right_computed: true,
                    parent_digest: combined,
                });
                next.push((parent, combined));
                i += 2;
            } else {
                let sib = reader.read_back_digest64()?;
                let (left_idx, left_d, left_c, right_idx, right_d, right_c) = if (idx & 1) == 0 {
                    (idx, node, true, idx ^ 1, sib, false)
                } else {
                    (idx ^ 1, sib, false, idx, node, true)
                };
                let combined = hash_node(&left_d, &right_d);
                merges.push(PrunedMergeStep {
                    level,
                    parent_idx: parent,
                    left_idx,
                    left_digest: left_d,
                    left_computed: left_c,
                    right_idx,
                    right_digest: right_d,
                    right_computed: right_c,
                    parent_digest: combined,
                });
                next.push((parent, combined));
                i += 1;
            }
        }
        frontier = next;
    }

    if frontier.len() != 1 || frontier[0].0 != 0 || frontier[0].1 != *root {
        return Err(WireError::MerkleMismatch);
    }

    let payloads = queries.iter().map(|q| opened_map[q].clone()).collect();
    Ok(PrunedOpeningTrace {
        payloads,
        unique_leaves,
        merges,
    })
}

/// Verifies a pruned Merkle opening from the back cursor of `reader` and returns
/// the opened payload bytes in the exact order of `queries` (handling duplicate
/// query indices consistently).
pub fn verify_pruned_opening(
    reader: &mut ProofReader<'_>,
    root: &Digest64,
    depth: usize,
    queries: &[usize],
    payload_bytes: usize,
    zk_salted: bool,
) -> Result<Vec<Vec<u8>>, WireError> {
    verify_pruned_opening_traced(reader, root, depth, queries, payload_bytes, zk_salted)
        .map(|t| t.payloads)
}
