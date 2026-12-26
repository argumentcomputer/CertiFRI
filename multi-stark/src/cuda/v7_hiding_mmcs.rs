//! CUDA hiding `BLAKE2b-512` MMCS (`v7-zk`, `F9 02`) using on-the-fly 64-byte
//! keyed `BLAKE2b-512` leaf salting (`V7_ZK_LEAF_SALT_BYTES = 64`,
//! `personal = "ix/v7zk/salt\0\0\0\0"`) with zero salt-matrix VRAM or RAM storage.
//!
//! Guarantees 100% bit-identical roots, 64-byte leaf salts, and pruned Merkle
//! proofs with CPU [`V7HidingFieldMmcs`].

use core::cmp::Reverse;
use core::mem::size_of;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

use itertools::Itertools;
use p3_commit::{BatchOpening, BatchOpeningRef, ExtensionMmcs, Mmcs};
use p3_field::{BasedVectorSpace, ExtensionField, PrimeField64};
use p3_goldilocks::Goldilocks;
use p3_matrix::dense::RowMajorMatrix;
use p3_matrix::{Dimensions, Matrix};
use p3_maybe_rayon::prelude::*;
use p3_merkle_tree::{MerkleTreeError, PrunedMerklePaths};
use p3_symmetric::MerkleCap;
use p3_util::log2_ceil_usize;

use super::v7_mmcs::{CudaV7MixedMerkleTree, multi_stark_cuda_v7_zk_leaf_salt_bytes};
use super::v7_plan::V7_DIGEST_BYTES;
use super::{
    CudaLde, mixed_lde_open_row, mixed_lde_open_row_at_height, mixed_lde_open_rows,
    mixed_lde_open_rows_at_height,
};
use crate::p3_adapter::cap::{CapValidatingMmcs, verify_merkle_cap_len_for_log_height};
use crate::p3_adapter::domain_blake2b::{
    Blake2bDomain, Commitment64, Digest64, bytes_to_digest64,
};
use crate::p3_adapter::spill::{SpillPackWriter, SpilledMatrix};
use crate::p3_adapter::v7_zk::{
    V7_ZK_LEAF_SALT_BYTES, V7HidingBatchProof, V7HidingFieldMmcs, V7HidingMerkleTree,
    V7HidingMultiProof, derive_v7_leaf_salt,
};
use crate::p3_adapter::zk::random_seed;

#[inline]
pub(crate) fn assert_device_v7_zk_leaf_salt_bytes() {
    let device = unsafe { multi_stark_cuda_v7_zk_leaf_salt_bytes() };
    assert_eq!(
        device, V7_ZK_LEAF_SALT_BYTES,
        "CUDA v7_kernels.cu V7_ZK_LEAF_SALT_BYTES ({device}) != Rust V7_ZK_LEAF_SALT_BYTES ({V7_ZK_LEAF_SALT_BYTES})"
    );
}

struct HeightGroup {
    height: usize,
    level: usize,
}

fn height_groups_tallest_first(heights: &[usize]) -> Vec<HeightGroup> {
    assert!(!heights.is_empty(), "v7-zk MMCS requires non-empty heights");
    let max_height = heights.iter().copied().max().unwrap();
    let log_max = log2_ceil_usize(max_height);
    let mut distinct: Vec<usize> = heights.to_vec();
    distinct.sort_unstable_by_key(|&h| Reverse(h));
    distinct.dedup();
    distinct
        .into_iter()
        .map(|h| HeightGroup {
            height: h,
            level: log_max - log2_ceil_usize(h),
        })
        .collect()
}

/// Computes the exact ordered single-query 64-byte leaf salts matching
/// `v7_zk.rs::open_v7_batch_salts` bit-for-bit.
pub(crate) fn open_v7_cuda_batch_salts(
    salt_seed: &[u8; 32],
    heights: &[usize],
    index: usize,
    cap_height: usize,
) -> Vec<[u8; V7_ZK_LEAF_SALT_BYTES]> {
    let groups = height_groups_tallest_first(heights);
    let max_height = groups[0].height;
    let log_max = log2_ceil_usize(max_height);
    let proof_levels = log_max - cap_height.min(log_max);
    groups
        .iter()
        .filter(|g| g.level <= proof_levels)
        .map(|g| derive_v7_leaf_salt(salt_seed, g.height, index >> g.level))
        .collect()
}

/// Computes the exact ordered multi-query 64-byte leaf salts matching
/// `v7_zk.rs::open_v7_multi_salts` bit-for-bit.
pub(crate) fn open_v7_cuda_multi_salts(
    salt_seed: &[u8; 32],
    heights: &[usize],
    indices: &[usize],
    cap_height: usize,
) -> Vec<Vec<[u8; V7_ZK_LEAF_SALT_BYTES]>> {
    if indices.is_empty() {
        return Vec::new();
    }
    let groups = height_groups_tallest_first(heights);
    let max_height = groups[0].height;
    let log_max = log2_ceil_usize(max_height);
    let proof_levels = log_max - cap_height.min(log_max);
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

/// Prover data for [`CudaV7HidingMmcs`], storing only the 32-byte `salt_seed`
/// alongside the committed LDEs and `64 B`-digest Merkle tree.
#[allow(clippy::large_enum_variant)]
pub enum CudaV7HidingMmcsData<M> {
    Cpu(V7HidingMerkleTree<M>),
    Cuda {
        resident: Arc<Vec<CudaLde>>,
        materialize: Box<dyn Fn() -> Vec<M> + Send + Sync>,
        committed_matrices: OnceLock<Vec<M>>,
        tree: CudaV7MixedMerkleTree,
        salt_seed: [u8; 32],
    },
    Hybrid {
        resident: Vec<Option<CudaLde>>,
        resident_active: Vec<AtomicBool>,
        materialize: Box<dyn Fn(&CudaLde) -> M + Send + Sync>,
        materialize_spilled: Box<dyn Fn(&SpilledMatrix) -> M + Send + Sync>,
        committed_matrices: Vec<OnceLock<Arc<M>>>,
        spilled_matrices: Vec<OnceLock<SpilledMatrix>>,
        dimensions: Vec<Dimensions>,
        retained_traces: Mutex<Vec<Option<M>>>,
        tree: CudaV7MixedMerkleTree,
        salt_seed: [u8; 32],
    },
}

impl<M> CudaV7HidingMmcsData<M> {
    #[must_use]
    pub fn resident(&self, index: usize) -> Option<&CudaLde> {
        match self {
            Self::Cuda { resident, .. } => resident.get(index),
            Self::Hybrid {
                resident,
                resident_active,
                ..
            } => resident_active
                .get(index)
                .is_some_and(|a| a.load(Ordering::Acquire))
                .then(|| resident.get(index).and_then(Option::as_ref))
                .flatten(),
            Self::Cpu(_) => None,
        }
    }

    #[allow(dead_code)]
    #[must_use]
    pub(crate) fn is_all_resident(&self) -> bool {
        matches!(self, Self::Cuda { .. })
    }

    #[allow(dead_code)]
    pub(crate) fn set_retained_traces(&self, traces: Vec<Option<M>>) {
        if let Self::Hybrid {
            retained_traces, ..
        } = self
        {
            *retained_traces
                .lock()
                .expect("v7-zk retained_traces lock poisoned") = traces;
        }
    }

    pub(crate) fn release_all_device_traces(&self) {
        match self {
            Self::Cuda { resident, .. } => {
                for lde in resident.iter() {
                    // SAFETY: called between prover stages once lookup scans finished.
                    unsafe { lde.release_trace() };
                }
            }
            Self::Hybrid { resident, .. } => {
                for lde in resident.iter().flatten() {
                    // SAFETY: called between prover stages once lookup scans finished.
                    unsafe { lde.release_trace() };
                }
            }
            Self::Cpu(_) => {}
        }
    }
}

/// CUDA salted `BLAKE2b-512` hiding MMCS (`64 B` digests, `64 B` per-leaf salts)
/// for Protocol `v7-zk` (`F9 02`).
#[derive(Clone, Debug)]
pub struct CudaV7HidingMmcs {
    device_id: i32,
    leaf_domain: Blake2bDomain,
    compress_domain: Blake2bDomain,
    cap_height: usize,
    cpu: V7HidingFieldMmcs,
    spill_dir: Option<PathBuf>,
}

impl CudaV7HidingMmcs {
    /// Creates a new Protocol `v7-zk` CUDA hiding MMCS on `device_id`.
    #[must_use]
    pub fn new(cap_height: usize, device_id: i32) -> Self {
        assert!(device_id >= 0, "CUDA device id must be non-negative");
        assert_eq!(
            cap_height, 0,
            "CUDA v7-zk MMCS requires cap_height = 0, got {cap_height}"
        );
        Self {
            device_id,
            leaf_domain: Blake2bDomain::V7ZkMerkleLeaf,
            compress_domain: Blake2bDomain::V7ZkMerkleCompress,
            cap_height,
            cpu: V7HidingFieldMmcs::new(cap_height),
            spill_dir: None,
        }
    }

    #[must_use]
    pub const fn device_id(&self) -> i32 {
        self.device_id
    }

    #[must_use]
    pub const fn cap_height(&self) -> usize {
        self.cap_height
    }

    pub fn set_spill_dir(&mut self, dir: Option<PathBuf>) {
        self.spill_dir = dir;
    }

    #[must_use]
    pub fn spill_dir(&self) -> Option<&Path> {
        self.spill_dir.as_deref()
    }

    /// Commits host matrices on CPU using an explicit `salt_seed`.
    #[must_use]
    pub(crate) fn commit_cpu_with_seed<M: Matrix<Goldilocks>>(
        &self,
        inputs: Vec<M>,
        salt_seed: [u8; 32],
    ) -> (Commitment64, CudaV7HidingMmcsData<M>) {
        let (commit, tree) = self.cpu.commit_with_seed(inputs, salt_seed);
        (commit, CudaV7HidingMmcsData::Cpu(tree))
    }

    /// Uploads host row-major matrices to the GPU and commits them resident
    /// under `salt_seed` with on-the-fly 64-byte keyed `BLAKE2b-512` leaf salting.
    #[must_use]
    pub fn commit_host_resident_with_seed(
        &self,
        matrices: &[RowMajorMatrix<Goldilocks>],
        salt_seed: [u8; 32],
    ) -> (Commitment64, CudaV7HidingMmcsData<RowMajorMatrix<Goldilocks>>) {
        let ldes: Vec<CudaLde> = matrices
            .iter()
            .map(|m| CudaLde::from_row_major_matrix(self.device_id, m))
            .collect();
        self.commit_cuda_resident_with_seed(ldes, salt_seed)
    }

    /// Commits resident GPU [`CudaLde`]s under `salt_seed` with on-the-fly 64 B
    /// keyed `BLAKE2b-512` leaf salting.
    #[must_use]
    pub(crate) fn commit_cuda_resident_with_seed(
        &self,
        ldes: Vec<CudaLde>,
        salt_seed: [u8; 32],
    ) -> (Commitment64, CudaV7HidingMmcsData<RowMajorMatrix<Goldilocks>>) {
        assert_device_v7_zk_leaf_salt_bytes();
        assert!(!ldes.is_empty());
        let tree = CudaV7MixedMerkleTree::from_ldes(
            self.device_id,
            &ldes,
            self.leaf_domain,
            self.compress_domain,
            Some(&salt_seed),
        );
        let commitment = MerkleCap::new(vec![tree.root()]);
        let resident = Arc::new(ldes);
        let for_mat = Arc::clone(&resident);
        let materialize = Box::new(move || {
            for_mat.iter().map(CudaLde::to_row_major_matrix).collect()
        });
        (
            commitment,
            CudaV7HidingMmcsData::Cuda {
                resident,
                materialize,
                committed_matrices: OnceLock::new(),
                tree,
                salt_seed,
            },
        )
    }

    /// Commits resident GPU [`CudaLde`]s in spillable `Hybrid` mode under `salt_seed`.
    #[must_use]
    pub(crate) fn commit_cuda_spillable_with_seed(
        &self,
        ldes: Vec<CudaLde>,
        salt_seed: [u8; 32],
    ) -> (Commitment64, CudaV7HidingMmcsData<RowMajorMatrix<Goldilocks>>) {
        assert_device_v7_zk_leaf_salt_bytes();
        assert!(!ldes.is_empty());
        let dimensions: Vec<Dimensions> = ldes
            .iter()
            .map(|l| Dimensions {
                width: l.width(),
                height: l.height(),
            })
            .collect();
        let tree = CudaV7MixedMerkleTree::from_ldes(
            self.device_id,
            &ldes,
            self.leaf_domain,
            self.compress_domain,
            Some(&salt_seed),
        );
        let commitment = MerkleCap::new(vec![tree.root()]);
        let n = ldes.len();
        (
            commitment,
            CudaV7HidingMmcsData::Hybrid {
                resident: ldes.into_iter().map(Some).collect(),
                resident_active: (0..n).map(|_| AtomicBool::new(true)).collect(),
                materialize: Box::new(CudaLde::to_row_major_matrix),
                materialize_spilled: Box::new(SpilledMatrix::read_all),
                committed_matrices: (0..n).map(|_| OnceLock::new()).collect(),
                spilled_matrices: (0..n).map(|_| OnceLock::new()).collect(),
                dimensions,
                retained_traces: Mutex::new(Vec::new()),
                tree,
                salt_seed,
            },
        )
    }

    /// Commits a hybrid mix of resident GPU LDEs, host matrices (streamed in
    /// bounded row windows), and spilled matrices under `salt_seed`.
    #[must_use]
    pub(crate) fn commit_cuda_hybrid_with_seed(
        &self,
        resident: Vec<Option<CudaLde>>,
        host_matrices: Vec<Option<RowMajorMatrix<Goldilocks>>>,
        spilled: Vec<Option<SpilledMatrix>>,
        salt_seed: [u8; 32],
    ) -> (Commitment64, CudaV7HidingMmcsData<RowMajorMatrix<Goldilocks>>) {
        assert_device_v7_zk_leaf_salt_bytes();
        let count = resident.len();
        assert!(count > 0);
        assert_eq!(host_matrices.len(), count);
        assert_eq!(spilled.len(), count);
        let dimensions: Vec<Dimensions> = (0..count)
            .map(|i| {
                if let Some(l) = resident[i].as_ref() {
                    Dimensions {
                        width: l.width(),
                        height: l.height(),
                    }
                } else if let Some(m) = host_matrices[i].as_ref() {
                    m.dimensions()
                } else if let Some(s) = spilled[i].as_ref() {
                    s.dimensions()
                } else {
                    panic!("v7-zk hybrid matrix {i} has no backing storage");
                }
            })
            .collect();

        let mut spilled_heights = std::collections::BTreeSet::new();
        for (i, sp) in spilled.iter().enumerate() {
            if sp.is_some() {
                spilled_heights.insert(dimensions[i].height);
            }
        }
        let mut host_digest_groups: Vec<(usize, Vec<Digest64>)> = Vec::new();
        for &h in &spilled_heights {
            let group: Vec<usize> = (0..count).filter(|&i| dimensions[i].height == h).collect();
            let leaf_dom = self.leaf_domain;
            let mat_rows: Vec<Vec<Vec<Goldilocks>>> = group
                .iter()
                .map(|&i| {
                    if let Some(l) = resident[i].as_ref() {
                        let m = l.to_row_major_matrix();
                        (0..h).map(|r| m.row(r).unwrap().into_iter().collect()).collect()
                    } else if let Some(m) = host_matrices[i].as_ref() {
                        (0..h).map(|r| m.row(r).unwrap().into_iter().collect()).collect()
                    } else {
                        let sp = spilled[i].as_ref().unwrap();
                        (0..h).map(|r| sp.read_row(r)).collect()
                    }
                })
                .collect();
            let digests: Vec<Digest64> = (0..h)
                .into_par_iter()
                .map(|row| {
                    let mut st = leaf_dom.state();
                    for rows in &mat_rows {
                        for &elem in &rows[row] {
                            st.update(&elem.as_canonical_u64().to_le_bytes());
                        }
                    }
                    let salt = derive_v7_leaf_salt(&salt_seed, h, row);
                    st.update(&salt);
                    let hash = st.finalize();
                    let mut out = [0u8; V7_DIGEST_BYTES];
                    out.copy_from_slice(hash.as_bytes());
                    bytes_to_digest64(&out)
                })
                .collect();
            host_digest_groups.push((h, digests));
        }

        let lde_refs: Vec<Option<&CudaLde>> = resident
            .iter()
            .enumerate()
            .map(|(i, l)| {
                (!spilled_heights.contains(&dimensions[i].height))
                    .then_some(l.as_ref())
                    .flatten()
            })
            .collect();
        let host_refs: Vec<Option<&RowMajorMatrix<Goldilocks>>> = host_matrices
            .iter()
            .enumerate()
            .map(|(i, m)| {
                (!spilled_heights.contains(&dimensions[i].height))
                    .then_some(m.as_ref())
                    .flatten()
            })
            .collect();
        let prehashed_dims: Vec<Option<Dimensions>> = dimensions
            .iter()
            .map(|&d| spilled_heights.contains(&d.height).then_some(d))
            .collect();

        let tree = CudaV7MixedMerkleTree::from_hybrid(
            self.device_id,
            &lde_refs,
            &host_refs,
            &prehashed_dims,
            &host_digest_groups,
            self.leaf_domain,
            self.compress_domain,
            Some(&salt_seed),
        );
        let commitment = MerkleCap::new(vec![tree.root()]);
        let resident_active: Vec<AtomicBool> = resident
            .iter()
            .map(|l| AtomicBool::new(l.is_some()))
            .collect();
        let committed_matrices: Vec<OnceLock<Arc<RowMajorMatrix<Goldilocks>>>> = host_matrices
            .into_iter()
            .map(|m| {
                let cell = OnceLock::new();
                if let Some(mat) = m {
                    let _ = cell.set(Arc::new(mat));
                }
                cell
            })
            .collect();
        let spilled_matrices: Vec<OnceLock<SpilledMatrix>> = spilled
            .into_iter()
            .map(|s| {
                let cell = OnceLock::new();
                if let Some(sp) = s {
                    let _ = cell.set(sp);
                }
                cell
            })
            .collect();
        (
            commitment,
            CudaV7HidingMmcsData::Hybrid {
                resident,
                resident_active,
                materialize: Box::new(CudaLde::to_row_major_matrix),
                materialize_spilled: Box::new(SpilledMatrix::read_all),
                committed_matrices,
                spilled_matrices,
                dimensions,
                retained_traces: Mutex::new(Vec::new()),
                tree,
                salt_seed,
            },
        )
    }

    /// Evicts largest hybrid resident LDEs until `device_memory_info` (honoring
    /// [`super::DeviceMemoryReservation`]) reports `>= target_free_bytes`.
    pub(crate) fn ensure_device_headroom_batch<M>(
        &self,
        datas: &[&CudaV7HidingMmcsData<M>],
        target_free_bytes: usize,
    ) -> usize {
        let mut free_bytes = super::device_memory_info(self.device_id).0;
        if free_bytes >= target_free_bytes {
            return free_bytes;
        }
        let mut candidates: Vec<(usize, usize, usize, bool)> = Vec::new();
        for (data_idx, data) in datas.iter().enumerate() {
            if let CudaV7HidingMmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                ..
            } = data
            {
                for (mat_idx, slot) in resident.iter().enumerate() {
                    if let Some(lde) = slot.as_ref()
                        && resident_active[mat_idx].load(Ordering::Acquire)
                    {
                        candidates.push((
                            data_idx,
                            mat_idx,
                            lde.height().saturating_mul(lde.width()),
                            committed_matrices[mat_idx].get().is_some()
                                || spilled_matrices[mat_idx].get().is_some(),
                        ));
                    }
                }
            }
        }
        candidates.sort_unstable_by_key(|&(_, _, cells, has_copy)| {
            (Reverse(has_copy), Reverse(cells))
        });
        for (data_idx, mat_idx, _, _) in candidates {
            if free_bytes >= target_free_bytes {
                break;
            }
            if let CudaV7HidingMmcsData::Hybrid {
                resident,
                resident_active,
                materialize,
                committed_matrices,
                spilled_matrices,
                ..
            } = datas[data_idx]
            {
                let lde = resident[mat_idx].as_ref().expect("hybrid LDE missing");
                if committed_matrices[mat_idx].get().is_none()
                    && spilled_matrices[mat_idx].get().is_none()
                {
                    let bytes = lde
                        .height()
                        .saturating_mul(lde.width())
                        .saturating_mul(size_of::<Goldilocks>());
                    if let Some(dir) = self.spill_dir.as_deref()
                        && !super::host_spill_headroom(self.device_id, bytes)
                    {
                        let mut pack = SpillPackWriter::create(dir);
                        let sp = lde.spill_to_pack(&mut pack);
                        pack.flush();
                        let _ = spilled_matrices[mat_idx].set(sp);
                    } else {
                        committed_matrices[mat_idx].get_or_init(|| Arc::new(materialize(lde)));
                    }
                }
                // SAFETY: eviction runs between phases; no kernel reads `lde`.
                unsafe { lde.release_values() };
                resident_active[mat_idx].store(false, Ordering::Release);
                free_bytes = super::device_memory_info(self.device_id).0;
            }
        }
        free_bytes
    }

    pub(crate) fn dimensions<M: Matrix<Goldilocks>>(
        &self,
        data: &CudaV7HidingMmcsData<M>,
    ) -> Vec<Dimensions> {
        match data {
            CudaV7HidingMmcsData::Cpu(cpu) => self
                .cpu
                .get_matrices(cpu)
                .into_iter()
                .map(Matrix::dimensions)
                .collect(),
            CudaV7HidingMmcsData::Cuda { resident, .. } => resident
                .iter()
                .map(|l| Dimensions {
                    width: l.width(),
                    height: l.height(),
                })
                .collect(),
            CudaV7HidingMmcsData::Hybrid { dimensions, .. } => dimensions.clone(),
        }
    }

    pub(crate) fn cpu_matrices<'a, M: Matrix<Goldilocks>>(
        &self,
        data: &'a CudaV7HidingMmcsData<M>,
    ) -> Vec<Option<&'a M>> {
        match data {
            CudaV7HidingMmcsData::Cpu(cpu) => {
                self.cpu.get_matrices(cpu).into_iter().map(Some).collect()
            }
            CudaV7HidingMmcsData::Cuda { resident, .. } => vec![None; resident.len()],
            CudaV7HidingMmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                ..
            } => (0..resident.len())
                .map(|i| {
                    let active =
                        resident[i].is_some() && resident_active[i].load(Ordering::Acquire);
                    if active || spilled_matrices[i].get().is_some() {
                        None
                    } else {
                        committed_matrices[i].get().map(Arc::as_ref)
                    }
                })
                .collect(),
        }
    }

    pub(crate) fn spilled_matrices<'a, M: Matrix<Goldilocks>>(
        &self,
        data: &'a CudaV7HidingMmcsData<M>,
    ) -> Vec<Option<&'a SpilledMatrix>> {
        match data {
            CudaV7HidingMmcsData::Cpu(cpu) => vec![None; self.cpu.get_matrices(cpu).len()],
            CudaV7HidingMmcsData::Cuda { resident, .. } => vec![None; resident.len()],
            CudaV7HidingMmcsData::Hybrid {
                spilled_matrices, ..
            } => spilled_matrices.iter().map(OnceLock::get).collect(),
        }
    }
}

impl Mmcs<Goldilocks> for CudaV7HidingMmcs {
    type ProverData<M> = CudaV7HidingMmcsData<M>;
    type Commitment = Commitment64;
    type Proof = V7HidingBatchProof;
    type MultiProof = V7HidingMultiProof;
    type Error = MerkleTreeError;

    fn commit<M: Matrix<Goldilocks>>(
        &self,
        inputs: Vec<M>,
    ) -> (Self::Commitment, Self::ProverData<M>) {
        self.commit_cpu_with_seed(inputs, random_seed())
    }

    fn open_batch<M: Matrix<Goldilocks>>(
        &self,
        index: usize,
        prover_data: &Self::ProverData<M>,
    ) -> BatchOpening<Goldilocks, Self> {
        match prover_data {
            CudaV7HidingMmcsData::Cpu(cpu) => {
                let (vals, proof) = self.cpu.open_batch(index, cpu).unpack();
                BatchOpening::new(vals, proof)
            }
            CudaV7HidingMmcsData::Cuda {
                resident,
                tree,
                salt_seed,
                ..
            } => {
                let heights: Vec<usize> = resident.iter().map(CudaLde::height).collect();
                let opened = mixed_lde_open_row(resident, index);
                let siblings = tree.open_siblings(index);
                let salts = open_v7_cuda_batch_salts(salt_seed, &heights, index, self.cap_height);
                BatchOpening::new(opened, V7HidingBatchProof { salts, siblings })
            }
            CudaV7HidingMmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                dimensions,
                tree,
                salt_seed,
                ..
            } => {
                let heights: Vec<usize> = dimensions.iter().map(|d| d.height).collect();
                let max_height = heights.iter().copied().max().unwrap();
                let active_ldes: Vec<&CudaLde> = resident
                    .iter()
                    .zip(resident_active)
                    .filter_map(|(r, a)| a.load(Ordering::Acquire).then_some(r.as_ref()).flatten())
                    .collect();
                let mut gpu_rows = if active_ldes.is_empty() {
                    Vec::new().into_iter()
                } else {
                    mixed_lde_open_row_at_height(active_ldes, max_height, index).into_iter()
                };
                let opened: Vec<Vec<Goldilocks>> = (0..dimensions.len())
                    .map(|i| {
                        if resident[i].is_some() && resident_active[i].load(Ordering::Acquire) {
                            gpu_rows.next().unwrap()
                        } else if let Some(sp) = spilled_matrices[i].get() {
                            let row = index
                                >> (max_height.trailing_zeros() - sp.height().trailing_zeros());
                            sp.read_row(row)
                        } else {
                            let mat = committed_matrices[i]
                                .get()
                                .expect("v7-zk hybrid host matrix missing");
                            let row = index
                                >> (max_height.trailing_zeros() - mat.height().trailing_zeros());
                            mat.row(row).unwrap().into_iter().collect()
                        }
                    })
                    .collect();
                let siblings = tree.open_siblings(index);
                let salts = open_v7_cuda_batch_salts(salt_seed, &heights, index, self.cap_height);
                BatchOpening::new(opened, V7HidingBatchProof { salts, siblings })
            }
        }
    }

    fn get_matrices<'a, M: Matrix<Goldilocks>>(
        &self,
        prover_data: &'a Self::ProverData<M>,
    ) -> Vec<&'a M> {
        match prover_data {
            CudaV7HidingMmcsData::Cpu(cpu) => self.cpu.get_matrices(cpu),
            CudaV7HidingMmcsData::Cuda {
                materialize,
                committed_matrices,
                ..
            } => committed_matrices.get_or_init(materialize).iter().collect(),
            CudaV7HidingMmcsData::Hybrid {
                resident,
                resident_active,
                materialize,
                materialize_spilled,
                committed_matrices,
                spilled_matrices,
                ..
            } => (0..committed_matrices.len())
                .map(|i| {
                    committed_matrices[i]
                        .get_or_init(|| {
                            if let Some(sp) = spilled_matrices[i].get() {
                                Arc::new(materialize_spilled(sp))
                            } else {
                                assert!(resident_active[i].load(Ordering::Acquire));
                                Arc::new(materialize(resident[i].as_ref().unwrap()))
                            }
                        })
                        .as_ref()
                })
                .collect(),
        }
    }

    fn get_matrix_heights<M: Matrix<Goldilocks>>(
        &self,
        prover_data: &Self::ProverData<M>,
    ) -> Vec<usize> {
        match prover_data {
            CudaV7HidingMmcsData::Cpu(cpu) => self.cpu.get_matrix_heights(cpu),
            CudaV7HidingMmcsData::Cuda { resident, .. } => {
                resident.iter().map(CudaLde::height).collect()
            }
            CudaV7HidingMmcsData::Hybrid { dimensions, .. } => {
                dimensions.iter().map(|d| d.height).collect()
            }
        }
    }

    fn get_max_height<M: Matrix<Goldilocks>>(&self, prover_data: &Self::ProverData<M>) -> usize {
        match prover_data {
            CudaV7HidingMmcsData::Cpu(cpu) => self.cpu.get_max_height(cpu),
            CudaV7HidingMmcsData::Cuda { resident, .. } => {
                resident.iter().map(CudaLde::height).max().unwrap_or(0)
            }
            CudaV7HidingMmcsData::Hybrid { dimensions, .. } => {
                dimensions.iter().map(|d| d.height).max().unwrap_or(0)
            }
        }
    }

    fn verify_batch(
        &self,
        commit: &Self::Commitment,
        dimensions: &[Dimensions],
        index: usize,
        batch_opening: BatchOpeningRef<'_, Goldilocks, Self>,
    ) -> Result<(), Self::Error> {
        self.cpu.verify_batch(
            commit,
            dimensions,
            index,
            BatchOpeningRef::new(batch_opening.opened_values, batch_opening.opening_proof),
        )
    }

    fn open_multi_batch<M: Matrix<Goldilocks>>(
        &self,
        indices: &[usize],
        prover_data: &Self::ProverData<M>,
    ) -> (Vec<Vec<Vec<Goldilocks>>>, Self::MultiProof) {
        match prover_data {
            CudaV7HidingMmcsData::Cpu(cpu) => self.cpu.open_multi_batch(indices, cpu),
            CudaV7HidingMmcsData::Cuda {
                resident,
                tree,
                salt_seed,
                ..
            } => {
                let heights: Vec<usize> = resident.iter().map(CudaLde::height).collect();
                let opened = if indices.is_empty() {
                    Vec::new()
                } else {
                    mixed_lde_open_rows(resident, indices)
                };
                let pruned = tree.open_pruned_siblings(indices);
                let salts = open_v7_cuda_multi_salts(salt_seed, &heights, indices, self.cap_height);
                (opened, V7HidingMultiProof { salts, pruned })
            }
            CudaV7HidingMmcsData::Hybrid {
                resident,
                resident_active,
                committed_matrices,
                spilled_matrices,
                dimensions,
                tree,
                salt_seed,
                ..
            } => {
                if indices.is_empty() {
                    return (
                        Vec::new(),
                        V7HidingMultiProof {
                            salts: Vec::new(),
                            pruned: PrunedMerklePaths {
                                sibling_hashes: Vec::new(),
                            },
                        },
                    );
                }
                let heights: Vec<usize> = dimensions.iter().map(|d| d.height).collect();
                let max_height = heights.iter().copied().max().unwrap();
                let active_ldes: Vec<&CudaLde> = resident
                    .iter()
                    .zip(resident_active)
                    .filter_map(|(r, a)| a.load(Ordering::Acquire).then_some(r.as_ref()).flatten())
                    .collect();
                let mut gpu_queries = if active_ldes.is_empty() {
                    vec![Vec::new(); indices.len()].into_iter()
                } else {
                    mixed_lde_open_rows_at_height(active_ldes, max_height, indices).into_iter()
                };
                let opened = indices
                    .iter()
                    .map(|&index| {
                        let mut gpu_rows = gpu_queries.next().unwrap().into_iter();
                        (0..dimensions.len())
                            .map(|i| {
                                if resident[i].is_some()
                                    && resident_active[i].load(Ordering::Acquire)
                                {
                                    gpu_rows.next().unwrap()
                                } else if let Some(sp) = spilled_matrices[i].get() {
                                    let row = index
                                        >> (max_height.trailing_zeros()
                                            - sp.height().trailing_zeros());
                                    sp.read_row(row)
                                } else {
                                    let mat = committed_matrices[i]
                                        .get()
                                        .expect("v7-zk hybrid host matrix missing");
                                    let row = index
                                        >> (max_height.trailing_zeros()
                                            - mat.height().trailing_zeros());
                                    mat.row(row).unwrap().into_iter().collect()
                                }
                            })
                            .collect()
                    })
                    .collect();
                let pruned = tree.open_pruned_siblings(indices);
                let salts = open_v7_cuda_multi_salts(salt_seed, &heights, indices, self.cap_height);
                (opened, V7HidingMultiProof { salts, pruned })
            }
        }
    }

    fn verify_multi_batch<R: AsRef<[Goldilocks]> + PartialEq>(
        &self,
        commit: &Self::Commitment,
        dimensions: &[Dimensions],
        indices: &[usize],
        opened_values: &[Vec<R>],
        proof: &Self::MultiProof,
    ) -> Result<(), Self::Error> {
        self.cpu
            .verify_multi_batch(commit, dimensions, indices, opened_values, proof)
    }
}

impl CapValidatingMmcs<Goldilocks> for CudaV7HidingMmcs {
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

/// Extension-field CUDA `v7-zk` hiding MMCS for FRI commit rounds.
pub type CudaV7HidingChallengeMmcs<EF> = ExtensionMmcs<Goldilocks, EF, CudaV7HidingMmcs>;

/// Device-resident salted `v7-zk` FRI commit-phase round.
#[doc(hidden)]
pub struct CudaV7HidingFriRound {
    pub(crate) codeword: CudaLde,
    pub(crate) tree: CudaV7MixedMerkleTree,
    pub(crate) arity: usize,
    pub(crate) salt_seed: [u8; 32],
}

/// Trait implemented by CUDA `v7-zk` hiding FRI commit-phase MMCS types.
#[doc(hidden)]
pub trait CudaV7HidingFriMmcs<Challenge: Send + Sync + Clone>: Mmcs<Challenge> {
    fn commit_cuda_v7_fri_hiding(
        &self,
        codeword: CudaLde,
        log_arity: usize,
    ) -> (Self::Commitment, CudaV7HidingFriRound);

    fn open_cuda_v7_fri_hiding_batch(
        &self,
        round: &CudaV7HidingFriRound,
        rows: &[usize],
    ) -> (Vec<Vec<Challenge>>, Self::MultiProof);
}

impl<Challenge> CudaV7HidingFriMmcs<Challenge>
    for ExtensionMmcs<Goldilocks, Challenge, CudaV7HidingMmcs>
where
    Challenge: ExtensionField<Goldilocks> + BasedVectorSpace<Goldilocks>,
{
    fn commit_cuda_v7_fri_hiding(
        &self,
        codeword: CudaLde,
        log_arity: usize,
    ) -> (Self::Commitment, CudaV7HidingFriRound) {
        assert_device_v7_zk_leaf_salt_bytes();
        assert_eq!(
            <Challenge as BasedVectorSpace<Goldilocks>>::DIMENSION,
            5,
            "CudaV7HidingFriMmcs requires Goldilocks^5"
        );
        let arity = 1usize << log_arity;
        let salt_seed = random_seed();
        let tree = CudaV7MixedMerkleTree::from_fri_codeword(
            &codeword,
            arity,
            Blake2bDomain::V7ZkMerkleLeaf,
            Blake2bDomain::V7ZkMerkleCompress,
            Some(&salt_seed),
        );
        let commitment = MerkleCap::new(vec![tree.root()]);
        (
            commitment,
            CudaV7HidingFriRound {
                codeword,
                tree,
                arity,
                salt_seed,
            },
        )
    }

    fn open_cuda_v7_fri_hiding_batch(
        &self,
        round: &CudaV7HidingFriRound,
        rows: &[usize],
    ) -> (Vec<Vec<Challenge>>, Self::MultiProof) {
        let codeword_rows = rows
            .iter()
            .flat_map(|&row| (0..round.arity).map(move |col| row * round.arity + col))
            .collect_vec();
        let opened = round.codeword.rows(&codeword_rows);
        let opened_rows = opened
            .chunks_exact(round.arity)
            .map(|query_rows| {
                query_rows
                    .iter()
                    .map(|row| {
                        Challenge::from_basis_coefficients_slice(row).expect("Fp^5 extension row")
                    })
                    .collect()
            })
            .collect();
        let tree_height = round.codeword.height() / round.arity;
        let pruned = round.tree.open_pruned_siblings(rows);
        let salts = open_v7_cuda_multi_salts(&round.salt_seed, &[tree_height], rows, 0);
        (opened_rows, V7HidingMultiProof { salts, pruned })
    }
}
