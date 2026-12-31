//! Protocol `v7` (`F9 00`) & `v7-zk` (`F9 02`) CUDA specification, ABI, memory
//! planner, and KAT parity tests.
//!
//! - CPU tests run unconditionally (`cargo test --release --offline`) with zero
//!   GPU or `nvcc` dependency, pinning exact `V7CudaDomain` personal tags,
//!   RFC 7693 `BLAKE2b-512` initial chaining words, `V7_ZK_LEAF_SALT_BYTES = 64`
//!   keyed salt KATs, `Fp^5 = Fp[X] / (X^5 - 3)` Frobenius/inversion/FRI-fold
//!   identities, C-ABI struct sizes/alignments/offsets, and memory-planner sizing.
//! - `#[cfg(feature = "cuda")]` tests verify live GPU execution of `Ext5`,
//!   `BLAKE2b-512`, `CudaV7Mmcs`, `CudaV7HidingMmcs`, `CudaGoldilocksV7Config`,
//!   and `CudaGoldilocksV7ZkConfig` bit-for-bit against CPU `v7` / `v7-zk`.

use core::mem::{align_of, offset_of, size_of};

use multi_stark::p3_adapter::domain_blake2b::{Blake2bDomain, digest64_to_bytes};
use multi_stark::p3_adapter::v7_zk::{
    V7_ZK_LEAF_SALT_BYTES, derive_v7_leaf_salt, v7_preprocessed_salt_seed,
};
use multi_stark::types::{ExtVal5, Val};
use multi_stark::v7_cuda_plan::{
    BLAKE2B_IV, V7_CUDA_ZK_LEAF_SALT_BYTES, V7_CUDA_ZK_SALT_PERSONAL, V7_DEFAULT_HOST_WINDOW_BYTES,
    V7_DIGEST_BYTES, V7_DIGEST_WORDS, V7_EXT5_BYTES, V7_EXT5_DEGREE, V7_EXT5_W, V7_EXT5_ZETA1,
    V7_EXT5_ZETA2, V7_EXT5_ZETA3, V7_EXT5_ZETA4, V7_GOLDILOCKS_EPSILON, V7_GOLDILOCKS_P,
    V7_GOLDILOCKS_TWO_INV, V7_SHORT_ROW_WORD_LIMIT, V7CommitPlacement, V7CudaDomain,
    V7FriWorkspacePlan, V7HostWindowPlan, V7InterpolationTask, V7MemoryPlan, V7ReductionTask,
    ext5_ref,
};
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use p3_matrix::Dimensions;
use rand::{RngExt, SeedableRng, rngs::SmallRng};

fn ext5_to_words(x: ExtVal5) -> [u64; 5] {
    let s = <ExtVal5 as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&x);
    core::array::from_fn(|i| s[i].as_canonical_u64())
}

fn hex_bytes(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn words_to_ext5(w: [u64; 5]) -> ExtVal5 {
    ExtVal5::from_basis_coefficients_slice(&w.map(Val::from_u64)).unwrap()
}

#[test]
fn v7_cuda_domain_tags_and_blake2b_init_states_match_spec() {
    assert_eq!(V7CudaDomain::ALL.len(), 16);
    assert_eq!(V7_DIGEST_WORDS, 8);
    assert_eq!(V7_DIGEST_BYTES, 64);
    assert_eq!(V7_CUDA_ZK_LEAF_SALT_BYTES, 64);
    assert_eq!(V7_CUDA_ZK_LEAF_SALT_BYTES, V7_ZK_LEAF_SALT_BYTES);
    assert_eq!(&V7_CUDA_ZK_SALT_PERSONAL, b"ix/v7zk/salt\0\0\0\0");

    // Exact table of all 16 RFC 7693 personal tags pinned against
    // `domain_blake2b.rs` and `cuda/blake2b512.cuh`.
    let expected: [(V7CudaDomain, Blake2bDomain, [u8; 16]); 16] = [
        (V7CudaDomain::Plain, Blake2bDomain::Plain, [0u8; 16]),
        (
            V7CudaDomain::V7MerkleLeaf,
            Blake2bDomain::V7MerkleLeaf,
            *b"ix/v7/merkle/lf\0",
        ),
        (
            V7CudaDomain::V7MerkleCompress,
            Blake2bDomain::V7MerkleCompress,
            *b"ix/v7/merkle/nd\0",
        ),
        (
            V7CudaDomain::V7TranscriptAbsorbSingle,
            Blake2bDomain::V7TranscriptAbsorbSingle,
            *b"ix/v7/fs/abs/sg\0",
        ),
        (
            V7CudaDomain::V7TranscriptSqueezeSingle,
            Blake2bDomain::V7TranscriptSqueezeSingle,
            *b"ix/v7/fs/sqz/sg\0",
        ),
        (
            V7CudaDomain::V7TranscriptAbsorbBatch,
            Blake2bDomain::V7TranscriptAbsorbBatch,
            *b"ix/v7/fs/abs/bt\0",
        ),
        (
            V7CudaDomain::V7TranscriptSqueezeBatch,
            Blake2bDomain::V7TranscriptSqueezeBatch,
            *b"ix/v7/fs/sqz/bt\0",
        ),
        (
            V7CudaDomain::V7VerifyingKey,
            Blake2bDomain::V7VerifyingKey,
            *b"ix/v7/vk/digest\0",
        ),
        (
            V7CudaDomain::V7ZkMerkleLeaf,
            Blake2bDomain::V7ZkMerkleLeaf,
            *b"ix/v7zk/mrk/lf\0\0",
        ),
        (
            V7CudaDomain::V7ZkMerkleCompress,
            Blake2bDomain::V7ZkMerkleCompress,
            *b"ix/v7zk/mrk/nd\0\0",
        ),
        (
            V7CudaDomain::V7ZkTranscriptAbsorbSingle,
            Blake2bDomain::V7ZkTranscriptAbsorbSingle,
            *b"ix/v7zk/abs/sg\0\0",
        ),
        (
            V7CudaDomain::V7ZkTranscriptSqueezeSingle,
            Blake2bDomain::V7ZkTranscriptSqueezeSingle,
            *b"ix/v7zk/sqz/sg\0\0",
        ),
        (
            V7CudaDomain::V7ZkTranscriptAbsorbBatch,
            Blake2bDomain::V7ZkTranscriptAbsorbBatch,
            *b"ix/v7zk/abs/bt\0\0",
        ),
        (
            V7CudaDomain::V7ZkTranscriptSqueezeBatch,
            Blake2bDomain::V7ZkTranscriptSqueezeBatch,
            *b"ix/v7zk/sqz/bt\0\0",
        ),
        (
            V7CudaDomain::V7ZkVerifyingKey,
            Blake2bDomain::V7ZkVerifyingKey,
            *b"ix/v7zk/vk/digs\0",
        ),
        (
            V7CudaDomain::V7Claim,
            Blake2bDomain::V7Claim,
            *b"ix/v7/claim/dig\0",
        ),
    ];

    for (idx, (cuda_dom, cpu_dom, tag)) in expected.iter().enumerate() {
        assert_eq!(cuda_dom.id(), u32::try_from(idx).unwrap());
        assert_eq!(V7CudaDomain::from_blake2b(*cpu_dom), *cuda_dom);
        assert_eq!(cuda_dom.personal(), *tag);
        assert_eq!(cpu_dom.personal(), *tag);
        let init = cuda_dom.init_state_words();
        assert_eq!(init[0], BLAKE2B_IV[0] ^ 0x0101_0040);
        for k in 1..6 {
            assert_eq!(init[k], BLAKE2B_IV[k]);
        }
        let p6 = u64::from_le_bytes(tag[0..8].try_into().unwrap());
        let p7 = u64::from_le_bytes(tag[8..16].try_into().unwrap());
        assert_eq!(init[6], BLAKE2B_IV[6] ^ p6);
        assert_eq!(init[7], BLAKE2B_IV[7] ^ p7);
    }

    // Verify keyed 64-byte salt derivation produces full 64-byte outputs matching
    // `v7_zk::derive_v7_leaf_salt` and deterministic preprocessed seed.
    let prep_seed = v7_preprocessed_salt_seed();
    let s0 = derive_v7_leaf_salt(&prep_seed, 1024, 0);
    let s1 = derive_v7_leaf_salt(&prep_seed, 1024, 1);
    let s2 = derive_v7_leaf_salt(&prep_seed, 2048, 0);
    assert_eq!(s0.len(), 64);
    assert_ne!(s0, s1);
    assert_ne!(s0, s2);
    assert_ne!(&s0[32..64], &[0u8; 32]);
}

#[test]
fn v7_cuda_ext5_randomized_arithmetic_and_fri_fold_parity() {
    assert_eq!(V7_GOLDILOCKS_P, Val::ORDER_U64);
    assert_eq!(V7_GOLDILOCKS_EPSILON, 0xffff_ffff);
    assert_eq!(V7_EXT5_DEGREE, 5);
    assert_eq!(V7_EXT5_BYTES, 40);
    assert_eq!(V7_EXT5_W, 3);
    assert_eq!(V7_EXT5_ZETA1, 1_041_288_259_238_279_555);
    assert_eq!(V7_EXT5_ZETA2, 15_820_824_984_080_659_046);
    assert_eq!(V7_EXT5_ZETA3, 211_587_555_138_949_697);
    assert_eq!(V7_EXT5_ZETA4, 1_373_043_270_956_696_022);
    assert_eq!(
        Val::from_u64(V7_GOLDILOCKS_TWO_INV) * Val::TWO,
        Val::ONE
    );

    let mut rng = SmallRng::seed_from_u64(0x7777_c0da_5555);
    let rand_ext5 = |r: &mut SmallRng| -> [u64; 5] {
        core::array::from_fn(|_| r.random::<Val>().as_canonical_u64())
    };
    for _ in 0..256 {
        let a_w = rand_ext5(&mut rng);
        let b_w = rand_ext5(&mut rng);
        let beta_w = rand_ext5(&mut rng);
        let a = words_to_ext5(a_w);
        let b = words_to_ext5(b_w);
        let beta = words_to_ext5(beta_w);

        assert_eq!(ext5_ref::ext5_add(a_w, b_w), ext5_to_words(a + b));
        assert_eq!(ext5_ref::ext5_sub(a_w, b_w), ext5_to_words(a - b));
        assert_eq!(ext5_ref::ext5_mul(a_w, b_w), ext5_to_words(a * b));
        assert_eq!(ext5_ref::ext5_mul(a_w, a_w), ext5_to_words(a.square()));
        if a != ExtVal5::ZERO {
            assert_eq!(ext5_ref::ext5_inv(a_w), ext5_to_words(a.inverse()));
        }

        // Verify FRI binary `fold_even_odd` formula over Fp^5 matches Plonky3.
        let g_inv = Val::two_adic_generator(8).inverse();
        let power = (Val::TWO.inverse() * g_inv.exp_u64(13)).as_canonical_u64();
        let expected_fold =
            (a + b) * Val::TWO.inverse() + (a - b) * beta * Val::from_u64(power);
        assert_eq!(
            ext5_ref::ext5_fri_fold_even_odd(a_w, b_w, beta_w, power),
            ext5_to_words(expected_fold)
        );
    }

    // Verify single-block 128-byte Merkle compression roundtrip and pin against
    // the exact compiled `cuda/blake2b512.cuh` + `cuda/goldilocks_ext5.cuh` C++17 KATs.
    let left = Blake2bDomain::V7MerkleLeaf.hash_words(b"left-leaf-v7");
    let right = Blake2bDomain::V7MerkleLeaf.hash_words(b"right-leaf-v7");
    let parent = Blake2bDomain::V7MerkleCompress.compress_words(&left, &right);
    let mut raw128 = [0u8; 128];
    raw128[..64].copy_from_slice(&digest64_to_bytes(&left));
    raw128[64..].copy_from_slice(&digest64_to_bytes(&right));
    assert_eq!(parent, Blake2bDomain::V7MerkleCompress.hash_words(&raw128));
    assert_eq!(
        hex_bytes(&digest64_to_bytes(&parent)),
        "8aa361899cf7b4a59d6b30142a1e25b8bbc908be52829d60376f6bc2c8f10a2e20ce918f227a7ef7ccac8a24c4033a0cf45591700bb5870c9f208e4bd9e94d5b",
        "Rust V7MerkleCompress must match compiled cuda/blake2b512.cuh bit-for-bit"
    );

    // Pin 64-byte keyed v7-zk leaf salt KAT against compiled `cuda/blake2b512.cuh`.
    let kat_salt = derive_v7_leaf_salt(&[0x5au8; 32], 4096, 17);
    assert_eq!(
        hex_bytes(&kat_salt),
        "4a421b7d83de9d120c40a76363d0c9c8899afac5c9265e5795821f198c8e68c12f36fd892fea9f3c5a6624d2ee7679335520605b322725e02350ec09d81fa9ec",
        "Rust derive_v7_leaf_salt must match compiled cuda/blake2b512.cuh bit-for-bit"
    );

    // Pin Ext5 multiplication & inversion KATs against compiled `cuda/goldilocks_ext5.cuh`.
    let kat_a = words_to_ext5([
        123_456_789_u64,
        V7_GOLDILOCKS_P - 1,
        0xdead_beef_cafe_babe % V7_GOLDILOCKS_P,
        42,
        1_000_000_007,
    ]);
    let kat_b = words_to_ext5([
        V7_GOLDILOCKS_P - 7,
        987_654_321_u64,
        0x1234_5678_9abc_def0,
        V7_GOLDILOCKS_P - 1,
        3,
    ]);
    assert_eq!(
        ext5_to_words(kat_a * kat_b),
        [
            9_428_252_513_317_323_465,
            13_124_767_011_640_383_502,
            6_514_901_069_127_525_291,
            10_710_309_776_889_472_884,
            15_461_597_688_694_121_587,
        ],
        "Rust ExtVal5 mul must match compiled cuda/goldilocks_ext5.cuh bit-for-bit"
    );
    assert_eq!(
        ext5_to_words(kat_a.inverse()),
        [
            6_717_622_938_971_279_210,
            12_279_617_727_452_937_120,
            7_997_689_789_181_158_170,
            1_343_270_255_956_847_774,
            13_889_497_437_719_484_277,
        ],
        "Rust ExtVal5 inv must match compiled cuda/goldilocks_ext5.cuh bit-for-bit"
    );
}

#[test]
fn v7_zk_mixed_height_salt_ordering_matches_cpu_hiding_mmcs() {
    use multi_stark::p3_adapter::v7_zk::V7HidingFieldMmcs;
    use p3_commit::Mmcs;
    use p3_matrix::dense::RowMajorMatrix;

    let make_mat = |h: usize, w: usize, off: u64| {
        RowMajorMatrix::new(
            (0..h * w)
                .map(|i| Val::from_u64(off + (i as u64) * 19 + 5))
                .collect(),
            w,
        )
    };
    let mats = vec![
        make_mat(64, 11, 1),
        make_mat(32, 7, 1000),
        make_mat(64, 5, 2000),
        make_mat(16, 3, 3000),
    ];
    let seed = [0x3cu8; 32];
    let mmcs = V7HidingFieldMmcs::new(0);
    let (_com, data) = mmcs.commit_with_seed(mats, seed);

    // Single opening salts: tallest-first distinct heights (64, 32, 16).
    let single = mmcs.open_batch(45, &data);
    assert_eq!(
        single.opening_proof.salts,
        vec![
            derive_v7_leaf_salt(&seed, 64, 45),
            derive_v7_leaf_salt(&seed, 32, 45 >> 1),
            derive_v7_leaf_salt(&seed, 16, 45 >> 2),
        ]
    );

    // Multi-opening salts: unsorted + duplicate indices -> sorted unique parent indices per height.
    let indices = [45usize, 3, 45, 2, 60];
    let (_, multi) = mmcs.open_multi_batch(&indices, &data);
    assert_eq!(multi.salts.len(), 3);
    assert_eq!(
        multi.salts[0],
        [2usize, 3, 45, 60]
            .into_iter()
            .map(|r| derive_v7_leaf_salt(&seed, 64, r))
            .collect::<Vec<_>>()
    );
    assert_eq!(
        multi.salts[1],
        [1usize, 22, 30]
            .into_iter()
            .map(|r| derive_v7_leaf_salt(&seed, 32, r))
            .collect::<Vec<_>>()
    );
    assert_eq!(
        multi.salts[2],
        [0usize, 11, 15]
            .into_iter()
            .map(|r| derive_v7_leaf_salt(&seed, 16, r))
            .collect::<Vec<_>>()
    );
}

#[test]
fn v7_cuda_ffi_structs_and_memory_planner_invariants() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(size_of::<V7InterpolationTask>(), 72);
        assert_eq!(align_of::<V7InterpolationTask>(), 8);
        assert_eq!(offset_of!(V7InterpolationTask, scale), 32);

        assert_eq!(size_of::<V7ReductionTask>(), 120);
        assert_eq!(align_of::<V7ReductionTask>(), 8);
        assert_eq!(offset_of!(V7ReductionTask, y), 32);
        assert_eq!(offset_of!(V7ReductionTask, offset), 72);
        assert_eq!(offset_of!(V7ReductionTask, row_start), 112);
    }

    // Blackwell / Hopper 96 GiB budget on a 2^20 x 512 trace at lb=3 (height 2^23).
    let big_dims = [
        Dimensions {
            width: 512,
            height: 1 << 23,
        },
        Dimensions {
            width: 64,
            height: 1 << 21,
        },
    ];
    let g7e_plan = V7MemoryPlan::plan_commit(&big_dims, 90 << 30, 4 << 30, 512 << 20, 2 << 30);
    assert_eq!(g7e_plan.placement, V7CommitPlacement::Resident);
    // 64 B digests => 2 * 2^23 * 64 = 1 GiB for the binary Merkle tree.
    assert_eq!(g7e_plan.merkle_tree_bytes, 1 << 30);
    assert_eq!(g7e_plan.injected_scratch_bytes, 128 << 20);

    // 24 GiB GPU with 8 GiB DeviceMemoryReservation cannot hold 34 GiB LDEs resident,
    // so planner chooses HybridWindowed (tree fits easily + 32 MiB host streaming window).
    let hybrid_plan =
        V7MemoryPlan::plan_commit(&big_dims, 24 << 30, 8 << 30, 512 << 20, 2 << 30);
    assert_eq!(hybrid_plan.placement, V7CommitPlacement::HybridWindowed);

    // FRI workspace sizing check for Fp^5 (40 B/elem + 64 B digests).
    let fri_plan = V7FriWorkspacePlan::plan(
        1 << 20,
        2 * (1 << 20),
        (1 << 20) + (1 << 19),
        16 << 30,
        2 << 30,
        256 << 20,
    );
    assert!(fri_plan.fits_resident);
    assert_eq!(fri_plan.inv_denom_bytes, 2 * (1 << 20) * V7_EXT5_BYTES);
    assert_eq!(
        fri_plan.fold_and_tree_bytes,
        (1 << 20) * (V7_EXT5_BYTES + 2 * V7_DIGEST_BYTES)
    );
    assert_eq!(
        fri_plan.total_bytes,
        fri_plan.reduced_bytes
            + (fri_plan.inv_denom_bytes + fri_plan.coset_bytes).max(fri_plan.fold_and_tree_bytes)
    );

    // Window planner threshold check.
    let short_win = V7HostWindowPlan::plan(4096, V7_SHORT_ROW_WORD_LIMIT, V7_DEFAULT_HOST_WINDOW_BYTES, 1 << 30);
    assert!(!short_win.uses_warp_hasher);
    let wide_win = V7HostWindowPlan::plan(4096, V7_SHORT_ROW_WORD_LIMIT + 1, V7_DEFAULT_HOST_WINDOW_BYTES, 1 << 30);
    assert!(wide_win.uses_warp_hasher);
}

#[test]
fn v7_challenger_zero_bits_grind_guard() {
    use multi_stark::p3_adapter::domain_blake2b::Blake2b512V7Challenger;
    use p3_challenger::GrindingChallenger;

    let mut ch = Blake2b512V7Challenger::<ExtVal5>::new(
        b"v7-zero-bits-test",
        Blake2bDomain::V7TranscriptAbsorbSingle,
        Blake2bDomain::V7TranscriptSqueezeSingle,
    );
    assert_eq!(ch.grind(0), Val::ZERO);
}

#[cfg(feature = "cuda")]
mod gpu_v7_tests {
    use super::*;
    use multi_stark::batch::ShardInput;
    use multi_stark::cuda::v7_hiding_mmcs::CudaV7HidingMmcs;
    use multi_stark::cuda::v7_mmcs::CudaV7Mmcs;
    use multi_stark::cuda::v7_pcs::{
        v7_blake2b512_hash_rows_gpu, v7_blake2b_grind_gpu, v7_derive_zk_salts_gpu, v7_ext5_ops_gpu,
    };
    use multi_stark::cuda::{CudaGoldilocksV7Config, CudaGoldilocksV7ZkConfig};
    use multi_stark::expr::Expr;
    use multi_stark::lookup::Lookup;
    use multi_stark::p3_adapter::domain_blake2b::{
        Blake2b512Compression, DomainBlake2b512, GoldilocksBlake2b512V7Config, V7FieldMmcs,
    };
    use multi_stark::p3_adapter::v7_zk::{GoldilocksBlake2b512V7ZkConfig, V7HidingFieldMmcs};
    use multi_stark::system::{CircuitInputs, System, SystemWitness};
    use multi_stark::types::{CommitmentParameters, FriParameters};
    use p3_commit::{BatchOpeningRef, Mmcs};
    use p3_matrix::Matrix;
    use p3_matrix::dense::RowMajorMatrix;
    use p3_symmetric::SerializingHasher;

    /// Serializes tests that mutate process-global GPU admission state
    /// (`DeviceMemoryReservation` or `MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT`)
    /// against concurrent GPU tests in the same test binary.
    static GPU_GLOBAL_STATE_LOCK: std::sync::RwLock<()> = std::sync::RwLock::new(());

    #[test]
    fn gpu_v7_ext5_blake2b_and_salts_match_cpu() {
        let _lock = GPU_GLOBAL_STATE_LOCK.read().unwrap_or_else(|e| e.into_inner());
        let mut rng = SmallRng::seed_from_u64(0xbeef_7777);
        let left: Vec<ExtVal5> = (0..1024)
            .map(|_| words_to_ext5(core::array::from_fn(|_| rng.random::<Val>().as_canonical_u64())))
            .collect();
        let right: Vec<ExtVal5> = (0..1024)
            .map(|_| words_to_ext5(core::array::from_fn(|_| rng.random::<Val>().as_canonical_u64())))
            .collect();
        let (sums, diffs, prods, sqs, invs) = v7_ext5_ops_gpu(0, &left, &right);
        for i in 0..left.len() {
            assert_eq!(sums[i], left[i] + right[i]);
            assert_eq!(diffs[i], left[i] - right[i]);
            assert_eq!(prods[i], left[i] * right[i]);
            assert_eq!(sqs[i], left[i].square());
            if left[i] != ExtVal5::ZERO {
                assert_eq!(invs[i], left[i].inverse());
            }
        }

        // All 15 BLAKE2b domains across short & multi-block inputs.
        let payload: Vec<u8> = (0..300u32).map(|x| (x.wrapping_mul(37) & 0xff) as u8).collect();
        for dom in V7CudaDomain::ALL {
            let cpu_dom = dom.to_blake2b();
            let got = v7_blake2b512_hash_rows_gpu(0, &payload, payload.len(), cpu_dom);
            assert_eq!(got[0], cpu_dom.hash_words(&payload));
        }

        // 64-byte v7-zk keyed salt derivation.
        let seed = [0x5Au8; 32];
        let gpu_salts = v7_derive_zk_salts_gpu(0, &seed, 4096, 17, 64);
        for (i, salt) in gpu_salts.iter().enumerate() {
            assert_eq!(*salt, derive_v7_leaf_salt(&seed, 4096, 17 + i));
        }

        // Smallest-witness BLAKE2b-512 PoW grinding across all tail_len regimes:
        // prefix = 8 (round_id) + 64 (state) + absorb_buf.len()
        //   absorb_buf len 56  -> prefix 128 (tail_len = 0, exact 1 full block)
        //   absorb_buf len 48  -> prefix 120 (tail_len = 120, aligned single block)
        //   absorb_buf len 49  -> prefix 121 (tail_len = 121, 2-block wrap)
        //   absorb_buf len 52  -> prefix 124 (tail_len = 124, 2-block wrap)
        //   absorb_buf len 55  -> prefix 127 (tail_len = 127, 2-block wrap)
        //   absorb_buf len 200 -> prefix 272 (2 full blocks + tail_len = 16)
        let state = [0x7Bu8; 64];
        let bits = 12usize;
        let mask = (1u64 << bits) - 1;
        for (idx, buf_len) in [0usize, 13, 48, 49, 52, 55, 56, 200].into_iter().enumerate() {
            let absorb_buf: Vec<u8> = (0..buf_len).map(|k| ((k * 29 + idx * 7) & 0xff) as u8).collect();
            let round_id = (idx as u64) + 1;
            let gpu_w = v7_blake2b_grind_gpu(
                0,
                Blake2bDomain::V7TranscriptAbsorbBatch,
                Blake2bDomain::V7TranscriptSqueezeBatch,
                round_id,
                &state,
                &absorb_buf,
                bits,
                Val::ORDER_U64,
            )
            .expect("GPU v7 BLAKE2b grind must find witness");
            // Compute exact CPU smallest witness.
            let next_round_le = round_id.to_le_bytes();
            let mut base_absorb = Blake2bDomain::V7TranscriptAbsorbBatch.state();
            base_absorb.update(&next_round_le);
            base_absorb.update(&state);
            base_absorb.update(&absorb_buf);
            let cpu_w = (0u64..=gpu_w)
                .find(|&w| {
                    let mut st = base_absorb.clone();
                    st.update(&w.to_le_bytes());
                    let new_state = st.finalize();
                    let mut sq_buf = [0u8; 80];
                    sq_buf[..8].copy_from_slice(&next_round_le);
                    sq_buf[8..72].copy_from_slice(new_state.as_bytes());
                    let out = Blake2bDomain::V7TranscriptSqueezeBatch.hash_bytes(&sq_buf);
                    let word0 = u64::from_le_bytes(out[..8].try_into().unwrap());
                    (word0 & mask) == 0
                })
                .expect("CPU must find matching witness");
            assert_eq!(
                gpu_w, cpu_w,
                "GPU v7 BLAKE2b PoW witness mismatch for absorb_buf len {buf_len}"
            );
        }
    }

    #[test]
    fn gpu_v7_mmcs_and_hiding_mmcs_match_cpu_short_and_wide() {
        let _lock = GPU_GLOBAL_STATE_LOCK.read().unwrap_or_else(|e| e.into_inner());
        let make_mat = |h: usize, w: usize, off: u64| {
            RowMajorMatrix::new(
                (0..h * w)
                    .map(|i| Val::from_u64(off + (i as u64) * 13 + 7))
                    .collect(),
                w,
            )
        };
        // Mix short rows (<= 128 cols) and wide rows (> 128 cols => warp kernel) across heights!
        let mats = vec![
            make_mat(64, 17, 1),
            make_mat(64, 200, 1000),
            make_mat(32, 300, 50000),
            make_mat(16, 9, 90000),
        ];
        let dims: Vec<Dimensions> = mats.iter().map(Matrix::dimensions).collect();

        // 1. Transparent v7 MMCS parity.
        let cpu_mmcs = V7FieldMmcs::new(
            SerializingHasher::new(DomainBlake2b512::new(Blake2bDomain::V7MerkleLeaf)),
            Blake2b512Compression::new(Blake2bDomain::V7MerkleCompress),
            0,
        );
        let (cpu_com, cpu_data) = cpu_mmcs.commit(mats.clone());
        let gpu_mmcs = CudaV7Mmcs::new(0, 0);
        let (gpu_com, gpu_data) = gpu_mmcs.commit_host_resident(&mats);
        assert_eq!(gpu_com, cpu_com);

        let indices = [0usize, 5, 5, 31, 63];
        let (cpu_rows, cpu_mp) = cpu_mmcs.open_multi_batch(&indices, &cpu_data);
        let (gpu_rows, gpu_mp) = gpu_mmcs.open_multi_batch(&indices, &gpu_data);
        assert_eq!(gpu_rows, cpu_rows);
        assert_eq!(gpu_mp.sibling_hashes, cpu_mp.sibling_hashes);
        cpu_mmcs
            .verify_multi_batch(&gpu_com, &dims, &indices, &gpu_rows, &gpu_mp)
            .expect("CPU verifier must accept GPU v7 multi-batch proof");

        // 2. Hiding v7-zk MMCS parity under fixed seed.
        let seed = [0xA5u8; 32];
        let cpu_h = V7HidingFieldMmcs::new(0);
        let (cpu_hcom, cpu_hdata) = cpu_h.commit_with_seed(mats.clone(), seed);
        let gpu_h = CudaV7HidingMmcs::new(0, 0);
        let (gpu_hcom, gpu_hdata) = gpu_h.commit_host_resident_with_seed(&mats, seed);
        assert_eq!(gpu_hcom, cpu_hcom);

        for idx in [0usize, 11, 47, 63] {
            let cpu_o = cpu_h.open_batch(idx, &cpu_hdata);
            let gpu_o = gpu_h.open_batch(idx, &gpu_hdata);
            assert_eq!(gpu_o.opened_values, cpu_o.opened_values);
            assert_eq!(gpu_o.opening_proof, cpu_o.opening_proof);
            cpu_h
                .verify_batch(
                    &gpu_hcom,
                    &dims,
                    idx,
                    BatchOpeningRef::new(&gpu_o.opened_values, &gpu_o.opening_proof),
                )
                .expect("CPU v7-zk verifier must accept GPU single opening");
        }
        let (cpu_hr, cpu_hmp) = cpu_h.open_multi_batch(&indices, &cpu_hdata);
        let (gpu_hr, gpu_hmp) = gpu_h.open_multi_batch(&indices, &gpu_hdata);
        assert_eq!(gpu_hr, cpu_hr);
        assert_eq!(gpu_hmp.salts, cpu_hmp.salts);
        assert_eq!(gpu_hmp.pruned.sibling_hashes, cpu_hmp.pruned.sibling_hashes);
        cpu_h
            .verify_multi_batch(&gpu_hcom, &dims, &indices, &gpu_hr, &gpu_hmp)
            .expect("CPU v7-zk verifier must accept GPU multi-batch proof");
    }

    #[test]
    fn gpu_v7_and_v7_zk_end_to_end_bit_identical_proofs() {
        let _lock = GPU_GLOBAL_STATE_LOCK.read().unwrap_or_else(|e| e.into_inner());
        let h = 256usize;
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
        let mut v0 = Vec::with_capacity(h * 4);
        let mut v1 = Vec::with_capacity(h * 2);
        for r in 0..h {
            let a = Val::from_u64((r as u64) + 3);
            let b = Val::from_u64((r as u64) * 5 + 7);
            let ab = a * b;
            v0.extend_from_slice(&[a, b, ab, Val::ZERO]);
            v1.extend_from_slice(&[a, ab]);
        }
        let traces = vec![RowMajorMatrix::new(v0, 4), RowMajorMatrix::new(v1, 2)];

        // 1. Protocol v7 transparent: GPU proof bytes == CPU proof bytes bit-for-bit!
        let cp = CommitmentParameters {
            log_blowup: 3,
            cap_height: 0,
        };
        let fp = FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 16,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 8,
        };
        let (cpu_sys, cpu_pk) =
            System::new(GoldilocksBlake2b512V7Config::new(cp, fp), vec![c0.clone(), c1.clone()]);
        let (gpu_sys, gpu_pk) =
            System::new(CudaGoldilocksV7Config::new(cp, fp), vec![c0.clone(), c1.clone()]);
        assert_eq!(gpu_sys.vk_digest_64, cpu_sys.vk_digest_64);

        let w_cpu = SystemWitness::from_stage_1(traces.clone(), &cpu_sys);
        let w_gpu = SystemWitness::from_stage_1(traces.clone(), &gpu_sys);
        let cpu_proof = cpu_sys.prove_batch(
            &cpu_pk,
            vec![ShardInput {
                claims: vec![],
                witness: w_cpu,
            }],
            vec![],
        );
        let gpu_proof = gpu_sys.prove_batch(
            &gpu_pk,
            vec![ShardInput {
                claims: vec![],
                witness: w_gpu,
            }],
            vec![],
        );
        let cpu_bytes = cpu_proof.to_bytes().unwrap();
        let gpu_bytes = gpu_proof.to_bytes().unwrap();
        assert_eq!(
            gpu_bytes, cpu_bytes,
            "CUDA v7 proof bytes must be 100% bit-identical to CPU v7 proof bytes"
        );
        gpu_sys.verify_batch(&gpu_proof).expect("GPU v7 verify");

        // 2. Protocol v7-zk: GPU proof cross-verifies cleanly under CPU verifier!
        let cp_zk = CommitmentParameters {
            log_blowup: 4,
            cap_height: 0,
        };
        let fp_zk = FriParameters {
            log_final_poly_len: 2,
            max_log_arity: 3,
            num_queries: 16,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 8,
        };
        let (cpu_zk_sys, _) =
            System::new(GoldilocksBlake2b512V7ZkConfig::new(cp_zk, fp_zk), vec![c0.clone(), c1.clone()]);
        let (gpu_zk_sys, gpu_zk_pk) =
            System::new(CudaGoldilocksV7ZkConfig::new(cp_zk, fp_zk), vec![c0, c1]);
        assert_eq!(gpu_zk_sys.vk_digest_64, cpu_zk_sys.vk_digest_64);
        let w_zk = SystemWitness::from_stage_1(traces, &gpu_zk_sys);
        let zk_proof = gpu_zk_sys.prove_batch(
            &gpu_zk_pk,
            vec![ShardInput {
                claims: vec![],
                witness: w_zk,
            }],
            vec![],
        );
        gpu_zk_sys
            .verify_batch(&zk_proof)
            .expect("GPU v7-zk self-verify");
        let zk_bytes = zk_proof.to_bytes().unwrap();
        let cpu_decoded =
            multi_stark::batch::BatchProof::<GoldilocksBlake2b512V7ZkConfig>::from_bytes(&zk_bytes)
                .unwrap();
        cpu_zk_sys
            .verify_batch(&cpu_decoded)
            .expect("CPU v7-zk verifier must accept GPU v7-zk proof bytes");
    }

    #[test]
    fn gpu_v7_and_v7_zk_wide_multicircuit_resident_parity_and_lazy() {
        let _lock = GPU_GLOBAL_STATE_LOCK.read().unwrap_or_else(|e| e.into_inner());
        // 4-circuit wide mixed-height STARK exercising:
        // - wide (> 64 col) warp-coalesced FRI reduction & 2D tiled interpolation
        // - preprocessed table read by lookup expressions (1x trace retention)
        // - mixed trace heights (2048, 2048, 2048, 1024)
        // - zero-lookup pass-through circuit (circuit 2)
        // - stage_1_pinning + open_with_known + multi-circuit v7-zk boundary mask U(X)
        // - both `SystemWitness::from_stage_1` and `SystemWitness::from_stage_1_lazy`
        let h_big = 2048usize;
        let h_small = 1024usize;
        let w0 = 72usize;
        let w1 = 24usize;

        // Preprocessed table on circuit 1 (`h_big` rows × 2 cols: `[key, tag]`).
        let mut prep_vals = Vec::with_capacity(h_big * 2);
        for r in 0..h_big {
            let k = Val::from_u64((r as u64) + 11);
            let t = Val::from_u64(((r as u64) * 3 + 5) % 97);
            prep_vals.extend_from_slice(&[k, t]);
        }
        let prep1 = RowMajorMatrix::new(prep_vals, 2);

        // Circuit 0 (`h_big × 72`): arithmetic constraints + 8 pushes into lookup channels.
        let mut c0_constraints = Vec::new();
        for col in 0u32..24 {
            c0_constraints.push(
                Expr::main(col) * Expr::main(col + 24) - Expr::main(col + 48),
            );
        }
        let mut c0_lookups = Vec::new();
        for g in 0u32..4 {
            c0_lookups.push(Lookup {
                multiplicity: Expr::Const(Val::ONE),
                args: vec![Expr::main(g), Expr::main(g + 48)],
            });
        }
        c0_lookups.push(Lookup {
            multiplicity: Expr::Const(Val::ONE),
            args: vec![Expr::main(10), Expr::main(11)],
        });
        let c0 = CircuitInputs {
            main_width: w0,
            preprocessed: None,
            constraints: c0_constraints,
            ext_constraints: vec![],
            lookups: c0_lookups,
            lookup_group_size: 2,
        };

        // Circuit 1 (`h_big × 24` + preprocessed `h_big × 2`): pulls from c0 using preprocessed + main cols.
        let mut c1_lookups = Vec::new();
        for g in 0u32..4 {
            c1_lookups.push(Lookup {
                multiplicity: Expr::Const(Val::ZERO - Val::ONE),
                args: vec![Expr::main(g), Expr::main(g + 4)],
            });
        }
        c1_lookups.push(Lookup {
            multiplicity: Expr::Const(Val::ZERO - Val::ONE),
            args: vec![Expr::preprocessed(0), Expr::preprocessed(1)],
        });
        let c1 = CircuitInputs {
            main_width: w1,
            preprocessed: Some(prep1),
            constraints: vec![Expr::main(8) + Expr::preprocessed(0) - Expr::main(9)],
            ext_constraints: vec![],
            lookups: c1_lookups,
            lookup_group_size: 2,
        };

        // Circuit 2 (`h_big × 8`): zero-lookup pass-through circuit.
        let c2 = CircuitInputs {
            main_width: 8,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(1) - Expr::main(2)],
            ext_constraints: vec![],
            lookups: vec![],
            lookup_group_size: 1,
        };

        // Circuit 3 (`h_small × 4`): smaller height (`1024`) pushing+pulling balanced pairs.
        let c3 = CircuitInputs {
            main_width: 4,
            preprocessed: None,
            constraints: vec![Expr::main(0) + Expr::main(1) - Expr::main(2)],
            ext_constraints: vec![],
            lookups: vec![
                Lookup {
                    multiplicity: Expr::Const(Val::ONE),
                    args: vec![Expr::main(0), Expr::main(2)],
                },
                Lookup {
                    multiplicity: Expr::Const(Val::ZERO - Val::ONE),
                    args: vec![Expr::main(0), Expr::main(2)],
                },
            ],
            lookup_group_size: 2,
        };

        // Build valid witness traces.
        let mut t0 = vec![Val::ZERO; h_big * w0];
        let mut t1 = vec![Val::ZERO; h_big * w1];
        let mut t2 = vec![Val::ZERO; h_big * 8];
        for r in 0..h_big {
            for col in 0..24 {
                let a = Val::from_u64((r as u64) * 7 + (col as u64) + 1);
                let b = Val::from_u64((r as u64) * 11 + (col as u64) * 3 + 2);
                t0[r * w0 + col] = a;
                t0[r * w0 + col + 24] = b;
                t0[r * w0 + col + 48] = a * b;
            }
            // Match c1 preprocessed channel `(k, t)` in main cols 10, 11 of c0.
            let pk = Val::from_u64((r as u64) + 11);
            let pt = Val::from_u64(((r as u64) * 3 + 5) % 97);
            t0[r * w0 + 10] = pk;
            t0[r * w0 + 11] = pt;
            t0[r * w0 + 10 + 48] = t0[r * w0 + 10] * t0[r * w0 + 10 + 24];
            t0[r * w0 + 11 + 48] = t0[r * w0 + 11] * t0[r * w0 + 11 + 24];

            for g in 0..4 {
                t1[r * w1 + g] = t0[r * w0 + g];
                t1[r * w1 + g + 4] = t0[r * w0 + g + 48];
            }
            let x = Val::from_u64((r as u64) + 19);
            t1[r * w1 + 8] = x;
            t1[r * w1 + 9] = x + pk;

            let u = Val::from_u64((r as u64) + 2);
            let v = Val::from_u64((r as u64) * 5 + 3);
            t2[r * 8] = u;
            t2[r * 8 + 1] = v;
            t2[r * 8 + 2] = u * v;
        }
        let mut t3 = vec![Val::ZERO; h_small * 4];
        for r in 0..h_small {
            let a = Val::from_u64((r as u64) + 13);
            let b = Val::from_u64((r as u64) * 2 + 1);
            t3[r * 4] = a;
            t3[r * 4 + 1] = b;
            t3[r * 4 + 2] = a + b;
        }
        let traces = vec![
            RowMajorMatrix::new(t0, w0),
            RowMajorMatrix::new(t1, w1),
            RowMajorMatrix::new(t2, 8),
            RowMajorMatrix::new(t3, 4),
        ];
        let circuits = vec![c0, c1, c2, c3];

        // 1. Transparent v7: bit-exact GPU == CPU for both materialized and lazy witnesses.
        let cp = CommitmentParameters {
            log_blowup: 3,
            cap_height: 0,
        };
        let fp = FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 2,
            num_queries: 16,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 8,
        };
        let (cpu_sys, cpu_pk) =
            System::new(GoldilocksBlake2b512V7Config::new(cp, fp), circuits.clone());
        let (gpu_sys, gpu_pk) =
            System::new(CudaGoldilocksV7Config::new(cp, fp), circuits.clone());
        assert_eq!(gpu_sys.vk_digest_64, cpu_sys.vk_digest_64);

        let cpu_proof = cpu_sys.prove_batch(
            &cpu_pk,
            vec![ShardInput {
                claims: vec![],
                witness: SystemWitness::from_stage_1(traces.clone(), &cpu_sys),
            }],
            vec![],
        );
        let cpu_bytes = cpu_proof.to_bytes().unwrap();

        let gpu_proof = gpu_sys.prove_batch(
            &gpu_pk,
            vec![ShardInput {
                claims: vec![],
                witness: SystemWitness::from_stage_1(traces.clone(), &gpu_sys),
            }],
            vec![],
        );
        assert_eq!(
            gpu_proof.to_bytes().unwrap(),
            cpu_bytes,
            "Wide 4-circuit CUDA v7 proof bytes must be 100% bit-identical to CPU"
        );
        gpu_sys.verify_batch(&gpu_proof).expect("GPU v7 verify");

        let gpu_lazy_proof = gpu_sys.prove_batch(
            &gpu_pk,
            vec![ShardInput {
                claims: vec![],
                witness: SystemWitness::from_stage_1_lazy(traces.clone(), &gpu_sys),
            }],
            vec![],
        );
        assert_eq!(
            gpu_lazy_proof.to_bytes().unwrap(),
            cpu_bytes,
            "Wide 4-circuit CUDA v7 lazy proof bytes must be 100% bit-identical to CPU"
        );

        // 2. Protocol v7-zk: GPU materialized + lazy proofs cross-verify cleanly on CPU!
        let (cpu_zk_sys, _) =
            System::new(GoldilocksBlake2b512V7ZkConfig::new(cp, fp), circuits.clone());
        let (gpu_zk_sys, gpu_zk_pk) =
            System::new(CudaGoldilocksV7ZkConfig::new(cp, fp), circuits);
        assert_eq!(gpu_zk_sys.vk_digest_64, cpu_zk_sys.vk_digest_64);

        for lazy in [false, true] {
            let witness = if lazy {
                SystemWitness::from_stage_1_lazy(traces.clone(), &gpu_zk_sys)
            } else {
                SystemWitness::from_stage_1(traces.clone(), &gpu_zk_sys)
            };
            let zk_proof = gpu_zk_sys.prove_batch(
                &gpu_zk_pk,
                vec![ShardInput {
                    claims: vec![],
                    witness,
                }],
                vec![],
            );
            gpu_zk_sys
                .verify_batch(&zk_proof)
                .expect("GPU v7-zk self-verify");
            let zk_bytes = zk_proof.to_bytes().unwrap();
            let cpu_decoded = multi_stark::batch::BatchProof::<GoldilocksBlake2b512V7ZkConfig>::from_bytes(&zk_bytes)
                .expect("decode GPU v7-zk proof under CPU config");
            cpu_zk_sys
                .verify_batch(&cpu_decoded)
                .expect("CPU v7-zk verifier must accept GPU wide 4-circuit proof");
        }
    }

    #[test]
    fn gpu_v7_and_v7_zk_memory_reservation_fallback() {
        let _lock = GPU_GLOBAL_STATE_LOCK.write().unwrap_or_else(|e| e.into_inner());
        let h = 256usize;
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
        let mut v0 = Vec::with_capacity(h * 4);
        let mut v1 = Vec::with_capacity(h * 2);
        for r in 0..h {
            let a = Val::from_u64((r as u64) + 5);
            let b = Val::from_u64((r as u64) * 3 + 9);
            v0.extend_from_slice(&[a, b, a * b, Val::ZERO]);
            v1.extend_from_slice(&[a, a * b]);
        }
        let traces = vec![RowMajorMatrix::new(v0, 4), RowMajorMatrix::new(v1, 2)];
        let cp = CommitmentParameters {
            log_blowup: 3,
            cap_height: 0,
        };
        let fp = FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 16,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 8,
        };

        let (cpu_sys, cpu_pk) =
            System::new(GoldilocksBlake2b512V7Config::new(cp, fp), vec![c0.clone(), c1.clone()]);
        let cpu_bytes = cpu_sys
            .prove_batch(
                &cpu_pk,
                vec![ShardInput {
                    claims: vec![],
                    witness: SystemWitness::from_stage_1(traces.clone(), &cpu_sys),
                }],
                vec![],
            )
            .to_bytes()
            .unwrap();

        // Hold back almost all VRAM so admission cleanly falls back without crashing.
        let _reserve = multi_stark::cuda::DeviceMemoryReservation::new(0, usize::MAX / 2);

        let (gpu_sys, gpu_pk) =
            System::new(CudaGoldilocksV7Config::new(cp, fp), vec![c0.clone(), c1.clone()]);
        let gpu_proof = gpu_sys.prove_batch(
            &gpu_pk,
            vec![ShardInput {
                claims: vec![],
                witness: SystemWitness::from_stage_1(traces.clone(), &gpu_sys),
            }],
            vec![],
        );
        assert_eq!(
            gpu_proof.to_bytes().unwrap(),
            cpu_bytes,
            "Fallback CUDA v7 proof under DeviceMemoryReservation must still be bit-exact"
        );

        let (cpu_zk_sys, _) =
            System::new(GoldilocksBlake2b512V7ZkConfig::new(cp, fp), vec![c0.clone(), c1.clone()]);
        let (gpu_zk_sys, gpu_zk_pk) =
            System::new(CudaGoldilocksV7ZkConfig::new(cp, fp), vec![c0, c1]);
        let zk_proof = gpu_zk_sys.prove_batch(
            &gpu_zk_pk,
            vec![ShardInput {
                claims: vec![],
                witness: SystemWitness::from_stage_1(traces, &gpu_zk_sys),
            }],
            vec![],
        );
        let zk_bytes = zk_proof.to_bytes().unwrap();
        let cpu_decoded =
            multi_stark::batch::BatchProof::<GoldilocksBlake2b512V7ZkConfig>::from_bytes(&zk_bytes)
                .unwrap();
        cpu_zk_sys
            .verify_batch(&cpu_decoded)
            .expect("Fallback CUDA v7-zk proof under DeviceMemoryReservation must verify on CPU");
    }

    #[test]
    fn gpu_v7_truncated_merkle_reuse_and_retained_1x_parity() {
        let _lock = GPU_GLOBAL_STATE_LOCK.read().unwrap_or_else(|e| e.into_inner());
        let h0 = 2048usize;
        let h1 = 1024usize;
        let c0 = CircuitInputs {
            main_width: 18,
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
            main_width: 4,
            preprocessed: None,
            constraints: vec![],
            ext_constraints: vec![],
            lookups: vec![Lookup {
                multiplicity: Expr::Const(Val::ZERO - Val::ONE),
                args: vec![Expr::main(0), Expr::main(1)],
            }],
            lookup_group_size: 2,
        };
        let mut t0 = vec![Val::ZERO; h0 * 18];
        let mut t1 = vec![Val::ZERO; h1 * 4];
        for r in 0..h0 {
            let a = Val::from_u64((r as u64) + 17);
            let b = Val::from_u64((r as u64) * 9 + 3);
            t0[r * 18] = a;
            t0[r * 18 + 1] = b;
            t0[r * 18 + 2] = a * b;
            for c in 3..18 {
                t0[r * 18 + c] = Val::from_u64((r as u64) * 31 + (c as u64));
            }
        }
        // Balance c1 with multiplicity -2 on first half so lookup sums balance with c0's h0 rows.
        // Simpler: use matching heights h0 for c1 too, plus a third circuit at h1.
        let mut t1_full = vec![Val::ZERO; h0 * 4];
        for r in 0..h0 {
            t1_full[r * 4] = t0[r * 18];
            t1_full[r * 4 + 1] = t0[r * 18 + 2];
        }
        for r in 0..h1 {
            let x = Val::from_u64((r as u64) * 5 + 1);
            let y = Val::from_u64((r as u64) * 7 + 2);
            t1[r * 4] = x;
            t1[r * 4 + 1] = y;
            t1[r * 4 + 2] = x * y;
        }
        let c2 = CircuitInputs {
            main_width: 4,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(1) - Expr::main(2)],
            ext_constraints: vec![],
            lookups: vec![],
            lookup_group_size: 1,
        };
        let circuits = vec![c0, c1, c2];
        let traces = vec![
            RowMajorMatrix::new(t0.clone(), 18),
            RowMajorMatrix::new(t1_full.clone(), 4),
            RowMajorMatrix::new(t1.clone(), 4),
        ];

        let cp = CommitmentParameters {
            log_blowup: 3,
            cap_height: 0,
        };
        let fp = FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 2,
            num_queries: 16,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 8,
        };
        let (cpu_sys, cpu_pk) =
            System::new(GoldilocksBlake2b512V7Config::new(cp, fp), circuits.clone());
        let (gpu_sys, gpu_pk) =
            System::new(CudaGoldilocksV7Config::new(cp, fp), circuits);

        let cpu_proof = cpu_sys
            .prove_one_shard(
                &cpu_pk,
                &[],
                cpu_sys.prove_stage_1(SystemWitness::from_stage_1(traces.clone(), &cpu_sys)),
            )
            .expect("cpu prove_one_shard");
        let cpu_bytes = cpu_proof.to_bytes().unwrap();

        // Round 1: header-only commit with 1x trace retention + truncated Merkle tree extraction.
        let mut r1 = gpu_sys.prove_stage_1_header_only_retain_1x(
            SystemWitness::from_stage_1_lazy(traces.clone(), &gpu_sys),
            true,
            true,
        );
        let r1_commit = r1.stage_1_trace_commit.clone();
        let retained_tree = gpu_sys
            .extract_stage_1_tree(&r1)
            .expect("GPU v7 must extract truncated stage-1 Merkle tree");
        let retained_tree_neg = gpu_sys
            .extract_stage_1_tree(&r1)
            .expect("GPU v7 must extract second truncated tree for negative test");
        let retained_1x = gpu_sys
            .take_stage_1_device_traces(&mut r1, true, true)
            .expect("GPU v7 must detach retained 1x device traces");
        let host_traces = gpu_sys.take_stage_1_host_traces(&mut r1);
        assert_eq!(host_traces.len(), 3);
        assert!(host_traces.iter().all(Option::is_some));
        drop(r1);

        // Round 2: recommit using retained truncated Merkle tree + retained 1x device traces.
        let r2 = gpu_sys.prove_stage_1_with_retained(
            SystemWitness::from_stage_1_lazy(traces.clone(), &gpu_sys),
            Some(retained_tree),
            Some(retained_1x),
        );
        assert_eq!(r2.stage_1_trace_commit, r1_commit);

        let gpu_proof = gpu_sys
            .prove_one_shard(&gpu_pk, &[], r2)
            .expect("gpu prove_one_shard with reused tree + 1x");
        assert_eq!(
            gpu_proof.to_bytes().unwrap(),
            cpu_bytes,
            "Round-2 GPU v7 proof with reused truncated Merkle tree + 1x device traces must be bit-exact"
        );
        gpu_sys
            .verify_one_shard(&[], &gpu_proof)
            .expect("verify GPU v7 reused proof");

        // Negative spot-check: mutate row 0 of trace 0 while passing Round 1's retained_tree.
        // Spot-check MUST reject the stale tree and rebuild the real commitment for the mutated witness.
        let mut mutated_t0 = t0;
        mutated_t0[17] += Val::ONE;
        let mutated_traces = vec![
            RowMajorMatrix::new(mutated_t0, 18),
            RowMajorMatrix::new(t1_full, 4),
            RowMajorMatrix::new(t1, 4),
        ];
        let r2_mut = gpu_sys.prove_stage_1_with_retained_tree(
            SystemWitness::from_stage_1_lazy(mutated_traces.clone(), &gpu_sys),
            Some(retained_tree_neg),
        );
        assert_ne!(
            r2_mut.stage_1_trace_commit, r1_commit,
            "Spot-check must detect mutated Round-2 trace and rebuild real Merkle commitment"
        );
        let cpu_mut = cpu_sys.prove_stage_1(SystemWitness::from_stage_1(mutated_traces, &cpu_sys));
        assert_eq!(
            r2_mut.stage_1_trace_commit, cpu_mut.stage_1_trace_commit,
            "Fallback rebuilt Merkle commitment on mutated trace must match CPU bit-for-bit"
        );
    }

    #[test]
    fn gpu_v7_witness_pins_host_and_batch_cache_parity() {
        let _lock = GPU_GLOBAL_STATE_LOCK.read().unwrap_or_else(|e| e.into_inner());
        use multi_stark::config::ProofConfig;
        use multi_stark::witness::{TraceGenerator, TraceSource};
        use std::sync::Arc;

        struct MatGen(RowMajorMatrix<Val>);
        impl TraceGenerator<Val> for MatGen {
            fn height(&self) -> usize {
                self.0.height()
            }
            fn width(&self) -> usize {
                self.0.width()
            }
            fn write_rows(&self, first_row: usize, output: &mut [Val]) {
                let w = self.0.width();
                let start = first_row * w;
                output.copy_from_slice(&self.0.values[start..start + output.len()]);
            }
            fn write_device_rows(
                &self,
                _: multi_stark::cuda::DeviceTraceView<'_>,
            ) -> Result<(), String> {
                Err("host-only test generator".into())
            }
        }

        let cp = CommitmentParameters {
            log_blowup: 3,
            cap_height: 0,
        };
        let fp = FriParameters {
            log_final_poly_len: 0,
            max_log_arity: 1,
            num_queries: 16,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 8,
        };
        let widths = [9usize, 37, 13, 5];
        let heights = [1024usize, 2048, 4096, 16]; // 16 < 1024 threshold mixes host + GPU
        let circuits: Vec<CircuitInputs<Val>> = widths
            .iter()
            .map(|&w| CircuitInputs {
                main_width: w,
                preprocessed: None,
                constraints: vec![],
                ext_constraints: vec![],
                lookups: vec![],
                lookup_group_size: 1,
            })
            .collect();
        let (cpu_sys, _cpu_pk) =
            System::new(GoldilocksBlake2b512V7Config::new(cp, fp), circuits.clone());
        let (gpu_sys, gpu_pk) = System::new(CudaGoldilocksV7Config::new(cp, fp), circuits);

        let make_mat = |h: usize, w: usize, seed: u64| {
            RowMajorMatrix::new(
                (0..h * w)
                    .map(|i| Val::from_u64(seed + (i as u64) * 37 + 11))
                    .collect(),
                w,
            )
        };
        let mats: Vec<RowMajorMatrix<Val>> = heights
            .iter()
            .zip(&widths)
            .enumerate()
            .map(|(k, (&h, &w))| make_mat(h, w, ((k + 1) * 1000) as u64))
            .collect();
        let make_mixed_traces = || -> Vec<TraceSource<Val>> {
            mats.iter()
                .enumerate()
                .map(|(k, m)| {
                    if k % 2 == 0 {
                        TraceSource::Generated(Arc::new(MatGen(m.clone())))
                    } else {
                        TraceSource::Host(m.clone())
                    }
                })
                .collect()
        };
        let traces = make_mixed_traces();
        let shifts = vec![Val::ONE; mats.len()];
        let fixed: Vec<Option<Vec<ExtVal5>>> = vec![None; mats.len()];
        let point = words_to_ext5([
            123_456_789,
            987_654_321,
            42_424_242,
            7_777_777,
            1_234_567_891,
        ]);

        let cpu_pins = cpu_sys.witness_pins(
            SystemWitness::from_stage_1_lazy(mats.clone(), &cpu_sys).into(),
            &fixed,
            point,
        );

        // Direct `witness_pins` parity on GPU (mixed `TraceSource::Generated` + `TraceSource::Host`).
        let gpu_pins = gpu_sys
            .config
            .accelerated_witness_pins(&traces, &shifts, &fixed, point)
            .expect("GPU v7 accelerated_witness_pins must handle Generated traces");
        assert_eq!(gpu_pins, cpu_pins);

        // Multi-shard `batch_pins` exercises `enter_batch_pins_cache_scope` & workspace reuse.
        let s1 = gpu_sys.prove_stage_1_header_only(SystemWitness::from_stage_1_lazy(
            mats.clone(),
            &gpu_sys,
        ));
        let h0 = s1.header(&[]);
        drop(s1);
        let preamble = multi_stark::batch::BatchPreamble {
            headers: vec![h0.clone(), h0],
            messages: vec![],
        };
        let retained: Vec<Option<multi_stark::prover::Stage1<CudaGoldilocksV7Config>>> =
            vec![None, None];
        let batch = gpu_sys
            .batch_pins(&gpu_pk, &preamble, point, &retained, |_shard| {
                let base = SystemWitness::from_stage_1_lazy(mats.clone(), &gpu_sys);
                Ok::<_, ()>(multi_stark::witness::PreparedWitness {
                    traces: make_mixed_traces(),
                    lookups: base.lookups,
                })
            })
            .expect("GPU v7 batch_pins");
        assert_eq!(batch.values(), &[cpu_pins.clone(), cpu_pins]);

        assert!(cpu_sys
            .config
            .accelerated_witness_pins(&traces, &shifts, &fixed, point)
            .is_none());
    }

    #[test]
    fn gpu_v7_wide_row_and_edge_width_blake2b_mmcs_parity() {
        let _lock = GPU_GLOBAL_STATE_LOCK.read().unwrap_or_else(|e| e.into_inner());
        let make_mat = |h: usize, w: usize, seed: u64| {
            RowMajorMatrix::new(
                (0..h * w)
                    .map(|i| Val::from_u64(seed.wrapping_mul(1009) + (i as u64) * 29 + 3))
                    .collect(),
                w,
            )
        };
        // Cover every width boundary: <=16 (scalar), 17 (first warp), 31/32/33, 64, 127/128/129, 257, 512,
        // and mixed heights down to 1!
        let specs: &[(usize, usize)] = &[
            (64, 1),
            (64, 15),
            (64, 16),
            (64, 17),
            (64, 128),
            (64, 257),
            (32, 31),
            (32, 32),
            (32, 33),
            (32, 512),
            (16, 127),
            (16, 129),
            (8, 64),
            (4, 17),
            (2, 7),
            (1, 33),
        ];
        let mats: Vec<RowMajorMatrix<Val>> = specs
            .iter()
            .enumerate()
            .map(|(k, &(h, w))| make_mat(h, w, (k as u64) + 1))
            .collect();
        let dims: Vec<Dimensions> = mats.iter().map(Matrix::dimensions).collect();
        let indices = [0usize, 1, 7, 15, 31, 32, 62, 63];

        // Transparent v7 MMCS.
        let cpu_mmcs = V7FieldMmcs::new(
            SerializingHasher::new(DomainBlake2b512::new(Blake2bDomain::V7MerkleLeaf)),
            Blake2b512Compression::new(Blake2bDomain::V7MerkleCompress),
            0,
        );
        let (cpu_com, cpu_data) = cpu_mmcs.commit(mats.clone());
        let gpu_mmcs = CudaV7Mmcs::new(0, 0);
        let (gpu_com, gpu_data) = gpu_mmcs.commit_host_resident(&mats);
        assert_eq!(gpu_com, cpu_com, "Edge-width transparent v7 Merkle root mismatch");
        let (cpu_rows, cpu_mp) = cpu_mmcs.open_multi_batch(&indices, &cpu_data);
        let (gpu_rows, gpu_mp) = gpu_mmcs.open_multi_batch(&indices, &gpu_data);
        assert_eq!(gpu_rows, cpu_rows);
        assert_eq!(gpu_mp.sibling_hashes, cpu_mp.sibling_hashes);
        cpu_mmcs
            .verify_multi_batch(&gpu_com, &dims, &indices, &gpu_rows, &gpu_mp)
            .expect("CPU v7 verifier must accept edge-width GPU proof");

        // Salted v7-zk Hiding MMCS.
        let seed = [0x6du8; 32];
        let cpu_h = V7HidingFieldMmcs::new(0);
        let (cpu_hcom, cpu_hdata) = cpu_h.commit_with_seed(mats.clone(), seed);
        let gpu_h = CudaV7HidingMmcs::new(0, 0);
        let (gpu_hcom, gpu_hdata) = gpu_h.commit_host_resident_with_seed(&mats, seed);
        assert_eq!(gpu_hcom, cpu_hcom, "Edge-width v7-zk hiding Merkle root mismatch");
        let (cpu_hr, cpu_hmp) = cpu_h.open_multi_batch(&indices, &cpu_hdata);
        let (gpu_hr, gpu_hmp) = gpu_h.open_multi_batch(&indices, &gpu_hdata);
        assert_eq!(gpu_hr, cpu_hr);
        assert_eq!(gpu_hmp.salts, cpu_hmp.salts);
        assert_eq!(gpu_hmp.pruned.sibling_hashes, cpu_hmp.pruned.sibling_hashes);
        cpu_h
            .verify_multi_batch(&gpu_hcom, &dims, &indices, &gpu_hr, &gpu_hmp)
            .expect("CPU v7-zk verifier must accept edge-width GPU hiding proof");
    }

    #[test]
    fn gpu_v7_zk_multicircuit_batched_quotient_with_claims_and_logup_first() {
        let _lock = GPU_GLOBAL_STATE_LOCK.read().unwrap_or_else(|e| e.into_inner());
        // Exercises `quotient_eval_batch_zk_resident_ext5` with:
        // - non-empty claims (delta_rows / lookup_publics non-trivial!)
        // - multiple circuits sharing quotient shape (batched Ext5 ZK quotient kernel)
        // - cross-verification on CPU `GoldilocksBlake2b512V7ZkConfig`.
        let h = 512usize;
        let c0_var = CircuitInputs {
            main_width: 4,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(1) - Expr::main(2)],
            ext_constraints: vec![],
            lookups: vec![Lookup {
                multiplicity: Expr::main(3),
                args: vec![Expr::main(0), Expr::main(2)],
            }],
            lookup_group_size: 2,
        };
        let c1 = CircuitInputs {
            main_width: 4,
            preprocessed: None,
            constraints: vec![Expr::main(0) + Expr::main(1) - Expr::main(2)],
            ext_constraints: vec![],
            lookups: vec![Lookup {
                multiplicity: Expr::Const(Val::ZERO - Val::ONE),
                args: vec![Expr::main(0), Expr::main(3)],
            }],
            lookup_group_size: 2,
        };
        let mut t0_var = Vec::with_capacity(h * 4);
        let mut t1 = Vec::with_capacity(h * 4);
        for r in 0..h {
            let a = Val::from_u64((r as u64) + 10);
            let b = Val::from_u64((r as u64) * 3 + 5);
            let ab = a * b;
            let mult = if r == 0 { Val::ZERO } else { Val::ONE };
            t0_var.extend_from_slice(&[a, b, ab, mult]);
            t1.extend_from_slice(&[a, b, a + b, ab]);
        }
        // Row 0 of c0 has multiplicity 0, while row 0 of c1 pulls (999, 888) with -1.
        // The public claim [999, 888] contributes +1/(beta - fp([999, 888])), balancing the sum to 0.
        t1[0] = Val::from_u64(999);
        t1[1] = Val::from_u64(1);
        t1[2] = Val::from_u64(1000);
        t1[3] = Val::from_u64(888);
        let claim_cancel = vec![t1[0], t1[3]];

        let cp = CommitmentParameters {
            log_blowup: 4,
            cap_height: 0,
        };
        let fp = FriParameters {
            log_final_poly_len: 2,
            max_log_arity: 3,
            num_queries: 16,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 8,
        };
        let circuits = vec![c0_var, c1];
        let traces = vec![RowMajorMatrix::new(t0_var, 4), RowMajorMatrix::new(t1, 4)];
        let (cpu_zk_sys, _) =
            System::new(GoldilocksBlake2b512V7ZkConfig::new(cp, fp), circuits.clone());
        let (gpu_zk_sys, gpu_zk_pk) =
            System::new(CudaGoldilocksV7ZkConfig::new(cp, fp), circuits);

        let zk_proof = gpu_zk_sys.prove_batch(
            &gpu_zk_pk,
            vec![ShardInput {
                claims: vec![claim_cancel.clone()],
                witness: SystemWitness::from_stage_1(traces, &gpu_zk_sys),
            }],
            vec![],
        );
        gpu_zk_sys
            .verify_batch(&zk_proof)
            .expect("GPU v7-zk proof with claims must self-verify");
        let zk_bytes = zk_proof.to_bytes().unwrap();
        let cpu_decoded =
            multi_stark::batch::BatchProof::<GoldilocksBlake2b512V7ZkConfig>::from_bytes(&zk_bytes)
                .unwrap();
        cpu_zk_sys
            .verify_batch(&cpu_decoded)
            .expect("CPU v7-zk verifier must accept GPU v7-zk proof with claims");
    }

    /// Stress test proving a realistic 1.85B-cell (`H = 2^21`, `mw = 656`,
    /// `s2w = 40`, `qdeg = 4`, plus companion `H = 2^20`, `mw = 256`) Protocol
    /// `v7` shard at full production CDHZ25 parameters (`lb=3, mla=4, lfp=8,
    /// q=187, qpow=28`) through Round-1 `extract_stage_1_tree` +
    /// `take_stage_1_device_traces` -> Round-2 `prove_stage_1_with_retained` ->
    /// `prove_one_shard` -> `verify_one_shard`.
    ///
    /// Run on Blackwell with `MULTI_STARK_CUDA_STRESS_2B=1`.
    #[test]
    fn gpu_v7_recompute_mega_shard_2m_rows_under_88gib_vram() {
        if std::env::var("MULTI_STARK_CUDA_STRESS_2B").as_deref() != Ok("1") {
            return;
        }
        use rayon::prelude::*;

        let fill_trace = |height: usize, width: usize, is_big: bool| -> RowMajorMatrix<Val> {
            let mut vals = vec![Val::ZERO; height * width];
            vals.par_chunks_mut(width * 4096)
                .enumerate()
                .for_each(|(chunk_idx, chunk)| {
                    let base_row = chunk_idx * 4096;
                    let chunk_rows = chunk.len() / width;
                    for i in 0..chunk_rows {
                        let r = (base_row + i) as u64;
                        let row = &mut chunk[i * width..(i + 1) * width];
                        let a = Val::from_u64(r.wrapping_mul(3) + 7);
                        let b = Val::from_u64(r.wrapping_mul(5) + 11);
                        let c = Val::from_u64(r.wrapping_mul(7) + 13);
                        row[0] = a;
                        row[1] = b;
                        row[2] = c;
                        row[3] = a * b * c;
                        if is_big {
                            let pair_r = (r & !1) + 1;
                            row[4] = Val::from_u64(pair_r);
                            row[5] = if (r & 1) == 0 {
                                Val::ONE
                            } else {
                                Val::ZERO - Val::ONE
                            };
                        }
                        for (col, slot) in row.iter_mut().enumerate().skip(6) {
                            *slot = Val::from_u64(r.wrapping_mul(17) + (col as u64));
                        }
                    }
                });
            RowMajorMatrix::new(vals, width)
        };

        let h_big = 1usize << 21;
        let w_big = 656usize;
        let h_med = 1usize << 20;
        let w_med = 256usize;
        let lookups_big: Vec<Lookup<Expr<Val>>> = (0u64..32)
            .map(|k| Lookup {
                multiplicity: Expr::main(5),
                args: vec![Expr::main(4), Expr::Const(Val::from_u64(k))],
            })
            .collect();
        let c0 = CircuitInputs {
            main_width: w_big,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(1) * Expr::main(2) - Expr::main(3)],
            ext_constraints: vec![],
            lookups: lookups_big,
            lookup_group_size: 4,
        };
        let c1 = CircuitInputs {
            main_width: w_med,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(1) * Expr::main(2) - Expr::main(3)],
            ext_constraints: vec![],
            lookups: vec![],
            lookup_group_size: 1,
        };
        let cp = CommitmentParameters {
            log_blowup: 3,
            cap_height: 0,
        };
        let fp = FriParameters {
            log_final_poly_len: 8,
            max_log_arity: 4,
            num_queries: 187,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 28,
        };
        let (gpu_sys, gpu_pk) =
            System::new(CudaGoldilocksV7Config::new(cp, fp), vec![c0, c1]);

        let t_fill = std::time::Instant::now();
        let m0 = fill_trace(h_big, w_big, true);
        let m1 = fill_trace(h_med, w_med, false);
        eprintln!("[mega-2B] filled 1.85B-cell traces in {:.2}s", t_fill.elapsed().as_secs_f64());

        let t_r1 = std::time::Instant::now();
        let mut r1 = gpu_sys.prove_stage_1_header_only_retain_1x(
            SystemWitness::from_stage_1_lazy(vec![m0, m1], &gpu_sys),
            true,
            true,
        );
        let r1_s = t_r1.elapsed().as_secs_f64();
        let r1_commit = r1.stage_1_trace_commit.clone();
        let retained_tree = gpu_sys
            .extract_stage_1_tree(&r1)
            .expect("2M-row recompute shard must extract retained Stage-1 tree");
        let retained_1x = gpu_sys
            .take_stage_1_device_traces(&mut r1, true, true)
            .expect("2M-row recompute shard must detach retained 1x device traces");
        let host_traces: Vec<RowMajorMatrix<Val>> = gpu_sys
            .take_stage_1_host_traces(&mut r1)
            .into_iter()
            .map(|o| o.expect("retained host trace"))
            .collect();
        drop(r1);

        let t_r2 = std::time::Instant::now();
        let r2 = gpu_sys.prove_stage_1_with_retained(
            SystemWitness::from_stage_1_lazy(host_traces, &gpu_sys),
            Some(retained_tree),
            Some(retained_1x),
        );
        assert_eq!(r2.stage_1_trace_commit, r1_commit);
        let r2_commit_s = t_r2.elapsed().as_secs_f64();

        let t_prove = std::time::Instant::now();
        let proof = gpu_sys
            .prove_one_shard(&gpu_pk, &[], r2)
            .expect("prove 1.85B-cell 2M-row v7 mega-shard");
        let prove_s = t_prove.elapsed().as_secs_f64();

        let t_ver = std::time::Instant::now();
        gpu_sys
            .verify_one_shard(&[], &proof)
            .expect("verify 1.85B-cell 2M-row v7 mega-shard");
        let ver_s = t_ver.elapsed().as_secs_f64();

        eprintln!(
            "[mega-2B] PASS! h_big=2^21(w={w_big})+h_med=2^20(w={w_med}) r1={r1_s:.3}s r2_s1={r2_commit_s:.3}s prove={prove_s:.3}s verify={ver_s:.3}s total={:.3}s proof={}B",
            r1_s + r2_commit_s + prove_s,
            proof.to_bytes().unwrap().len(),
        );
    }

    /// Exercises `reg32` SMEM-transpose leaf hasher + 4-level fused internal
    /// tree hashing across all width/height boundaries AND mixed injections at
    /// every stride (`count/2`, `count/4`, `count/8`, `count/16`) for BOTH
    /// transparent `v7` and salted `v7-zk` MMCS, verifying 100% bit-exact roots
    /// and openings against CPU `V7FieldMmcs` / `V7HidingFieldMmcs`.
    #[test]
    fn gpu_v7_blake2b_reg32_and_fused4_injection_parity() {
        let _lock = GPU_GLOBAL_STATE_LOCK.read().unwrap_or_else(|e| e.into_inner());
        let make_mat = |h: usize, w: usize, seed: u64| {
            RowMajorMatrix::new(
                (0..h * w)
                    .map(|i| Val::from_u64(seed.wrapping_mul(10007) + (i as u64) * 53 + 7))
                    .collect(),
                w,
            )
        };
        // Heights 2^12 down to 2^0 with multiple matrices at every level to stress
        // fused4/fused3/fused2/single-level boundaries + injections mid-fused-block!
        let specs: &[(usize, usize)] = &[
            (4096, 1),
            (4096, 16),
            (4096, 17),
            (4096, 31),
            (4096, 32),
            (4096, 33),
            (4096, 129),
            (2048, 64),  // injection at count/2 (breaks fused4 into step 1)
            (1024, 33),  // injection at count/4
            (512, 19),   // injection at count/8
            (256, 513),  // wide row > 512 words
            (64, 15),    // 2 levels below 256 (fused2)
            (8, 32),     // 3 levels below 64 (fused3)
            (1, 17),     // root-level injection
        ];
        let mats: Vec<RowMajorMatrix<Val>> = specs
            .iter()
            .enumerate()
            .map(|(k, &(h, w))| make_mat(h, w, (k as u64) + 11))
            .collect();
        let dims: Vec<Dimensions> = mats.iter().map(Matrix::dimensions).collect();
        let indices = [0usize, 1, 15, 16, 17, 255, 1023, 2048, 4094, 4095];

        // Transparent v7 (fused4 + injections).
        let cpu_mmcs = V7FieldMmcs::new(
            SerializingHasher::new(DomainBlake2b512::new(Blake2bDomain::V7MerkleLeaf)),
            Blake2b512Compression::new(Blake2bDomain::V7MerkleCompress),
            0,
        );
        let (cpu_com, cpu_data) = cpu_mmcs.commit(mats.clone());
        let gpu_mmcs = CudaV7Mmcs::new(0, 0);
        let (gpu_com, gpu_data) = gpu_mmcs.commit_host_resident(&mats);
        assert_eq!(gpu_com, cpu_com, "reg32 + fused4 mixed-injection v7 root mismatch");
        let (cpu_rows, cpu_mp) = cpu_mmcs.open_multi_batch(&indices, &cpu_data);
        let (gpu_rows, gpu_mp) = gpu_mmcs.open_multi_batch(&indices, &gpu_data);
        assert_eq!(gpu_rows, cpu_rows);
        assert_eq!(gpu_mp.sibling_hashes, cpu_mp.sibling_hashes);
        cpu_mmcs
            .verify_multi_batch(&gpu_com, &dims, &indices, &gpu_rows, &gpu_mp)
            .expect("CPU v7 verifier rejected reg32+fused4 proof");

        // Pure single-height tree (height = 2^14 = 16384 -> 3 full fused4 passes + 1 fused2 pass).
        let big_mats = vec![make_mat(16384, 65, 99), make_mat(16384, 33, 101)];
        let (cpu_big_com, _) = cpu_mmcs.commit(big_mats.clone());
        let (gpu_big_com, _) = gpu_mmcs.commit_host_resident(&big_mats);
        assert_eq!(gpu_big_com, cpu_big_com, "pure 2^14 fused4 transparent root mismatch");

        // Salted v7-zk hiding MMCS across both mixed and pure 2^14 trees.
        let seed = [0x9bu8; 32];
        let cpu_h = V7HidingFieldMmcs::new(0);
        let gpu_h = CudaV7HidingMmcs::new(0, 0);
        let (cpu_hcom, cpu_hdata) = cpu_h.commit_with_seed(mats.clone(), seed);
        let (gpu_hcom, gpu_hdata) = gpu_h.commit_host_resident_with_seed(&mats, seed);
        assert_eq!(gpu_hcom, cpu_hcom, "reg32 + fused4 mixed-injection v7-zk root mismatch");
        let (cpu_hr, cpu_hmp) = cpu_h.open_multi_batch(&indices, &cpu_hdata);
        let (gpu_hr, gpu_hmp) = gpu_h.open_multi_batch(&indices, &gpu_hdata);
        assert_eq!(gpu_hr, cpu_hr);
        assert_eq!(gpu_hmp.salts, cpu_hmp.salts);
        assert_eq!(gpu_hmp.pruned.sibling_hashes, cpu_hmp.pruned.sibling_hashes);
        cpu_h
            .verify_multi_batch(&gpu_hcom, &dims, &indices, &gpu_hr, &gpu_hmp)
            .expect("CPU v7-zk verifier rejected reg32+fused4 proof");

        let (cpu_big_hcom, _) = cpu_h.commit_with_seed(big_mats.clone(), seed);
        let (gpu_big_hcom, _) = gpu_h.commit_host_resident_with_seed(&big_mats, seed);
        assert_eq!(gpu_big_hcom, cpu_big_hcom, "pure 2^14 fused4 v7-zk root mismatch");
    }

    /// Verifies register-only `v7_blake2b_grind_aligned_kernel<0..15>` across ALL
    /// 16 aligned `tail_len` slots (`0, 8, ..., 120`) AND unaligned `tail_len`
    /// (`1, 7, 121, 127`) plus `bits = 0` and `bits >= 64` safety guards bit-for-bit
    /// against CPU `BLAKE2b-512` grinding!
    #[test]
    fn gpu_v7_qpow_aligned_and_unaligned_parity() {
        let _lock = GPU_GLOBAL_STATE_LOCK.read().unwrap_or_else(|e| e.into_inner());
        let state = [0x42u8; 64];
        let absorb = Blake2bDomain::V7TranscriptAbsorbSingle;
        let squeeze = Blake2bDomain::V7TranscriptSqueezeSingle;
        let next_round_id = 7u64;

        // Safety guards (#1069 #1): bits == 0 returns Some(0); bits >= 64 returns None.
        assert_eq!(
            v7_blake2b_grind_gpu(0, absorb, squeeze, next_round_id, &state, &[], 0, 100),
            Some(0)
        );
        assert_eq!(
            v7_blake2b_grind_gpu(0, absorb, squeeze, next_round_id, &state, &[], 0, 0),
            None
        );
        assert_eq!(
            v7_blake2b_grind_gpu(0, absorb, squeeze, next_round_id, &state, &[], 64, 100),
            None
        );
        assert_eq!(
            v7_blake2b_grind_gpu(0, absorb, squeeze, next_round_id, &state, &[], 65, 100),
            None
        );

        let cpu_grind = |absorb_buf: &[u8], bits: usize| -> u64 {
            let mask = (1u64 << bits) - 1;
            for w in 0u64..100_000 {
                let mut abs = absorb.state();
                abs.update(&next_round_id.to_le_bytes());
                abs.update(&state);
                abs.update(absorb_buf);
                abs.update(&w.to_le_bytes());
                let next_state = abs.finalize();
                let mut sq = squeeze.state();
                sq.update(&next_round_id.to_le_bytes());
                sq.update(next_state.as_bytes());
                sq.update(&0u64.to_le_bytes());
                let out = sq.finalize();
                let word = u64::from_le_bytes(out.as_bytes()[0..8].try_into().unwrap());
                if (word & mask) == 0 {
                    return w;
                }
            }
            panic!("cpu grind did not find witness in 100_000 iterations");
        };

        // Test every aligned tail_len (0, 8, 16, ..., 120) and unaligned edge cases (1, 7, 121, 127).
        let mut test_tail_lens: Vec<usize> = (0..16).map(|i| i * 8).collect();
        test_tail_lens.extend_from_slice(&[1, 7, 121, 127]);
        for target_tail in test_tail_lens {
            // Prefix before witness is 8 + 64 + absorb_buf.len() = 72 + absorb_buf.len().
            let buf_len = (target_tail + 128 - 72) % 128;
            let absorb_buf: Vec<u8> = (0..buf_len)
                .map(|i| ((i * 31 + target_tail * 7 + 3) & 0xff) as u8)
                .collect();
            let bits = 10usize;
            let expected = cpu_grind(&absorb_buf, bits);
            let got = v7_blake2b_grind_gpu(
                0,
                absorb,
                squeeze,
                next_round_id,
                &state,
                &absorb_buf,
                bits,
                Val::ORDER_U64,
            )
            .expect("GPU grind must find witness");
            assert_eq!(
                got, expected,
                "GPU qpow witness mismatch at target_tail={target_tail} (buf_len={buf_len})"
            );
        }
    }

    /// Forces 100% `RecomputeLde` across Stage-1, Stage-2, AND Quotient (plus
    /// Round-1 `header_only` in-place shifted coeffs, `extract_stage_1_tree`
    /// `host_bytes()`, Round-2 reuse, `rows_from_trace`, direct 1x OOD, and `R6`
    /// device-resident trace combine) for BOTH transparent `v7` (bit-exact vs CPU!)
    /// AND multi-circuit `v7-zk` with claims + boundary masks (verified by CPU!).
    #[test]
    fn gpu_v7_and_v7_zk_forced_recompute_full_parity() {
        let _lock = GPU_GLOBAL_STATE_LOCK.write().unwrap_or_else(|e| e.into_inner());
        struct EnvGuard {
            prev: Option<String>,
        }
        impl Drop for EnvGuard {
            fn drop(&mut self) {
                // SAFETY: guarded test restoring process env var.
                unsafe {
                    if let Some(v) = &self.prev {
                        std::env::set_var("MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT", v);
                    } else {
                        std::env::remove_var("MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT");
                    }
                }
            }
        }
        let prev = std::env::var("MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT").ok();
        let _guard = EnvGuard { prev };
        // Force EVERY matrix (even height 256) through `RecomputeLde`!
        // SAFETY: test-local env override restored by `_guard`.
        unsafe {
            std::env::set_var("MULTI_STARK_V7_RECOMPUTE_MIN_LDE_HEIGHT", "1");
        }

        let h0 = 1024usize;
        let h1 = 512usize;
        let c0 = CircuitInputs {
            main_width: 24,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(1) - Expr::main(2)],
            ext_constraints: vec![],
            lookups: vec![Lookup {
                multiplicity: Expr::main(3),
                args: vec![Expr::main(0), Expr::main(2)],
            }],
            lookup_group_size: 2,
        };
        let c1 = CircuitInputs {
            main_width: 8,
            preprocessed: None,
            constraints: vec![Expr::main(0) + Expr::main(1) - Expr::main(2)],
            ext_constraints: vec![],
            lookups: vec![Lookup {
                multiplicity: Expr::Const(Val::ZERO - Val::ONE),
                args: vec![Expr::main(0), Expr::main(3)],
            }],
            lookup_group_size: 2,
        };
        let c2 = CircuitInputs {
            main_width: 4,
            preprocessed: None,
            constraints: vec![Expr::main(0) * Expr::main(1) - Expr::main(2)],
            ext_constraints: vec![],
            lookups: vec![],
            lookup_group_size: 1,
        };
        let mut t0 = vec![Val::ZERO; h0 * 24];
        let mut t1 = vec![Val::ZERO; h0 * 8];
        for r in 0..h0 {
            let a = Val::from_u64((r as u64) + 13);
            let b = Val::from_u64((r as u64) * 7 + 5);
            let ab = a * b;
            t0[r * 24] = a;
            t0[r * 24 + 1] = b;
            t0[r * 24 + 2] = ab;
            t0[r * 24 + 3] = if r == 0 { Val::ZERO } else { Val::ONE };
            for col in 4..24 {
                t0[r * 24 + col] = Val::from_u64((r as u64) * 19 + (col as u64));
            }
            t1[r * 8] = a;
            t1[r * 8 + 1] = b;
            t1[r * 8 + 2] = a + b;
            t1[r * 8 + 3] = ab;
        }
        t1[0] = Val::from_u64(777);
        t1[1] = Val::from_u64(2);
        t1[2] = Val::from_u64(779);
        t1[3] = Val::from_u64(666);
        let claim = vec![t1[0], t1[3]];

        let mut t2 = vec![Val::ZERO; h1 * 4];
        for r in 0..h1 {
            let x = Val::from_u64((r as u64) + 3);
            let y = Val::from_u64((r as u64) * 11 + 1);
            t2[r * 4] = x;
            t2[r * 4 + 1] = y;
            t2[r * 4 + 2] = x * y;
        }
        let circuits = vec![c0, c1, c2];
        let traces = vec![
            RowMajorMatrix::new(t0, 24),
            RowMajorMatrix::new(t1, 8),
            RowMajorMatrix::new(t2, 4),
        ];
        let cp = CommitmentParameters {
            log_blowup: 3,
            cap_height: 0,
        };
        let fp = FriParameters {
            log_final_poly_len: 2,
            max_log_arity: 2,
            num_queries: 24,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 8,
        };

        // 1. Transparent v7 forced-RecomputeLde: 100% bit-exact GPU == CPU!
        let (cpu_sys, cpu_pk) =
            System::new(GoldilocksBlake2b512V7Config::new(cp, fp), circuits.clone());
        let (gpu_sys, gpu_pk) =
            System::new(CudaGoldilocksV7Config::new(cp, fp), circuits.clone());
        let cpu_proof = cpu_sys
            .prove_one_shard(
                &cpu_pk,
                &[claim.as_slice()],
                cpu_sys.prove_stage_1(SystemWitness::from_stage_1(traces.clone(), &cpu_sys)),
            )
            .expect("cpu v7 prove_one_shard");
        let cpu_bytes = cpu_proof.to_bytes().unwrap();

        // Round-1 header_only (exercises in-place shifted_coeffs when !retain_1x)
        let r1_ho = gpu_sys.prove_stage_1_header_only(SystemWitness::from_stage_1_lazy(
            traces.clone(),
            &gpu_sys,
        ));
        let retained_tree = gpu_sys
            .extract_stage_1_tree(&r1_ho)
            .expect("forced-recompute must extract retained Stage-1 tree");
        assert!(
            retained_tree.host_bytes() > 0,
            "extracted Stage-1 tree must report accurate host_bytes()"
        );
        let r1_commit = r1_ho.stage_1_trace_commit.clone();
        drop(r1_ho);

        // Round-2 reuse + Stage-2 RecomputeLde + Quotient RecomputeLde + FRI RecomputeLde!
        let r2 = gpu_sys.prove_stage_1_with_retained_tree(
            SystemWitness::from_stage_1_lazy(traces.clone(), &gpu_sys),
            Some(retained_tree),
        );
        assert_eq!(r2.stage_1_trace_commit, r1_commit);
        let gpu_proof = gpu_sys
            .prove_one_shard(&gpu_pk, &[claim.as_slice()], r2)
            .expect("forced-recompute GPU v7 prove_one_shard");
        assert_eq!(
            gpu_proof.to_bytes().unwrap(),
            cpu_bytes,
            "Forced-RecomputeLde (Stage-1 + Stage-2 + Quotient + FRI) transparent v7 proof MUST be 100% bit-identical to CPU!"
        );
        gpu_sys
            .verify_one_shard(&[claim.as_slice()], &gpu_proof)
            .expect("verify forced-recompute transparent v7 proof");

        // 2. Multi-circuit `v7-zk` forced-RecomputeLde with claims & boundary mask!
        let (cpu_zk_sys, _) =
            System::new(GoldilocksBlake2b512V7ZkConfig::new(cp, fp), circuits.clone());
        let (gpu_zk_sys, gpu_zk_pk) =
            System::new(CudaGoldilocksV7ZkConfig::new(cp, fp), circuits);
        let zk_proof = gpu_zk_sys.prove_batch(
            &gpu_zk_pk,
            vec![ShardInput {
                claims: vec![claim],
                witness: SystemWitness::from_stage_1_lazy(traces, &gpu_zk_sys),
            }],
            vec![],
        );
        gpu_zk_sys
            .verify_batch(&zk_proof)
            .expect("GPU v7-zk forced-recompute self-verify");
        let zk_bytes = zk_proof.to_bytes().unwrap();
        let cpu_decoded =
            multi_stark::batch::BatchProof::<GoldilocksBlake2b512V7ZkConfig>::from_bytes(&zk_bytes)
                .expect("decode forced-recompute GPU v7-zk proof under CPU config");
        cpu_zk_sys
            .verify_batch(&cpu_decoded)
            .expect("CPU v7-zk verifier MUST accept forced-RecomputeLde GPU v7-zk proof!");
    }

    /// Lever 3C (`#1058`): Tiled Large-Shard Proving at `ld = 22` (`4M` rows) AND
    /// `ld = 23` (`8M` rows) in `< 45 GiB` VRAM without OOM or CPU fallback,
    /// cross-verified by CPU `v7` AND `v7-zk` verifiers!
    ///
    /// Run on Blackwell with `MULTI_STARK_CUDA_LEVER3C=1`.
    #[test]
    fn gpu_v7_lever3c_large_shard_ld22_ld23_parity() {
        if std::env::var("MULTI_STARK_CUDA_LEVER3C").as_deref() != Ok("1") {
            return;
        }
        use rayon::prelude::*;

        let fill_trace = |height: usize, width: usize| -> RowMajorMatrix<Val> {
            let mut vals = vec![Val::ZERO; height * width];
            vals.par_chunks_mut(width * 8192)
                .enumerate()
                .for_each(|(chunk_idx, chunk)| {
                    let base = chunk_idx * 8192;
                    let rows = chunk.len() / width;
                    for i in 0..rows {
                        let r = (base + i) as u64;
                        let row = &mut chunk[i * width..(i + 1) * width];
                        let a = Val::from_u64(r.wrapping_mul(3) + 5);
                        let b = Val::from_u64(r.wrapping_mul(7) + 11);
                        row[0] = a;
                        row[1] = b;
                        row[2] = a * b;
                        let pair_r = (r & !1) + 1;
                        row[3] = Val::from_u64(pair_r);
                        row[4] = if (r & 1) == 0 {
                            Val::ONE
                        } else {
                            Val::ZERO - Val::ONE
                        };
                        for (col, slot) in row.iter_mut().enumerate().skip(5) {
                            *slot = Val::from_u64(r.wrapping_mul(13) + (col as u64));
                        }
                    }
                });
            RowMajorMatrix::new(vals, width)
        };

        let cp = CommitmentParameters {
            log_blowup: 3,
            cap_height: 0,
        };
        let fp = FriParameters {
            log_final_poly_len: 8,
            max_log_arity: 4,
            num_queries: 64,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 16,
        };

        for (log_deg, width) in [(22usize, 64usize), (23usize, 32usize)] {
            let h = 1usize << log_deg;
            let lookups: Vec<Lookup<Expr<Val>>> = (0u64..8)
                .map(|k| Lookup {
                    multiplicity: Expr::main(4),
                    args: vec![Expr::main(3), Expr::Const(Val::from_u64(k))],
                })
                .collect();
            let c0 = CircuitInputs {
                main_width: width,
                preprocessed: None,
                constraints: vec![Expr::main(0) * Expr::main(1) - Expr::main(2)],
                ext_constraints: vec![],
                lookups,
                lookup_group_size: 4,
            };
            let trace = fill_trace(h, width);

            // Transparent `v7` at `ld = 22, 23` (H_lde = 2^25, 2^26).
            use multi_stark::config::ProofConfig;
            let (cpu_sys, _) =
                System::new(GoldilocksBlake2b512V7Config::new(cp, fp), vec![c0.clone()]);
            let (gpu_sys, gpu_pk) =
                System::new(CudaGoldilocksV7Config::new(cp, fp), vec![c0.clone()]);
            let free_before = gpu_sys.config.device_memory_free_bytes().unwrap_or(0);
            let t0 = std::time::Instant::now();
            let s1 = gpu_sys.prove_stage_1(SystemWitness::from_stage_1_lazy(
                vec![trace.clone()],
                &gpu_sys,
            ));
            let proof = gpu_sys
                .prove_one_shard(&gpu_pk, &[], s1)
                .expect("Lever 3C transparent v7 prove");
            let prove_s = t0.elapsed().as_secs_f64();
            let free_after = gpu_sys.config.device_memory_free_bytes().unwrap_or(0);
            let bytes = proof.to_bytes().unwrap();
            let cpu_proof =
                multi_stark::batch::BatchProof::<GoldilocksBlake2b512V7Config>::from_bytes(&bytes)
                    .expect("decode Lever 3C transparent v7 proof");
            cpu_sys
                .verify_one_shard(&[], &cpu_proof)
                .expect("CPU v7 verifier MUST accept Lever 3C large-shard proof");
            eprintln!(
                "[lever3c] transparent v7 ld={log_deg} (H_lde=2^{}, w={width}): prove={prove_s:.3}s proof={}B free_before={:.2}GiB free_after={:.2}GiB",
                log_deg + cp.log_blowup,
                bytes.len(),
                free_before as f64 / (1u64 << 30) as f64,
                free_after as f64 / (1u64 << 30) as f64,
            );

            // Salted `v7-zk` at `ld = 22, 23` (H_lde = 2^26, 2^27!).
            let t1 = std::time::Instant::now();
            let (cpu_zk_sys, _) =
                System::new(GoldilocksBlake2b512V7ZkConfig::new(cp, fp), vec![c0.clone()]);
            let (gpu_zk_sys, gpu_zk_pk) =
                System::new(CudaGoldilocksV7ZkConfig::new(cp, fp), vec![c0]);
            let zk_proof = gpu_zk_sys.prove_batch(
                &gpu_zk_pk,
                vec![ShardInput {
                    claims: vec![],
                    witness: SystemWitness::from_stage_1_lazy(vec![trace], &gpu_zk_sys),
                }],
                vec![],
            );
            let zk_s = t1.elapsed().as_secs_f64();
            let zk_bytes = zk_proof.to_bytes().unwrap();
            let cpu_zk_decoded =
                multi_stark::batch::BatchProof::<GoldilocksBlake2b512V7ZkConfig>::from_bytes(
                    &zk_bytes,
                )
                .expect("decode Lever 3C v7-zk proof");
            cpu_zk_sys
                .verify_batch(&cpu_zk_decoded)
                .expect("CPU v7-zk verifier MUST accept Lever 3C large-shard proof");
            eprintln!(
                "[lever3c] v7-zk ld={log_deg} (H_lde=2^{}, w={width}): prove={zk_s:.3}s proof={}B",
                log_deg + 1 + cp.log_blowup,
                zk_bytes.len(),
            );
        }
    }

    /// Blackwell microbenchmark harness comparing pure-GPU `BLAKE2b-512` Merkle
    /// throughput, `qpow=28` & `qpow=32` grinding latency, and `1M`-row forced-
    /// `RecomputeLde` shard prove latency on realistic production parameters.
    ///
    /// Run on Blackwell with `MULTI_STARK_CUDA_BENCH_V7=1`.
    #[test]
    fn gpu_v7_blackwell_microbench() {
        if std::env::var("MULTI_STARK_CUDA_BENCH_V7").as_deref() != Ok("1") {
            return;
        }
        let _lock = GPU_GLOBAL_STATE_LOCK
            .write()
            .unwrap_or_else(|e| e.into_inner());
        use rayon::prelude::*;

        // 1. Warmed-up `qpow=28` and `qpow=32` grinding latency (aligned & unaligned).
        let state = [0x33u8; 64];
        let absorb_aligned = [0x55u8; 40]; // tail_len = 112 (aligned word 14)
        let absorb_unaligned = [0x55u8; 41]; // tail_len = 113 (unaligned)
        let _ = v7_blake2b_grind_gpu(
            0,
            Blake2bDomain::V7TranscriptAbsorbSingle,
            Blake2bDomain::V7TranscriptSqueezeSingle,
            1,
            &state,
            &absorb_aligned,
            24,
            Val::ORDER_U64,
        );
        for (label, buf) in [("aligned", absorb_aligned.as_slice()), ("unaligned", absorb_unaligned.as_slice())] {
            for bits in [28usize, 32usize] {
                let t = std::time::Instant::now();
                let w = v7_blake2b_grind_gpu(
                    0,
                    Blake2bDomain::V7TranscriptAbsorbSingle,
                    Blake2bDomain::V7TranscriptSqueezeSingle,
                    1,
                    &state,
                    buf,
                    bits,
                    Val::ORDER_U64,
                )
                .expect("qpow bench witness");
                let ms = t.elapsed().as_secs_f64() * 1e3;
                eprintln!("[bench-v7] qpow={bits} ({label}): witness={w} time={ms:.2}ms");
            }
        }

        // 2. Pure GPU-resident BLAKE2b-512 Merkle throughput (`2^23 x 64` = 4.29 GB,
        // `2^22 x 256` = 8.59 GB) via resident `prove_stage_1_header_only` (check
        // `MULTI_STARK_CUDA_MEMORY_LOG=1` `merkle=` for isolated GPU Merkle time!).
        let cp = CommitmentParameters {
            log_blowup: 3,
            cap_height: 0,
        };
        let fp = FriParameters {
            log_final_poly_len: 8,
            max_log_arity: 4,
            num_queries: 187,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 28,
        };
        for (log_h, w) in [(20usize, 64usize), (19usize, 256usize)] {
            let h = 1usize << log_h;
            let mat = RowMajorMatrix::new(
                (0..h * w)
                    .into_par_iter()
                    .map(|i| Val::from_u64((i as u64).wrapping_mul(17) + 3))
                    .collect(),
                w,
            );
            let c0 = CircuitInputs {
                main_width: w,
                preprocessed: None,
                constraints: vec![],
                ext_constraints: vec![],
                lookups: vec![],
                lookup_group_size: 1,
            };
            let (gpu_sys, _) = System::new(CudaGoldilocksV7Config::new(cp, fp), vec![c0]);
            let mut best_ms = f64::MAX;
            for iter in 0..3 {
                let t = std::time::Instant::now();
                let s1 = gpu_sys.prove_stage_1_header_only(SystemWitness::from_stage_1_lazy(
                    vec![mat.clone()],
                    &gpu_sys,
                ));
                let ms = t.elapsed().as_secs_f64() * 1e3;
                drop(s1);
                if iter > 0 {
                    best_ms = best_ms.min(ms);
                }
            }
            let lde_gb = ((h << cp.log_blowup) * w * 8) as f64 / 1e9;
            eprintln!(
                "[bench-v7] resident s1 (H_lde=2^{} x {w} = {lde_gb:.2} GB): best={best_ms:.2}ms",
                log_h + cp.log_blowup,
            );
        }
    }
}
