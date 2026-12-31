//! Export the production Hop 3 ROM using the prover's canonical instruction encoder.
use std::{env, fs, io};
use whir_prover::{hop3_v7_aggr_air::build_prog_verify_batch_v7, micro_vm::encode_rom_entry_16b};

fn main() -> io::Result<()> {
    let path = env::args_os().nth(1).expect("provide an output file");
    let batch = build_prog_verify_batch_v7(true);
    assert!(batch.enforce_cdhz25_floor);
    let mut bytes = Vec::with_capacity(16 * batch.prog.len());
    for (pc, &instr) in batch.prog.iter().enumerate() {
        bytes.extend_from_slice(&encode_rom_entry_16b(pc, instr));
    }
    println!(
        "instructions={} memory={}",
        batch.prog.len(),
        batch.mem_size
    );
    for name in [
        "p2_sh_loop",
        "fail",
        "sub_assert_u32_lt",
        "sub_h3_log2_pow2",
        "sub_h3_read_digest16",
        "sub_b2_hash_val_slice",
        "sub_ch_init_from_bytes",
        "sub_b2_feed_blk_w_5pairs",
        "sub_b2_feed_blk_w_8pairs",
        "sub_b2_zero_blk",
        "sub_b2_init",
        "sub_b2_flush_block",
        "sub_b2_push_byte",
        "sub_b2_push_u32_word",
        "sub_b2_push_val",
        "sub_b2_push_u32_le",
        "sub_b2_push_digest_limbs",
        "sub_b2_finalize",
        "sub_h3_u32_lt_bool",
        "sub_v7ch_begin",
        "sub_v7ch_observe_val",
        "sub_b2_push_digest_h",
        "sub_v7ch_observe_digest_limbs",
        "sub_v7ch_observe_ext5",
        "sub_v7ch_flush",
    ] {
        println!("{name}={}", batch.labels[name]);
    }
    fs::write(path, bytes)
}
