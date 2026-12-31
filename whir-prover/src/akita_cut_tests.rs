//! Public regression inputs live outside the repository. The historical
//! comparison keys below are deliberately confined to this test module.
use super::*;
use std::{env, fs, path::PathBuf};

fn read(dir: &str, name: &str) -> Vec<u8> {
    let path = PathBuf::from(env::var_os(dir).expect(dir)).join(name);
    fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

#[test]
#[ignore = "set AKITA_INIT_HOP25 to the pinned A Init fixture directory"]
fn init_hop25() {
    let get = |name| read("AKITA_INIT_HOP25", name);
    let root = get("aggr.vk.bin");
    let original = get("root_claims.bin");
    let key = get("hop25.vk.bin");
    let body = get("hop25_v7_envelope.bin");
    let claims = get("hop25_claims.bin");
    let check = measure_hop25_execution;
    let n = check(&root, &original, &key, &body, &claims).unwrap();
    assert_eq!((n.v7_rows, n.v7_lookups), (210_239_488, 5_487_198_208));
    assert_eq!(
        (n.steps, n.macros, n.log_n, n.runtime_compressions),
        (16_399_618, 22_293_264, 27, 45_656)
    );
    let change = |data: &[u8], offset: usize| {
        let mut bytes = data.to_vec();
        bytes[offset] ^= 1;
        bytes
    };
    for i in [0, 8, 16, 159] {
        assert!(check(&root, &change(&original, i), &key, &body, &claims).is_err());
    }
    for i in [0, 8, 16, 24, 152, 175] {
        assert!(check(&root, &original, &key, &body, &change(&claims, i)).is_err());
    }
    for i in [0, 1, 13, 77, body.len() - 1] {
        assert!(check(&root, &original, &key, &change(&body, i), &claims).is_err());
    }
    assert!(check(&change(&root, 6), &original, &key, &body, &claims).is_err());
    assert!(check(&root, &original, &change(&key, 6), &body, &claims).is_err());
    assert!(check(&root, &original, &key, &body[141..], &claims).is_err());
    let pin = digest64_to_bytes(&digest64_from_hex(HOP25_TILING2_V7_A_VK64_HEX));
    assert!(measure_akita_execution(&key, &body, &claims, &pin).is_err());
}

#[test]
#[ignore = "set AKITA_69_ROOT and AKITA_69_HOP25 to the historical Mathlib pair"]
fn archived_mathlib_cuts() {
    // The old pair represents one claim at two boundaries. These are
    // measurements of a historical key, outside the current Ix A/C pins.
    let root = |name| read("AKITA_69_ROOT", name);
    let hop = |name| read("AKITA_69_HOP25", name);
    let key = root("aggr.vk.bin");
    let raw = root("root_v7_proof.bin");
    let original = root("root_claims.bin");
    let narrow_key = hop("hop25.vk.bin");
    let envelope = hop("hop25_v7_envelope.bin");
    let narrow = hop("hop25_claims.bin");
    assert_eq!(original, hop("root_claims.bin"));
    assert_eq!(narrow, narrow_claim(&original).unwrap());
    assert!(measure_hop25_execution(&key, &original, &narrow_key, &envelope, &narrow).is_err());
    let sys = decode_v7_key_bytes(&key, true).unwrap();
    let auth = sys.vk_auth_digest_64();
    assert_eq!(
        auth,
        digest64_from_hex(
            "6b101f989ab8574903e460b92159a059063d1740e06150fbac5bd1cd4a94c274ce53c3f655bef3b1712a648eca442eb24e0692af0c8d430c09490b1278229b25"
        )
    );
    assert!(paired_auth(auth).is_err());
    let proof = decode_v7_pinned_batch_proof(&raw).unwrap();
    let (expected, claim) = original_claim(&original).unwrap();
    let (v7_rows, v7_lookups) =
        check_profile(&sys, &proof, &expected, Profile::FixedCSizing).unwrap();
    let (scalars, ext) = encode_hop3_witness_tapes(&sys, &proof, true).unwrap();
    let direct = wide::WideInstance::new(Input {
        v7_rows,
        v7_lookups,
        vk_auth: auth,
        claim,
        extended: true,
        messages: proof.messages.len(),
        max_message_args: proof
            .messages
            .iter()
            .map(|m| m.args.len())
            .max()
            .unwrap_or(0),
        scalars,
        ext,
    })
    .unwrap();
    let narrow_auth = digest64_from_hex(
        "31fdf5374909de27c6096f7102435983018f9ba0617ac1688d9a3b8290a1b47e51bc7ad4b32b66eb5d6a2e126845c7499202504fbcb91c673d4593882959d7f3",
    );
    let words: Vec<_> = narrow[16..]
        .chunks_exact(8)
        .map(|b| val_from_le_bytes(b.try_into().unwrap()).unwrap())
        .collect();
    let input = prepare_checked(
        &narrow_key,
        &envelope,
        &words,
        v7_claim_digest64(&narrow[16..]),
        narrow_auth,
        Profile::Hop25Sizing,
    )
    .unwrap();
    let after = wide::WideInstance::new(input).unwrap();
    let (d, a) = (direct.execution(), after.execution());
    assert_eq!(
        (d.steps, d.macros, d.log_n, d.runtime_compressions),
        (198_413_309, 229_242_405, 30, 222_439)
    );
    assert_eq!(
        (a.steps, a.macros, a.log_n, a.runtime_compressions),
        (16_435_136, 22_353_562, 27, 45_866)
    );
    for (cut, instance) in [("direct", direct), ("hop25", after)] {
        let n = instance.execution();
        println!(
            "archived cut={cut} steps={} macros={} log_n={} runtime_b2={} ram={} lookups={} inner_rows={} rom_len={} messages={}",
            n.steps,
            n.macros,
            n.log_n,
            n.runtime_compressions,
            n.memory_cells,
            n.v7_lookups,
            n.v7_rows,
            n.rom_len,
            n.messages
        );
        if env::var("AKITA_REPLAY_CUTS").as_deref() == Ok("1") {
            let t = std::time::Instant::now();
            let stats = instance.check(&[]).unwrap();
            println!(
                "wide cut={cut} checked_macros={} replay_ms={:.3}",
                stats.total_macros,
                t.elapsed().as_secs_f64() * 1e3
            );
        }
    }
}
