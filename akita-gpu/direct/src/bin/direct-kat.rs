//! Interoperability vectors. No authorization or arithmetic proof is produced.
//! Statement and VK labels are from the public release fixture set.
//! The column stream, arithmetic length and transcript below are synthetic.
use certi_akita_direct::{
    commit, evaluate, lane, prepare_opening, wire::leaf, Digest, Input, OpeningRequestV1, Profile,
    Result, E, F, Q,
};
use certi_akita_direct::{
    native::{Layout, Pins},
    reduction, tail,
};
use jolt_field::Ring;
use std::{fs, path::Path, time::Instant};

const CASES: [(&str, Profile, usize, usize); 6] = [
    ("base-a", Profile::A26, 14336, 122803712),
    ("arithmetic-a", Profile::A27, 14368, 133250048),
    ("containers-a", Profile::A27, 14368, 185680384),
    ("base-c", Profile::C30, 17344, 950237184),
    ("leaf-a", Profile::A26, 14336, 120556032),
    ("leaf-c", Profile::C30, 17344, 922058240),
];

fn fixture_key(a: Profile) -> Digest {
    // These pins select a fixture role only. Production selects its own trusted key.
    let raw=match a{
        Profile::C30=>"25061fbadd208cde64a0ed9ee81698f2a80986672179f8800134775e144c7a753d56290697b4a8c0be231de05c7c43bab675e589fc1f5af81b2ecdf015503bb1",
        _=>"e209df0207e6dae90404d94889a26f2e2ce937fd8f5b515f45214614d760b085d6b753b9b619e85b139d9ca5c0001dd27b1dea24b2a835a4391868164eeffe2d",
    };
    std::array::from_fn(|i| u8::from_str_radix(&raw[2 * i..2 * i + 2], 16).unwrap())
}

fn fixture_pins(a: Profile) -> Pins {
    let (program,key)=match a{
        Profile::C30=>("4449570bc57311b3a22052d23e58a6d11ba4c9277cfffb74393ebe9668dce98bac6a8cadabe786043527fad5e8dbcfea0dbd1e993f8c22acbf2971bbc0f5a745","02bc426305cc9f7acb8496087c8b0a59bc3aca92be9c57674012f73700154c0da5e0f478d5dbdf56ff682240097ed2d78b69e725e484e216956107c934a335cd"),
        _=>("08bea4a6dcd6fcf7cdb06bf64b3c66c8d7e1b1640af12a618614d4f8f267cb05183b9fa3bc76a224e655ef827aac6fa3c4a92239dfe1858a24d39b83ef70683e","0f9af98315fda1179b18f997ddd4d56cba9947b2798212e68c2b7cde2c9b23ea33776c75283f27a452576e7ae439a32ad9af6bb083b12a57b0f8a460c824efea"),
    };
    let decode = |raw: &str| {
        std::array::from_fn(|i| u8::from_str_radix(&raw[2 * i..2 * i + 2], 16).unwrap())
    };
    Pins {
        profile: a,
        vk_auth: fixture_key(a),
        package_id: decode(program),
        standalone: decode(key),
    }
}

fn layout(live: usize) -> Result<Layout> {
    let (rank, lookups) = match live {
        122803712 => (65403392, 79692288),
        133250048 => (71552000, 86466048),
        185680384 => (93270016, 125912064),
        950237184 => (601826816, 558874624),
        120556032 => (63767552, 78384640),
        922058240 => (574578688, 548123136),
        _ => return Err("unregistered layout".into()),
    };
    Ok(Layout {
        live,
        rank,
        lookups,
    })
}

fn check(
    a: Profile,
    source: &Path,
    dir: &Path,
    arith: usize,
    old_live: usize,
    mode: &str,
) -> Result<()> {
    let read = |name: &str| fs::read(source.join(name));
    let statement = read("statement")?;
    let expected: Digest = read("statement.digest64")?.as_slice().try_into()?;
    let claims = read("claims")?;
    let claim = leaf(&statement, &expected, &claims)?;
    let vk_auth = fixture_key(a);
    assert_eq!(claim.as_slice(), read("claim.digest64")?);
    assert_eq!(vk_auth.as_slice(), read("vk_auth.digest64")?);
    let heights = read("heights")?;
    assert_eq!(heights.len(), a.heights());
    assert_eq!(read("arithmetic")?.len(), arith);
    let stock = read("request")?;
    let tag = match a {
        Profile::A26 => b"IXALFA01",
        Profile::A27 => b"IXALFA02",
        Profile::C30 => b"IXALFC01",
    };
    assert_eq!(stock.len(), 360 + 16 * (a.nv() + 1));
    assert_eq!(&stock[..8], b"IXOPREQ1");
    assert_eq!(&stock[8..16], tag);
    assert_eq!(stock[16..20], [1, a.nv() as u8, a.rank(), a.lookup()]);
    assert_eq!(stock[20..24], (a.heights() as u32).to_le_bytes());
    assert_eq!(stock[24..28], (arith as u32).to_le_bytes());
    assert_eq!(stock[28..36], (old_live as u64).to_le_bytes());
    assert_eq!(stock[36..40], [0; 4]);
    assert_eq!(stock[40..104], expected);
    assert_eq!(stock[104..168], vk_auth);
    assert_eq!(stock[168..232], claim);
    assert_eq!(
        stock[232..],
        [
            read("root")?,
            read("point")?,
            read("session")?,
            read("value")?
        ]
        .concat()
    );
    if matches!(mode, "--handoff" | "--handoff-b2") {
        // Public arithmetic output shared by the native team. The independent
        // expected bindings and shape come from the separate v1 set.
        let get = |name: &str| fs::read(dir.join(name));
        assert_eq!(statement, get("statement")?);
        assert_eq!(heights, get("heights")?);
        let old_context = read("context")?;
        let arithmetic = get("arithmetic")?;
        assert_eq!(arithmetic.len(), arith * 2);
        for limb in arithmetic.chunks_exact(16) {
            assert!(u128::from_le_bytes(limb.try_into()?) < Q);
        }
        let wide = mode == "--handoff-b2";
        if dir.join("tail.bin").exists() != dir.join("pending3.bin").exists() {
            return Err("incomplete tail handoff".into());
        }
        let x = if wide {
            let pins = fixture_pins(a);
            let x = pins.input(layout(old_live)?, &heights, expected, &statement, &claims)?;
            assert_eq!(&x.context[52..116], &pins.package_id);
            assert_eq!(&x.context[124..188], &pins.standalone);
            assert_eq!(x.context.len(), old_context.len() + 32);
            for name in [
                "reduction.bin",
                "pending.bin",
                "fold2.bin",
                "pending2.bin",
                "line.bin",
                "trace.bin",
            ] {
                if !dir.join(name).is_file() {
                    return Err(format!("missing full-width segment {name}").into());
                }
            }
            x
        } else {
            Input {
                profile: a,
                live: old_live,
                arithmetic_size: arithmetic.len(),
                statement: expected,
                vk_auth,
                claim,
                context: old_context.clone(),
            }
        };
        assert_eq!(x.context, get("context")?);
        assert_eq!(x.prefix()?.as_slice(), get("prefix")?);
        let cm = get("cm")?.as_slice().try_into()?;
        let op = get("opening")?.as_slice().try_into()?;
        assert_eq!(x.root(&cm)?.as_slice(), get("root")?);
        let request = get("request")?;
        let q = x.parse_fixture(&cm, &request)?;
        if wide {
            let old = Input {
                context: old_context,
                ..x.clone()
            };
            assert!(old.parse_fixture(&cm, &request).is_err());
            for off in [52, 83, 84, 115, 124, 155, 156, 187, x.context.len() - 1] {
                let mut changed = x.clone();
                changed.context[off] ^= 1;
                assert!(changed.parse_fixture(&cm, &request).is_err());
            }
            println!("full-width package context={} B", x.context.len());
        }
        assert!(x.parse_fixture(&cm, &stock).is_err());
        let seed = q.fold_seed(&x, &op)?;
        assert_eq!(seed.as_slice(), get("fold-seed")?);
        let subtotal = a.heights() + arithmetic.len() + 256 + reduction::size(a);
        println!("{a:?} real handoff nv={} live={old_live} arithmetic={} subtotal={subtotal} full proof pending",a.nv(),arithmetic.len());
        if dir.join("reduction.bin").exists() {
            let proof = get("reduction.bin")?;
            assert_eq!(proof[..256], op);
            let p = reduction::replay(&x, &cm, &q, &proof)?;
            assert_eq!(p.bytes()?, get("pending.bin")?);
            if dir.join("fold2.bin").exists() {
                let second = get("fold2.bin")?;
                let next = certi_akita_direct::second::replay(&x, &cm, &q, &proof, &second)?;
                assert_eq!(next.bytes()?, get("pending2.bin")?);
                println!("matched second reduction, pending nv={}", next.point.len());
                if dir.join("line.bin").exists() {
                    let line = get("line.bin")?;
                    let claim = certi_akita_direct::trace_line::replay(
                        &x, &cm, &q, &proof, &second, &line,
                    )?;
                    assert_eq!(claim.bytes()?, get("trace.bin")?);
                    if dir.join("tail.bin").exists() {
                        let raw = get("tail.bin")?;
                        let out = tail::replay(&x, &cm, &q, &proof, &second, &line, &raw)?;
                        assert_eq!(out.bytes()?, get("pending3.bin")?);
                        println!("packed tail={} pending nv={}", raw.len(), out.point.len());
                    }
                    println!(
                        "matched trace switch, packed coordinates={}",
                        claim.point.len()
                    );
                }
            }
            println!(
                "matched handoff reduction with {} pending variables",
                p.point.len()
            );
        }
        return Ok(());
    }
    let n = a.width() * 1024 + 3;
    let mut words = vec![0u128; n];
    for (i, z) in [
        (0, 1),
        (3, Q - 1),
        (1023, 1 << 123),
        (1024, Q / 2),
        (n - 1, Q - 2),
    ] {
        words[i] = z;
    }
    let x = Input {
        profile: a,
        live: n,
        arithmetic_size: 2 * arith,
        statement: expected,
        vk_auth,
        claim,
        context: [b"Ix.Akita.Direct.TestV1".as_slice(), &heights].concat(),
    };
    let start = Instant::now();
    let (cm, root) = commit(&x, words.iter().copied())?;
    let elapsed = start.elapsed();
    let point: Vec<E> = (0..a.nv())
        .map(|i| E::new(F::from_u64(i as u64 + 3), F::from_u64(7)))
        .collect();
    let value = evaluate(&x, &point, words.iter().copied())?;
    let session = *blake2b_simd::Params::new()
        .hash_length(64)
        .personal(b"IX.Akita.KAT0001")
        .hash(&root)
        .as_array();
    let q = OpeningRequestV1 {
        root,
        point,
        session,
        value,
    };
    let raw = q.encode(&x)?;
    assert_eq!(x.parse_fixture(&cm, &raw)?, q);
    let time = Instant::now();
    let (op, seed) = prepare_opening(&x, &cm, &q, words.iter().copied())?;
    let opening_time = time.elapsed();
    let mut lanes = Vec::with_capacity(256 * a.width());
    for i in 0..a.width() {
        let v = lane(&seed, i)?;
        assert_eq!(v.iter().filter(|&&x| x != 0).count(), 64);
        lanes.extend(v.map(|s| s as u8));
    }
    // Independent negative controls for the wire reader and for transcript binding.
    let rejects = |b: &[u8]| x.parse_fixture(&cm, b).is_err();
    assert!(rejects(&stock) && rejects(&raw[1..]) && rejects(&[&raw[..], &[0]].concat()));
    let mut widened = stock.clone();
    widened.resize(raw.len(), 0);
    assert!(rejects(&widened));
    for i in 0..296 {
        let mut bad = raw.clone();
        bad[i] ^= 1;
        assert!(rejects(&bad));
    }
    for at in (296..296 + 32 * a.nv())
        .step_by(16)
        .chain([raw.len() - 32, raw.len() - 16])
    {
        let mut bad = raw.clone();
        bad[at..at + 16].copy_from_slice(&Q.to_le_bytes());
        assert!(rejects(&bad));
    }
    for i in [
        296,
        296 + 16,
        raw.len() - 96,
        raw.len() - 33,
        raw.len() - 32,
        raw.len() - 16,
    ] {
        let mut alt = raw.clone();
        alt[i] ^= 1;
        let other = x.parse_fixture(&cm, &alt)?;
        assert_ne!(other, q);
        assert_ne!(other.fold_seed(&x, &op)?, seed);
    }
    let mut wrong = x.clone();
    wrong.context[0] ^= 1;
    assert!(wrong.parse_fixture(&cm, &raw).is_err());
    let mut bad = cm;
    bad[..16].copy_from_slice(&Q.to_le_bytes());
    assert!(x.parse_fixture(&bad, &raw).is_err());
    for i in 0..16 {
        for j in [0, 4] {
            let mut b = claims.clone();
            b[32 + i * 8 + j] ^= 1;
            assert!(leaf(&statement, &expected, &b).is_err());
        }
    }
    fs::create_dir_all(dir)?;
    for (file, bytes) in [
        ("cm.bin", &cm[..]),
        ("root.bin", &root),
        ("v1.bin", &raw),
        ("opening.bin", &op),
        ("fold-seed.bin", &seed),
        ("lanes.bin", &lanes),
        ("context.bin", &x.context),
    ] {
        fs::write(dir.join(file), bytes)?;
    }
    println!(
        "{a:?} nv={} bytes={} live={n} commit={elapsed:.3?} prepare={opening_time:.3?} lanes={} OK",
        a.nv(),
        raw.len(),
        a.width()
    );
    if matches!(mode, "--tail" | "--check-tail" | "--prefix-tail") {
        let started = Instant::now();
        if mode == "--prefix-tail" {
            let all = tail::prove_all(&x, &cm, &q, &op, words.iter().copied())?;
            fs::write(dir.join("reduction.bin"), &all.first)?;
            fs::write(dir.join("fold2.bin"), &all.second)?;
            fs::write(dir.join("line.bin"), &all.line)?;
            fs::write(dir.join("tail.bin"), &all.tail)?;
            let p = reduction::replay(&x, &cm, &q, &all.first)?;
            let next = certi_akita_direct::second::replay(&x, &cm, &q, &all.first, &all.second)?;
            let packed = certi_akita_direct::trace_line::replay(
                &x, &cm, &q, &all.first, &all.second, &all.line,
            )?;
            fs::write(dir.join("pending.bin"), p.bytes()?)?;
            fs::write(dir.join("pending2.bin"), next.bytes()?)?;
            fs::write(dir.join("trace.bin"), packed.bytes()?)?;
        }
        let first = fs::read(dir.join("reduction.bin"))?;
        let second = fs::read(dir.join("fold2.bin"))?;
        let line = fs::read(dir.join("line.bin"))?;
        if mode == "--tail" {
            let proof = tail::prove(&x, &cm, &q, &first, &second, &line, words.iter().copied())?;
            fs::write(dir.join("tail.bin"), proof)?;
        }
        let proof = fs::read(dir.join("tail.bin"))?;
        let produced = started.elapsed();
        let clock = Instant::now();
        let out = tail::replay(&x, &cm, &q, &first, &second, &line, &proof)?;
        let replayed = clock.elapsed();
        let expected = dir.join("pending3.bin");
        if mode != "--check-tail" {
            fs::write(&expected, out.bytes()?)?;
        }
        assert_eq!(fs::read(expected)?, out.bytes()?);
        let subtotal = x.profile.heights() + x.arithmetic_size + cm.len()
            + first.len() + second.len() + line.len() + proof.len();
        assert!(subtotal < 100000);
        assert!(tail::replay(&x, &cm, &q, &first, &second, &line, &proof[1..]).is_err());
        let mut changed = proof.clone();
        changed[520..528].fill(255);
        assert!(tail::replay(&x, &cm, &q, &first, &second, &line, &changed).is_err());
        changed = proof.clone();
        changed[264..280].copy_from_slice(&Q.to_le_bytes());
        assert!(tail::replay(&x, &cm, &q, &first, &second, &line, &changed).is_err());
        println!(
            "tail={} prefix={} pending_nv={} mode={} produce={:.3?} replay={:.3?} terminal pending",
            proof.len(), subtotal, out.point.len(), mode, produced, replayed
        );
        return Ok(());
    }
    if matches!(mode, "--line" | "--check-line" | "--prefix") {
        use certi_akita_direct::trace_line;
        if mode == "--prefix" {
            let prefix = trace_line::prove_all(&x, &cm, &q, &op, words.iter().copied())?;
            let p = reduction::replay(&x, &cm, &q, &prefix.first)?;
            let p2 =
                certi_akita_direct::second::replay(&x, &cm, &q, &prefix.first, &prefix.second)?;
            fs::write(dir.join("reduction.bin"), prefix.first)?;
            fs::write(dir.join("fold2.bin"), prefix.second)?;
            fs::write(dir.join("pending.bin"), p.bytes()?)?;
            fs::write(dir.join("pending2.bin"), p2.bytes()?)?;
            fs::write(dir.join("line.bin"), prefix.line)?;
        }
        let first = fs::read(dir.join("reduction.bin"))?;
        let second = fs::read(dir.join("fold2.bin"))?;
        let proof_file = dir.join("line.bin");
        let out_file = dir.join("trace.bin");
        if mode == "--line" {
            let message = trace_line::prove(&x, &cm, &q, &first, &second, words.iter().copied())?;
            fs::write(&proof_file, &message)?;
        }
        let proof = fs::read(proof_file)?;
        let c = trace_line::replay(&x, &cm, &q, &first, &second, &proof)?;
        if mode != "--check-line" {
            fs::write(&out_file, c.bytes()?)?;
        }
        assert_eq!(c.bytes()?, fs::read(out_file)?);
        println!(
            "line={} coordinates={} packed claim pending",
            proof.len(),
            c.point.len()
        );
        return Ok(());
    }
    if matches!(mode, "--fold-two" | "--check-two" | "--both") {
        use certi_akita_direct::second;
        if mode == "--both" {
            let (first, next) = second::prove_both(&x, &cm, &q, &op, words.iter().copied())?;
            let prev = reduction::replay(&x, &cm, &q, &first)?;
            fs::write(dir.join("reduction.bin"), first)?;
            fs::write(dir.join("pending.bin"), prev.bytes()?)?;
            fs::write(dir.join("fold2.bin"), next)?;
        }
        let first = fs::read(dir.join("reduction.bin"))?;
        let file = dir.join("fold2.bin");
        if mode == "--fold-two" {
            fs::write(
                &file,
                second::prove(&x, &cm, &q, &first, words.iter().copied())?,
            )?;
        }
        let proof = fs::read(file)?;
        let p = second::replay(&x, &cm, &q, &first, &proof)?;
        let output = dir.join("pending2.bin");
        if mode != "--check-two" {
            fs::write(&output, p.bytes()?)?;
        }
        assert_eq!(fs::read(output)?, p.bytes()?);
        let mut bad = proof.clone();
        let last = bad.len() - 1;
        bad[last] ^= 1;
        assert!(second::replay(&x, &cm, &q, &first, &bad).is_err());
        assert!(second::replay(&x, &cm, &q, &first, &proof[..last]).is_err());
        let mut changed = first.clone();
        changed[520] ^= 1;
        assert!(second::replay(&x, &cm, &q, &changed, &proof).is_err());
        println!(
            "fold2={} total_reduction={} pending_nv={} full proof pending",
            proof.len(),
            proof.len() + first.len(),
            p.point.len()
        );
        return Ok(());
    }
    if !mode.is_empty() {
        let file = dir.join("reduction.bin");
        let reduction = match mode {
            "--reduce" => {
                let out = reduction::prove(&x, &cm, &q, &op, words.iter().copied())?;
                fs::write(&file, &out)?;
                out
            }
            "--replay" => fs::read(&file)?,
            _ => return Err("expected --reduce or --replay".into()),
        };
        let pending = reduction::replay(&x, &cm, &q, &reduction)?;
        let wire = pending.bytes()?;
        let next = dir.join("pending.bin");
        if mode == "--reduce" {
            fs::write(&next, &wire)?;
        }
        assert_eq!(wire, fs::read(&next)?);
        let r = reduction.len();
        assert!(reduction::replay(&x, &cm, &q, &reduction[..r - 1]).is_err());
        assert!(reduction::replay(&x, &cm, &q, &[&reduction[..], &[0]].concat()).is_err());
        for i in [
            0,
            256,
            264,
            520,
            520 + 4 * (a.width().ilog2() as usize + 16),
            r - 33,
            r - 1,
        ] {
            let mut bad = reduction.clone();
            bad[i] ^= 1;
            assert!(reduction::replay(&x, &cm, &q, &bad).is_err());
        }
        let mut bad = q.clone();
        bad.session[63] ^= 1;
        assert!(reduction::replay(&x, &cm, &bad, &reduction).is_err());
        println!(
            "direct prefix bytes={r} pending nv={} opening still required",
            pending.point.len()
        );
    }
    Ok(())
}

fn main() -> Result<()> {
    let argv: Vec<_> = std::env::args_os().collect();
    if !matches!(argv.len(), 3 | 5) {
        return Err("usage direct-kat SESSION-A OUTPUT [--reduce|--replay|--handoff|--handoff-b2|--both|--prefix|--line|--check-line|--tail|--check-tail|--prefix-tail|--fold-two|--check-two CASE]".into());
    }
    let mode = if argv.len() == 5 {
        argv[3].to_str().ok_or("invalid operation")?
    } else {
        ""
    };
    if argv.len() == 5 && !CASES.iter().any(|c| argv[4] == c.0) {
        return Err("unknown case".into());
    }
    for (name, profile, arith, old_live) in CASES {
        if argv.len() == 5 && argv[4] != name {
            continue;
        }
        println!("fixture {name}");
        check(
            profile,
            &Path::new(&argv[1]).join("v1").join(name),
            &Path::new(&argv[2]).join(name),
            arith,
            old_live,
            mode,
        )?;
    }
    Ok(())
}
