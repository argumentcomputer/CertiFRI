"""Run on a clean, disposable checkout of Akita 3bb2915 using Rust 1.99.1.

The example uses the default Keccak backend and logging-transcript. Add
public outputs only after verification. Restore the example on failure.
"""
import hashlib
from pathlib import Path
import struct
import subprocess
import sys

ROW = "611a4ba9a0022741182161760eb8968734980eca2923f84ec1f46bfa89f7d8d1"
EXAMPLE = "f6635ee9a0c617884860ea125bfa6b10ef95388a0af8054e65a93fc98a6d4308"
PREPARE = r'''
    let layout = statement.claims().committed_layout()?;
    let resolved = scheme.schedules().resolve_selection(selection)?;
    let (_, descriptor) = akita_config::transcript_instance_descriptor::<F, Config>(
        setup.expanded.descriptor(), &layout, selection, resolved.schedule(), BasisMode::Lagrange, None,
    )?;
    let root_point = statement.claims().group_point(0)?.to_vec();
'''
EXPORT = r'''
    use akita_serialization::AkitaSerialize;
    use std::fmt::Write as _;
    let dir = std::path::Path::new(&std::env::args_os().nth(1).expect("output directory")).to_owned();
    let group = &commit_output.committed_group;
    let mut public = Vec::new();
    group.serialize_uncompressed(&mut public)?;
    let mut payload = Vec::new();
    for coeff in group.rows().coeffs() {
        coeff.serialize_uncompressed(&mut payload)?;
    }
    let matrix = setup.expanded.shared_matrix().as_field_slice();
    let mut samples = Vec::new();
    for i in [0, 1, 2, 3, 4095, 4096, 4097, 8191, 26623, 65535] {
        matrix[i].serialize_uncompressed(&mut samples)?;
    }
    let mut value = Vec::new();
    evaluation.serialize_uncompressed(&mut value)?;
    std::fs::write(dir.join("proof.bin"), &proof)?;
    std::fs::write(dir.join("row.bin"), selection.row_digest.as_bytes())?;
    std::fs::write(dir.join("group.bin"), public)?;
    std::fs::write(dir.join("payload.bin"), payload)?;
    std::fs::write(dir.join("digest.bin"), group.digest().as_bytes())?;
    std::fs::write(dir.join("seed.bin"), setup.expanded.descriptor().setup_seed.seed)?;
    std::fs::write(dir.join("setup-samples.bin"), samples)?;
    std::fs::write(dir.join("value.bin"), value)?;
    let mut trace = String::new();
    let mut offset = 0;
    for m in akita_transcript::thread_proof_ranges() {
        assert_eq!(offset, m.start);
        let c = m.context;
        let words = c.site_id.chunks_exact(4)
            .map(|w| u32::from_le_bytes(w.try_into().unwrap()).to_string())
            .collect::<Vec<_>>().join("\t");
        writeln!(trace, "{}\t{}\t{}\t{}\t{}", m.start, m.len, c.kind, c.atom_count, words)?;
        offset += m.len;
    }
    assert_eq!(offset, proof.len());
    std::fs::write(dir.join("ranges.tsv"), trace)?;
    std::fs::write(dir.join("descriptor.bin"), &descriptor)?;
    // Replay through the first fold draw on a fresh verifier channel.
    use akita_transcript::{ProofChannel, ProtocolSiteId, VerifierTranscript};
    let mut ch = akita_transcript::new_verifier_channel(TRANSCRIPT_DOMAIN, &proof);
    akita_transcript::bind_instance(&mut ch, &descriptor)?;
    let site = ProtocolSiteId::default(); // diagnostic only
    akita_transcript::public_bytes(&mut ch, site, group.digest().as_bytes())?;
    akita_transcript::public_extensions::<F, F, _>(&mut ch, site, &root_point)?;
    akita_transcript::public_extensions::<F, F, _>(&mut ch, site, &[evaluation])?;
    akita_transcript::receive_field_group::<F>(&mut ch, site, 16)?;
    akita_transcript::receive_nonce(&mut ch)?;
    ch.check_grind(3).expect("invalid work nonce");
    let draw = ch.challenge_message(128, |bytes| Ok(bytes.to_vec()))?;
    std::fs::write(dir.join("root-draw.bin"), draw)?;
'''


def main():
    root = Path(sys.argv[1]).resolve()
    out = Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    path = root / "crates/akita-pcs/examples/quickstart.rs"
    raw = path.read_bytes()
    anchor = b'    println!("Akita proof verified");'
    if hashlib.sha256(raw).hexdigest() != EXAMPLE or raw.count(anchor) != 1:
        raise ValueError("Unexpected upstream quickstart source")
    try:
        verify = b"    verifier.batched_verify("
        path.write_bytes(raw.replace(verify, PREPARE.encode() + verify)
                         .replace(anchor, EXPORT.encode() + anchor))
        subprocess.run(["cargo", "run", "--locked", "--release", "-p", "akita-pcs",
                        "--features", "logging-transcript", "--example", "quickstart", "--",
                        str(out)], cwd=root, check=True)
    finally:
        path.write_bytes(raw)
    if (out / "row.bin").read_bytes().hex() != ROW:
        raise ValueError("Selected an unexpected schedule")
    if int.from_bytes((out / "value.bin").read_bytes(), "little") != 229377:
        raise ValueError("Unexpected multilinear evaluation")
    ranges = (out / "ranges.tsv").read_text().splitlines()
    records = b"".join(struct.pack("<III", *map(int, row.split()[:3])) for row in ranges)
    print(len(ranges), "message ranges", hashlib.sha3_256(records).hexdigest())
    for f in sorted(out.glob("*.bin")):
        print(hashlib.sha256(f.read_bytes()).hexdigest(), f.name, f.stat().st_size)


if __name__ == "__main__":
    main()
