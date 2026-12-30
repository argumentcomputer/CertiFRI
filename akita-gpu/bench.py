"""Differential Akita proof benchmark. Run in the pinned schedule directory's workspace."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess


# SHA-256 of proof.bin from separate 3bb2915 CPU builds.
PROOFS = {
    "keccak": {
        14: "e7526e76e567c0d34ac872ed4f343bbb44027d89db37114bbd60049bed1af28c",
        20: "4719ab3c00394fea27f61f9c64a06e0dcf162f2dc9a0e4abfa7f6a99aecb409b",
        24: "ec7cb7bcb7b994dd793d1db36ba37dc8ea6f16d24a293d91ba794dfa624481ce",
        26: "e46d5bfe39a7dd36ee3efab1e2ad0ddd4b99dfd5660d2c06cff9f931c9b9bd51",
        28: "ff7830c01000a5205808a595e60217a7f434b2488f8d702f3343587bd8d102c6",
    },
    "blake2b": {
        14: "0868d2f75add29670ca39c0f87d42caae9ab529d6aac237f00adb3d2d120f95d",
        20: "a75060c55f8576143cc01f16245b89e57fb0445d072ed8170475a9ad047f03f6",
        24: "34e55281c306f868342c0ed546458d503b84a908785006329d4fdedb62bd8d38",
        26: "c7a9f9c29beeead2c4d67246bf6218fc4a7e9d5c2ebbcec7965f92e1fdbc54fe",
        28: "28cc0c6b8746b4709f57b243db2581c957f5a4e5cdd017fab9aad9d09d29a06e",
    },
}
# The recursive 20-variable BLAKE2b vector needs two additional probes
# at its last fold. Count attempts separately from range and lane calls.
FOLD_CALLS = {
    "keccak": {14: 6, 20: 3, 24: 7, 26: 7, 28: 7},
    "blake2b": {14: 6, 20: 5, 24: 7, 26: 7, 28: 7},
}
SUMCHECK_CALLS = {14: (2, 6), 20: (1, 8), 24: (3, 17), 26: (2, 18), 28: (3, 21)}
OUTPUTS = ("group.bin", "payload.bin", "row.bin", "value.bin", "proof.bin")


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def device_idle():
    processes = subprocess.check_output([
        "nvidia-smi", "--query-compute-apps=pid,process_name", "--format=csv,noheader"
    ], text=True).strip()
    check(not processes, f"GPU already in use by {processes}")


def measure(exe, dest, nv, count, mode, stream, transcript):
    env = os.environ.copy()
    for key in ("COMMIT", "FOLD", "SUMCHECK"):
        env[f"AKITA_GPU_{key}"] = "1"
    env["AKITA_GPU_CHECK"] = "1" if mode == "check" else "0"
    env["AKITA_GPU_RETAIN"] = "0" if stream else "1"
    if mode != "cpu":
        device_idle()
    log = dest.with_suffix(".log")
    with log.open("x") as handle:
        result = subprocess.run([exe, str(nv), dest, "open", str(count)],
                                stdout=handle, stderr=subprocess.STDOUT, env=env)
    check(result.returncode == 0, f"{mode} failed. See {log}")
    text = log.read_text()
    chunks = re.split(rf"^nv={nv} run=\d+$", text, flags=re.MULTILINE)
    check(len(chunks) == count + 1, f"wrong repetition count in {log}")
    rows = []
    folds = FOLD_CALLS[transcript][nv]
    ranges, lanes = SUMCHECK_CALLS[nv]
    proof_hash = PROOFS[transcript][nv]
    for index, part in enumerate(chunks[1:]):
        context = f"{mode} nv={nv} run={index}"
        check("verified=true rejected_claim=true rejected_proof=true" in part, context)
        if mode == "cpu":
            check("cuda_" not in part, f"reference used CUDA in {context}")
        else:
            stages = re.findall(r"^cuda_commit stage=(\w+)", part, flags=re.MULTILINE)
            check(stages == ["A", "B", "F1", "F2"] and "stages=4 retained=true" in part, context)
            check(part.count("cuda_fold d=") == folds, f"unexpected fold count in {context}")
            check(part.count("cached=true") == int(not stream), f"unexpected digit reuse in {context}")
            check(part.count("cuda_range live=") == ranges, f"missing range sessions in {context}")
            check(part.count("cuda_lane live=") == lanes, f"missing lane reductions in {context}")
            if mode == "check":
                check("retained_state_matches_cpu=true" in part, context)
                check(part.count("cuda_fold checked_coefficients=") == folds, context)
                check(part.count("check=true") == ranges, context)
        folder = dest if count == 1 else dest / str(index)
        proof = (folder / "proof.bin").read_bytes()
        check(sha256(proof).hexdigest() == proof_hash, f"proof digest changed in {context}")
        for name in OUTPUTS:
            original = dest.parent / "cpu" / "0" / name
            check(original.read_bytes() == (folder / name).read_bytes(), f"{name} differs in {context}")
        timings = {k: float(v) for k, v in re.findall(r"\b(commit|open|verify)_ms=([0-9.]+)", part)}
        check(len(timings) == 3, f"incomplete timings in {context}")
        timings["prove"] = round(timings["commit"] + timings["open"], 3)
        rows.append(timings)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", type=Path, required=True)
    parser.add_argument("--gpu", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True, help="new directory")
    parser.add_argument("--samples", type=int, default=5, help="warm runs after one cold run")
    parser.add_argument("--transcript", choices=PROOFS, default="keccak",
                        help="must match the transcript compiled into both binaries")
    parser.add_argument("--nv", nargs="+", type=int, choices=SUMCHECK_CALLS, default=list(SUMCHECK_CALLS))
    parser.add_argument("--check", action="store_true", help="also check intermediate GPU values")
    parser.add_argument("--stream", action="store_true", help="re-upload the source for its fold")
    args = parser.parse_args()
    if not 1 <= args.samples <= 100:
        parser.error("samples must be between 1 and 100")
    if len(set(args.nv)) != len(args.nv):
        parser.error("duplicate nv")
    os.environ.setdefault("RAYON_NUM_THREADS", "16")
    args.output.mkdir(parents=True)
    print("nv backend proof_bytes cold_prove_ms commit_ms open_ms prove_ms verify_ms", flush=True)
    for nv in args.nv:
        dest = args.output / str(nv)
        dest.mkdir()
        metrics = {"transcript": args.transcript, "proof_sha256": PROOFS[args.transcript][nv]}
        for mode, exe in [("cpu", args.cpu), ("gpu", args.gpu)]:
            rows = measure(exe.resolve(), dest / mode, nv, 1 + args.samples, mode,
                           args.stream, args.transcript)
            medians = {k: round(median(row[k] for row in rows[1:]), 3) for k in rows[0]}
            metrics[mode] = {"cold_ms": rows[0], "warm_ms": rows[1:], "median_ms": medians}
            size = (dest / mode / "0" / "proof.bin").stat().st_size
            print(nv, mode, size, rows[0]["prove"], *(medians[k] for k in
                  ("commit", "open", "prove", "verify")), flush=True)
        if args.check:
            measure(args.gpu.resolve(), dest / "check", nv, 1, "check", args.stream, args.transcript)
        (dest / "timings.json").write_text(json.dumps(metrics, indent=2) + "\n")


if __name__ == "__main__":
    main()
