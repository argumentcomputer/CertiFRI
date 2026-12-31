#!/usr/bin/env python3
"""Benchmark public v7 replay plus an Akita commitment on CPU.

All inputs are required for verification. A missing AIR section has
no interpretation as a compressed Ix proof.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import struct
import subprocess
import time


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stage", choices=["tapes", "air"])
    p.add_argument("worker", type=Path)
    p.add_argument("key", type=Path)
    p.add_argument("envelope", type=Path)
    p.add_argument("claims", type=Path)
    p.add_argument("out", type=Path)
    trust = p.add_mutually_exclusive_group(required=True)
    trust.add_argument("--ix-prover", type=Path, help="fixed-C v7-check plus akita-bench")
    trust.add_argument("--auth", type=Path, help="independent 64-byte binary authenticator")
    p.add_argument("--runs", default=1, type=int)
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    if a.runs < 1:
        p.error("--runs must be positive")
    auth = [] if a.ix_prover else [a.auth.read_bytes().hex()]
    if auth and len(auth[0]) != 128:
        p.error("--auth must contain exactly 64 bytes")
    worker = str(a.worker.resolve(strict=True))
    command = [worker]
    if a.ix_prover:
        command = [str(a.ix_prover.resolve(strict=True)), "akita-bench", worker]
    a.out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ)
    env.pop("AKITA_BENCH_CONTROLS", None)

    def invoke(verb, packet, run, *, claim=a.claims, envelope=a.envelope, reject=False):
        op = verb + "-" + a.stage
        argv = [*command, op, a.key, envelope, claim, *auth, packet]
        start = time.perf_counter()
        result = subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, env=env)
        ms = round((time.perf_counter() - start) * 1000, 3)
        log = a.out / f"{run}-{op}.log"
        log.write_text(result.stdout)
        if reject:
            if result.returncode != 1 or "panicked" in result.stdout:
                raise SystemExit(f"expected clean rejection, got {result.returncode} in {log}")
            return
        if result.returncode != 0 or "certified=false" not in result.stdout:
            raise SystemExit(f"failed {op} in {log}: {result.stdout[-512:]}")
        if verb == "verify" and "verified=true requires_v7_replay=true" not in result.stdout:
            raise SystemExit(f"missing independent verification in {log}")
        sample = {"wall_ms": ms}
        for field in result.stdout.split():
            if "=" in field:
                name, value = field.split("=", 1)
                if name.endswith("_ms"):
                    sample[name] = float(value)
                elif value.isdigit():
                    sample[name] = int(value)
        return sample

    results = []
    for i in range(a.runs):
        packet = a.out / f"run-{i}.bin"
        prove = invoke("prove", packet, i)
        verify = invoke("verify", packet, i)
        raw = packet.read_bytes()
        magic, mode, pcs, air = struct.unpack_from("<8sBII", raw)
        if (magic != b"IxAkCPU1" or mode != (1 if a.stage == "tapes" else 2)
                or len(raw) != 17 + pcs + air or pcs != prove["pcs_bytes"]
                or air != prove["air_bytes"] or (air > 0) != (mode == 2)
                or prove["packet_bytes"] != len(raw)
                or prove["total_including_v7"] != len(raw) + a.envelope.stat().st_size):
            raise SystemExit("packet sizes inconsistent with worker")
        results.append({"prove": prove, "verify": verify, "sha256": hashlib.sha256(raw).hexdigest()})
        print(f"{i}: packet {len(raw)} B, produce {prove['wall_ms']} ms, verify {verify['wall_ms']} ms",
              flush=True)
    rejected = []
    if a.controls:
        def changed(path, name, pos):
            b = bytearray(path.read_bytes())
            b[pos] ^= 1
            dst = a.out / (name + ".bad")
            dst.write_bytes(b)
            return dst

        for name, pos in [("framing", 8), ("pcs", 17 + pcs - 1)] + ([("air", -1)] if air else []):
            invoke("verify", changed(packet, name, pos), name, reject=True)
            rejected.append(name)
        bad_claim = changed(a.claims, "claims", -8)
        invoke("verify", packet, "claims", claim=bad_claim, reject=True)
        rejected.append("claims")
        bad_batch = changed(a.envelope, "batch", a.envelope.stat().st_size // 2)
        invoke("verify", packet, "batch", envelope=bad_batch, reject=True)
        rejected.append("batch")
    report = {
        "stage": a.stage, "ix_validation": bool(a.ix_prover), "certified": False,
        "requires_v7_replay": True, "envelope_bytes": a.envelope.stat().st_size,
        "envelope_sha256": hashlib.sha256(a.envelope.read_bytes()).hexdigest(),
        "key_sha256": hashlib.sha256(a.key.read_bytes()).hexdigest(),
        "rayon_threads": env.get("RAYON_NUM_THREADS"), "controls": rejected,
        "median_prove_ms": statistics.median(r["prove"]["wall_ms"] for r in results),
        "median_verify_ms": statistics.median(r["verify"]["wall_ms"] for r in results),
        "samples": results,
    }
    (a.out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "samples"}))


if __name__ == "__main__":
    main()
