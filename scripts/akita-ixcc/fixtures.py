"""Compare a verified outer sum-check ELF against the public fixture."""
from pathlib import Path
from subprocess import run
import sys

if len(sys.argv) != 2:
    raise SystemExit("expected path to the reviewed Route D executable")

exe = Path(sys.argv[1]).resolve(strict=True)
root = Path(__file__).resolve().parents[2]
proof = (root / "CryptixTest/CertiAkita/vectors/outer_q2.bin").read_bytes()


def flip(i):
    return proof[:i] + bytes([proof[i] ^ 1]) + proof[i + 1:]


q = 2**128 - 0x6A23801F
cases = {
    "honest": proof,
    "claim": flip(0),
    "coefficient": flip(32),
    "nonce": flip(192),
    "late": flip(len(proof) - 1),
    "truncated": proof[:-1],
    "trailing": proof + b"\0",
    "noncanonical": q.to_bytes(16, "little") + proof[16:],
}
for name, data in cases.items():
    result = run([exe], input=data, capture_output=True, check=True, timeout=150)
    expected = b"#1\n" if name == "honest" else b"#0\n"
    if result.stdout != expected:
        raise SystemExit(f"{name} returned {result.stdout[:64]!r}, expected {expected!r}")
    print(f"{name} {len(data)} bytes {result.stdout.decode().strip()}")
