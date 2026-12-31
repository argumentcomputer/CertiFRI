"""Compare a verified sum-check, GKR or AIR ELF against the public fixture."""
from pathlib import Path
from subprocess import run
import sys

args = sys.argv[1:]
gkr = args[:1] == ["--gkr-v2"]
air = args[:1] == ["--air"]
if gkr or air:
    args = args[1:]
if len(args) != 1:
    raise SystemExit("expected [--gkr-v2|--air] PATH_TO_VERIFIED_ELF")
exe = Path(args[0]).resolve(strict=True)
vectors = Path(__file__).resolve().parents[2] / "CryptixTest/CertiAkita/vectors"
if air:
    proof = (vectors / "air_public.bin").read_bytes()
elif gkr:
    proof = (6).to_bytes(32, "little") + (vectors / "gkr_v2.bin").read_bytes()
else:
    proof = (vectors / "outer_q2.bin").read_bytes()


def flip(i):
    return proof[:i] + bytes([proof[i] ^ 1]) + proof[i + 1:]


q = 2**128 - 0x6A23801F
cases = {
    "honest": proof,
    "claim": flip(0),
    "coefficient": flip(32 + 172 if gkr else 32),
    "nonce": flip(64 if gkr else 192),
    "late": flip(len(proof) - 1),
    "truncated": proof[:-1],
    "trailing": proof + b"\0",
    "noncanonical": q.to_bytes(16, "little") + proof[16:],
}
if gkr:
    cases.update({
        "imaginary": flip(16),
        "denominator": flip(32),
        "child": flip(32 + 336),
        "noncanonical-root": proof[:32] + q.to_bytes(16, "little") + proof[48:],
        "high-fold": flip(32 + 596),
        "wrong-stage": (vectors / "outer_q2.bin").read_bytes(),
    })
if air:
    # 8,796 GKR bytes, 10 work nonces, 9 AIR rounds, 32 targets,
    # column nonce, and 16,384 little-endian two-byte public cells.
    cases = {
        "honest": proof,
        "truncated": proof[:-1],
        "trailing": proof + b"\0",
        "noncanonical-root": q.to_bytes(16, "little") + proof[16:],
        "gkr": flip(32),
        "weight": flip(8796),
        "mix": flip(8832),
        "air-round": flip(8836),
        "air-nonce": flip(8996),
        "column": flip(10312),
        "noncanonical-column": proof[:10312] + q.to_bytes(16, "little") + proof[10328:],
        "batch": flip(11336),
        "padding": flip(11340 + 30 * 1024),
        "disclosure": flip(11340),
    }
for name, data in cases.items():
    result = run([exe], input=data, capture_output=True, check=True, timeout=600 if air else 150)
    expected = b"#1\n" if name == "honest" else b"#0\n"
    if result.stdout != expected:
        raise SystemExit(f"{name} returned {result.stdout[:64]!r}, expected {expected!r}")
    print(f"{name} {len(data)} bytes {result.stdout.decode().strip()}")
