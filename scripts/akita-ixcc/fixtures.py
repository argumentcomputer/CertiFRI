"""Check the stdin ABI of a verified CertiAkita example against public fixtures."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
import sys

args = sys.argv[1:]
jobs = 1
if args[:1] == ["--jobs"]:
    if len(args) < 2 or not args[1].isdecimal() or int(args[1]) < 1:
        raise SystemExit("--jobs requires a positive worker count")
    jobs = int(args[1])
    args = args[2:]
gkr = args[:1] == ["--gkr-v2"]
air = args[:1] == ["--air"]
paired = args[:1] == ["--paired"]
paired_public = args[:1] in (["--paired-public"], ["--paired-checked"])
if gkr or air or paired or paired_public:
    args = args[1:]
if len(args) != 1:
    raise SystemExit("expected [--jobs N] [--gkr-v2|--air|--paired|--paired-public|--paired-checked] PATH_TO_VERIFIED_ELF")
exe = Path(args[0]).resolve(strict=True)
vectors = Path(__file__).resolve().parents[2] / "CryptixTest/CertiAkita/vectors"
if paired_public:
    proof = (vectors / "paired_public.bin").read_bytes()
elif paired:
    proof = (vectors / "paired_fold.bin").read_bytes()
elif air:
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
if paired or paired_public:
    # AFQ2, four-byte work nonce, fixed AIR prefix, second response,
    # then the D message, B images, compact partials and first response.
    start = 324 if paired_public else 0
    length = start + 8 + 11340
    second = length + 2
    msg = second + int.from_bytes(proof[length:second], "little")
    images = msg + 512
    tag = images + 65536
    first = tag + 1 + 256
    if proof[start:start+4] != b"AFQ2" or len(proof) != start + 97215 or proof[tag] != 1:
        raise SystemExit("expected the compact AFQ2 fixture")
    cases = {
        "honest": proof,
        "wrong-stage": (vectors / "first_fold.bin").read_bytes(),
        "bad-header": flip(start),
        "truncated": proof[:-1],
        "trailing": proof + b"\0",
        "at-size-limit": proof.ljust(100000, b"\0"),
        "work": flip(start + 4),
        "mix": flip(start + 8 + 8832),
        "batch": flip(start + 8 + 11336),
        "second-length": flip(length),
        "message": flip(msg),
        "b-input": flip(images),
        "d-tag": proof[:tag] + b"\x02" + proof[tag+1:],
        "partial": flip(tag + 1),
        "noncanonical-partial": proof[:tag+1] + q.to_bytes(16, "little") + proof[tag+17:],
        "first-response": flip(first + 1),
        "second-response": flip(second + 1),
        "swapped-responses": proof[:second] + proof[first:] + proof[msg:first] + proof[second:msg],
    }
    if paired_public:
        # APQ2 binds a 64-byte claim and sixteen 16-byte commitment cells.
        if proof[:4] != b"APQ2":
            raise SystemExit("expected an APQ2 statement header")
        legacy = (vectors / "paired_fold.bin").read_bytes()
        cases.update({
            "bad-public-header": flip(0),
            "claim-first": flip(4),
            "claim-last": flip(67),
            "commitment": flip(68),
            "noncanonical-commitment": proof[:68] + q.to_bytes(16, "little") + proof[84:],
            "short-scope": proof[:start-1],
            "stripped-scope": proof[start:],
            "legacy-packet": legacy,
            "legacy-body": proof[:start] + legacy,
        })


def check(case):
    name, data = case
    result = run([exe], input=data, capture_output=True, check=True,
                 timeout=600 if air or paired or paired_public else 150)
    expected = b"#1\n" if name == "honest" else b"#0\n"
    if result.stdout != expected:
        raise SystemExit(f"{name} returned {result.stdout[:64]!r}, expected {expected!r}")
    return f"{name} {len(data)} bytes {result.stdout.decode().strip()}"


# Keep independent stdin processes and deterministic report order.
with ThreadPoolExecutor(max_workers=jobs) as pool:
    for line in pool.map(check, cases.items()):
        print(line, flush=True)
