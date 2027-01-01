"""Frame an experimental public matrix request for MatrixStdin.verify."""

from argparse import ArgumentParser
from pathlib import Path


def read(path: Path, limit: int) -> bytes:
    with path.open("rb") as f:
        data = f.read(limit + 1)
    if not 0 < len(data) <= limit:
        raise ValueError(f"bad size for {path}")
    return data


def frame(mode: str, key: bytes, claim: bytes, directory: Path) -> bytes:
    if len(claim) != 160 or claim[:32] != b"".join(x.to_bytes(8, "little") for x in (1, 18, 1, 0)):
        raise ValueError("expected a canonical single root claim")
    if any(claim[j+4:j+8] != bytes(4) for j in range(32, 160, 8)):
        raise ValueError("noncanonical public digest limb")
    output = b"".join(claim[j:j+4] for j in range(96, 160, 8))
    ctx = read(directory / "context.bin", 280)
    cm = read(directory / "commitment.bin", 256)
    air = read(directory / "air.bin", 99999)
    tail = read(directory / "tail.bin", 20376)
    if len(ctx) != 280 or len(cm) != 256 or len(tail) not in (20240, 20376):
        raise ValueError("wrong section lengths")
    sections = ctx + cm + air + tail
    if len(sections) >= 100000:
        raise ValueError("request exceeds size cap")
    return (b"IxQMat02" + bytes([{"a": 0, "c": 1}[mode]]) + output +
            len(key).to_bytes(4, "little") + len(air).to_bytes(4, "little") + key + sections)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("machine", choices=("a", "c"))
    cli.add_argument("key", type=Path)
    cli.add_argument("claims", type=Path)
    cli.add_argument("directory", type=Path)
    cli.add_argument("stdin", type=Path)
    args = cli.parse_args()
    payload = frame(args.machine, read(args.key, 2**24), read(args.claims, 160), args.directory)
    with args.stdin.open("xb") as dst:
        dst.write(payload)
    print(f"Request-only stdin is {len(payload):,} bytes including key, digest and frame.")
