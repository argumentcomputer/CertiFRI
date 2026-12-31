"""Replay the candidate quadratic opening message by integer convolution.

Read the actual AIR request and full public trace. Contract the five
noncontiguous coordinates in one MLE for each of 512 partials. The same
setup prefix is used for both base-field D and compression chains.
"""
from hashlib import sha256
from pathlib import Path
import runpy
import struct

import air_public as air
from gkr_v2 import Q, encode, read, require


HERE = Path(__file__).resolve().parent
SHA256 = "93074094a0d228d6f6cf6280cea9f33ce26e4ff9f66c1d69fd8b4a338c72639a"


def partials(grid, point):
    require(len(grid) == 16384 and len(point) == 14, "wrong grid or point size")
    low = point[:3] + point[9:11]
    retained = point[3:9] + point[11:]
    es = [air.mle([air.embed(grid[(4*b+j)*512 + 8*k + u])
                   for j in range(4) for u in range(8)], low)
          for b in range(8) for k in range(64)]
    value = air.mle(es, retained)
    require(value == air.mle(list(map(air.embed, grid)), point), "partial scalar")
    return es, value


def opening(row, setup, es):
    def limb(xs):
        raw = row(setup, 64, xs, 3, 43)
        first = row(setup, 32, raw, 1, 128)
        return row(setup, 16, first, 1, 128)

    re, im = zip(*es)
    return list(zip(limb(re), limb(im)))


def check(packet, expected):
    require(len(packet) == 512, "wrong message size")
    got = [read(packet[i:i+32]) for i in range(0, 512, 32)]
    require(got == expected, "wrong quadratic message")


def generate():
    # This reference uses integer multiplication and hashlib. No CUDA
    # library or native Lean code participates.
    ref = runpy.run_path(str(HERE.parents[2] / "akita-gpu" / "prepare.py"))
    setup = list(ref["setup"]((0xDEADBEEFCAFEBABE).to_bytes(32, "little")))
    row = ref["row"]
    frame = (HERE / "air_public.bin").read_bytes()
    require(sha256(frame).hexdigest() == air.FIXTURE_SHA256, "changed AIR frame")
    rows = [air.native_row(x, y) for x, y in air.INPUTS]
    grid = struct.unpack("<16384H", frame[air.PREFIX:])
    _, point, value, targets, _ = air.Replay(frame[:air.PREFIX]).request(rows, air.COMMITMENT)
    air.check_opening(grid, air.COMMITMENT, point, value, targets)
    es, got = partials(grid, point)
    require(got == value == air.EXPECTED_VALUE, "wrong derived AIR scalar")
    expected = opening(row, setup, es)

    # The AIR rows have period eight. A dense source also checks the
    # order of all retained positions and the embedded Rust base point.
    source = list(range(1, 16385))
    dense, _ = partials(source, point)
    require(len(set(dense)) == 512, "degenerate dense fixture")
    base, result = partials(source, list(map(air.embed, range(2, 16))))
    require(result == (229377, 0), "wrong quickstart evaluation")
    real, imag = zip(*opening(row, setup, base))
    rust = (HERE / "fp128_dense_14" / "proof.bin").read_bytes()
    require(not any(imag) and ref["encode"](real) == rust[:256], "base opening mismatch")
    return expected


def main():
    expected = generate()
    packet = Path(__file__).with_suffix(".bin").read_bytes()
    check(packet, expected)
    require(encode(*expected) == packet, "wrong limb order")
    require(sha256(packet).hexdigest() == SHA256, "changed quadratic fixture")
    air.reject(check, packet[:-1], expected)
    air.reject(check, packet + b"\0", expected)
    for i in range(0, 512, 16):
        air.reject(check, packet[:i] + Q.to_bytes(16, "little") + packet[i+16:], expected)
        air.reject(check, packet[:i] + bytes([packet[i] ^ 1]) + packet[i+1:], expected)
    print(f"{len(packet)} bytes, sha256={SHA256}")
    print("AIR and dense scalar identities, D and H images, Rust base opening, 66 rejections")


if __name__ == "__main__":
    main()
