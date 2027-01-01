"""Reconstruct the seven link hash families on one public CPU fixture.

The expected trace goes to stdout. Counts go to stderr. The caller
compares stdout with CheckLinkedCalls.lean. This diagnostic assumes a
separately verified statement and does not decide proof acceptance.
"""
import argparse
import hashlib
from collections import Counter
from pathlib import Path
import sys

P = 0xFFFFFFFF00000001
Q = 0xFFFFFFFFFFFFFFFFFFFFFFFF95DC7FE1
START = 4 + 11 * 704 + 16 * 635


def require(valid, message):
    if not valid:
        raise ValueError(message)


def le(value, size=4):
    return value.to_bytes(size, "little")


def num(data):
    return int.from_bytes(data, "little")


def frame(*parts):
    return b"".join(le(len(p), 8) + p for p in parts)


def digest(tag, data):
    require(len(tag) == 16, "wrong personalization length")
    return hashlib.blake2b(data, digest_size=64, person=tag).digest()


class Account:
    def __init__(self):
        self.calls = Counter()
        self.blocks = Counter()
        self.bad_candidates = 0

    def query(self, family, *parts):
        body = frame(*parts)
        self.calls[family] += 1
        self.blocks[family] += max(1, (len(body) + 127) // 128)
        return digest(b"IX.Akita.L" + family.encode("ascii") + b"01", body)

    def draw(self, state, index, gold=False):
        size, modulus = (8, P) if gold else (16, Q)
        for trial in range(16):
            value = num(self.query("Gold" if gold else "Draw", state, le(index), le(trial))[:size])
            if value < modulus:
                return value
            self.bad_candidates += 1
        raise ValueError("sampler exhausted")

    def bank(self, seed, side, n):
        # The comparison digest is outside the protocol call counts.
        check = hashlib.blake2b(digest_size=64)
        for index in range(n):
            args = seed, le(side, 1), le(index)
            check.update(self.query("Sign", *args, le(0)))
            check.update(self.query("Sign", *args, le(1))[:24])
        return check.digest()

    def report(self, nv, air_length):
        maximum = 131 + 4 * (1 << (nv // 2)) + 17 * nv
        block_cap = (379 + air_length) // 128 + 272 + 4 * (1 << (nv // 2)) + 17 * nv
        spare = 15 * (nv + 8) - self.bad_candidates
        require(sum(self.calls.values()) + spare == maximum, "trial count disagreement")
        require(sum(self.blocks.values()) + spare == block_cap, "block count disagreement")
        for family in sorted(self.calls):
            print(f"{family} calls={self.calls[family]} blocks={self.blocks[family]}", file=sys.stderr)
        print(f"nv={nv} rejected_candidates={self.bad_candidates} "
              f"calls={sum(self.calls.values())} slots={maximum} "
              f"blocks={sum(self.blocks.values())} block_cap={block_cap}", file=sys.stderr)


def section(directory, name, bound):
    with (directory / f"{name}.bin").open("rb") as src:
        data = src.read(bound + 1)
    require(0 < len(data) <= bound, f"invalid {name} length")
    return data


def trace(directory):
    ctx = section(directory, "context", 280)
    pcs = section(directory, "pcs", 1 << 20)
    air = section(directory, "air", 1 << 20)
    wire = section(directory, "link", START + 32 * 32)
    require(len(ctx) == 280 and ctx[:16] == b"IX.Akita.Link.v1", "invalid context")
    require(len(pcs) > 576 and pcs[:8] == b"IxAkPCS1", "invalid PCS header")
    nv = pcs[8]
    require(nv in (30, 32) and len(wire) == START + 32 * nv, "wrong profile or body count")
    root = digest(b"IX.Akita.Root.v1", frame(ctx, pcs[:556]))
    require(air[4:68] == root, "AIR root mismatch")
    require(num(wire[:4]) < 16, "nonce out of range")
    log = Account()
    seed = log.query("Seed", ctx, root, air, wire[:4])
    gold = [log.draw(seed, j, True) for j in range(5)]
    banks = [log.bank(seed, side, 1 << (nv // 2)) for side in range(2)]
    state = log.query("Body", seed, wire[4:START])
    r, s, w = (log.draw(state, j) for j in range(3))
    reports = [num(wire[k:k+11]) - (1 << 83) for k in range(4, 4+11*704, 11)]
    moments = [int.from_bytes(wire[k:k+16], "little", signed=True)
               for k in range(4+11*704, START, 16)]
    require(max(map(abs, reports)) <= 1 << 83, "signed report out of range")
    require(max(map(abs, moments)) <= (1 << 117) * 13 * 64, "moment out of range")
    claim = (sum(x * pow(w, j + 1, Q) for j, x in enumerate(reports)) +
             sum(d * pow(r, j % 127, Q) * pow(s, j // 127, Q)
                 for j, d in enumerate(moments))) % Q
    out = bytearray(root + seed + b"".join(le(x, 8) for x in gold) + b"".join(banks))
    out += state + b"".join(le(x, 16) for x in (r, s, w, claim))
    for i in range(nv):
        body = wire[START+i*32:START+(i+1)*32]
        a, b = num(body[:16]), num(body[16:])
        require(max(a, b) < Q, "noncanonical coefficient")
        state = log.query("Step", state, le(i), body)
        u = log.draw(state, 3)
        out += le(u, 16)
        claim = (a + u * (claim - 2*a - b + u*b)) % Q
    out += state + log.query("Open", root, state) + le(claim, 16)
    log.report(nv, len(air))
    return out


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    sys.stdout.buffer.write(trace(cli.parse_args().directory))
