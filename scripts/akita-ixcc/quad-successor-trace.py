"""Replay the three successor domains and count BLAKE2b-512 compressions.

Supply an already checked public matrix packet. Product replay takes
the public target and weight from the CPU checker. This diagnostic has
no access to the source and does not authenticate the final claim.
"""

import argparse
from collections import Counter
from hashlib import blake2b
import json
from pathlib import Path
import runpy


helpers = runpy.run_path(str(Path(__file__).with_name("quad-call-trace.py")))
P, le, pair, encode, add, mul, horner, require = (
    helpers[k] for k in ("P", "le", "pair", "encode", "add", "mul", "horner", "require")
)
ZERO = (0, 0)
ONE = (1, 0)


def frame(*xs):
    return b"".join(le(len(x), 8) + x for x in xs)


def elements(bs):
    require(len(bs) % 32 == 0, "incomplete extension element")
    return [pair(bs[i:i+32]) for i in range(0, len(bs), 32)]


def points(xs):
    return b"".join(map(encode, xs))


def gate(stage, j, x):
    if stage:
        return mul(x, add(x, ONE))
    if j == 0:
        return x
    out = ONE
    for i in range(8):
        out = mul(out, add(x, (i*(i+1), 0), -1))
    return out


def evaluate(claim, values, r):
    linear = add(claim, values[0], -1)
    for term in values:
        linear = add(linear, term, -1)
    return horner([values[0], linear, *values[1:]], r)


def trace(directory, product_inputs):
    calls, blocks = Counter(), Counter()

    def draw(tag, *parts):
        data = frame(*parts)
        calls[tag] += 1
        blocks[tag] += (len(data)+127)//128
        digest = blake2b(data, person=tag.encode()).digest()
        require(digest[45:48] == bytes(3), "failed work check in " + tag)
        return pair(digest)

    def read(name, limit):
        with (directory / (name+".bin")).open("rb") as stream:
            data = stream.read(limit+1)
        require(0 < len(data) <= limit, "wrong length for " + name)
        return data

    b = (read("context", 280), read("commitment", 256), read("air", 99999), read("tail", 20376))
    nv, n = {20240: (30, 26), 20376: (32, 27)}[len(b[3])]
    header, sc = read("range16", 372), read("range16-sc", 10912)
    require(len(header) == 264+4*n and header.startswith(b"IxQR1601"), "invalid range extension")
    require(len(sc) == 328+392*n, "invalid range proof")
    count = sum(map(len, b))+len(header)+len(sc)
    require(count < 100000, "too large")
    row = header[8:264]
    require(all(int.from_bytes(row[i:i+16], "little") < P for i in range(0, 256, 16)), "row")
    xs = []
    for i in range(n):
        xs.append(draw("IX.Akita.QRng016", *b, header[:8], le(nv, 8), row,
                       points(xs), le(i, 8), header[264+4*i:268+4*i]))
    results = {"range_point": blake2b(points(xs)).hexdigest()}
    off = 0
    initial = [ZERO]*5
    for stage, degree in enumerate([9, 3]):
        target, xs = xs, []
        eq = ONE

        def sample(weight, claim, coeff):
            nonlocal off
            end = off+len(coeff)
            code = 2*stage + bool(coeff)
            result = draw("IX.Akita.QSum016", *b, header, sc[:off], row, points(target),
                          points(initial), encode(weight), encode(claim), points(xs), coeff,
                          le(code, 8), le(len(xs), 8), le(nv, 8), sc[end:end+4])
            off = end+4
            return result

        beta = sample(ZERO, ZERO, b"")
        claim = horner(initial, beta)
        for t in target:
            body = sc[off:off+32*degree]
            r = sample(beta, claim, body)
            claim = evaluate(claim, elements(body), r)
            xs.append(r)
            eq = mul(eq, add(mul(t, r), mul(add(ONE, t, -1), add(ONE, r, -1))))
        initial = elements(sc[off:off+160])
        off += 160
        terms = [gate(stage, j, x) for j, x in enumerate(initial)]
        require(claim == mul(eq, horner(terms, beta)), "invalid terminal relation")
    require(off == len(sc), "unused proof suffix")
    results["five_claims"] = blake2b(points(xs+initial)).hexdigest()
    if product_inputs:
        proof = read("fusion16", 2008)
        count += len(proof)
        require(len(proof) == 36+68*(n+2) and count < 100000, "invalid product shape")
        claim, weight = elements(bytes.fromhex(product_inputs))
        prior = frame(*b, header, sc, le(nv, 8))
        z = encode(ZERO)
        alpha = draw("IX.Akita.QFus016", prior, z, z, b"", z, z, le(0, 8), b"\x01", proof[:4])
        xs = []
        for i in range(n+2):
            raw = proof[4+68*i:4+68*(i+1)]
            r = draw("IX.Akita.QFus016", prior, encode(alpha), encode(claim), points(xs),
                     raw[:32], raw[32:64], le(i, 8), b"\x00", raw[64:])
            xs.append(r)
            claim = evaluate(claim, elements(raw[:64]), r)
        value = pair(proof[-32:])
        require(claim == mul(weight, value), "invalid product endpoint")
        results["single_claim"] = blake2b(points(xs+[value])).hexdigest()
    results.update(bytes=count, calls=calls, blocks=blocks, opening_pending=True)
    return results


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    cli.add_argument("--product-inputs", help="CPU target and weight as concatenated hex")
    args = cli.parse_args()
    print(json.dumps(trace(args.directory, args.product_inputs), indent=2))
