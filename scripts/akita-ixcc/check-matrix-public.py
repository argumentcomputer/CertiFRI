"""Compare the first-fold trace and exercise rejection on the public packet."""

from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def changed(data, i):
    return data[:i] + bytes([data[i] ^ 1]) + data[i+1:]


def check(args):
    fields = {k: (args.directory / (k+".bin")).read_bytes()
              for k in ("context", "commitment", "air", "tail")}
    ref = Path(__file__).with_name("quad-call-trace.py")
    trace = subprocess.check_output([sys.executable, "-B", ref, "--matrix", args.directory])
    if len(trace) != 128:
        raise ValueError("wrong trace length")

    with TemporaryDirectory() as tmp:
        case = Path(tmp)

        def run(packet, mode=args.machine, alter=None):
            for name, raw in packet.items():
                (case / (name+".bin")).write_bytes(raw)
            key, claims = args.key, args.claims
            if alter:
                path = case / "altered"
                if alter == "key":
                    path.write_bytes(changed(key.read_bytes(), 95))
                    key = path
                else:
                    path.write_bytes(changed(claims.read_bytes(), 136))
                    claims = path
            return subprocess.run([args.tool.resolve(), "matrix-public", case, mode, key, claims],
                                  text=True, capture_output=True)

        passed = run(fields)
        if passed.returncode or "challenge_trace="+trace.hex() not in passed.stdout.splitlines():
            raise ValueError(f"request did not match the independent trace {passed.stderr}")

        def reject(label, packet, **kw):
            result = run(packet, **kw)
            if result.returncode != 1 or "panicked" in result.stderr:
                raise ValueError(f"unexpected outcome for {label} {result}")
            print(f"{label} rejected")

        reject("machine", fields, mode="c" if args.machine == "a" else "a")
        for item in ("key", "claims"):
            reject(item, fields, alter=item)
        for field, data in fields.items():
            for label, raw in [("short", data[:-1]), ("extra", data+b"x"), ("changed", changed(data, 9))]:
                reject(f"{label} {field}", dict(fields, **{field: raw}))
        tail = fields["tail"]
        cap = 100000 - len(tail) - len(fields["context"]) - len(fields["commitment"])
        reject("100000-byte request", dict(fields, air=bytes(cap)))
        reject("changed scalar", dict(fields, tail=changed(tail, len(tail)-288)))
        p = (2**128-275).to_bytes(16, "little")
        reject("noncanonical opening", dict(fields, tail=tail[:-16]+p))
        reject("noncanonical commitment", dict(fields, commitment=fields["commitment"][:-16]+p))
        # A different canonical H image is a new challenge input. The
        # public request does not authenticate it against the witness.
        h = bytes(256) if any(tail[-256:]) else bytes([1]) + bytes(255)
        other = run(dict(fields, tail=tail[:-256]+h))
        if other.returncode or "challenge_trace=" not in other.stdout or other.stdout == passed.stdout:
            raise ValueError("failed to bind the alternative H image")
        print("Changed canonical opening issued a new challenge.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tool", type=Path)
    parser.add_argument("machine", choices=("a", "c"))
    parser.add_argument("key", type=Path)
    parser.add_argument("claims", type=Path)
    parser.add_argument("directory", type=Path)
    check(parser.parse_args())
