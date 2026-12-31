#!/usr/bin/env python3
r"""Exact scalar-query and byte accounting for a proposed public Akita route.

Example for a hypothetical pair of 64-coordinate extractions

    python3 scripts/akita-shell/route_budget.py --nv 24 --lanes 64,64 \
      --q 2^60 --verifier-calls 100 --sites 1 --success 2^-128 --call-cap 2^128

Use --air-file or --air-bytes and supply all other transmitted sizes. The
JSON distinguishes absent measurements from explicitly out-of-band fields
(zero bytes). Run --self-test for deterministic checks without a prover.

ShellAdvantageFresh.lean uses one accepted anchor at one site. For a list
of widths we account for separate invocations with the same public
assumptions. Their sum is a workload estimate only. No multi-fold success,
circuit time, efficient preparation or security claim follows.
"""

import argparse
import json
import re
import unittest
from fractions import Fraction
from pathlib import Path


# Akita 3bb2915 artifacts/schedule-catalog.tsv, singleton rows.
# (fold_levels including terminal, PACK challenge subring dimensions,
#  measured BLAKE2b-512 proof.bin bytes from akita-gpu/README.md).
# Never substitute the catalog's planned proof_bytes for a measurement.
ROWS = {
    14: (6, (64, 256), 68_787),
    16: (6, (64, 128), None),
    20: (3, (64, 64), 178_980),  # recursive only
    24: (7, (64, 64), 73_540),
    26: (7, (64, 64), 75_027),
    28: (7, (64, 64), 75_490),
    30: (8, (128, 64), None),
    32: (8, (128, 64), None),
}

# ShellProbe.lean, ShellProfile.lean. The calibrated theorem always uses
# the common upper bound, including for profiles with larger alphabets.
SLOTS = {256: 267, 512: 265, 1024: 268, 2048: 265}
TICKET = Fraction(1, 2**265)
CAP = 100_000


def number(text):
    """Parse exact powers of two, fractions and decimals."""
    if re.fullmatch(r"2\^-?\d+", text):
        exponent = int(text[2:])
        if abs(exponent) > 4096:
            raise ValueError("exponent exceeds budget calculator range")
        return Fraction(2) ** exponent
    try:
        return Fraction(text)
    except ZeroDivisionError as error:
        raise ValueError("zero denominator") from error


def natural(text):
    x = number(text)
    if x < 0 or x.denominator != 1:
        raise ValueError(f"expected a nonnegative integer, got {text}")
    return int(x)


def status(lo, hi, cap):
    if cap is None:
        return "unpriced"
    if lo > cap:
        return "over_cap"
    return "fits" if hi <= cap else "undetermined"


def fresh(q, nv_calls, sites, m, success, cap):
    """Cost of the full, unshortened ShellAdvantage.freshCalls experiment.

    m is the selected live width, here also the promised upper bound k on
    all eligible widths for this invocation. Each attempt uses Q calls
    plus between 0 and Nv adaptive verifier calls. There are m cached
    reads. Early stopping and different extraction algorithms can cost less.
    """
    if q < 0 or not 1 <= m <= min(nv_calls, 2**64):
        raise ValueError("require Q >= 0 and 1 <= lanes <= min(verifier-calls, 2^64)")
    if not 1 <= sites <= 3 * 2**512 or not 0 <= success <= 1:
        raise ValueError("invalid eligible-site count or success outside [0,1]")
    loss = sites * m * TICKET
    gap = success - loss
    out = {"lanes": m, "ticket_loss": str(loss), "gap": str(gap)}
    if gap <= 0:
        return dict(out, status="no_positive_gap")
    # ShellAdvantage.inverseBudget, .scale, .rounds and .polynomial
    d = (gap.denominator + gap.numerator - 1) // gap.numerator
    scale = 2 * d * sites * m
    rounds = scale * (m.bit_length() + 1)
    trials = 1 + rounds * m
    lo = trials * q + m
    hi = trials * (q + nv_calls) + m
    return dict(out, inverse_budget=d, repetitions_per_lane=rounds,
                polynomial_repetition_bound=scale * (m + 2), preparations=trials,
                calls_low=lo, calls_high=hi, status=status(lo, hi, cap),
                calls_low_floor_log2=lo.bit_length() - 1,
                calls_high_ceil_log2=(hi - 1).bit_length(),
                recovery_before_recoding_and_conflicts=str(gap / 4))


def wire(nv, air, opening, setup, commitment, header):
    stock = opening is None
    if stock:
        opening = ROWS[nv][2]
    parts = dict(air=air, opening=opening, setup=setup, commitment=commitment, header=header)
    if any(v is not None and v < 0 for v in parts.values()) or air == 0 or opening == 0:
        raise ValueError("AIR and opening sizes must be positive, other sizes nonnegative")
    missing = [k for k, v in parts.items() if v is None]
    subtotal = sum(v for v in parts.values() if v is not None)
    return {
        "bytes": parts, "missing": missing, "known_subtotal": subtotal,
        "opening_source": ("unmeasured" if opening is None else
                           "stock_blake2b512_singleton" if stock else "caller"),
        "total_bytes": None if missing else subtotal,
        "exclusive_cap": CAP, "headroom_bytes": CAP - 1 - subtotal,
        "status": "over_cap" if subtotal >= CAP else "incomplete" if missing else "fits",
    }


class Checks(unittest.TestCase):
    def test_exact_rounds_and_charges(self):
        # g=1/3, d=3, D=36, R=108 with floor(log2(3))=1.
        args = (5, 7, 2, 3, Fraction(1, 3) + 6 * TICKET)
        result = fresh(*args, 3903)
        self.assertEqual(result["repetitions_per_lane"], 108)
        self.assertEqual(result["calls_low"], 1628)
        self.assertEqual(result["calls_high"], 3903)
        self.assertEqual(result["calls_low_floor_log2"], 10)
        self.assertEqual(result["calls_high_ceil_log2"], 12)
        self.assertEqual(result["status"], "fits")
        self.assertEqual(fresh(*args, 1627)["status"], "over_cap")
        self.assertEqual(fresh(*args, 1628)["status"], "undetermined")

    def test_gap_and_ceiling(self):
        self.assertEqual(fresh(1, 1, 1, 1, TICKET, 50)["status"], "no_positive_gap")
        self.assertEqual(fresh(1, 1, 1, 1, number("2^-128"), None)["inverse_budget"],
                         2**128 + 1)
        self.assertEqual(natural("2^64"), 1 << 64)
        with self.assertRaises(ValueError):
            fresh(1, 3, 1, 4, Fraction(1), None)

    def test_wire(self):
        self.assertEqual(wire(24, None, None, None, None, None)["status"], "incomplete")
        self.assertEqual(wire(20, None, None, None, None, None)["status"], "over_cap")
        self.assertIsNone(wire(16, 10, None, 0, 0, 0)["total_bytes"])
        self.assertEqual(wire(24, 26_459, None, 0, 0, 0)["status"], "fits")
        self.assertEqual(wire(24, 26_460, None, 0, 0, 0)["status"], "over_cap")
        self.assertEqual(wire(24, 100, 200, 32, 256, 73)["total_bytes"], 661)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--nv", type=int, choices=sorted(ROWS), help="Akita singleton variables")
    parser.add_argument("--q", type=natural, help="prover scalar queries per preparation")
    parser.add_argument("--verifier-calls", type=natural, help="Nv upper bound per packet")
    parser.add_argument("--lanes", help="comma-separated assumed live widths, one per invocation")
    parser.add_argument("--sites", type=natural, help="public eligible-parent cardinality t")
    parser.add_argument("--success", help="assumed acceptance per invocation, e.g. 2^-128")
    parser.add_argument("--call-cap", type=natural, help="inclusive extraction scalar-query cap")
    air = parser.add_mutually_exclusive_group()
    air.add_argument("--air-file", type=Path, help="measured raw transparent AIR section")
    air.add_argument("--air-bytes", type=natural)
    parser.add_argument("--opening-bytes", type=natural, help="override stock proof.bin with measured bytes")
    parser.add_argument("--setup-bytes", type=natural, help="transmitted setup identity or setup")
    parser.add_argument("--commitment-bytes", type=natural, help="complete serialized commitment group")
    parser.add_argument("--header-bytes", type=natural, help="all other framing, claims and evaluation bytes")
    a = parser.parse_args()
    if a.self_test:
        return int(not unittest.TextTestRunner().run(
            unittest.defaultTestLoader.loadTestsFromTestCase(Checks)).wasSuccessful())
    if a.nv is None:
        parser.error("--nv is required")
    levels, subrings, _ = ROWS[a.nv]
    result = {
        "nv": a.nv, "family": "fp128_dense_recursive" if a.nv == 20 else "fp128_dense",
        "catalog_levels_including_terminal": levels, "pack_subring_dimensions": subrings,
        "terminal_dimension": 64, "shell_slot_bits_by_dimension": SLOTS,
        "scope": ("Stock singleton size comparison only. Lean shell costs require a separate "
                  "eligible-site and sampler proof. No multi-fold extraction or security guarantee."),
    }
    try:
        if a.air_file and not a.air_file.is_file():
            parser.error("--air-file must name a measured AIR section file")
        size = a.air_file.stat().st_size if a.air_file else a.air_bytes
        result["wire"] = wire(a.nv, size, a.opening_bytes, a.setup_bytes,
                              a.commitment_bytes, a.header_bytes)
        fields = [a.q, a.verifier_calls, a.sites, a.lanes, a.success]
        if any(v is not None for v in fields + [a.call_cap]):
            if None in fields:
                parser.error("costing requires --q --verifier-calls --sites --lanes --success")
            success = number(a.success)
            costs = [fresh(a.q, a.verifier_calls, a.sites, natural(m), success, a.call_cap)
                     for m in a.lanes.split(",")]
            n = a.q + a.verifier_calls
            result["fresh"] = {
                "q": a.q, "verifier_calls": a.verifier_calls, "sites": a.sites,
                "success": str(success), "ticket_rate": str(TICKET), "call_cap": a.call_cap,
                "comparison_curve": str(Fraction(n, 2**128)**2), "n_le_2^64": n <= 2**64,
                "separate_invocations": costs,
            }
            if all("calls_high" in c for c in costs):
                lo = sum(c["calls_low"] for c in costs)
                hi = sum(c["calls_high"] for c in costs)
                result["fresh"]["full_workload"] = {
                    "calls_low": lo, "calls_high": hi, "status": status(lo, hi, a.call_cap)}
    except (ValueError, ZeroDivisionError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
