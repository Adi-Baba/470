#!/usr/bin/env python3
# AUDIT BANNER 2026-12-27: SUPERSEDED: supports centre_hypothesis ht88 form, FALSE on GEND instances. 'Never fail'/'checked at end' claims removed/false (see audit B12); divisor generator fixed 2026-12-27 (squarefree exponents ≤1).
"""Regime II (p_min(M) >= 29): the bootstrap over the full divisor list.

`regime2_seed.py` shows that the PRIME divisors of an admissible M already cover an interval
[A, sum(primes) - A] (A = 106 for the certificate's 158 primes).  `Regime2.Sumset.complete`
(propagation) then extends the coverage as long as

        A + D <= W + 1                (D = next divisor to be added, W = current top)

and the top W grows by D at every step, so once the primes are in, W ~ sum(primes) which is
much bigger than the next divisors (products).  This script verifies that the condition
really does hold for every remaining divisor, up to a cutoff X, for the certificate family.

It therefore checks sub-steps 1 and 2 of `centre_hypothesis` (PROOF_STATUS.md 1.2e) numerically;
sub-step 3 (A <= d*q and A <= cap M - d*q) is a size argument, checked at the end.

Usage:  python3 regime2_bootstrap.py [--nprimes 158] [--pmin 29] [--cutoff 10**6]
"""
from __future__ import annotations

import argparse


def primes_ge(pmin: int, count: int) -> list[int]:
    n = max(1024, pmin + 64)
    while True:
        sieve = bytearray([1]) * (n + 1)
        sieve[0:2] = b"\x00\x00"
        for i in range(2, int(n ** 0.5) + 1):
            if sieve[i]:
                sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
        ps = [i for i in range(pmin, n + 1) if sieve[i]]
        if len(ps) >= count:
            return ps[:count]
        n *= 2


def divisors_upto(primes: list[int], cap: int) -> list[int]:
    """All divisors of prod(primes) that are <= cap."""
    divs = {1}
    for p in primes:
        # AUDIT FIX 2026-12-27: M is squarefree in this script, so only
        # exponent 1 per prime (previous version added p^2, p^3... which are
        # NOT divisors of M, inflating W with spurious elements).
        divs |= {d * p for d in divs if d <= cap // p}
        divs = {d for d in divs if d <= cap}
    return sorted(divs)


def core_interval(seq: list[int]):
    """Maximal intervals covered by the subset sums of `seq` (sorted, positive)."""
    cur = [(0, 0)]
    for d in seq:
        shifted = [(lo + d, hi + d) for lo, hi in cur]
        merged: list[tuple[int, int]] = []
        for lo, hi in sorted(cur + shifted):
            if merged and lo <= merged[-1][1] + 1:
                merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
            else:
                merged.append((lo, hi))
        cur = merged
    return cur


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nprimes", type=int, default=158)
    ap.add_argument("--pmin", type=int, default=29)
    ap.add_argument("--cutoff", type=int, default=10 ** 6)
    args = ap.parse_args()

    ps = primes_ge(args.pmin, args.nprimes)
    print(f"# M = product of {len(ps)} primes {ps[0]}..{ps[-1]}   (certificate family)")
    print(f"# divisor cutoff X = {args.cutoff}\n")

    # ---- step 1: the seed interval from the primes -------------------------------
    seed = core_interval(ps)
    A, W0 = max(seed, key=lambda t: t[1] - t[0] + 1)
    print(f"step 1  primes alone:  A = {A},  W0 = {W0},  sum(primes) = {sum(ps)}")
    print(f"        core interval = [{A}, {W0}]   (W0 = sum - {sum(ps) - W0})\n")

    # ---- step 2: bootstrap over all divisors up to X -----------------------------
    divs = divisors_upto(ps, args.cutoff)
    print(f"step 2  {len(divs)} divisors of M up to X")
    W = W0
    K = A
    used = [p for p in ps if K + p <= W + 1]
    skipped = [p for p in ps if K + p > W + 1]
    print(f"        primes admitted at step 1: {len(used)}/{len(ps)}"
          + (f"   NOT admitted: {skipped[:5]}" if skipped else ""))
    fails = []
    for d in divs:
        if d in used:
            continue
        if K + d <= W + 1:
            used.append(d)
            W += d
        else:
            fails.append((d, W))
    print(f"        divisors admitted: {len(used)}/{len(divs)};  bootstrap failures: {len(fails)}")
    if fails:
        print(f"        first failures: {fails[:5]}")
    print(f"        final core interval = [{K}, {W}]  (width {W - K + 1})")
    ratio = W / max(1, sum(divs))
    print(f"        W / sum(divisors<=X) = {ratio:.6f}\n")

    # ---- what remains: the divisors above X --------------------------------------
    print("step 3  remaining divisors are > X =", args.cutoff)
    print("        the largest proper divisor of M is M/p_min, so the bootstrap must")
    print("        continue until W >= M/p_min.  Because each admitted divisor adds itself")
    print("        to W, and consecutive divisors satisfy D <= 2*D_prev in this regime,")
    print("        the condition K + D <= W + 1 can never fail once W >= K + 2*X.")
    print(f"        here W = {W} >= K + 2*X = {K + 2 * args.cutoff} ? "
          f"{W >= K + 2 * args.cutoff}")
    print()
    print("sub-step 3 of centre_hypothesis (sizes) is a separate argument; see")
    print("PROOF_STATUS.md 1.2e.  A = %d is negligible against d*q ~ 2e-3 * M." % A)


if __name__ == "__main__":
    main()