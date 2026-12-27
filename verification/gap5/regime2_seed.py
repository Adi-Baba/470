#!/usr/bin/env python3
# AUDIT BANNER 2026-12-27: Code OK / framing FALSE: presents ht88 centre route as live — that hypothesis is FALSE (GEND); repaired centre open (H5′). Audit B13.
"""Regime II (p_min(M) >= 29): does the prime-divisor list bootstrap the subset sums?

Regime II has no fringe (PROOF_STATUS.md 1.2b), so criterion (C) cannot start.  The plan
(1.2e) is the complement trick + `Sumset.complete`.  For `Sumset.complete` to start we need
an *initial covered interval* `[K, W]` built from proper divisors of M; the cheapest
candidates are the prime divisors themselves.

This script computes, for a given sorted list of numbers, the exact set of maximal intervals
covered by `Sigma(S) = {sum of sub-finsets of S}` (by repeated interval-merging), and reports
the largest such interval.  It answers:

  * for the certificate prime set (the 158 primes 29..7867), how far do the PRIMES alone get?
  * is the answer good enough to bootstrap the full divisor list (i.e. is the largest interval
    wide enough that the next divisor fits:  K + D <= W + 1  for the next unused divisor D)?

Usage:  python3 regime2_seed.py [--maxprimes N] [--pmin 29]
"""
from __future__ import annotations

import argparse
from bisect import bisect_left


def intervals_for(seq):
    """Exact maximal intervals covered by the subset sums of `seq` (sorted, positive ints).

    `cur` is the union of maximal intervals contained in the subset sums of `seq[:i]`.
    Adding `d` gives `cur | (cur + d)`, then merged.
    """
    cur = [(0, 0)]
    for d in seq:
        if d <= 0:
            raise ValueError("non-positive element")
        shifted = [(lo + d, hi + d) for lo, hi in cur]
        merged = []
        for lo, hi in sorted(cur + shifted):
            if merged and lo <= merged[-1][1] + 1:
                merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
            else:
                merged.append((lo, hi))
        cur = merged
    return cur


def largest(cur):
    return max(cur, key=lambda t: t[1] - t[0] + 1)


def primes_ge(pmin, count):
    """The first `count` primes >= pmin (sieve; no sympy dependency)."""
    import math
    n = pmin + 1
    while True:
        # crude bound: nth prime <= n log n log log n; just grow
        if count < 100 or (count and True):
            pass
        sieve = bytearray([1]) * (n + 1)
        sieve[0:2] = b"\x00\x00"
        for i in range(2, int(n ** 0.5) + 1):
            if sieve[i]:
                sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
        ps = [i for i in range(pmin, n + 1) if sieve[i]]
        if len(ps) >= count:
            return ps[:count]
        n *= 2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pmin", type=int, default=29)
    ap.add_argument("--maxprimes", type=int, default=200)
    args = ap.parse_args()

    print(f"# Regime II seed: primes >= {args.pmin}\n")

    for n in (2, 3, 4, 5, 8, 20, 60, 158, args.maxprimes):
        ps = primes_ge(args.pmin, n)
        cur = intervals_for(ps)
        k, w = largest(cur)
        # bootstrap condition for the *next* element of a larger list (e.g. a product
        # p_i * p_j, or a prime power): does some unused divisor D fit?
        fits = [d for d in ps if k + d <= w + 1]
        print(f"n = {len(ps):4d}  largest interval = [{k}, {w}]  (width {w - k + 1})"
              f"  #intervals = {len(cur)}  #primes that fit: {len(fits)}")
        if len(ps) <= 20:
            print(f"        all intervals: {cur[:8]}{' ...' if len(cur) > 8 else ''}")
        print(f"        sum of primes = {sum(ps)},  W/sum = {w / max(1, sum(ps)):.4f}")

    print()
    print("Reading: if the largest interval starts at K = p_min and its top W satisfies")
    print("  W >= sum(primes) - p_min + 1,")
    print("then the complete-sequence criterion (Sumset.complete, Lean-proved) propagates the")
    print("coverage from the primes to the rest of the divisors, and only the arithmetic")
    print("step 'centre_hypothesis' (A <= d*q, A <= cap M - d*q) is left.")


if __name__ == "__main__":
    main()