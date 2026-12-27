# AUDIT BANNER 2026-12-27: FALSE CLAIM (scope+definition): q≥11 only (q=5,7 excluded); K computed from gaps <24 only, so K≤24 by construction ('K>23' can only mean gap at 23). Audit B6.
"""GAP 5, step 1: the low-gap table over ALL configurations (not just 5 | M).

K(N) = 1 + (largest gap of Sigma(N) below 24), and the subset sums below 24 use only
divisors <= 23.  Divisors of N = M*q (q prime, q > every prime of M, q >= 11) that are
<= 23 are therefore:

    1, 3, 9 (if 9|N), 5, 7, 11, 13, 15, 17, 19, 21, 23, and q itself if q <= 23.

15 = 3*5 and 21 = 3*7 are present iff 3,5 | N resp. 3,7 | N resp.  Everything else is
one of the primes dividing M (T), or q.

We enumerate every T subset {5,7,11,13,17,19,23}, every 3-status, every q in
{11,13,17,19,23} or q > 23, and report every configuration with a gap > 23 below 24.
"""
from itertools import combinations
from fractions import Fraction as F

P = [5,7,11,13,17,19,23]

def divisors_le_23(T, three, nine, q):
    D = {1}
    if three:
        D |= {3}
        if nine: D |= {9}
    for p in T:
        if p <= 23: D.add(p)
    if three and 5 in T and 15 <= 23: D.add(15)
    if three and 7 in T and 21 <= 23: D.add(21)
    if q <= 23: D.add(q)
    return sorted(D)

def sums(D):
    S = {0}
    for d in D:
        S |= {s + d for s in list(S)}
    return S

def lowgap(T, three, nine, q):
    D = divisors_le_23(T, three, nine, q)
    S = sums(D)
    gaps = [g for g in range(2, 24) if g not in S]
    return (max(gaps) if gaps else 1) + 1, D, gaps

bad = []
for r in range(len(P) + 1):
    for T in combinations(P, r):
        for three in (False, True):
            for nine in ((False, True) if three else (False,)):
                for q in (11, 13, 17, 19, 23, 1000000):
                    K, D, gaps = lowgap(set(T), three, nine, q)
                    if K > 23:
                        bad.append((T, three, nine, q, K, D, gaps))

print("configurations with K > 23:", len(bad))
for (T, three, nine, q, K, D, gaps) in bad:
    print("   T=%-28s 3|M=%-5s 9|N=%-5s q=%-8s K=%-3d D<=23=%s gaps=%s"
          % (T, three, nine, q, K, D, gaps))
