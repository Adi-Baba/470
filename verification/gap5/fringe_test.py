"""GAP 5 decisive test on the configurations that matter (small search, exact)."""
from fractions import Fraction as F
from itertools import combinations, product

def sigma_pp(p, a): return (p**(a+1) - 1)//(p-1)
def divisors(fac):
    ds = [1]
    for p, a in fac:
        ds = [d * p**e for d in ds for e in range(a+1)]
    return sorted(set(ds))

def fringe(ds):
    """K = 1 + max gap below 24; then greedy coverage from [K, W] over the divisors."""
    small = [d for d in ds if d <= 23]
    S = {0}
    for d in small: S |= {s + d for s in list(S)}
    gaps = [g for g in range(2, 24) if g not in S]
    K = (max(gaps) if gaps else 1) + 1
    W = K - 1
    while W + 1 in S: W += 1
    for d in ds:
        if d <= 23: continue
        if K + d > W + 1: return K, (d, W)  # AUDIT FIX 2026-12-27: K-shifted condition (was d>W+1)
        W += d
    return K, None

cases = []
# the three survivors of kill23.py, plus the dense configurations
for T, qs in [((7,11), (13,17,19,23,29)),
              ((7,11,17), (19,23,29,31,37)),
              ((5,7), (11,13,17,19,23)),
              ((5,7,11), (13,17,19,23,29)),
              ((5,7,13), (17,19,23,29)),
              ((5,11,13), (17,19,23,29)),
              ((5,11), (13,17,19,23,29)),
              ((7,13), (17,19,23,29)),
              ((5,7,11,13), (17,19,23,29))]:
    for exps in product(range(1, 5), repeat=len(T)):
        for va in range(1, 5):
            for q in qs:
                cases.append((T, exps, va, q))

tested = viol = 0
worstK = {}
for (T, exps, va, q) in cases:
    if any(p >= q for p in T): continue
    M3 = 3**va; s3 = sigma_pp(3, va)
    for p, a in zip(T, exps):
        M3 *= p**a; s3 *= sigma_pp(p, a)
    I = F(s3, M3)
    if not (F(2*q, q+1) < I < 2): continue
    if 2*M3 - s3 <= 0: continue
    fac = sorted(list(zip(T, exps)) + [(3, va), (q, 1)])
    ds = divisors(fac)
    K, bad = fringe(ds)
    tested += 1
    if bad:
        viol += 1
        if viol <= 8:
            print("VIOLATION T=%s exps=%s v3=%d q=%d K=%d first bad d=%d below=%d" % (T, exps, va, q, K, bad[0], bad[1]))
    key = (T, q)
    if key not in worstK or K > worstK[key][0]: worstK[key] = (K, exps, va)  # AUDIT FIX: worst=max, not min
print("admissible pairs tested:", tested, " fringe violations:", viol)
print("min K per (T,q):")
for k in sorted(worstK, key=str): print("   T=%-14s q=%-4d  worst(max) K = %d   (attained at exps=%s v3=%d)" % (k[0], k[1], worstK[k][0], worstK[k][1], worstK[k][2]))
