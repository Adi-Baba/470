# AUDIT BANNER 2026-12-27: FALSE CLAIM in general: valid only if p_max(M)≤23 and q≥11. Index bound omits primes >23 — exactly the C2/158-prime mechanism refuting the universal form. Audit B4.
"""GAP 5 reduced to:  23 in Sigma(N)  for  N = M*q, M odd deficient, q > p_max(M) prime,
2q/(q+1) < I(M) < 2.  (K(N) <= 23  <=>  23 is a sum of distinct divisors of N, because
K = 1 + max{gap below 24} and the only way to get K = 24 is a gap AT 23.)

Step 1: which small-divisor configurations fail to represent 23?
Step 2: kill each by the index bound  I(M) <= prod p/(p-1)  vs  I(M) > 2q/(q+1).
"""
from itertools import combinations
from fractions import Fraction as F

SMALL = [5, 7, 11, 13, 17, 19, 23]

def divisors_le_23(T, v3, q):
    """divisors of N = M*q that are <= 23, given: T = primes of M that are <= 23,
       v3 = v_3(M) (0,1,2,3 -> 3,9,27; only 3 and 9 matter), q = the prime."""
    D = {1}
    if v3 >= 1: D |= {3}
    if v3 >= 2: D |= {9}
    for p in T:
        if p <= 23: D.add(p)
    if v3 >= 1 and 5 in T: D.add(15)
    if v3 >= 1 and 7 in T: D.add(21)
    if q <= 23: D.add(q)
    return D

def representable(D, target=23):
    S = {0}
    for d in sorted(D):
        S |= {s + d for s in list(S)}
        if target in S: return True
    return target in S

def primes_max(q):
    return [q] if q < 100 else []

QS = [11, 13, 17, 19, 23, 10**6]     # 10**6 == "q > 23", so q >= 29

fails = []
total = 0
for r in range(len(SMALL) + 1):
    for T in combinations(SMALL, r):
        for v3 in (0, 1, 2):
            for q in QS:
                # q must exceed every prime of M
                if any(p >= q for p in T) or (q < 100 and v3 and 3 >= q):
                    continue
                total += 1
                D = divisors_le_23(set(T), v3, q)
                if representable(D):
                    continue
                # kill by the index bound
                Imax = F(1)
                if v3: Imax *= F(3, 2) if v3 == 1 else (F(3,2) if v3 >= 1 else F(1))
                # I(3^a) < 3/2 for any a >= 1
                if v3: Imax = F(3, 2)
                for p in T: Imax *= F(p, p - 1)
                qreal = 29 if q > 100 else q  # smallest prime > 23 not dividing M...
                # careful: q must not divide M; q > max(T); take the least such prime
                mx = max(T) if T else 1
                cand = [x for x in [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]
                        if x > mx and x > 3]
                qmin = cand[0] if cand else 101
                Imin = F(2*qmin, qmin + 1)
                status = "KILLED" if Imax <= Imin else "** survives the index bound **"
                fails.append((T, v3, q, sorted(D), float(Imax), qmin, float(Imin), status))

print("configurations checked:", total)
print("configurations where 23 is NOT a subset sum:", len(fails))
surv = [f for f in fails if f[7].startswith("**")]
for f in fails[:40]:
    print("   T=%-24s v3=%d q=%-8s D<=23=%-30s Imax=%.4f  Imin(q>=%d)=%.4f  %s"
          % (f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7]))
print("...")
print("SURVIVORS (not killed by the index bound):", len(surv))
for f in surv:
    print("   T=%-24s v3=%d q=%-8s D<=23=%-30s Imax=%.4f  Imin(q>=%d)=%.4f"
          % (f[0], f[1], f[2], f[3], f[4], f[5], f[6]))
