# AUDIT BANNER 2026-12-27: FALSE CLAIM (universal (C)/(★)): finite scan M<80000, q<500 only; universal form falsified by C5 (M=∏{3,29,…,163}, q=167). Audit B9.
"""Check criterion (C) of PROOF_STATUS.md 1.2a:  h_N(q*e) <= W0+1 = 24 for every divisor
e | M with e < M, over all admissible pairs (M odd deficient, q prime > p_max(M),
2q/(q+1) < I(M) < 2)."""
from fractions import Fraction as F
import sys

def sig(n):
    s = 0; i = 1
    while i*i <= n:
        if n % i == 0:
            s += i
            if i != n//i: s += n//i
        i += 1
    return s

def divs(n):
    ds = []; i = 1
    while i*i <= n:
        if n % i == 0:
            ds.append(i)
            if i != n//i: ds.append(n//i)
        i += 1
    return sorted(set(ds))

def lpf(n):
    best = 1; d = 2
    while d*d <= n:
        while n % d == 0:
            n //= d; best = max(best, d)
        d += 1
    if n > 1: best = max(best, n)
    return best

def isprime(n):
    if n < 2: return False
    d = 2
    while d*d <= n:
        if n % d == 0: return False
        d += 1
    return True

PR = [q for q in range(3, 500) if isprime(q)]
LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 80000
v = 0; tested = 0; worst = None
for M in range(3, LIM, 2):
    sM = sig(M); d = 2*M - sM
    if d <= 0: continue
    I = F(sM, M); pmax = lpf(M)
    for q in PR:
        if q <= pmax or M % q == 0: continue
        if not (F(2*q, q+1) < I < 2): continue
        tested += 1
        DN = sorted(set(divs(M)) | {q*e for e in divs(M)})
        for e in divs(M):
            if e >= M: continue
            D = q*e
            h = D - sum(x for x in DN if x < D)
            if h > 24:
                v += 1
                if worst is None or h > worst[0]: worst = (h, M, q, d, e)
print("admissible pairs: %d ; violations of h_N(q*e) <= 24 : %d ; worst = %s"
      % (tested, v, worst))
