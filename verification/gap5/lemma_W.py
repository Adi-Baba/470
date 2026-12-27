# AUDIT BANNER 2026-12-27: Candidate Lemma W FALSE as derived (C3: I(x)≥I(M) backwards). Scan is finite evidence only; corrected form lemma_W2. Audit B5.
"""Lemma W (candidate):  for odd M > 1 with d = d(M) = 2M - sigma(M) > 0,
        max_{x | M, x < M} ( x - Psi_M(x) )  <=  d,
where Psi_M(x) = sum of divisors of M strictly below x.
This single inequality is what the coverage step needs (see proof notes).
"""
from fractions import Fraction as F
import sys

def sigma(n):
    s = 0; i = 1
    while i*i <= n:
        if n % i == 0:
            s += i
            if i != n//i: s += n//i
        i += 1
    return s

def divisors(n):
    ds = []; i = 1
    while i*i <= n:
        if n % i == 0:
            ds.append(i)
            if i != n//i: ds.append(n//i)
        i += 1
    return sorted(set(ds))

worst = []
viol = 0
tested = 0
LIM = 3000000
for n in range(3, LIM, 2):
    d = 2*n - sigma(n)
    if d <= 0: continue
    tested += 1
    ds = divisors(n)
    S = 0
    hmax = -10**9; arg = None
    for x in ds:
        if x == n: break
        h = x - S
        if h > hmax: hmax, arg = h, x
        S += x
    if hmax > d:
        viol += 1
        if len(worst) < 8: worst.append((n, d, hmax, arg))
print("odd deficient n < %d tested: %d" % (LIM, tested))
print("violations of Lemma W:", viol, worst)
