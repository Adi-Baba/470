"""Is Proposition B true?  The greedy coverage can break when d(M) is small and q is large,
because the coverage after processing D(M) is only sigma(M) = 2M - d, while the next divisor
is q (or 3q).  Admissibility gives q < 2M/d - 1.  So look for admissible pairs with the
*first* break: process divisors in increasing order, coverage from [K, W0] using divisors <= 23.
"""
from fractions import Fraction as F
from itertools import combinations, product

def sig_pp(p,a): return (p**(a+1)-1)//(p-1)
def divs(fac):
    ds=[1]
    for p,a in fac: ds=[d*p**e for d in ds for e in range(a+1)]
    return sorted(set(ds))

def greedy_break(fac):
    ds = divs(fac); N = ds[-1]
    small = [d for d in ds if d <= 23]
    S = {0}
    for d in small: S |= {x+d for x in list(S)}
    g = [x for x in range(2,24) if x not in S]
    K = (max(g) if g else 1)+1
    W = K-1
    while W+1 in S: W += 1
    for d in ds:
        if d <= 23: continue
        if d == N: break
        if K + d > W+1: return K, d, W  # AUDIT FIX 2026-12-27: K-shifted condition
        W += d
    return K, None, W

# hunt: M with SMALL deficiency d, and q as large as admissibility allows
best = []
PR = [3,5,7,11,13,17,19,23,29]
for r in range(2,6):
    for T in combinations(PR, r):
        for exps in product(range(1,6), repeat=len(T)):
            M=1; sM=1
            for p,a in zip(T,exps): M*=p**a; sM*=sig_pp(p,a)
            d = 2*M-sM
            if d <= 0: continue
            if d > 40: continue
            # largest admissible q: q prime > p_max(M), q < 2M/d - 1
            lim = 2*M//d - 1
            qs = [x for x in range(PR[-1]+2, min(lim, 10**5)) if all(x % p for p in range(2, int(x**0.5)+1))]
            for q in qs[-3:] if qs else []:
                if q in T: continue
                if not (F(2*q, q+1) < F(sM,M) < 2): continue
                K, bd, W = greedy_break(sorted(list(zip(T,exps))+[(q,1)]))
                best.append((d, T, exps, q, K, bd, 2*M//d-1))
best.sort(key=lambda t: t[0])
print("admissible pairs with d(M) <= 40:", len(best))
print("smallest deficiencies found:")
seen=set()
for b in best:
    if b[0] in seen: continue
    seen.add(b[0])
    print("   d=%-4d M=%s exps=%s q=%-6d K=%-3d break-at=%s  (q max allowed %d)"
          % (b[0], str(b[1]), b[2], b[3], b[4], b[5], b[6]))
brk = [b for b in best if b[5] is not None]
print("pairs where the greedy breaks:", len(brk))
for b in brk[:10]: print("   ", b)
