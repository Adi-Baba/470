# AUDIT BANNER 2026-12-27: FALSE CLAIM (universal scope): finite sample only (3∣M, ≤4 extra primes ≤37, exps≤4, q≤47; K capped ≤24 by construction). Not 'every admissible N'. Audit B2.
"""Is the classical practical-number criterion (K-shifted) satisfied by every admissible N?

Criterion: with N = p_1^a1 * ... * p_k^ak (p_1 = 3 < p_2 < ... < p_k = q), let
    W_0 = end of the interval [K, W_0] covered by the divisors <= 23 (the low-gap step),
and require, for i >= 2,
    p_i  <=  K + sum_{j<i} sigma(p_j^a_j) .
If this holds for every i, the standard practical-number induction gives
[K, cap-K] subset of Sigma(N) (no break).
"""
from fractions import Fraction as F
from itertools import combinations, product

def sig_pp(p,a): return (p**(a+1)-1)//(p-1)
def divisors(fac):
    ds=[1]
    for p,a in fac: ds=[d*p**e for d in ds for e in range(a+1)]
    return sorted(set(ds))
def lowgap_K(ds):
    S={0}
    for d in ds:
        if d<=23: S|={s+d for s in list(S)}
    g=[x for x in range(2,24) if x not in S]
    K=(max(g) if g else 1)+1
    W=K-1
    while W+1 in S: W+=1
    return K,W

tested=0; bad=[]
SMALL=[5,7,11,13,17,19,23,29,31,37]
QS=[11,13,17,19,23,29,31,37,41,43,47]
for r in range(1,5):
    for T in combinations(SMALL,r):
        for exps in product(range(1,5),repeat=len(T)):
            for va in range(1,6):
                M=3**va; sM=sig_pp(3,va)
                for p,a in zip(T,exps): M*=p**a; sM*=sig_pp(p,a)
                if 2*M-sM<=0: continue
                for q in QS:
                    if any(p>=q for p in T): continue
                    if not (F(2*q,q+1) < F(sM,M) < 2): continue
                    tested+=1
                    fac=sorted(list(zip(T,exps))+[(3,va),(q,1)])
                    ds=divisors(fac); K,W=lowgap_K(ds)
                    acc=K                       # running "coverage budget" = K + sum of sigma of earlier blocks
                    block=0
                    for (p,a) in fac:
                        s=sig_pp(p,a)
                        if p!=3 and s==sig_pp(p,a) and p>3:
                            # condition: p <= K + sum of sigma of the earlier blocks
                            if p > K + block:
                                bad.append((T,exps,va,q,K,p,K+block))
                                break
                        block += s
print("admissible pairs tested:",tested)
print("pairs violating the K-shifted practical criterion:",len(bad))
for b in bad[:12]: print("   T=%s exps=%s v3=%d q=%d K=%d  prime=%d  > K+sum sigma(earlier)=%d"%b)
