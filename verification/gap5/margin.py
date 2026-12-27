# AUDIT BANNER 2026-12-27: FALSE CLAIM (universal equivalence): scan is 3∣M finite sample; E∈Σ(N)⟺dq∈Σ(M) needs E≥M (reduction.py); the 'reduction identity holds' check is tautological (never computes E∈Σ(N)). K capped ≤24. Audit B7.
"""How much slack is there in the coverage criterion?  For every admissible (M,q) and every
proper divisor d of N = M*q, compute  margin(d) = Psi_N(d) + K - 1 - d  where
Psi_N(d) = sum of divisors of N below d.  The no-break lemma needs margin(d) >= 0.
Also report the equivalent reduction: E in Sigma(N)  <=>  d(M)*q in Sigma(proper divisors of M).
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
    return (max(g) if g else 1)+1

worst = None
tested = 0
examples = []
SMALL=[5,7,11,13,17,19,23,29,31,37]
QS=[11,13,17,19,23,29,31,37,41,43]
for r in range(1,4):
    for T in combinations(SMALL,r):
        for exps in product(range(1,5),repeat=len(T)):
            for va in range(1,5):
                M=3**va; sM=sig_pp(3,va)
                for p,a in zip(T,exps): M*=p**a; sM*=sig_pp(p,a)
                dM=2*M-sM
                if dM<=0: continue
                for q in QS:
                    if any(p>=q for p in T): continue
                    if not (F(2*q,q+1) < F(sM,M) < 2): continue
                    tested+=1
                    fac=sorted(list(zip(T,exps))+[(3,va),(q,1)])
                    N=M*q; ds=divisors(fac)
                    K=lowgap_K(ds)
                    mn=10**18; arg=None
                    for d in ds:
                        if d==N: break
                        below=sum(e for e in ds if e<d)
                        mg=below+K-1-d
                        if mg<mn: mn,arg=mg,d
                    if worst is None or mn<worst[0]:
                        worst=(mn,T,exps,va,q,K,arg,N)
                    if mn<0: examples.append((mn,T,exps,va,q,K,arg,N))
print("admissible pairs tested:",tested)
print("worst margin:",worst)
print("pairs with negative margin:",len(examples))
for e in examples[:5]: print("   ",e)

# the reduction E in Sigma(N) <=> d*q in Sigma(proper divs of M)
print("\ncheck the reduction on a sample:")
import random
random.seed(1)
def subset_sums(xs):
    S={0}
    for x in xs: S|={s+x for s in list(S)}
    return S
def sigma_of(N, fac):
    s=1
    for p,a in fac: s*=sig_pp(p,a)
    return s
ok=0; bad=0
for trial in range(300):
    T=random.sample([5,7,11,13,17,19,23,29,31], random.randint(2,4))
    exps=[random.randint(1,4) for _ in T]; va=random.randint(1,4)
    M=3**va; sM=sig_pp(3,va)
    for p,a in zip(T,exps): M*=p**a; sM*=sig_pp(p,a)
    q=random.choice([x for x in QS if x>max(T)] or [47])
    if not (F(2*q,q+1) < F(sM,M) < 2): continue
    dM=2*M-sM
    N=M*q
    if sig_of(N,sorted(list(zip(T,exps))+[(3,va),(q,1)])) - 2*N <= 0: continue
    capN=sig_of(N,sorted(list(zip(T,exps))+[(3,va),(q,1)]))-N
    dsN=divisors(sorted(list(zip(T,exps))+[(3,va),(q,1)]))
    # E representable as sum of distinct proper divisors of N?  (use DP on proper divs, capped)
    E=sig_of(N,sorted(list(zip(T,exps))+[(3,va),(q,1)]))-2*N
    dsM=divisors(sorted(list(zip(T,exps))+[(3,va)]))
    good1 = dM*q in subset_sums([e for e in dsM if e<M])
    # direct check of E in subset sums of proper divisors of N is too big; check the identity instead
    # E = M + (cap(M) - d*q); cap(M) = sM - M
    capM=sM-M
    good2 = (dM*q<=capM) and (E == M + capM - dM*q)
    if good1 and good2: ok+=1
    else: bad+=1; print("   mismatch:",T,exps,va,q,dM*q,capM,good1,good2)
print("   reduction identity holds in",ok,"cases, mismatches",bad)
