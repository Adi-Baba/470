# AUDIT BANNER 2026-12-27: OK (algebra verified in audit). Caveats: random sampling is sanity only; construction forces 3∣M, q∈QS unstated in header. Audit B10.
"""KEY REDUCTION (18 -> a statement about M alone), corrected.

N = M*q, q prime > p_max(M);  d := d(M) = 2M - sigma(M);  D_p(M) = divisors of M except M,
total cap(M) = sigma(M) - M = M - d;  E := E(N) = sigma(N) - 2N = 2M - d(q+1).  Exact identity:

    E = M + ( cap(M) - d*q ).                                                     (*)

The map s -> cap(M) - s is an involution on the subset sums of D_p(M).  Hence:

    E in Sigma(N)  <=>  cap(M) - d*q in Sigma(D_p(M))  <=>  d*q in Sigma(D_p(M)),

but the middle statement needs cap(M) - d*q >= 0.  (*) shows that condition is EXACTLY E >= M.
So:

  * regime E >= M  ("M small deficiency"):  N is pseudoperfect  <=>  d*q is a sum of distinct
    proper divisors of M.  Since d*q >= q >= 11 and a fringe [K_M, cap(M)-K_M] for M exists,
    the whole question is d*q >= K_M  (plus d*q <= cap(M)-K_M).
  * regime E < M : the direct fringe argument on N is needed instead.

This script verifies (*) exactly, and checks on samples which regime each pair falls in.
"""
import random
from fractions import Fraction as F

def sig_pp(p, a): return (p**(a+1)-1)//(p-1)

random.seed(7)
PR = [5, 7, 11, 13, 17, 19, 23, 29, 31]
QS = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

ident = mism = reg_GE = reg_LT = 0
for _ in range(6000):
    k = random.randint(1, 3)
    T = random.sample(PR, k)
    exps = [random.randint(1, 4) for _ in T]
    va = random.randint(1, 4)
    M = 3**va; sM = sig_pp(3, va)
    for p, a in zip(T, exps):
        M *= p**a; sM *= sig_pp(p, a)
    d = 2*M - sM
    if d <= 0: continue
    q = random.choice([x for x in QS if x > max(T)])
    if not (F(2*q, q+1) < F(sM, M) < 2): continue
    E = 2*M - d*(q+1)
    if E <= 0: continue
    capM = sM - M
    sN = sM*(q+1); N = M*q; capN = sN - N
    if E != M + capM - d*q or capN != M*q + E:
        mism += 1; continue
    ident += 1
    if capM - d*q >= 0: reg_GE += 1
    else: reg_LT += 1

print("admissible samples:", ident, " identity (*) exact:", ident - mism, " mismatches:", mism)
print("  regime E >= M (complement trick applies):", reg_GE)
print("  regime E <  M (needs the direct fringe) :", reg_LT)
print()
print("worked example  M = 3^2*5*7*11*13*17:")
M = 3**2*5*7*11*13*17
sM = sig_pp(3,2)*sig_pp(5,1)*sig_pp(7,1)*sig_pp(11,1)*sig_pp(13,1)*sig_pp(17,1)
d = 2*M - sM
print("   M=%d  sigma(M)=%d  I(M)=%.6f  d(M)=%d" % (M, sM, float(F(sM,M)), d))
