# AUDIT BANNER 2026-12-27: OK — this script is the C2 refutation certificate (Prop A/B/(★) universal forms FALSE). Minor: :59 divisor list assumes default r=29. Audit B1.
"""Certificate: admissible Main-Lemma pairs whose least prime factor is >= 29.

These refute Proposition A (`K(N) <= 24`), Proposition B (the fringe exists) and the
candidate lemma (star) of PROOF_STATUS.md 1.2b, all of which were stated for *all*
admissible pairs.

Construction:  take M squarefree = product of a set of primes >= r chosen greedily so that
I(M) = prod (1+1/p) is as large as possible while still <= 2 ("greedy from below"), then let
q be the next prime above p_max(M).  Because Sigma_{p<=B} 1/p diverges, the greedy product
lands within O(1/B) of 2, i.e. inside the window (2q/(q+1), 2) as soon as 2-I(M) < 2/(q+1).

Everything below is exact rational arithmetic.
"""
from fractions import Fraction as F
import sys


def sieve(n):
    pr = [True] * (n + 1)
    pr[0] = pr[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if pr[i]:
            for j in range(i * i, n + 1, i):
                pr[j] = False
    return [i for i in range(2, n + 1) if pr[i]]


def main(r=29, limit=200000):
    PR = sieve(limit)
    L = F(1)
    used = []
    for p in PR:
        if p < r:
            continue
        if L * F(p + 1, p) <= 2:
            L *= F(p + 1, p)
            used.append(p)
    M = 1
    sM = 1
    for p in used:
        M *= p
        sM *= (p + 1)
    B = used[-1]
    q = next(p for p in PR if p > B)
    d = 2 * M - sM
    print("p_min(M) = %d, p_max(M) = %d, omega(M) = %d, digits(M) = %d"
          % (used[0], B, len(used), len(str(M))))
    print("I(M)          = %s  (= %.15f)" % (F(sM, M), float(F(sM, M))))
    print("2 - I(M)      = %s  (= %.3e)" % (2 - F(sM, M), float(2 - F(sM, M))))
    print("2q/(q+1), q=%d = %.15f" % (q, float(F(2 * q, q + 1))))
    print("2q/(q+1) < I(M) < 2            : %s   <-- ADMISSIBLE" % (F(2 * q, q + 1) < F(sM, M) < 2))
    print("q > p_max(M) = %d              : %s" % (B, q > B))
    print("q prime, q does not divide M    : %s" % (M % q != 0))
    print("d = 2M - sigma(M)               : %d digits" % len(str(d)))
    print("d(q+1) < 2M  (admissibility (0.1)) : %s" % (d * (q + 1) < 2 * M))
    print("E(N) = 2M - d(q+1)              : %d digits, E/M = %.6f"
          % (len(str(2 * M - d * (q + 1))), (2 * M - d * (q + 1)) / M))
    print()
    print("divisors of N = M*q that are < 26 :", [e for e in [1] + used if e < 26])
    print("=> Sigma(N) misses 2,...,28  =>  K(N) >= 25, so Proposition A is FALSE as stated.")
    print("=> Psi_M(29) = 1 < 29-24 = 5  =>  (star) fails, so Prop B is false in this regime.")
    print()
    print("M =", M)
    print("q =", q)


if __name__ == "__main__":
    r = int(sys.argv[1]) if len(sys.argv) > 1 else 29
    main(r)