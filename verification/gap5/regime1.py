# AUDIT BANNER 2026-12-27: FALSE CLAIM (3): sharp target Ψ'_M(D)≥2D for 25≤D<q under pmin≤23 alone is false (C5, slack(29)=-1); (1)(2) 'PROVED' are finite checks only. Superseded by (Rmax)/(Rmid). Audit B11.
"""Regime-I verification suite for PROOF_STATUS.md 1.3.

Checks, in order:

 (1) (L')  the lifting inequality   tau_M(d p^i) >= G_i tau_A(d) + 2 d (p^i-1)/(p-1)
          for M = A p^a, p > p_max(A);  G_i = (p^(i+1)-1)/(p-1).           [claimed PROVED]
 (2) (L)   the exact recurrence      Psi'_M(d p^i) = sum_{j<=a} p^j sum_{e|A, e <= d p^(i-j)} e
                                                                          [claimed PROVED]
 (3) the sharp target of Regime I:   Psi'_M(D) >= 2D   for 25 <= D < q
     over every admissible pair with p_min(M) <= 23.
 (4) the same over the weaker hypothesis  I(M) > 2 - 2/(p_max(M)+1)  alone.
 (5) g(y) >= 0 for y <= 11 (crude odd-harmonic bound) -- checked exhaustively.
"""
from fractions import Fraction as F


def fac(n):
    f = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            f.append((p, a))
        p += 1
    if n > 1:
        f.append((n, 1))
    return f


def divs(n):
    ds = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            ds.append(i)
            if i != n // i:
                ds.append(n // i)
        i += 1
    return sorted(set(ds))


def psip(M, D):
    return sum(e for e in divs(M) if e <= D)


def sig(n):
    s = 0
    i = 1
    while i * i <= n:
        if n % i == 0:
            s += i
            if i != n // i:
                s += n // i
        i += 1
    return s


def lpf(n):
    best = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            n //= d
            best = max(best, d)
        d += 1
    if n > 1:
        best = max(best, n)
    return best


def isprime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


PR = [q for q in range(3, 300) if isprime(q)]


def check_lifting():
    bad = tot = 0
    bad2 = tot2 = 0
    for A in range(3, 4000):
        fa = fac(A)
        pmaxA = max(p for p, _ in fa)
        for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
            if p <= pmaxA:
                continue
            for a in [1, 2, 3]:
                M = A * p ** a
                if M > 200000:
                    continue
                dA = divs(A)
                for d in dA:
                    for i in range(0, a + 1):
                        D = d * p ** i
                        if D > M:
                            continue
                        tot += 1
                        tauM = psip(M, D) - 2 * D
                        tauA = psip(A, d) - 2 * d
                        Gi = sum(p ** j for j in range(i + 1))
                        rhs = Gi * tauA + 2 * d * F(p ** i - 1, p - 1)
                        if F(tauM) < rhs:
                            bad += 1
                        tot2 += 1
                        lhs = psip(M, D)
                        rhs2 = 0
                        for j in range(a + 1):
                            lim = F(d * p ** (i - j))
                            rhs2 += p ** j * sum(e for e in dA if F(e) <= lim)
                        if F(lhs) != F(rhs2):
                            bad2 += 1
    print("(1) (L') lifting inequality : %d cases, violations %d" % (tot, bad))
    print("(2) (L)  exact recurrence   : %d cases, mismatches %d" % (tot2, bad2))


def check_regime1(LIM=120000):
    tot = bad = 0
    for M in range(3, LIM, 2):
        sM = sig(M)
        d = 2 * M - sM
        if d <= 0:
            continue
        I = F(sM, M)
        pmax = lpf(M)
        D = divs(M)
        if D[1] > 23:
            continue
        for q in PR:
            if q <= pmax or M % q == 0:
                continue
            if not (F(2 * q, q + 1) < I < 2):
                continue
            tot += 1
            run = 0
            for x in D:
                if x >= q:
                    break
                run += x
                if x < 25:
                    continue
                if run < 2 * x:
                    bad += 1
    print("(3) sharp target Psi'_M(D) >= 2D, 25<=D<q, admissible + p_min<=23 : "
          "%d pairs, failures %d" % (tot, bad))


def check_index_only(LIM=300000):
    tot = bad = 0
    for M in range(3, LIM, 2):
        sM = sig(M)
        I = F(sM, M)
        if I >= 2:
            continue
        P = lpf(M)
        if not (I > 2 - F(2, P + 1)):
            continue
        tot += 1
        D = divs(M)
        run = 0
        for x in D:
            run += x
            if x < 25:
                continue
            if x > M // 3:
                break
            if run < 2 * x:
                bad += 1
    print("(4) same with the index hypothesis alone (I(M) > 2-2/(p_max+1)) : "
          "%d numbers, failures %d" % (tot, bad))


def check_g_small():
    bad = 0
    for y in range(3, 12, 2):
        T = F(1) + sum((F(1, f) for f in range(3, y, 2)), F(0))
        if T > 2 - F(2, y):
            bad += 1
            print("   g(%d) < 0 : T = %s > %s" % (y, T, 2 - F(2, y)))
    print("(5) g(y) >= 0 for y = 3,5,7,9,11 (odd-harmonic bound) : violations %d" % bad)


if __name__ == "__main__":
    check_lifting()
    check_g_small()
    check_regime1()
    check_index_only()