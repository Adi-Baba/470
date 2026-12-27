# AUDIT BANNER 2026-12-27: Algebra OK at divisors D; universal (★) reading FALSE (C5). Tail claim needs base case slack≥0 at tail start. Finite scan only. Audit B14.
"""The slack criterion for (star), and a scan of the doubling condition.

PROOF_STATUS.md 1.2b.  For the divisors D_1 = 1 < D_2 < ... of M define

    slack(D) = sum_{e | M, e <= D} e  -  2 D + 24 .

Then (star)   Psi_M(D) = sum_{e|M, e<D} e >= D - 24   is equivalent to  slack(D) >= 0,
and for CONSECUTIVE divisors D' < D of M
    slack(D) = slack(D') + 2 D' - D.
Hence (star) holds on a whole tail of the divisor list as soon as the doubling condition
D <= 2 D' holds there.

This script checks (a) the equivalence, (b) for which admissible pairs the doubling
condition D <= 2 D' fails beyond 24, and (c) whether slack stays >= 0 anyway.
"""
from fractions import Fraction as F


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


PR = [q for q in range(3, 400) if isprime(q)]


def slack_report(D):
    """slack at each divisor, and the first place where the doubling condition fails."""
    run = 0
    prev = None
    sl = {}
    bad_doubling = []
    for d in D:
        run += d
        sl[d] = run - 2 * d + 24
        if prev is not None and d > 2 * prev:
            bad_doubling.append((prev, d, sl[prev]))
        prev = d
    return sl, bad_doubling


def main(LIM=80000, W0=23):
    bad_slack = 0
    bad_doubling = 0
    tested = 0
    examples = []
    for M in range(3, LIM, 2):
        sM = sig(M)
        d = 2 * M - sM
        if d <= 0:
            continue
        I = F(sM, M)
        pmax = lpf(M)
        D = divs(M)
        if D[-1] != M:
            continue
        # Regime I: M has a prime factor <= 23 (so the low-divisor set is non-trivial)
        if D[1] > 23:
            continue
        for q in PR:
            if q <= pmax or M % q == 0:
                continue
            if not (F(2 * q, q + 1) < I < 2):
                continue
            tested += 1
            sl, bd = slack_report(D)
            # only divisors < q matter for (star)
            rel = [x for x in D if x < q]
            minsl = min((sl[x] for x in rel), default=None)
            if minsl is not None and minsl < 0:
                bad_slack += 1
                if len(examples) < 8:
                    examples.append(("SLACK", M, q, d, minsl, [x for x in rel if sl[x] < 0][:3]))
            if any(a >= W0 or b > W0 for a, b, _ in bd):
                bad_doubling += 1
                if len(examples) < 16:
                    examples.append(("DOUBLING", M, q, d, None, bd[:3]))
    print("Regime-I admissible pairs tested: %d" % tested)
    print("  (star) failures  (min slack < 0 for some D < q) : %d" % bad_slack)
    print("  doubling-condition failures beyond 24 (D' >= 24 or D > 24) : %d" % bad_doubling)
    for e in examples:
        print("   ", e)


def margins(LIM=60000):
    """Quantitative margins: how much room bound (R) and (star) actually have in Regime I."""
    from fractions import Fraction as F
    worst_slack = None
    worst_g = None
    worst_R = None
    tested = 0
    PR = [q for q in range(3, 300) if isprime(q)]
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
            tested += 1
            run = 0
            for x in D:
                if x >= q:
                    break
                run += x
                sl = run - 2 * x + 24
                if worst_slack is None or sl < worst_slack[0]:
                    worst_slack = (sl, M, q, d, x)
            for y in D:
                if y < 3:
                    continue
                S = sum((F(1, e) for e in D if e < y), F(0))
                g = F(2) - F(2, y) - S
                if worst_g is None or g < worst_g[0]:
                    worst_g = (g, M, y, d)
                R = M * g - (d - 24)
                if worst_R is None or R < worst_R[0]:
                    worst_R = (R, M, q, d, y)
    print("Regime-I admissible pairs: %d" % tested)
    print("  min slack(D),  D<q            :", worst_slack)
    print("  min g(y),     y|M, y>=3       :", worst_g)
    print("  min M*g(y)-(d(M)-24)  [(R)]   :", worst_R)


if __name__ == "__main__":
    main()
    margins()
