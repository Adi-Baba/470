# AUDIT BANNER 2026-12-27: STALE/FALSE premise: encodes Lemma 2.2′ forcing, which is FALSE (M=3003², d=819, r=0, m=11011). Usable form is RE/H8 with Even d. Audit C5.
"""Windows for the conditional Lemma 2.2 (square case, tiny pairs, 3|M)."""
from fractions import Fraction as F
from math import log

# M = 3^(2a) 5^(2e); A = 16 - X - 1 = 3*5^(-2e) + 5*3^(-2a) - 3^(-2a)5^(-2e)
# m(16-X) = 8 - 8r/M with M >= 225, 0 <= r <= 11, m >= 6, X < 15.
# => m < 8 (since m(16-X) > m and < 8) => m in {6,7}
# => 16-X = (8-8r/M)/m in [7.60889/7 , 8/6]  =>  A in [lo_m, hi_m]
lo8, hi8 = F(8) - F(88,225), F(8)
wins = {m: (lo8/m - 1, hi8/m - 1) for m in (6, 7)}
print("r/M window: 8-8r/M in [%.6f, %d]" % (float(lo8), 8))
for m, (lo, hi) in wins.items():
    print("  m=%d  =>  A in [%.6f, %.6f]" % (m, float(lo), float(hi)))

def A(a, e):
    return F(3, 5**(2*e)) + F(5, 3**(2*a)) - F(1, 3**(2*a) * 5**(2*e))

def M(a, e):
    return 3**(2*a) * 5**(2*e)

def sig_pow(p, k):  # sigma(p^k)
    return (p**(k+1) - 1)//(p-1)

print("\nchecking every (a,e) with a,e >= 1, M <= 10^40:")
bad = 0
for a in range(1, 40):
    for e in range(1, 40):
        if M(a, e) > 10**40: break
        Av = A(a, e); Mv = M(a, e)
        for m in (6, 7):
            # exact equation:  m(16-X) = 8 - 8r/M  <=>  r = M*(8 - m(1+A))/8
            rhs = F(Mv) * (F(8) - m*(1+Av)) / 8
            lo, hi = F(0), F(11)
            if lo <= rhs <= hi:
                print("  HIT a=%d e=%d m=%d r=%s" % (a, e, m, rhs)); bad += 1
        # also the exact index check used to force p=5: I(M) in [11/6, 2)
        I = F(sig_pow(3,2*a)*sig_pow(5,2*e), Mv)
        if not (F(11,6) <= I < 2):
            print("  note: I(M) out of range for a=%d e=%d (I=%.4f)" % (a, e, float(I)))
print("hits:", bad)

print("\nsanity: A in window for m=7 at (a>=3, e=1)?")
for a in (3, 4, 5, 10):
    print("  a=%-3d A=%.6f  in m=7 window %s" % (a, float(A(a,1)),
          wins[7][0] <= A(a,1) <= wins[7][1]))
print("=> those still die because r = M(8-7(1+A))/8 = M(1-7A)/8 >= M*0.1117/8 > 11.")
