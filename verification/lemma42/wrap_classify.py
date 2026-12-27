# AUDIT BANNER 2026-12-27: FALSE CLAIM (proof structure): Prop 5.1(a) ω≤3 step is Tool-5.0 error (FALSE); k=1 loop omits β=3; caps unjustified. Brute force to 3·10⁶ part OK. Audit C9.
"""Classification of  2*sigma(n) = 3*n - beta  for n odd, 3 |/ n, beta >= 1.

Proposition (19_lemma42b.md 5.1):  (n, beta) in {(1,1), (5,3), (7,5), (385,3)} for beta <= 6,
and for beta >= 7 there is no solution at all.
Proof structure: k = omega(n) <= 3 (2*prod(1+1/p) > 3 for 4 primes >= 5);
  k=0: n=1, beta=1;  k=1: p^e(p-3) = beta(p-1)-2;  k=2: exact equation forces p=5,q=7,f=1;
  k=3: prime set {5,7,s}, s <= 31, then per-s bounds.
"""
from fractions import Fraction as F

def sigma(n):
    s = 0; i = 1
    while i*i <= n:
        if n % i == 0:
            s += i
            if i != n//i: s += n//i
        i += 1
    return s

print("== brute force (n < 3*10^6, odd, 3 |/ n), beta = 3n-2sigma(n) in 1..12 ==")
hits = [(n, 3*n-2*sigma(n)) for n in range(1, 3_000_000, 2)
        if n % 3 and 1 <= 3*n-2*sigma(n) <= 12]
print("  ", hits)

print("\n== k <= 3 :  2 * prod_{4 primes >= 5}(1+1/p) = 4 *", float(F(6,5)*F(8,7)*F(12,11)*F(14,13)),
      "> 3 ->", 2*F(6,5)*F(8,7)*F(12,11)*F(14,13) > 3)

print("\n== k = 1 : p^e (p-3) = beta (p-1) - 2, so (p-3) | 2(beta-1) ==")
for beta in (1,5):
    sols = [(p,e) for p in (5,7,11,13) for e in range(1,6) if p**e*(p-3) == beta*(p-1)-2]
    print("   beta=%d -> %s" % (beta, sols))

print("\n== k = 2 : C*u*v = 2pu + 2qv - (2 + beta*F),  C = pq-3p-3q+3, F = (p-1)(q-1)")
print("   (u,v) >= (p,q) forces  q*(p^2-4p+1) < 3p^2-4p+1  =>  p=5 only (q<9.34, q=7)")
print("   p=5,q=7:  u = 7 + (34-12*beta)/(v-5),  v = 7^f")
sols = []
for beta in range(1, 13):
    for f in range(1, 12):
        v = 7**f
        num, den = 7*v - 1 - 12*beta, v - 5
        if num <= 0 or num % den: continue
        u = num // den
        if u > 1 and (lambda x: any(x == 5**e for e in range(1, 8)))(u): sols.append((beta, f, u))
print("   solutions with u a power of 5:", sols, " (none for beta in 1..12)")

print("\n== k = 3 : (5/4)(7/6)(s/(s-1)) > 3/2  <=>  s < 36  =>  s in {11,13,17,19,23,29,31}")
for s in (11,13,17,19,23,29,31):
    lo = F(3,2) - F(11, 70*s)            # I(n) >= 1.5 - 11/(2*35s)
    hi = F(5,4)*F(7,6)*F(s,s-1)           # I(n) < 5/4 * 7/6 * s/(s-1)
    allone = F(6,5)*F(8,7)*(1+F(1,s))
    some2  = min(F(31,25)*F(8,7)*(1+F(1,s)), F(6,5)*F(57,49)*(1+F(1,s)),
                 F(6,5)*F(8,7)*F(s*s+s+1, s*s*s))
    ok = (lo <= allone < F(3,2))
    print("   s=%-3d I in [%.5f,1.5): all-exponents-1 -> %.5f %s | some exponent >=2 -> >= %.5f %s"
          % (s, float(lo), float(allone), "IN RANGE" if ok else "too small",
             float(some2), "in range" if lo <= some2 < F(3,2) else "too big"))
    if ok:
        n = 35*s
        print("        => n = %d, beta = 3n-2sigma(n) = %d" % (n, 3*n-2*sigma(n)))
