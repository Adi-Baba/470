# AUDIT BANNER 2026-12-27: INCOMPLETE: (e,f) truncated at 60 unjustified (unbounded-e family exists); superseded by a1_k3b.py. Step-1 forcing asserted, not proved. Audit C1.
"""a1 = 1, omega(n) = 3 -- exact case analysis (19_lemma42b.md 5.4, rewritten).

Master equation 4m*sigma(n) = 3(2m-1)n + r with m >= 4, r in {5,7,11}, n odd, 3 |/ n.
 1. I(n) < 3/2  =>  k <= 3, and for k = 3 the primes are {5,7,s} with s < 36.
 2. 3 |/ r and the master equation give 3 |/ m and 3 |/ beta = 3n-2sigma(n); hence (RE2):
    no prime = 2 (mod 3) occurs to an odd power  =>  v5(n) even >= 2, and v_s(n) even if
    s = 2 (mod 3); also 3 |/ sigma(7^f)  =>  f != 2 (mod 3).
 3. I(n) < 3/2 with v5 >= 2  =>  s in {19,23,29,31} and (e,f) in a finite set.
 4. For each (s,e,f): n = N0*s^g, beta = (A*s^g + 2*S0)/(s-1), so
       2 beta | 3n - r   <=>   s^g * [3*N0*(s-1) - 2*m*A] = 4*S0*m + (s-1)*r ,
    an equation linear in s^g and m with m bounded  =>  finite exact check.
"""
from fractions import Fraction as F

PRIMES = [2,3,5,7,11,13,17,19,23,29,31]
def sig_pow(p,a): return (p**(a+1)-1)//(p-1)
def I_pow(p,a): return F(sig_pow(p,a), p**a)

print("step 1: three primes p<q<s with (5,7,s) forced, prod p/(p-1) > 3/2  <=>  s < 36")
print("   -> s in", [s for s in PRIMES if s > 7 and F(5,4)*F(7,6)*F(s,s-1) > F(3,2)])

print("\nstep 3: surviving (e,f) per s   [e even >= 2, f != 2 mod 3, I(5^e)I(7^f)I(s) < 3/2]")
cands = []
for s in PRIMES:
    if s <= 7 or not F(5,4)*F(7,6)*F(s,s-1) > F(3,2): continue
    for e in range(2, 61, 2):
        for f in range(1, 61):
            if (f + 1) % 3 == 0: continue
            if I_pow(5,e)*I_pow(7,f)*I_pow(s,1) < F(3,2):
                cands.append((s,e,f))
print("   ", cands)

print("\nstep 4: exact divisibility check (m bounded, g >= 1 with parity if s = 2 mod 3)")
total = 0
for (s,e,f) in cands:
    N0 = 5**e * 7**f
    S0 = sig_pow(5,e) * sig_pow(7,f)
    A  = 3*N0*(s-1) - 2*S0*s                       # beta*(s-1) = A*s^g + 2*S0
    assert (A + 2*S0) % (s-1) == 0
    Mmax = (3*N0*(s-1) - 1) // (2*A)               # denominator > 0 forces this bound on m
    hits = []
    for m in range(4, Mmax+1):
        for r in (5,7,11):
            num, den = 4*S0*m + (s-1)*r, 3*N0*(s-1) - 2*m*A
            if den <= 0 or num % den: continue
            v = num // den
            # is v a power of s ?
            t, g = v, 0
            while t % s == 0 and t > 1: t //= s; g += 1
            if t == 1 and g >= 1:
                if s % 3 != 2 or g % 2 == 0:
                    hits.append((m, r, g))
    total += len(hits)
    print("   s=%-3d e=%-3d f=%-3d  N0=%-22d A=%-22d m<=%-6d hits: %s"
          % (s, e, f, N0, A, Mmax, hits if hits else "none"))
print("\ntotal hits:", total)
