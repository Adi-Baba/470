# AUDIT BANNER 2026-12-27: BUG: solver hard-codes base 5 / extraction 7 while survivors range over all (p,q)<400; N=0 case skipped. Restrict to (5,7) or parametrize. Audit C3.
# Finite completion of (G3): n = p^e q^f (p<q primes >=5), 4 m0 sigma(n) = 3(2 m0 -1) n + r0.
# Necessary conditions:
#  (N1) m0 <= 17                      [from I(n) <= 35/24 and I(n) > 3(2m0-1)/(4m0)]
#  (N2) (2 m0 - 3) <= 3(2 m0 -1) S + 2/(p q),  S = 1/p + 1/q - 1/(pq)
# Exact identity (starstar):  7^f (5^e C - 4 m0 q) = 4 m0 p 5^e - 4 m0 + r0 (p-1)(q-1)
#   with  C = 4 m0 - (2 m0 -3) p q + 3(2 m0 -1)(p+q-1),  requiring  5^e C > 4 m0 q,
#   and then  D := 5^e C - 4 m0 q  divides  N := 16 m0^2 p q - C(4 m0 - r0 (p-1)(q-1)).
from fractions import Fraction as F
import sympy as sp

primes = list(sp.primerange(5, 400))
survivors = []
for m0 in range(4, 18):
    for i, p in enumerate(primes):
        for q in primes[i+1:]:
            S = F(1, p) + F(1, q) - F(1, p*q)
            if F(2*m0 - 3) <= 3*(2*m0 - 1)*S + F(2, p*q):
                survivors.append((m0, p, q))
print("cases surviving (N1)+(N2):", len(survivors))
print("  (m0,p,q):", survivors)

# solve the exact equation in (e,f) for each survivor and r0, using D | N
found = []
checked = 0
for (m0, p, q) in survivors:
    for r0 in (5, 7, 11):
        C = 4*m0 - (2*m0 - 3)*p*q + 3*(2*m0 - 1)*(p + q - 1)
        N = 16*m0*m0*p*q - C*(4*m0 - r0*(p-1)*(q-1))
        if C <= 0:
            continue                      # 5^e C > 4 m0 q impossible
        e = 1
        while True:
            D = 5**e * C - 4*m0*q
            if D <= 0:
                break
            if abs(N) and D <= abs(N):   # D | N can only hold if D <= |N|
                if N % D == 0:
                    num = 4*m0*p*5**e - 4*m0 + r0*(p-1)*(q-1)
                    if num > 0 and num % D == 0:
                        qv = num // D
                        f = 0; tmp = qv
                        while tmp % 7 == 0 and tmp > 0:
                            tmp //= 7; f += 1
                        if tmp == 1 and f >= 1:
                            found.append((m0, p, e, q, f, r0, C, D, N))
                        checked += 1
            e += 1
            if e > 400: break
print("candidate (e,f) passing the D|N screen:", checked)
print("actual solutions found:", found)
