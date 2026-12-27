# AUDIT BANNER 2026-12-27: FALSE CLAIM in prints: several 'for all' prints cover only finite ranges (a∈{3,5,7,9}, m<60, p<60, e<6); closing correction (:70-77) is correct. Reword prints to ranges / cite analytic proof. Audit C8.
from fractions import Fraction as F
import sympy as sp
primes = list(sp.primerange(5,60))
ok = True

# ---- (G1) k=2 screen: 1 = 1/p+1/q-3/(pq)-1/v+1/(uv)+4/(uvq)  with u=p^e>=p, v=q^f>=q
mx = F(0)
for p in primes:
    for q in primes:
        if q<=p: continue
        u,v = p,q                      # smallest u,v  (e=f=1) : RHS increasing in u,v? check both ends
        r1 = F(1,p)+F(1,q)-F(3,p*q)-F(1,v)+F(1,u*v)+F(4,u*v*q)
        # also try large u,v (limit)
        r2 = F(1,p)+F(1,q)-F(3,p*q)      # limit as u,v->inf
        mx = max(mx, r1, r2)
print("(G1) k=2 RHS max over p,q>=5 :", float(mx), " < 1 :", mx < 1)
assert mx < 1

# ---- (G2) k=2 screens
# (i) p>=7 : RHS = 5/p+5/q-3/(pq)-5/v+5/(uv)-2/(uvq) <= 5/p + 5/(uv)  <= 5/7+5/49
lim7 = F(5,7)+F(5,49)
print("(G2) p>=7 screen bound:", float(lim7), "<1:", lim7<1); assert lim7 < 1
# (ii) p=5 : exact relation 11 v = 10 q + 1  => q | 1
for f in range(1,12):
    for q in primes:
        v = q**f
        assert not (11*v == 10*q+1)
print("(G2) p=5: 11 q^f = 10 q + 1 has no prime solution: OK")

# ---- (G3) screens and the a>=3 k=2 screen
# (N1) I(n) <= p/(p-1) q/(q-1) but I(n) > 3(2m0-1)/(4 m0)
# (N3) 4 m0 (1+1/p)(1+1/q) <= 3(2m0-1) + 11/(pq)
# (a>=3,k=2) I(n) >= 48/35 but I(n) <= (2*2m*3^a + 22/n)/(m(3^(a+1)-1)/2), n>=pq>=35
worst = F(0)
for m0 in range(4,18):
    for i,p in enumerate(primes):
        for q in primes[i+1:]:
            N1 = F(p,p-1)*F(q,q-1) > F(3*(2*m0-1),4*m0)
            N3 = 4*m0*F(p+1,p)*F(q+1,q) <= F(3*(2*m0-1)*p*q+11, p*q)
            if N1 and N3:
                print("  survives screens: m0=%d p=%d q=%d"%(m0,p,q))
                worst = max(worst, F(p+1,p)*F(q+1,q))
print("(G3) surviving triples all have (1+1/p)(1+1/q) =", float(worst), "= 48/35:", worst==F(48,35))
for a in (3,5,7,9):
    for m in range(4,60):   # 3∤m in the RE regime, so m>=4
        ub = F(2)*(2*m*3**a + F(11,35))/(m*(3**(a+1)-1))   # I(n) = [(2m-1)3^a+r/n]/(m sigma(3^a)), sigma(3^a)=(3^(a+1)-1)/2
        assert ub < F(48,35), (a,m,float(ub))
print("(a>=3, k=2): I(n) < 48/35 for all a>=3, m>=3: OK")

# ---- (G3) k=1 bracket: p^e[(3-2m)p + 6m-3] = r p + 4 m - r  (a=1)
for m0 in range(4,18):
    for p in primes:
        for e in range(1,6):
            for r0 in (5,7,11):
                lhs = p**e*((3-2*m0)*p + 6*m0-3); rhs = r0*p + 4*m0 - r0
                assert not (lhs==rhs)
print("(G3) k=1: bracket identity never satisfied for m0>=4,p>=5: OK")

# ---- a>=2 k=1 : p=5, m<=7, 3^a = [5^{e+1} m + 8 r - m]/[5^e(8-m) - 3m]
found=[]
for m in (4,5,6,7):
    for r0 in (5,7,11):
        for e in range(1,30):
            for a in range(2,12):
                if 5**e*(3**a*(8-m) - 5*m) == 8*r0 + m*(3**(a+1)-1):
                    found.append((m,r0,e,a))
print("(a>=2, k=1) solutions of the exact equation:", found)
assert not found

# --- (G1)/(G2): the corrected two-factor bound (a per-factor 12/5 is FALSE for p>5) ---
from fractions import Fraction as F
f = [2*(1+F(1,p)) for p in (5,7,11,13,17,19,23,29)]
print("\n(G1)/(G2) wrap regimes:")
print("  per-factor 2(1+1/p):", [str(x) for x in f[:4]], "  -> 2(1+1/7) >= 12/5 ?", f[1] >= F(12,5), "(FALSE)")
prod2 = f[0]*f[1]
print("  k>=2 bound (12/5)(16/7) = %s  > 3 ? %s" % (prod2, prod2 > 3))
print("  k=1 possible (p=5, one factor):", f[0], "< 3 ?", f[0] < 3)
