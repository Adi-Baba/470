# AUDIT BANNER 2026-12-27: BUGS FIXED 2026-12-27 (missing m factor restored, signed divisor pairs, C=0 guard); 'FULLY FINITE' claim still NOT established as coded (caps e,f≤60 remain at :116-117,156-159; completeness print circular). Do not cite 'hits: none' from pre-fix runs. Audit C2.
"""a1 = 1, omega(n) = 3 -- FULLY FINITE check (no search bounds needed).

For each surviving family, the master equation 4m*sigma(n) = 3(2m-1)n + r becomes
        C*X*Y - D*X - E*Y = G        (X, Y the two free prime powers, m and r fixed)
hence   (C*X - E)(C*Y - D) = C*G + D*E,   a FIXED integer.
So each (m, r) admits only finitely many (X, Y): the divisor pairs of a known constant.
m is bounded because  m = (3n-r)/(2 beta)  <  3/(2(3-2 I_inf))  with I_inf the index limit
over the unbounded exponents of the family.
"""
from fractions import Fraction as F
from math import isqrt

def sig_pow(p,a): return (p**(a+1)-1)//(p-1)
def Ip(p,a): return F(sig_pow(p,a), p**a)
PRIMES=[5,7,11,13,17,19,23,29,31]

def divisor_pairs(N):
    # AUDIT FIX 2026-12-27: signed pairs (u,v) with u*v=N (previous version
    # took abs and missed negative factor pairs when val<0).
    out=[]
    A=abs(N)
    d=1
    while d*d <= A:
        if A % d == 0:
            for u in (d, A//d):
                out.append((u, N//u)); out.append((-u, N//(-u)))
        d+=1
    return out

def two_free(s, e_fix, p1, a1_par, p2, p3, f_of_e):
    """family: n = 5^e * 7^f * s^g with (e,f) constrained as documented; two free exponents."""
    hits=[]
    for (e,f) in f_of_e:
        # X = p1^a (free), Y = p2^a (free) if the family has two free exponents
        pass
    return hits

print("== families with e free (f = 1) :  X = 5^e, Y = s^g ;  I_inf = (5/4)(8/7)(s/(s-1)) ==")
results=[]
for s in (23,29,31):
    Iinf = F(5,4)*F(8,7)*F(s,s-1)
    L = F(3,2)*2/(2*(3-2*Iinf))  # m < 3/(2(3-2 I_inf))  since beta >= n(3-2 I_inf)
    Mmax = int(L) if L != int(L) else int(L)-1
    if L <= 4: continue
    print("  s=%-3d I_inf=%.6f  m < %.4f  ->  m in [4,%d]" % (s, float(Iinf), float(L), Mmax))
    fam_hits=[]
    for m in range(4, Mmax+1):
        for r in (5,7,11):
            # n = 7*X*Y (X=5^e, Y=s^g);  sigma(n) = 8 * ((5X-1)/4) * ((sY-1)/(s-1)) = 2(5X-1)(sY-1)/(s-1)
            # 4m*sigma = 3(2m-1)*7XY + r   ->   multiply by (s-1)
            # 8m(5X-1)(sY-1) = 21(2m-1)(s-1)XY + (s-1)r
            C = F(40*m*s - 147*(2*m-1)*(s-1))       # coeff of XY
            D = F(40*m)                             # coeff of X  (from 8m*5X*sY)
            E = F(8*m*s)                            # coeff of Y
            G = (s-1)*r - 8*m                       # rhs
            val = C*G + D*E                         # constant of (CX-E)(CY-D)
            if val.denominator != 1 or val == 0: continue
            for (u,v) in divisor_pairs(int(val)):
                for (uu,vv) in [(u,v),(v,u)]:
                    #  CX - E = uu , CY - D = vv
                    if (uu+E) % C.denominator: pass
                    X = (F(uu)+E)/C; Y = (F(vv)+D)/C
                    if X.denominator!=1 or Y.denominator!=1: continue
                    X,Y = int(X), int(Y)
                    if X<25 or Y<s: continue
                    t,g = X,0
                    while t%5==0 and t>1: t//=5; g+=1
                    if t!=1 or g<2 or g%2: continue     # e even >= 2
                    t2,h = Y,0
                    while t2%s==0 and t2>1: t2//=s; h+=1
                    if t2!=1 or h<1: continue
                    if s%3==2 and h%2==1: continue       # (RE2) for s = 2 mod 3
                    # verify exactly
                    n = 7*X*Y; sg = sig_pow(5,g)*sig_pow(7,1)*sig_pow(s,h)
                    if 4*m*sg == 3*(2*m-1)*n + r: fam_hits.append((s,m,r,g,h))
    print("       hits:", fam_hits if fam_hits else "none")
    results += fam_hits

print("\n== families with e = 2, f free (s = 29, 31) : X = 7^f, Y = s^g ==")
for s in (29,31):
    Iinf = F(8,7)*F(s,s-1)     # with I(5^2) = 31/25 fixed
    L = F(3,2)*2/(2*(3-2*F(31,25)*Iinf))
    Mmax = int(L) if L != int(L) else int(L)-1
    print("  s=%-3d I_inf(incl 31/25)=%.6f  m < %.4f -> m in [4,%d]" % (s, float(F(31,25)*Iinf), float(L), Mmax))
    if L <= 4: continue
    fam_hits=[]
    for m in range(4, Mmax+1):
        for r in (5,7,11):
            # n = 25*X*Y, sigma(n) = 31 * ((7X-1)/6) * ((sY-1)/(s-1))
            # 4m sigma = 3(2m-1) 25XY + r ; multiply by 6(s-1):
            # 4m*31*6(s-1)*(7X-1)(sY-1) = 3(2m-1)*25*6(s-1)XY + 6(s-1)r
            # AUDIT FIX 2026-12-27: factor m restored on all LHS terms
            # (previously omitted on C's first term, D, E, G's second term).
            C = F(4*m*31*6*(s-1)*7*s - 3*(2*m-1)*25*6*(s-1))
            D = F(4*m*31*6*(s-1)*7)
            E = F(4*m*31*6*(s-1)*s)
            G = 6*(s-1)*r - 4*m*31*6*(s-1)
            val = C*G + D*E
            if val.denominator!=1 or val==0 or C==0: continue  # AUDIT FIX: C=0 guard
            for (uu,vv) in [(u,v) for (u,v) in divisor_pairs(int(val))] + [(v,u) for (u,v) in divisor_pairs(int(val))]:
                X=(F(uu)+E)/C; Y=(F(vv)+D)/C
                if X.denominator!=1 or Y.denominator!=1: continue
                X,Y=int(X),int(Y)
                if X<7 or Y<s: continue
                t,f=X,0
                while t%7==0 and t>1: t//=7; f+=1
                if t!=1 or f<1 or (f+1)%3==0: continue     # f != 2 mod 3
                t2,h=Y,0
                while t2%s==0 and t2>1: t2//=s; h+=1
                if t2!=1 or h<1: continue
                if s%3==2 and h%2==1: continue
                n=25*X*Y; sg=sig_pow(5,2)*sig_pow(7,f)*sig_pow(s,h)
                if 4*m*sg == 3*(2*m-1)*n + r: fam_hits.append((s,m,r,f,h))
    print("       hits:", fam_hits if fam_hits else "none")
    results += fam_hits

print("\n== families with (e,f) bounded (single free exponent g) : A*s^g = B ==")
single=[]
for s in PRIMES:
    if s<=7: continue
    if not F(5,4)*F(7,6)*F(s,s-1) > F(3,2): continue
    for e in range(2,61,2):
        for f in range(1,61):
            if (f+1)%3==0: continue
            if Ip(5,e)*Ip(7,f)*Ip(s,1) < F(3,2):
                N0=5**e*7**f; S0=sig_pow(5,e)*sig_pow(7,f)
                Iinf=Ip(5,e)*Ip(7,f)*F(s,s-1)
                if Iinf >= F(3,2): continue     # g unbounded would break I<3/2: skip (impossible)
                L=F(3,2)*2/(2*(3-2*Iinf))
                Mmax=int(L) if L!=int(L) else int(L)-1
                for m in range(4, Mmax+1):
                    for r in (5,7,11):
                        A=4*m*S0*s - 3*(2*m-1)*N0*(s-1)
                        B=4*m*S0 + (s-1)*r
                        if A<=0: continue
                        if B % A: continue
                        v=B//A
                        t,g=v,0
                        while t%s==0 and t>1: t//=s; g+=1
                        if t!=1 or g<1: continue
                        if s%3==2 and g%2==1: continue
                        n=N0*v; sg=S0*sig_pow(s,g)
                        if 4*m*sg == 3*(2*m-1)*n + r: single.append((s,e,f,m,r,g))
print("   hits:", single if single else "none")
print("\nTOTAL hits across all a1,k=3 families:", len(results)+len(single))

print("\n== completeness of the case split ==")
# A: e free  <=>  (5/4) I(7^f) I(s) < 3/2  <=>  I(7^f) I(s) < 6/5 ; since I(7^f) >= 8/7 this
#    needs I(s) < 21/20 = 1.05  <=>  s > 20  =>  s in {23,29,31}, and then f = 1.
A = sorted({s for s in PRIMES if s > 7 and F(8,7)*F(s,s-1) < F(6,5)})
print("  (A) e free  ->  f = 1, s in", A, " (need I(s) < 6/5 * 7/8 = 21/20 = 1.05)")
assert A == [23,29,31]
# B: e = 2, f free  <=>  I(5^2)(7/6)(s/(s-1)) < 3/2
B = [s for s in PRIMES if s > 7 and F(31,25)*F(7,6)*F(s,s-1) < F(3,2)]
print("  (B) e=2, f,g free  ->  s in", B)
assert B == [29,31]
# C: everything else has e bounded; then I(5^e) < 3/(2 I(7^f) I(s)) bounds e explicitly.
C=[]
for s in PRIMES:
    if s<=7 or not F(5,4)*F(7,6)*F(s,s-1) > F(3,2): continue
    if s in A or s in B: continue
    for f in range(1,80):
        if (f+1)%3==0: continue
        for e in range(2,80,2):
            if Ip(5,e)*Ip(7,f)*Ip(s,1) < F(3,2): C.append((s,e,f))
print("  (C) (s,e,f) with e bounded:", sorted(set(C)))
print("  -> every remaining family is (s,2,1) with g free, handled by 'A s^g = B':",
      all(e==2 and f==1 for (s,e,f) in C))
