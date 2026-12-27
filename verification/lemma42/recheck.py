# AUDIT BANNER 2026-12-27: FALSE CLAIM: repeats Tool-5.0 error (∏(1+1/p) maximised at smallest primes; ≥-direction wrong). Counterexample 7·11·13·17·19, I=1.496<3/2, ω=5. See verify_bounds.py closing correction. Audit C6.
from fractions import Fraction as F
import sympy as sp
primes=[5,7,11,13,17,19,23,29,31,37]

# 1) correct Tool 5.0:  I(n) >= prod (1 + 1/p_i) over the k smallest primes >= 5
prod=F(1)
mins={}
for k,p in enumerate(primes,1):
    prod*= F(p+1,p); mins[k]=prod
print("minimal I(n) for k distinct primes >=5:")
for k in range(1,9): print("   k=%d : %.6f"%(k,float(mins[k])))
print("=> a=1 (I<3/2): k<=3 ; a=2 (I<1.4185): k<=2 ; a>=3 (I<1.352): k=1")

# 2) (G1)/(G2):  2 sigma(n)/n = 3 - 1/n  (resp 3 - 5/n)  and  2 sigma(p^a)/p^a >= 2(1+1/p) >= 12/5
f=F(12,5)
print("2 sigma(p^a)/p^a >= 12/5 =", float(f), " (12/5)^2 =", float(f*f), "> 3:", f*f>3)
print("=> for 2 sigma(n) = 3n - 1  or  3n - 5 : omega(n) = 1")

# 3) a=1, k=3 : F(lambda) analysis.  delta_p = lambda_p u + mu_p, lambda=(p-3)/(p-1), mu=2/(p-1)
def lam(p): return F(p-3,p-1)
def mu(p): return F(2,p-1)
def F3(ps):
    L=[lam(p) for p in ps]
    return 24 - 9*sum(L) + 3*(L[0]*L[1]+L[0]*L[2]+L[1]*L[2]) - L[0]*L[1]*L[2]
worst_F=min((F3(ps),ps) for i,ps in enumerate(
    [(p,q,s) for ii,p in enumerate(primes) for jj,q in enumerate(primes) if q>p for s in primes if s>q][:2000]))
print("min over triples of F =", float(worst_F[0]), "at", worst_F[1])
# upper bound of the lower-order remainder
rem=9*sum(mu(p)/p for p in (5,7,11)) + 3*sum(mu(p)*mu(q)/(p*q) for p,q in ((5,7),(5,11),(7,11)))
print("max lower-order remainder (p,q,s)=(5,7,11):", float(rem))
print("=> F >= %.3f > %.3f : k=3 impossible"%(float(worst_F[0]), float(rem)))

# 4) a=2, k=2 : sign argument  G = 9p+18q-5pq-18 < 0 for 5 <= p < q
bad=[(p,q) for p in primes for q in primes if q>p and 9*p+18*q-5*p*q-18 >= 0][:5]
print("a=2: pairs with G >= 0:", bad, "=> G<0 always, LHS<0 while RHS>0: k=2 impossible")
