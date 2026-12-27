# AUDIT BANNER 2026-12-27: Random sanity only — boolean agreement on random tests proves no identity. Do not cite as proof. Audit C7.
from builtins import range
from fractions import Fraction as F
import random, sympy as sp

# ---------- (G3): 4 m0 sigma(n) = 3(2 m0 -1) n + r0 , n = p^e q^f ----------
def sigma_pu(p,u):  # sigma(p^e) with u = p^e
    return (p*u - 1)//(p-1)

def g3_orig(p,e,q,f,m0,r0):
    u,v = p**e, q**f
    return 4*m0*sigma_pu(p,u)*sigma_pu(q,v) == 3*(2*m0-1)*u*v + r0

def g3_id(p,e,q,f,m0,r0):
    u,v = p**e, q**f
    # identity (***) after multiplying by uv:
    L = (2*m0-3)*p*q*u*v - 3*(2*m0-1)*(p+q-1)*u*v + 4*m0*(p*u+q*v-1) + r0*(p-1)*(q-1)
    return L == 0

# ---------- (G1): 2 sigma(n) = 3n - 1 ----------
def g1_orig(p,e,q,f):
    u,v = p**e, q**f
    return 2*sigma_pu(p,u)*sigma_pu(q,v) == 3*u*v - 1

def g1_id(p,e,q,f):
    u,v = p**e, q**f
    return u*v - 3*u*v - 3*q*v + 3*v - p*q + p + q - 3 + 2*p*u + 2*q*v == 0   # puvq = ... form (mult by uvq)

# ---------- (G2): 2 sigma(n) = 3n - 5 ----------
def g2_orig(p,e,q,f):
    u,v = p**e, q**f
    return 2*sigma_pu(p,u)*sigma_pu(q,v) == 3*u*v - 5

def g2_id(p,e,q,f):
    u,v = p**e, q**f
    # 1 = 5/p + 5/q - 3/(pq) - 5/v + 5/(uv) - 2/(uvq)
    val = F(5,p) + F(5,q) - F(3,p*q) - F(5,v) + F(5,u*v) - F(2,u*v*q)
    return val == 1

primes = [5,7,11,13,17,19,23,29,31]
random.seed(7)
bad = 0
for _ in range(3000):
    p = random.choice(primes[:len(primes)-1]); q = random.choice([x for x in primes if x>p])
    e = random.randint(1,4); f = random.randint(1,3)
    m0 = random.randint(4,30); r0 = random.choice([5,7,11])
    if g3_orig(p,e,q,f,m0,r0) != g3_id(p,e,q,f,m0,r0):
        bad += 1
        if bad < 4: print("G3 mismatch", p,e,q,f,m0,r0)
print("G3 identity equivalence: mismatches =", bad)

bad = 0
for _ in range(2000):
    p = random.choice(primes[:len(primes)-1]); q = random.choice([x for x in primes if x>p])
    e = random.randint(1,4); f = random.randint(1,3)
    if g1_orig(p,e,q,f) != g1_id(p,e,q,f):
        bad += 1
        if bad < 4: print("G1 mismatch", p,e,q,f)
print("G1 identity equivalence: mismatches =", bad)

bad = 0
for _ in range(2000):
    p = random.choice(primes[:len(primes)-1]); q = random.choice([x for x in primes if x>p])
    e = random.randint(1,4); f = random.randint(1,3)
    if g2_orig(p,e,q,f) != g2_id(p,e,q,f):
        bad += 1
        if bad < 4: print("G2 mismatch", p,e,q,f)
print("G2 identity equivalence: mismatches =", bad)

# ---------- k=1 brackets ----------
def k1_G3(p,e,m0,r0):
    u = p**e
    return (4*m0*sigma_pu(p,u) == 3*(2*m0-1)*u + r0)
def k1_G3_id(p,e,m0,r0):
    u = p**e
    # p^a[(3-2m0)p + 6m0-3] = r0 p + 4m0 - r0
    return (3-2*m0)*p*u + (6*m0-3)*u == r0*p + 4*m0 - r0
bad=0
for _ in range(2000):
    p = random.choice(primes); e=random.randint(1,5); m0=random.randint(4,40); r0=random.choice([5,7,11])
    if k1_G3(p,e,m0,r0) != k1_G3_id(p,e,m0,r0):
        bad+=1
        if bad<4: print("G3k1 mismatch", p,e,m0,r0)
print("G3 k=1 identity equivalence: mismatches =", bad)

def k1_G1(p,e):
    u=p**e
    return 2*sigma_pu(p,u) == 3*u - 1
def k1_G1_id(p,e):
    u=p**e
    return u*(3-p) == 3-p   # (p-3)(p^a - 1) = 0
bad=0
for _ in range(2000):
    p = random.choice(primes+[3]); e=random.randint(1,5)
    if k1_G1(p,e) != k1_G1_id(p,e):
        bad+=1
        if bad<4: print("G1k1 mismatch",p,e)
print("G1 k=1 identity equivalence: mismatches =", bad)

def k1_G2(p,e):
    u=p**e
    return 2*sigma_pu(p,u) == 3*u - 5
def k1_G2_id(p,e):
    u=p**e
    return u*(p-3) == 5*p-7
bad=0
for _ in range(2000):
    p = random.choice(primes+[3]); e=random.randint(1,5)
    if k1_G2(p,e) != k1_G2_id(p,e):
        bad+=1
        if bad<4: print("G2k1 mismatch",p,e)
print("G2 k=1 identity equivalence: mismatches =", bad)
