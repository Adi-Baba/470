# AUDIT BANNER 2026-12-27: FALSE CLAIM (scope): hand-picked divisor rows only, not generated from (M,q) factorizations; K≤24 by construction. Audit C4.
"""GAP 5: low-gap table for the 5 |/ M rows (3|M, 5|/M), and the 5|M reference rows.
K(N) = 1 + (largest gap of Sigma(N) below 24), cf. 17_gap5.md section 2."""
from itertools import combinations

def sums(ds, cap=24):
    S={0}
    for d in sorted(ds):
        S |= {s+d for s in list(S)}
    return {s for s in S if 1 <= s <= cap}

def row(ds):
    S=sums(ds)
    gaps=[g for g in range(2,24) if g not in S]
    return (1+max(gaps) if gaps else 1), gaps

cases = [
 ("5 | M (dense, reference)", [[1,3,5,7,9,11],[1,3,5,7,9,11,13],[1,3,5,7,9,13],
                               [1,3,5,7,9,11,13],[1,3,5,9,11,13],[1,3,5,9,11],[1,3,5,9,13],
                               [1,3,5,9,11,13]]),
 ("5 |/ M, 7 | N",           [[1,3,7],[1,3,7,9],[1,3,7,11],[1,3,7,9,11],[1,3,7,11,13],
                               [1,3,7,9,11,13],[1,3,7,9,11,17,21]]),
 ("5 |/ M, 9 | N, 7 |/ N",   [[1,3,9],[1,3,9,11],[1,3,9,11,13],[1,3,9,13],[1,3,9,11,13,17]]),
 ("5 |/ M, 7 |/ N, 9 |/ N",  [[1,3,11,13],[1,3,11,13,17],[1,3,11],[1,3,11,13,17,19]]),
]
for title, groups in cases:
    print("==", title)
    for ds in groups:
        K,g = row(ds)
        print("   {%s}  K=%-3d low gaps %s" % (",".join(map(str,ds)), K, g))
print()
print("max K over all rows above:", max(row(ds)[0] for _,gs in cases for ds in gs))
print("K(N) <= 23 uniformly:", all(row(ds)[0] <= 23 for _,gs in cases for ds in gs))
