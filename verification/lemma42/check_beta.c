/* AUDIT BANNER 2026-12-27: Finite sanity scan only (identities algebraic; corroboration, not proof). Audit D5. */
// check_beta.c -- machine check of the a1=1 identities derived in 19_lemma42b.md §5.
//
// For every base (n, beta, r0, m0):  n odd, 3∤n, beta = 3n - 2 sigma(n) >= 1,
//   r0 = 3n mod 2 beta  (odd),  m0 = (3n - r0)/(2 beta) >= 3.
// Verifies, with 0 expected failures:
//   (I1)  2 sigma(n) = (2 m0 - 1) beta + r0                    [master system]
//   (I2)  gcd(n, beta) | r0                                    [§5.3]
//   (I3)  (2 m0 - 3) n = -r0  (mod 4 m0)                       [§5.4]
//   (I4)  m0 = 4  =>  n = 3 r0 + 16 k, beta = r0 + 6 k, sigma(n) = 4 r0 + 21 k
//                    with k an INTEGER (k may be negative: n=325, r0=119 gives k=-2)
//   (I5)  16 | sigma(n)  =>  n = -61 r0 (mod 256)               [m0 = 4 consequence]
//   (I6)  sigma(n) = ((6 m0 - 3) n + r0)/(4 m0)                 [fixed-m0 form]
// Reports the m0-histogram and, for m0 = 4, the histogram of r0 < 16.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u32; typedef uint64_t u64;

static u64 gcd64(u64 a, u64 b){ while (b) { u64 t = a % b; a = b; b = t; } return a; }

int main(int argc, char **argv){
  u64 N = strtoull(argv[1], 0, 10);          // scan n < N
  u64 H = (N + 1) / 2; u32 *sig = calloc(H, 4);
  if (!sig) { fprintf(stderr, "alloc fail\n"); return 1; }
  for (u64 i = 0; i < H; i++) sig[i] = 1;
  for (u64 d = 3; d < N; d += 2){ u32 du = (u32)d; for (u64 t = d; t < N; t += 2*d) sig[(t-1)/2] += du; }

  u64 bases = 0, f1 = 0, f2 = 0, f3 = 0, f4 = 0, f5 = 0, f6 = 0;
  u64 m0hist[64]; for (int i = 0; i < 64; i++) m0hist[i] = 0;
  u64 m4 = 0, m4_r[16]; for (int i = 0; i < 16; i++) m4_r[i] = 0;

  for (u64 i = 1; i < H; i++){
    u64 n = 2*i+1; if (n >= N) break;
    if (n % 3 == 0) continue;
    u64 s = sig[i];
    if (3*n <= 2*s) continue;                 // beta >= 1
    u64 b = 3*n - 2*s;
    u64 r0 = (3*n) % (2*b);
    if ((r0 & 1) == 0) continue;
    u64 m0 = (3*n - r0) / (2*b);
    if (m0 < 3) continue;                     // not a base
    bases++;

    if (2*s != (2*m0 - 1)*b + r0) { if (f1++ < 5) printf("I1 fail n=%llu b=%llu r0=%llu m0=%llu\n",
        (unsigned long long)n,(unsigned long long)b,(unsigned long long)r0,(unsigned long long)m0); }
    if (r0 % gcd64(n, b) != 0) { if (f2++ < 5) printf("I2 fail n=%llu b=%llu r0=%llu\n",
        (unsigned long long)n,(unsigned long long)b,(unsigned long long)r0); }
    { u64 mod = 4*m0; u64 lhs = ((2*m0 - 3) * n) % mod; u64 rhs = (mod - (r0 % mod)) % mod;
      if (lhs != rhs) { if (f3++ < 5) printf("I3 fail n=%llu m0=%llu r0=%llu\n",
          (unsigned long long)n,(unsigned long long)m0,(unsigned long long)r0); } }
    if (4*m0*s != (6*m0 - 3)*n + r0) { if (f6++ < 5) printf("I6 fail n=%llu m0=%llu\n",
        (unsigned long long)n,(unsigned long long)m0); }
    if (m0 < 64) m0hist[m0]++;
    if (m0 == 4){
      m4++; if (r0 < 16) m4_r[r0]++;
      long long dk = (long long)n - 3LL*(long long)r0;
      if (dk % 16 != 0) {
        if (f4++ < 5) printf("I4a fail n=%llu r0=%llu\n",
            (unsigned long long)n,(unsigned long long)r0);
      } else {
        long long k = dk / 16;
        if ((long long)b != (long long)r0 + 6*k) { if (f4++ < 5) printf("I4b fail n=%llu r0=%llu k=%lld b=%llu\n",
            (unsigned long long)n,(unsigned long long)r0,k,(unsigned long long)b); }
        if ((long long)s != 4LL*(long long)r0 + 21*k) { if (f4++ < 5) printf("I4c fail n=%llu r0=%llu k=%lld s=%llu\n",
            (unsigned long long)n,(unsigned long long)r0,k,(unsigned long long)s); }
        if (s % 16 == 0){
          u64 lhs = n % 256, rhs = ((256 - (61*r0) % 256) % 256);
          if (lhs != rhs) { if (f5++ < 5) printf("I5 fail n=%llu r0=%llu s=%llu\n",
              (unsigned long long)n,(unsigned long long)r0,(unsigned long long)s); }
        }
      }
    }
  }
  printf("scan n < %llu : bases = %llu\n", (unsigned long long)N, (unsigned long long)bases);
  printf("failures: I1=%llu I2=%llu I3=%llu I4=%llu I5=%llu I6=%llu\n",
    (unsigned long long)f1,(unsigned long long)f2,(unsigned long long)f3,
    (unsigned long long)f4,(unsigned long long)f5,(unsigned long long)f6);
  printf("m0 histogram (m0 = 3..15): ");
  for (int i = 3; i < 16; i++) printf("%d:%llu ", i, (unsigned long long)m0hist[i]);
  printf("\nm0 = 4 bases: %llu ; r0 < 16 histogram:", (unsigned long long)m4);
  for (int i = 0; i < 16; i++) printf(" %d:%llu", i, (unsigned long long)m4_r[i]);
  printf("\n");
  return 0;
}
