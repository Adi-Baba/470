/* AUDIT BANNER 2026-12-27: OK selection; spf5/spf7 are divisibility flags, not smallest prime factors (mislabel propagated to outputs). Audit D2. */
// a1dump.c -- dump every a1=1 "base" solution (j=0, minimal r0) with m0 >= 3:
//   n odd, 3∤n, beta = 3n - 2 sigma(n) >= 1, r0 = 3n mod 2beta, m0 = (3n-r0)/(2beta) >= 3.
// r values in {5,7,11} occur for some j iff r0 <= 11 (large beta) or r0 mod 2beta in a
// short window (small beta); this dump exposes the genuine small residues.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u32; typedef uint64_t u64;
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10);
  u64 RM=(argc>2)?strtoull(argv[2],0,10):61;
  u64 H=(N+1)/2; u32 *sig=calloc(H,4);
  for(u64 i=0;i<H;i++) sig[i]=1;
  for(u64 d=3;d<N;d+=2){ u32 du=(u32)d; for(u64 t=d;t<N;t+=2*d) sig[(t-1)/2]+=du; }
  // print all bases with r0 <= 61 (genuine minimal residue)
  for(u64 i=1;i<H;i++){
    u64 n=2*i+1; if(n>=N) break;
    if(n%3==0) continue;
    u64 s=sig[i];
    if(3*n <= 2*s) continue;
    u64 b=3*n-2*s;
    u64 r0=(3*n)%(2*b);
    if((r0&1)==0) continue;
    u64 m0=(3*n-r0)/(2*b);
    if(m0<3) continue;
    if(r0<=RM) printf("r0=%3llu  n=%12llu  beta=%8llu  m0=%10llu  spf5=%d spf7=%d\n",
       (unsigned long long)r0,(unsigned long long)n,(unsigned long long)b,(unsigned long long)m0,
       (n%5==0),(n%7==0));
  }
  return 0;
}
