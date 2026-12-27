/* AUDIT BANNER 2026-12-27: Minor inconsistencies: header β≥7 needs m0≥4 vs code m0≥3; β=1 count label overcounts (needs m0≥5,6,8 for r∈{5,7,11}). Finite scan only. Audit D4. */
// beta_small.c -- the wrap regimes of the a1 = 1 analysis (19_lemma42b.md §4.2-4.3)
// For odd n with 3∤n, beta = 3n - 2*sigma(n) >= 1 (odd).  A quasi-miss solution with
// residue r ∈ {5,7,11} exists iff n is a base (m0 = (3n - r0)/(2*beta) >= 3) whose
// minimal residue r0 = 3n mod 2*beta is one of
//   beta >= 7 : r0 ∈ {5,7,11}                        (then m = m0 >= 4)
//   beta = 5  : r0 ∈ {5,7} (j=0, m0>=3) or r0 = 1 (j=1, m0>=4)
//   beta = 3  : impossible (r0 = 3)
//   beta = 1  : r0 = 1, r = 1+2j, j ∈ {2,3,5} with m0 >= j+3
// This program reports the small-beta regimes separately (they are the open goals
// (G1) beta = 1, (G2) beta = 5) and cross-checks the general claim.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint32_t u32; typedef uint64_t u64;
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10);          // scan n < N  (M = 3n < 3N)
  u64 H=(N+1)/2; u32 *sig=calloc(H,4);
  if(!sig){ fprintf(stderr,"alloc fail\n"); return 1; }
  for(u64 i=0;i<H;i++) sig[i]=1;
  for(u64 d=3;d<N;d+=2){ u32 du=(u32)d; for(u64 t=d;t<N;t+=2*d) sig[(t-1)/2]+=du; }
  u64 n_b1=0, n_b1_ex=0, n_b5=0, n_b5_ex=0, n_b3=0, n_hit=0;
  u64 first_b1=0, first_b5=0; int b1_ex_3free=0;
  for(u64 i=1;i<H;i++){
    u64 n=2*i+1; if(n>=N) break;
    if(n%3==0) continue;
    u64 s=sig[i]; if(3*n<=2*s) continue;          // beta >= 1
    u64 b=3*n-2*s;                                 // beta, odd
    u64 r0=(3*n)%(2*b); if((r0&1)==0) continue;  // r0 odd
    u64 m0=(3*n-r0)/(2*b);
    if(b==1){
      n_b1++; if(!first_b1) first_b1=n;
      if(m0>=3){ n_b1_ex++; printf("BETA=1 BASE n=%llu m0=%llu  (r=5,7,11 need m0>=5,6,8)\n",
        (unsigned long long)n,(unsigned long long)m0); }
    } else if(b==3){
      n_b3++;                                      // r0 = 3, dead
    } else if(b==5){
      n_b5++; if(!first_b5) first_b5=n;
      if((r0==5||r0==7)&&m0>=3){ n_b5_ex++; printf("BETA=5 r0=%llu n=%llu m0=%llu\n",
        (unsigned long long)r0,(unsigned long long)n,(unsigned long long)m0); }
      if(r0==1&&m0>=4){ n_b5_ex++; printf("BETA=5 r0=1 n=%llu m0=%llu  -> r=11, m=%llu\n",
        (unsigned long long)n,(unsigned long long)m0,(unsigned long long)(m0-1)); }
    } else {
      if(m0>=3&&(r0==5||r0==7||r0==11)){ n_hit++; printf("HIT beta>=7 r0=%llu n=%llu m0=%llu\n",
        (unsigned long long)r0,(unsigned long long)n,(unsigned long long)m0); }
    }
  }
  printf("\nscan n < %llu, 3∤n, beta >= 1:\n",(unsigned long long)N);
  printf("  beta = 1 : %llu values (first n = %llu); bases with m0 >= 3: %llu\n",
         (unsigned long long)n_b1,(unsigned long long)first_b1,(unsigned long long)n_b1_ex);
  printf("  beta = 3 : %llu values (all dead: r0 = 3)\n",(unsigned long long)n_b3);
  printf("  beta = 5 : %llu values (first n = %llu); counterexamples: %llu\n",
         (unsigned long long)n_b5,(unsigned long long)first_b5,(unsigned long long)n_b5_ex);
  printf("  beta >= 7 with r0 in {5,7,11} and m0 >= 3 : %llu\n",(unsigned long long)n_hit);
  return 0;
}
