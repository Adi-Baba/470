import Erdos470.QuasiMiss
import Erdos470.Sigma
import Erdos470.MasterEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Swarm 09 — Erdos470 gap C (corrected Lemma 4.2), strongest provable components

Proved here:

* geometric identity for `sigma (p^e)` and `beta (3^e) = 1`
  (so the `3 ∤ n` hypothesis in `beta_one` is essential);
* `beta_one_prime_pow`, `beta_five_prime_pow`: the `beta_one` / `beta_five`
  sub-goals under the prime-power (`ω(n) = 1`) assumption;
* `beta_small_omega_two_false`, `beta_one_omega_two`, `beta_five_omega_two`:
  `β(n) ∈ {1, 5}` is impossible for `ω(n) = 2` (so both sub-goals hold
  vacuously in that case, the former without any base condition);
* `three_pow_dvd_master`: `3^a ∣ m * sigma n + 2r` (the `mod 3^a` filter),
  derived from `MasterEq.master_general_int` (#07) — the general-`a` master
  equation and `gcd(C,K) ∣ 2r` themselves are **not** re-proved here
  (see `MasterEq.master_general_int`, `MasterEq.gcdCK_dvd_two_r`);
* `beta_one_imp_odd`: `beta_one` as stated needs no oddness hypothesis
  (`β(n) = 1` forces `n` odd);
* `lemma42_a1_conditional_four` / `lemma42_a1_conditional`: `lemma42_a1`
  (in fact `r ∉ {1, 5, 7, 11}`) modulo the three sub-goals
  `beta_one`, `beta_five`, `r0_large` taken as explicit hypotheses;
* `a1_re_thirteen_conditional`: the RE-needed `a = 1` statement
  (`3 ∤ m·d`, `m ≥ 3`, `n` odd ⟹ `r ≥ 13`), via
  `MasterEq.re_small_cases` (#07) plus the same three sub-goals.

Not proved: full `beta_one` / `beta_five` for `ω(n) ≥ 3` (their proofs in
`19_lemma42b.md` §5.1 use the retracted Tool 5.0 bound `ω(n) ≤ 3`, so the
`ω(n) ≥ 4` case is not covered there; the `ω(n) = 3` case there uses
separate index-bound forcing not formalised here), and `r0_large`.
-/
namespace Erdos470

/-- For `n > 1`, the divisors `1` and `n` are distinct, so `n + 1 ≤ σ(n)`. -/
theorem sigma_ge_add_one {n : ℕ} (hn : 1 < n) : n + 1 ≤ sigma n := by
  have hn0 : n ≠ 0 := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hn0⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (s := ({1, n} : Finset ℕ)) (f := fun d : ℕ => d) (fun i _ _ => Nat.zero_le i)
  rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ n)] at hsum
  unfold sigma
  omega

/-- `σ(n) = 1` forces `n = 1`. -/
theorem eq_one_of_sigma_eq_one {n : ℕ} (h : sigma n = 1) : n = 1 := by
  rcases eq_or_ne n 1 with rfl | hne
  · rfl
  · exfalso
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · interval_cases n
      · simp [sigma] at h
      · exact absurd rfl hne
    · have hle := sigma_ge_add_one (by omega : 1 < n)
      omega

/-- `(p - 1) * σ(p^e) = p^(e+1) - 1` in `ℤ`. -/
theorem prime_pow_sigma_mul {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((p : ℤ) - 1) * (sigma (p ^ e) : ℤ) = (p : ℤ) ^ (e + 1) - 1 := by
  have hcast : (sigma (p ^ e) : ℤ) = ∑ i ∈ Finset.range (e + 1), (p : ℤ) ^ i := by
    rw [sigma_prime_pow_sum hp]
    push_cast
    rfl
  rw [hcast]
  have h := geom_sum_mul (p : ℤ) (e + 1)
  linarith

/-- `β(3^e) = 1` for every `e`: without the hypothesis `3 ∤ n`, the conclusion
of `beta_one` is false (for `e ≥ 1`, `σ(3^e) > 1`). -/
theorem beta_three_pow (e : ℕ) : beta (3 ^ e) = 1 := by
  have hgeom := prime_pow_sigma_mul Nat.prime_three e
  have hcast : ((3 ^ e : ℕ) : ℤ) = (3 : ℤ) ^ e := by push_cast; ring
  have hsucc : (3 : ℤ) ^ (e + 1) = 3 * (3 : ℤ) ^ e := by ring
  unfold beta
  rw [hcast]
  push_cast at hgeom
  linarith

/-- Truth check for `beta_one` as stated (no oddness or base hypotheses):
`β(n) = 1` already forces `n` odd, since `2σ(n) = 3n - 1` is even.
In particular there is no even counterexample with `β(n) = 1`, `σ(n) ≠ 1`.
(Computationally, `β(n) = 1` with `σ(n) ≠ 1` occurs exactly at `n = 3^e`,
`e ≥ 1`, for `n ≤ 2·10⁶` by sieve and `n ≤ 3·10⁸` by the project's
`beta_small` verification; those `n` are excluded by `3 ∤ n`.) -/
theorem beta_one_imp_odd {n : ℕ} (h : beta n = 1) : Odd n := by
  rcases Nat.even_or_odd n with hev | hodd
  · exfalso
    obtain ⟨k, hk⟩ := hev
    have hβeq : beta n = 3 * (n : ℤ) - 2 * (sigma n : ℤ) := rfl
    rw [h] at hβeq
    have hnc : (n : ℤ) = 2 * (k : ℤ) := by rw [hk]; push_cast; ring
    omega
  · exact hodd

/-- **Prime-power case of `beta_one`.** If `n = p^e` is a prime power with
`3 ∤ n` and `β(n) = 1`, then `σ(n) = 1` (hence `n = 1`).

The full `beta_one` additionally needs the exclusion of `ω(n) ≥ 3`
(`ω(n) ≤ 2` is proved in this file: prime powers above and
`beta_one_omega_two` below); see the report. The suggested one-line proof
via `σ(n) ≥ n + 1` does not close: for `n ≥ 3` it is compatible with
`2σ(n) = 3n - 1` (equality case `n = 3`). -/
theorem beta_one_prime_pow {p e : ℕ} (hp : p.Prime) (hn : ¬ (3 ∣ p ^ e))
    (h : beta (p ^ e) = 1) : sigma (p ^ e) = 1 := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  · exfalso
    have heqZ : 2 * (sigma (p ^ e) : ℤ) = 3 * (p : ℤ) ^ e - 1 := by
      have hcast : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ e := by push_cast; ring
      unfold beta at h
      rw [hcast] at h
      linarith
    have hgeom := prime_pow_sigma_mul hp e
    have key : ((p : ℤ) ^ e - 1) * ((p : ℤ) - 3) = 0 := by
      linear_combination -((p : ℤ) - 1) * heqZ + 2 * hgeom
    rcases mul_eq_zero.mp key with h1 | h2
    · have hge : p ≤ p ^ e := Nat.le_self_pow he p
      have hpe : p ^ e = 1 := by
        have hc : ((p ^ e : ℕ) : ℤ) = 1 := by push_cast; linarith
        exact_mod_cast hc
      have hp2 := hp.two_le
      omega
    · have hp3 : p = 3 := by exact_mod_cast sub_eq_zero.mp h2
      subst hp3
      exact hn (dvd_pow_self 3 he)

/-- **Prime-power case of `beta_five`.** If `n = p^e` is a prime power with
`3 ∤ n`, `β(n) = 5` and the base condition `6β ≤ 3n`, then the three residues
`3n mod 10 ∈ {1, 5, 7}` do not occur. In fact the hypotheses force `n = 7`,
which violates the base condition. -/
theorem beta_five_prime_pow {p e : ℕ} (hp : p.Prime) (hn : ¬ (3 ∣ p ^ e))
    (h : beta (p ^ e) = 5) (hbase : 6 * beta (p ^ e) ≤ 3 * ((p ^ e : ℕ) : ℤ)) :
    ¬ ((3 * p ^ e) % 10 = 1 ∨ (3 * p ^ e) % 10 = 5 ∨ (3 * p ^ e) % 10 = 7) := by
  intro _
  rcases eq_or_ne e 0 with rfl | he
  · have hb1 : beta (p ^ 0) = 1 := by rw [pow_zero]; decide
    omega
  · have heqZ : 2 * (sigma (p ^ e) : ℤ) = 3 * (p : ℤ) ^ e - 5 := by
      have hcast : ((p ^ e : ℕ) : ℤ) = (p : ℤ) ^ e := by push_cast; ring
      unfold beta at h
      rw [hcast] at h
      linarith
    have hgeom := prime_pow_sigma_mul hp e
    have key : (p : ℤ) ^ e * ((p : ℤ) - 3) = 5 * ((p : ℤ) - 1) - 2 := by
      linear_combination -((p : ℤ) - 1) * heqZ + 2 * hgeom
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact hn (dvd_pow_self 3 he)
    have hpne2 : p ≠ 2 := by
      rintro rfl
      have h2e : (2 : ℤ) ≤ (2 : ℤ) ^ e := by
        have hge : 2 ≤ 2 ^ e := Nat.le_self_pow he 2
        have hc : (((2 ^ e : ℕ)) : ℤ) = (2 : ℤ) ^ e := by push_cast; ring
        have : ((2 : ℕ) : ℤ) ≤ ((2 ^ e : ℕ) : ℤ) := by exact_mod_cast hge
        rw [hc] at this
        exact this
      ring_nf at key
      nlinarith [key, h2e]
    have hpne4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hpe : (p : ℤ) ≤ (p : ℤ) ^ e := by
      have hge : p ≤ p ^ e := Nat.le_self_pow he p
      have hc : (((p ^ e : ℕ)) : ℤ) = (p : ℤ) ^ e := by push_cast; ring
      have hle : ((p : ℕ) : ℤ) ≤ ((p ^ e : ℕ) : ℤ) := by exact_mod_cast hge
      rw [hc] at hle
      exact hle
    have hineq : (p : ℤ) * ((p : ℤ) - 3) ≤ 5 * (p : ℤ) - 7 := by
      have hmul := mul_le_mul_of_nonneg_right hpe (by linarith : (0 : ℤ) ≤ (p : ℤ) - 3)
      rw [key] at hmul
      linarith
    have hp7 : p ≤ 7 := by
      by_contra hlt
      have hp8 : (8 : ℤ) ≤ (p : ℤ) := by
        have h8 : 8 ≤ p := by omega
        exact_mod_cast h8
      have hnonneg : (0 : ℤ) ≤ (p : ℤ) * ((p : ℤ) - 8) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hineq, hnonneg]
    interval_cases p
    · -- p = 5: key gives 5^e = 9, impossible
      ring_nf at key
      have h5e : (5 : ℤ) ^ e = 9 := by linarith
      have h5n : 5 ^ e = 9 := by
        have hc : (((5 ^ e : ℕ)) : ℤ) = (5 : ℤ) ^ e := by push_cast; ring
        have : (((5 ^ e : ℕ)) : ℤ) = 9 := by rw [hc]; exact h5e
        exact_mod_cast this
      rcases (by omega : e ≤ 1 ∨ 1 < e) with hele | hgt
      · have : e = 1 := by omega
        subst this
        simp at h5n
      · have hge : 5 ^ 2 ≤ 5 ^ e := Nat.pow_le_pow_right (by norm_num) hgt
        omega
    · -- p = 6 is not prime
      exact (by decide : ¬ Nat.Prime 6) hp
    · -- p = 7: key gives 7^e = 7, so n = 7, contradicting the base condition
      ring_nf at key
      have h7e : (7 : ℤ) ^ e = 7 := by linarith
      have h7n : 7 ^ e = 7 := by
        have hc : (((7 ^ e : ℕ)) : ℤ) = (7 : ℤ) ^ e := by push_cast; ring
        have : (((7 ^ e : ℕ)) : ℤ) = 7 := by rw [hc]; exact h7e
        exact_mod_cast this
      have he1 : e = 1 := by
        rcases (by omega : e ≤ 1 ∨ 1 < e) with hele | hgt
        · omega
        · have hge : 7 ^ 2 ≤ 7 ^ e := Nat.pow_le_pow_right (by norm_num) hgt
          omega
      subst he1
      simp only [pow_one] at hbase h
      rw [h] at hbase
      norm_num at hbase

/-- **The `mod 3^a` filter** (`20_lemma42_omega4.md` §6.2), derived here
from `MasterEq.master_general_int` (#07): `3^a ∣ m * σ(n) + 2r` in `ℤ`,
with explicit quotient `3m·σ(n) - 2n(2m-1)`. -/
theorem three_pow_dvd_master {a n r m : ℕ} (_ha : 0 < a) (hn : ¬ (3 ∣ n)) (hm : 0 < m)
    (h : QuasiMiss (3 ^ a * n) r m) :
    ((3 ^ a : ℕ) : ℤ) ∣ (m : ℤ) * (sigma n : ℤ) + 2 * (r : ℤ) := by
  have heig := master_general_int h hn hm
  have h3a : ((3 ^ a : ℕ) : ℤ) = (3 : ℤ) ^ a := by push_cast; ring
  rw [h3a]
  refine ⟨3 * (m : ℤ) * (sigma n : ℤ) - 2 * (n : ℤ) * (2 * (m : ℤ) - 1), ?_⟩
  linear_combination -heig

/-- **Two-prime (`ω(n) = 2`) case of the small-`β` classification.**
If `n` has exactly two distinct prime factors, `3 ∤ n`, and `β(n) ∈ {1, 5}`,
then `False` (so both `beta_one` and `beta_five` hold vacuously in this case).

This is Proposition 5.1(b) of `19_lemma42b.md` for `β ∈ {1, 5}`: writing
`n = p^a q^b` (`5 ≤ p < q` up to order), clearing denominators in
`2σ(n) = 3n - β` gives `C·U·V + 2pU + 2qV = β·F + 2` with
`U = p^a`, `V = q^b`, `F = (p-1)(q-1)`, `C = pq - 3p - 3q + 3 ≥ 2`.
The left side is `≥ C·p·q + 2p² + 2q² ≥ 2pq + 4pq = 6pq`, while the right
side is `≤ 5F + 2 = 5pq - 5p - 5q + 7 < 6pq`: contradiction. -/
theorem beta_small_omega_two_false {n : ℕ} (hn : ¬ (3 ∣ n))
    (hcard : n.primeFactors.card = 2) (hβ : beta n = 1 ∨ beta n = 5) : False := by
  obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.mp hcard
  have hpmem : p ∈ n.primeFactors := by rw [hpf]; simp
  have hqmem : q ∈ n.primeFactors := by rw [hpf]; simp
  obtain ⟨hpprime, hpdvd, hn0⟩ := Nat.mem_primeFactors.mp hpmem
  obtain ⟨hqprime, hqdvd, -⟩ := Nat.mem_primeFactors.mp hqmem
  have ha0 : 0 < n.factorization p :=
    hpprime.factorization_pos_of_dvd hn0 hpdvd
  have hb0 : 0 < n.factorization q :=
    hqprime.factorization_pos_of_dvd hn0 hqdvd
  set a := n.factorization p with ha_def
  set b := n.factorization q with hb_def
  have hprod : n = p ^ a * q ^ b := by
    have h := Nat.prod_primeFactors_pow_factorization (n := n) hn0
    rw [hpf, Finset.prod_pair hpq] at h
    exact h
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    ((Nat.coprime_primes hpprime hqprime).mpr hpq).pow a b
  have hσn : sigma n = sigma (p ^ a) * sigma (q ^ b) := by
    rw [hprod]
    exact sigma_mul_of_coprime hcop
  -- `n` is odd: `2σ(n) = 3n - β` with `β` odd.
  have hnodd : Odd n := by
    rcases Nat.even_or_odd n with hev | hodd
    · exfalso
      obtain ⟨k, hk⟩ := hev
      have hβeq : beta n = 3 * (n : ℤ) - 2 * (sigma n : ℤ) := rfl
      have hnc : (n : ℤ) = 2 * (k : ℤ) := by rw [hk]; push_cast; ring
      rcases hβ with hb | hb <;> rw [hb] at hβeq <;> omega
    · exact hodd
  have hpodd : Odd p := hnodd.of_dvd_nat hpdvd
  have hqodd : Odd q := hnodd.of_dvd_nat hqdvd
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact hn hpdvd
  have hq3 : q ≠ 3 := by
    rintro rfl
    exact hn hqdvd
  have hp5 : 5 ≤ p := by
    obtain ⟨u, hu⟩ := hpodd
    have := hpprime.two_le
    omega
  have hq5 : 5 ≤ q := by
    obtain ⟨u, hu⟩ := hqodd
    have := hqprime.two_le
    omega
  -- The master identity for `ω = 2`.
  have heqZ : 2 * ((sigma (p ^ a) : ℤ) * (sigma (q ^ b) : ℤ))
      = 3 * ((p : ℤ) ^ a * (q : ℤ) ^ b) - beta n := by
    have hβeq : beta n = 3 * (n : ℤ) - 2 * (sigma n : ℤ) := rfl
    have h1 : (sigma n : ℤ) = (sigma (p ^ a) : ℤ) * (sigma (q ^ b) : ℤ) := by
      exact_mod_cast hσn
    have h2 : (n : ℤ) = (p : ℤ) ^ a * (q : ℤ) ^ b := by
      rw [hprod]; push_cast; ring
    linarith
  have hgp := prime_pow_sigma_mul hpprime a
  have hgq := prime_pow_sigma_mul hqprime b
  have keyE : ((p : ℤ) * (q : ℤ) - 3 * (p : ℤ) - 3 * (q : ℤ) + 3)
        * ((p : ℤ) ^ a * (q : ℤ) ^ b)
      + 2 * (p : ℤ) * (p : ℤ) ^ a + 2 * (q : ℤ) * (q : ℤ) ^ b
      = beta n * ((p : ℤ) - 1) * ((q : ℤ) - 1) + 2 := by
    linear_combination (-(((p : ℤ) - 1) * ((q : ℤ) - 1))) * heqZ
      + (2 * ((q : ℤ) - 1) * (sigma (q ^ b) : ℤ)) * hgp
      + (2 * (p : ℤ) * (p : ℤ) ^ a - 2) * hgq
  -- `C = pq - 3p - 3q + 3 ≥ 2` for distinct odd primes `≥ 5`.
  have hp5Z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have hq5Z : (5 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq5
  have hC2 : (2 : ℤ) ≤ (p : ℤ) * (q : ℤ) - 3 * (p : ℤ) - 3 * (q : ℤ) + 3 := by
    have hCeq : (p : ℤ) * (q : ℤ) - 3 * (p : ℤ) - 3 * (q : ℤ) + 3
        = ((p : ℤ) - 3) * ((q : ℤ) - 3) - 6 := by ring
    rw [hCeq]
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have hq7 : (7 : ℤ) ≤ (q : ℤ) := by
        obtain ⟨u, hu⟩ := hpodd
        obtain ⟨v, hv⟩ := hqodd
        have hlt' : p < q := hlt
        have : 7 ≤ q := by omega
        exact_mod_cast this
      have hprod8 : (8 : ℤ) ≤ ((p : ℤ) - 3) * ((q : ℤ) - 3) := by
        have h := mul_le_mul (by linarith : (2 : ℤ) ≤ (p : ℤ) - 3)
          (by linarith : (4 : ℤ) ≤ (q : ℤ) - 3) (by norm_num) (by linarith)
        linarith
      linarith
    · have hp7 : (7 : ℤ) ≤ (p : ℤ) := by
        obtain ⟨u, hu⟩ := hpodd
        obtain ⟨v, hv⟩ := hqodd
        have hgt' : q < p := hgt
        have : 7 ≤ p := by omega
        exact_mod_cast this
      have hprod8 : (8 : ℤ) ≤ ((p : ℤ) - 3) * ((q : ℤ) - 3) := by
        have h := mul_le_mul (by linarith : (2 : ℤ) ≤ (q : ℤ) - 3)
          (by linarith : (4 : ℤ) ≤ (p : ℤ) - 3) (by norm_num) (by linarith)
        rw [mul_comm] at h ⊢
        linarith
      linarith
  -- Size bounds: `p^a ≥ p`, `q^b ≥ q`.
  have hU : (p : ℤ) ≤ (p : ℤ) ^ a := by
    have hge : p ≤ p ^ a := Nat.le_self_pow (by omega) p
    have hc : (((p ^ a : ℕ)) : ℤ) = (p : ℤ) ^ a := by push_cast; ring
    have hle : ((p : ℕ) : ℤ) ≤ ((p ^ a : ℕ) : ℤ) := by exact_mod_cast hge
    rw [hc] at hle
    exact hle
  have hV : (q : ℤ) ≤ (q : ℤ) ^ b := by
    have hge : q ≤ q ^ b := Nat.le_self_pow (by omega) q
    have hc : (((q ^ b : ℕ)) : ℤ) = (q : ℤ) ^ b := by push_cast; ring
    have hle : ((q : ℕ) : ℤ) ≤ ((q ^ b : ℕ) : ℤ) := by exact_mod_cast hge
    rw [hc] at hle
    exact hle
  have hUV : (p : ℤ) * (q : ℤ) ≤ (p : ℤ) ^ a * (q : ℤ) ^ b :=
    mul_le_mul hU hV (by linarith) (by linarith)
  have hCUV : ((p : ℤ) * (q : ℤ) - 3 * (p : ℤ) - 3 * (q : ℤ) + 3)
        * ((p : ℤ) * (q : ℤ))
      ≤ ((p : ℤ) * (q : ℤ) - 3 * (p : ℤ) - 3 * (q : ℤ) + 3)
        * ((p : ℤ) ^ a * (q : ℤ) ^ b) :=
    mul_le_mul_of_nonneg_left hUV (by linarith)
  have hpU : (p : ℤ) * (p : ℤ) ≤ (p : ℤ) * (p : ℤ) ^ a :=
    mul_le_mul_of_nonneg_left hU (by linarith)
  have hqV : (q : ℤ) * (q : ℤ) ≤ (q : ℤ) * (q : ℤ) ^ b :=
    mul_le_mul_of_nonneg_left hV (by linarith)
  have hβle : beta n ≤ 5 := by
    rcases hβ with hb | hb <;> rw [hb] <;> norm_num
  have hCpq : (2 : ℤ) * ((p : ℤ) * (q : ℤ))
      ≤ ((p : ℤ) * (q : ℤ) - 3 * (p : ℤ) - 3 * (q : ℤ) + 3) * ((p : ℤ) * (q : ℤ)) :=
    mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hsq : 2 * ((p : ℤ) * (q : ℤ)) ≤ (p : ℤ) * (p : ℤ) + (q : ℤ) * (q : ℤ) := by
    nlinarith [sq_nonneg ((p : ℤ) - (q : ℤ))]
  have hFnonneg : (0 : ℤ) ≤ ((p : ℤ) - 1) * ((q : ℤ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hupper : beta n * ((p : ℤ) - 1) * ((q : ℤ) - 1) + 2
      ≤ 5 * (((p : ℤ) - 1) * ((q : ℤ) - 1)) + 2 := by
    have h := mul_le_mul_of_nonneg_right hβle hFnonneg
    linarith
  have hpq25 : (25 : ℤ) ≤ (p : ℤ) * (q : ℤ) :=
    mul_le_mul hp5Z hq5Z (by norm_num) (by linarith)
  linarith [keyE, hCUV, hCpq, hpU, hqV, hsq, hupper, hpq25, hp5Z, hq5Z]

/-- `beta_one` in the `ω(n) = 2` case. -/
theorem beta_one_omega_two {n : ℕ} (hn : ¬ (3 ∣ n))
    (hcard : n.primeFactors.card = 2) (h : beta n = 1) : sigma n = 1 :=
  (beta_small_omega_two_false hn hcard (Or.inl h)).elim

/-- `beta_five` in the `ω(n) = 2` case (no base condition needed:
`β(n) = 5` is already impossible for `ω(n) = 2`). -/
theorem beta_five_omega_two {n : ℕ} (hn : ¬ (3 ∣ n))
    (hcard : n.primeFactors.card = 2) (h : beta n = 5)
    (_hbase : 6 * beta n ≤ (3 : ℤ) * n) :
    ¬ ((3 * n) % 10 = 1 ∨ (3 * n) % 10 = 5 ∨ (3 * n) % 10 = 7) :=
  fun _ => beta_small_omega_two_false hn hcard (Or.inr h)

/-- **Lemma 4.2 for `a₁ = 1` (four residues), conditional on the three sub-goals.**
The hypotheses `h_beta_one`, `h_beta_five`, `h_r0` are exactly the
statements of `beta_one`, `beta_five`, `r0_large` in
`Erdos470/Lemma42.lean`, taken as arguments. The proof below
is the complete reduction to those three sub-goals:
`β ≤ 0` is excluded by size, `β` is odd, `β = 3` is excluded modulo `3`,
and `β = 1, 5, ≥ 7` are discharged by the three hypotheses via
`3n = 2βm + r`. Note `r = 1` is excluded by the same argument
(`r ∈ {1, 5, 7, 11}` is precisely the list needed for the RE form). -/
theorem lemma42_a1_conditional_four
    (h_beta_one : ∀ {n : ℕ}, ¬ (3 ∣ n) → beta n = 1 → sigma n = 1)
    (h_beta_five : ∀ {n : ℕ}, ¬ (3 ∣ n) → beta n = 5 → 6 * beta n ≤ (3 : ℤ) * n →
      ¬ ((3 * n) % 10 = 1 ∨ (3 * n) % 10 = 5 ∨ (3 * n) % 10 = 7))
    (h_r0 : ∀ {n : ℕ}, ¬ (3 ∣ n) → 7 ≤ beta n → 0 < n → 6 * beta n ≤ (3 : ℤ) * n →
      ¬ ((3 * n) % (2 * beta n) = 1 ∨ (3 * n) % (2 * beta n) = 5
        ∨ (3 * n) % (2 * beta n) = 7 ∨ (3 * n) % (2 * beta n) = 11
        ∨ (3 * n) % (2 * beta n) = 13 ∨ (3 * n) % (2 * beta n) = 17
        ∨ (3 * n) % (2 * beta n) = 19 ∨ (3 * n) % (2 * beta n) = 23))
    {n r m : ℕ} (h : QuasiMiss (3 * n) r m) (hm : 3 ≤ m) (hn : ¬ (3 ∣ n)) :
    r ≠ 1 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 11 := by
  have hn0 : 0 < n := by
    have hne := h.1
    omega
  have hm0 : 0 < m := by omega
  -- The β-system identity `3n = 2βm + r` in ℤ.
  have hkey := quasiMiss_deficiency h hm0
  rw [a1_deficiency hn] at hkey
  have hB : (3 : ℤ) * (n : ℤ) = 2 * beta n * (m : ℤ) + (r : ℤ) := by
    push_cast at hkey
    linear_combination -hkey
  have hmain : ¬ (r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) := by
    intro hr
    have hrle : (r : ℤ) ≤ 11 := by
      rcases hr with rfl | rfl | rfl | rfl <;> norm_num
    -- β ≥ 1: otherwise 3n ≤ r ≤ 11, so n ≤ 3, checked directly.
    have hβpos : 1 ≤ beta n := by
      by_contra hlt
      have hβ0 : beta n ≤ 0 := by omega
      have hprod : 2 * beta n * (m : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (by exact_mod_cast Nat.zero_le m)
      have hnle : n ≤ 3 := by
        have h3 : (3 : ℤ) * (n : ℤ) ≤ 11 := by linarith
        omega
      interval_cases n
      · have hb1 : beta 1 = 1 := by decide
        omega
      · have hb2 : beta 2 = 0 := by decide
        rw [hb2] at hB
        norm_num at hB
        rcases hr with rfl | rfl | rfl | rfl <;> omega
      · exact absurd (by norm_num : (3 : ℕ) ∣ 3) hn
    -- n is odd (from `3n = 2βm + r` with `r` odd), hence β is odd.
    have hnodd : Odd n := by
      rcases Nat.even_or_odd n with hev | hodd
      · exfalso
        obtain ⟨k, hk⟩ := hev
        have hB2 : (3 : ℤ) * (n : ℤ) = 2 * (beta n * (m : ℤ)) + (r : ℤ) := by
          linear_combination hB
        generalize beta n * (m : ℤ) = X at hB2
        clear hB hkey
        rw [hk] at hB2
        push_cast at hB2
        rcases hr with rfl | rfl | rfl | rfl <;> omega
      · exact hodd
    have hβodd : Odd (beta n) := by
      obtain ⟨k, hk⟩ := hnodd
      refine ⟨3 * (k : ℤ) + 1 - (sigma n : ℤ), ?_⟩
      unfold beta
      rw [hk]
      push_cast
      ring
    by_cases hβ1 : beta n = 1
    · have hσ : sigma n = 1 := h_beta_one hn hβ1
      have hn1 : n = 1 := eq_one_of_sigma_eq_one hσ
      subst hn1
      rw [hβ1] at hB
      norm_num at hB
      have hm3 : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
      rcases hr with rfl | rfl | rfl | rfl <;> omega
    by_cases hβ5 : beta n = 5
    · have hbase : 6 * beta n ≤ (3 : ℤ) * (n : ℤ) := by
        rw [hβ5] at hB ⊢
        have hm3 : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
        nlinarith [hB, hm3]
      have hcontra := h_beta_five hn hβ5 hbase
      apply hcontra
      have h3n : 3 * n = 10 * m + r := by
        rw [hβ5] at hB
        have hB' : ((3 * n : ℕ) : ℤ) = ((10 * m + r : ℕ) : ℤ) := by
          push_cast
          push_cast at hB
          linarith
        exact_mod_cast hB'
      have hmod : (3 * n) % 10 = r % 10 := by omega
      rcases hr with rfl | rfl | rfl | rfl <;> simp [hmod]
    by_cases hβ3 : beta n = 3
    · rw [hβ3] at hB
      rcases hr with rfl | rfl | rfl | rfl <;> omega
    · -- β ≥ 7 (β ≥ 1, odd, ≠ 1, 3, 5): use `r0_large`.
      have hβ7 : 7 ≤ beta n := by
        obtain ⟨t, ht⟩ := hβodd
        omega
      have hbase : 6 * beta n ≤ (3 : ℤ) * (n : ℤ) := by
        have hm3 : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
        have hβ0 : (0 : ℤ) ≤ beta n := by linarith
        nlinarith [hB, hm3, hβ0, mul_le_mul_of_nonneg_left hm3 (by linarith : (0 : ℤ) ≤ 2 * beta n)]
      have hcontra := h_r0 hn hβ7 hn0 hbase
      apply hcontra
      have hmodZ : (3 : ℤ) * (n : ℤ) % (2 * beta n) = (r : ℤ) := by
        have h3n : (3 : ℤ) * (n : ℤ) = (r : ℤ) + (2 * beta n) * (m : ℤ) := by
          linear_combination hB
        rw [h3n, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le r) (by linarith)
      rcases hr with rfl | rfl | rfl | rfl
      · left; rw [hmodZ]; norm_num
      · right; left; rw [hmodZ]; norm_num
      · right; right; left; rw [hmodZ]; norm_num
      · right; right; right; left; rw [hmodZ]; norm_num
  refine ⟨fun hr => hmain (Or.inl hr), fun hr => hmain (Or.inr (Or.inl hr)),
    fun hr => hmain (Or.inr (Or.inr (Or.inl hr))),
    fun hr => hmain (Or.inr (Or.inr (Or.inr hr)))⟩

/-- **Lemma 4.2 for `a₁ = 1`**: the `r ∉ {5, 7, 11}` conclusion of
`lemma42_a1`, conditional on the three sub-goals (derived from the
four-residue version above). -/
theorem lemma42_a1_conditional
    (h_beta_one : ∀ {n : ℕ}, ¬ (3 ∣ n) → beta n = 1 → sigma n = 1)
    (h_beta_five : ∀ {n : ℕ}, ¬ (3 ∣ n) → beta n = 5 → 6 * beta n ≤ (3 : ℤ) * n →
      ¬ ((3 * n) % 10 = 1 ∨ (3 * n) % 10 = 5 ∨ (3 * n) % 10 = 7))
    (h_r0 : ∀ {n : ℕ}, ¬ (3 ∣ n) → 7 ≤ beta n → 0 < n → 6 * beta n ≤ (3 : ℤ) * n →
      ¬ ((3 * n) % (2 * beta n) = 1 ∨ (3 * n) % (2 * beta n) = 5
        ∨ (3 * n) % (2 * beta n) = 7 ∨ (3 * n) % (2 * beta n) = 11
        ∨ (3 * n) % (2 * beta n) = 13 ∨ (3 * n) % (2 * beta n) = 17
        ∨ (3 * n) % (2 * beta n) = 19 ∨ (3 * n) % (2 * beta n) = 23))
    {n r m : ℕ} (h : QuasiMiss (3 * n) r m) (hm : 3 ≤ m) (hn : ¬ (3 ∣ n)) :
    r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 11 := by
  have h4 := lemma42_a1_conditional_four h_beta_one h_beta_five h_r0 h hm hn
  exact ⟨h4.2.1, h4.2.2.1, h4.2.2.2⟩

/-- **RE form for `a₁ = 1`** (coordinator target (3)): for `M = 3n` with
`3 ∤ n`, `n` odd, a quasi-miss with `m ≥ 3`, `3 ∤ m` and
`3 ∤ Int.toNat (deficiency M)`, one has `r ≥ 13`, conditional on the three
sub-goals `beta_one` / `beta_five` / `r0_large`.

Via `MasterEq.re_small_cases` (#07), `r < 13` would force
`r ∈ {1, 5, 7, 11}`, all excluded by `lemma42_a1_conditional_four`.

The hypothesis `Odd n` is the odd-`M` hypothesis of the (corrected)
`lemma42_re` in `Lemma42.lean`; the `β`-system analysis in
`19_lemma42b.md` §4 is for odd `n`. Without `Odd n`, even-`β` cases
would need separate classification (no counterexample with `r < 13`
was found for `n ≤ 2·10⁵`, any parity; see the report). -/
theorem a1_re_thirteen_conditional
    (h_beta_one : ∀ {n : ℕ}, ¬ (3 ∣ n) → beta n = 1 → sigma n = 1)
    (h_beta_five : ∀ {n : ℕ}, ¬ (3 ∣ n) → beta n = 5 → 6 * beta n ≤ (3 : ℤ) * n →
      ¬ ((3 * n) % 10 = 1 ∨ (3 * n) % 10 = 5 ∨ (3 * n) % 10 = 7))
    (h_r0 : ∀ {n : ℕ}, ¬ (3 ∣ n) → 7 ≤ beta n → 0 < n → 6 * beta n ≤ (3 : ℤ) * n →
      ¬ ((3 * n) % (2 * beta n) = 1 ∨ (3 * n) % (2 * beta n) = 5
        ∨ (3 * n) % (2 * beta n) = 7 ∨ (3 * n) % (2 * beta n) = 11
        ∨ (3 * n) % (2 * beta n) = 13 ∨ (3 * n) % (2 * beta n) = 17
        ∨ (3 * n) % (2 * beta n) = 19 ∨ (3 * n) % (2 * beta n) = 23))
    {n r m : ℕ} (h : QuasiMiss (3 * n) r m) (hm : 3 ≤ m) (hn : ¬ (3 ∣ n))
    (hnodd : Odd n) (hdef : 0 ≤ deficiency (3 * n))
    (h1 : ¬ ((3 : ℕ) ∣ m)) (h2 : ¬ ((3 : ℕ) ∣ Int.toNat (deficiency (3 * n)))) :
    13 ≤ r := by
  by_contra hlt
  have hrlt : r < 13 := by omega
  have hOddM : Odd (3 * n) := by
    obtain ⟨k, hk⟩ := hnodd
    refine ⟨3 * k + 1, ?_⟩
    rw [hk]; ring
  have hEven : Even (deficiency (3 * n)) := by
    rw [a1_deficiency hn]
    exact ⟨beta n, by ring⟩
  have hsmall := re_small_cases h (by omega) hOddM (dvd_mul_right 3 n) hdef hEven h1 h2 hrlt
  have h4 := lemma42_a1_conditional_four h_beta_one h_beta_five h_r0 h hm hn
  rcases hsmall with rfl | rfl | rfl | rfl
  · exact h4.1 rfl
  · exact h4.2.1 rfl
  · exact h4.2.2.1 rfl
  · exact h4.2.2.2 rfl

end Erdos470
