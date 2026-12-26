import Erdos470.T4Tiny

/-!
Scratch (wave4_07, W4-G T4 leaves). Compile from project `lean/`:
`lake env lean /tmp/opencode/wave4_07_T4leaves.lean`

New proved components (strictly reducing T4-tiny / T4-d1top in wave3_07):

* `gcd_eq_one_of_small_residue` — a quasi-miss with `0 < r < 29` and
  `pmin(M) ≥ 29` has `gcd(M, σ(M)) = 1` (sharper than `gcd ≤ r ≤ 420`:
  for `E ≤ 56` the gcd is forced to be exactly `1`).
* `primeFactors_sumset_lt_sixty` — a subset sum `< 60` of distinct prime
  divisors (all `≥ 29`) is `0` or a single prime divisor (two distinct such
  primes sum to `≥ 29 + 31 = 60`).
* `tiny_char_lt_sixty` — for even `2 ≤ E < 60` under the `tiny_char`
  hypotheses: `E ∈ Σ(Prop(Mq)) ↔ E - 1 ∈ primeFactors M`.  Hence even
  `E < 60` with `E - 1` composite (or `E < 30`) is *never* representable;
  the residual tiny statement for such `E` is pure pair-non-existence, and
  for `E ∈ {30,32,38,42,44,48,54}` it is exactly the support condition
  `(E-1) ∣ M`.
* `d1top_j4_support` / `d1top_j6_support` — unrestricted (no `pmin ≥ 29`)
  d1top divisor-version support conditions for gaps `j = 4` and `j = 6`:
  `j = 4` representable iff `3 ∣ M` (via divisors `1 + 3`), `j = 6` iff
  `5 ∣ M` (via `1 + 5`).  These use divisors, not only primes: the
  prime-subset characterisation `d1top_prime_char` requires `pmin ≥ 29`.
* Mod-3 arithmetic: `gap_mod3_ne_two_of_M_mod3_eq_one`,
  `gap_mod3_ne_zero_of_three_dvd`, `square_mod3_of_not_dvd_three`.
-/

namespace Erdos470

open Finset

/-- **GCD = 1 for very small residue.** In a quasi-miss with `0 < r < 29` and
every prime factor of `M` at least `29`, `gcd(M, σ(M)) = 1`: a prime divisor
of the gcd divides `M` (hence is `≥ 29`) and divides `r` (`gcd_dvd_residue`),
but `r < 29`. -/
theorem gcd_eq_one_of_small_residue {M r m : ℕ} (h : QuasiMiss M r m)
    (hr : 0 < r) (hr29 : r < 29)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) :
    Nat.gcd M (sigma M) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpM : p ∣ M := dvd_trans hpdvd (Nat.gcd_dvd_left M (sigma M))
  have hpr : p ∣ r := dvd_trans hpdvd (gcd_dvd_residue h)
  have hp29 : 29 ≤ p := hpmin p hp hpM
  have hple : p ≤ r := Nat.le_of_dvd hr hpr
  omega

/-- **Prime-divisor subset sums `< 60` are trivial.** A subset sum of distinct
prime divisors of `M` (all `≥ 29`) that is `< 60` is `0` or a single prime
divisor: two distinct such primes are both odd, so are at least `29` and
`31`, summing to `≥ 60`. -/
theorem primeFactors_sumset_lt_sixty {M s : ℕ}
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p)
    (hs : s ∈ Sumset M.primeFactors) (hs60 : s < 60) :
    s = 0 ∨ s ∈ M.primeFactors := by
  simp only [Sumset, Set.mem_setOf_eq] at hs
  obtain ⟨U, hU, hsum⟩ := hs
  by_cases hcard : U.card ≤ 1
  · -- card 0: sum 0; card 1: a singleton, sum is its element
    rcases Nat.eq_zero_or_pos U.card with hc | hc
    · left
      have : U = ∅ := Finset.card_eq_zero.mp hc
      rw [this] at hsum
      simp at hsum
      exact hsum.symm
    · right
      have hc1 : U.card = 1 := by omega
      obtain ⟨a, haU⟩ := Finset.card_eq_one.mp hc1
      rw [haU] at hU hsum
      simp at hsum
      rw [← hsum]
      · exact hU (Finset.mem_singleton_self a)
  · -- card ≥ 2: two distinct elements, both primes ≥ 29, both odd, so sum ≥ 60
    exfalso
    have h2 : 1 < U.card := by omega
    obtain ⟨a, haU, b, hbU, hab⟩ := Finset.one_lt_card.mp h2
    have haPF : a ∈ M.primeFactors := hU haU
    have hbPF : b ∈ M.primeFactors := hU hbU
    have haPrime : a.Prime := Nat.prime_of_mem_primeFactors haPF
    have hbPrime : b.Prime := Nat.prime_of_mem_primeFactors hbPF
    have haM : a ∣ M := (Nat.mem_primeFactors.mp haPF).2.1
    have hbM : b ∣ M := (Nat.mem_primeFactors.mp hbPF).2.1
    have ha29 : 29 ≤ a := hpmin a haPrime haM
    have hb29 : 29 ≤ b := hpmin b hbPrime hbM
    have haOdd : Odd a := haPrime.odd_of_ne_two (by omega)
    have hbOdd : Odd b := hbPrime.odd_of_ne_two (by omega)
    obtain ⟨x, hx⟩ := haOdd
    obtain ⟨y, hy⟩ := hbOdd
    have hsub : ({a, b} : Finset ℕ) ⊆ U := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact haU
      · exact hbU
    have hle : a + b ≤ ∑ t ∈ U, t := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (s := ({a, b} : Finset ℕ)) (t := U) (fun i _ _ => Nat.zero_le i)
      rwa [Finset.sum_pair hab] at h
    omega

/-- **Tiny taxonomy below 60.** For even `2 ≤ E < 60` under the `tiny_char`
hypotheses, `E ∈ Σ(Prop(Mq)) ↔ E - 1` is a prime divisor of `M`.
(Indeed `E` itself, even and `< 60`, is never a prime-divisor subset sum,
and `E - 1 < 60` is one iff it is `0` or a single prime divisor.) -/
theorem tiny_char_lt_sixty {M q E : ℕ} (hMpos : 0 < M) (hq : q.Prime)
    (hE2 : 2 ≤ E) (hE60 : E < 60) (hqE : E < q) (hEM : E < M)
    (hEven : Even E)
    (hpmin : ∀ p : ℕ, p.Prime → p ∣ M → 29 ≤ p) :
    E ∈ Sumset (M * q).properDivisors ↔ E - 1 ∈ M.primeFactors := by
  have hchar := tiny_char hMpos hq (by omega) (by omega) hqE hEM hpmin
  rw [hchar]
  constructor
  · rintro (h | h)
    · rcases primeFactors_sumset_lt_sixty hpmin h hE60 with h0 | hmem
      · omega
      · have hp : E.Prime := Nat.prime_of_mem_primeFactors hmem
        have hE29 : 29 ≤ E := hpmin E hp (Nat.mem_primeFactors.mp hmem).2.1
        have hodd : Odd E := hp.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hodd
        obtain ⟨l, hl⟩ := hEven
        omega
    · rcases primeFactors_sumset_lt_sixty hpmin h (by omega : E - 1 < 60) with h0 | hmem
      · omega
      · exact hmem
  · intro h
    right
    exact ⟨{E - 1}, Finset.singleton_subset_iff.mpr h, by simp⟩

/-- **Mod 3 for a square not divisible by 3:** `M % 3 = 1`. -/
theorem square_mod3_of_not_dvd_three {M k : ℕ} (hM : M = k * k) (h3 : ¬ 3 ∣ M) :
    M % 3 = 1 := by
  have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
    have := Nat.mod_lt k (show 0 < 3 by norm_num)
    omega
  rcases hk3 with h | h | h
  · exfalso
    apply h3
    rw [hM]
    exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) k
  · simp [hM, Nat.mul_mod, h]
  · simp [hM, Nat.mul_mod, h]

/-- If `3 ∤ q`, `M % 3 = 1` and `q = M + j`, then `j % 3 ≠ 2`. -/
theorem gap_mod3_ne_two_of_M_mod3_eq_one {M q j : ℕ} (hq3 : ¬ 3 ∣ q)
    (hM : M % 3 = 1) (hq : q = M + j) : j % 3 ≠ 2 := by
  intro hj
  apply hq3
  rw [hq]
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hM, hj]

/-- If `3 ∤ q`, `3 ∣ M` and `q = M + j`, then `j % 3 ≠ 0`. -/
theorem gap_mod3_ne_zero_of_three_dvd {M q j : ℕ} (hq3 : ¬ 3 ∣ q)
    (hM : 3 ∣ M) (hq : q = M + j) : j % 3 ≠ 0 := by
  intro hj
  apply hq3
  rw [hq]
  obtain ⟨c, hc⟩ := hM
  obtain ⟨e, he⟩ : ∃ e, j = 3 * e := ⟨j / 3, by omega⟩
  use c + e
  rw [hc, he]
  ring

/-- Every divisor of an odd `M` is odd and positive. -/
theorem odd_of_dvd_odd {M t : ℕ} (hM : Odd M) (ht : t ∣ M) (hMpos : 0 < M) : Odd t ∧ 0 < t := by
  obtain ⟨k, hk⟩ := ht
  have hodd : Odd t ∧ Odd k := (Nat.odd_mul).mp (hk ▸ hM)
  refine ⟨hodd.1, ?_⟩
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    simp at hk
    omega
  · exact h0

/-- **D1-top support condition for gap `j = 4` (divisor version, unrestricted).**
For odd `M` with `σ(M) = 2M - 1` and a prime `q` with `M < q < 2M - 1`, `q - M = 4`:
representability of `E = 2M - q - 1` in `Σ(Prop(Mq))` holds iff `3 ∣ M`
(the divisor partition `1 + 3`; note `E` represents iff `4 ∈ Σ(Prop M)` by
`d1top_equiv`). -/
theorem d1top_j4_support {M q : ℕ} (hM : 0 < M) (hσ : sigma M = 2 * M - 1)
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hqgt : M < q) (hq1t : q < 2 * M - 1)
    (hj : q - M = 4) (hModd : Odd M) :
    (2 * M - q - 1) ∈ Sumset (M * q).properDivisors ↔ 3 ∣ M := by
  have h5M : 5 < M := by omega
  rw [d1top_equiv hM hσ hq hqM hqgt hq1t]
  constructor
  · intro hrep
    simp only [Sumset, Set.mem_setOf_eq] at hrep
    obtain ⟨T, hT, hsum⟩ := hrep
    -- every element of T is an odd proper divisor ≤ 4, hence 1 or 3
    have hsmall : ∀ t ∈ T, t = 1 ∨ t = 3 := by
      intro t ht
      have htM : t ∣ M := (Nat.mem_properDivisors.mp (hT ht)).1
      obtain ⟨hodd, hpos⟩ := odd_of_dvd_odd hModd htM hM
      obtain ⟨x, hx⟩ := hodd
      have hle : t ≤ 4 := by
        have h1 : t ≤ ∑ x ∈ T, x :=
          Finset.single_le_sum (fun i _ => Nat.zero_le i) ht
        omega
      omega
    -- 3 ∈ T, else T ⊆ {1} and sum ≤ 1 < 4
    by_cases h3T : (3 : ℕ) ∈ T
    · exact (Nat.mem_properDivisors.mp (hT h3T)).1
    · exfalso
      have hsub : T ⊆ ({1} : Finset ℕ) := by
        intro t ht
        rcases hsmall t ht with rfl | rfl
        · simp
        · exact absurd ht h3T
      have hle : ∑ t ∈ T, t ≤ ∑ t ∈ ({1} : Finset ℕ), t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le i)
      simp at hle
      omega
  · intro h3M
    refine ⟨{1, 3}, ?_, by rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 3)]; omega⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Nat.mem_properDivisors]
    rcases ht with rfl | rfl
    · exact ⟨one_dvd M, by omega⟩
    · exact ⟨h3M, by omega⟩

/-- **D1-top support condition for gap `j = 6` (divisor version, unrestricted).**
For odd `M` with `σ(M) = 2M - 1` and a prime `q` with `M < q < 2M - 1`, `q - M = 6`:
representability holds iff `5 ∣ M` (the divisor partition `1 + 5`). -/
theorem d1top_j6_support {M q : ℕ} (hM : 0 < M) (hσ : sigma M = 2 * M - 1)
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hqgt : M < q) (hq1t : q < 2 * M - 1)
    (hj : q - M = 6) (hModd : Odd M) :
    (2 * M - q - 1) ∈ Sumset (M * q).properDivisors ↔ 5 ∣ M := by
  have h7M : 7 < M := by omega
  rw [d1top_equiv hM hσ hq hqM hqgt hq1t]
  constructor
  · intro hrep
    simp only [Sumset, Set.mem_setOf_eq] at hrep
    obtain ⟨T, hT, hsum⟩ := hrep
    have hsmall : ∀ t ∈ T, t = 1 ∨ t = 3 ∨ t = 5 := by
      intro t ht
      have htM : t ∣ M := (Nat.mem_properDivisors.mp (hT ht)).1
      obtain ⟨hodd, hpos⟩ := odd_of_dvd_odd hModd htM hM
      obtain ⟨x, hx⟩ := hodd
      have hle : t ≤ 6 := by
        have h1 : t ≤ ∑ x ∈ T, x :=
          Finset.single_le_sum (fun i _ => Nat.zero_le i) ht
        omega
      omega
    by_cases h5T : (5 : ℕ) ∈ T
    · exact (Nat.mem_properDivisors.mp (hT h5T)).1
    · exfalso
      have hsub : T ⊆ ({1, 3} : Finset ℕ) := by
        intro t ht
        rcases hsmall t ht with rfl | rfl | rfl
        · simp
        · simp
        · exact absurd ht h5T
      have hle : ∑ t ∈ T, t ≤ ∑ t ∈ ({1, 3} : Finset ℕ), t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le i)
      norm_num [Finset.sum_pair] at hle
      omega
  · intro h5M
    refine ⟨{1, 5}, ?_, by rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 5)]; omega⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Nat.mem_properDivisors]
    rcases ht with rfl | rfl
    · exact ⟨one_dvd M, by omega⟩
    · exact ⟨h5M, by omega⟩

end Erdos470
