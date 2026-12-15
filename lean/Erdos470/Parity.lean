import Erdos470.Sigma

/-!
# Parity of `σ` — Lemma 2.1 of `18_gap6.md`

**Lemma 2.1.** For odd `n`, `d(M) = 2M − σ(M)` is odd iff `σ(n)` is odd iff `n` is a square.

Proved here:

* `sum_pow_odd` — for odd `p`, `1 + p + … + p^k ≡ k+1 (mod 2)`;
* `sigma_prime_pow_parity` — hence `σ(p^a) % 2 = (a+1) % 2`;
* `sigma_prime_pow_odd_iff` — `σ(p^a)` odd iff `a` even (one prime-power factor);
* `sigma_square_odd` — **`σ(n)` odd whenever `n` is an odd square** (Lemma 2.1,
  direction “square ⟹ odd σ”, which is what `18_gap6.md` needs to see `d(M)` odd
  for squares).  Proof: via the prime-factor product
  `σ(n) = ∏_{p ∣ n} (1 + p + … + p^{v_p n})`, every exponent of a square is even,
  so every factor is odd.

* `sigma_odd_iff_square` — **the converse**, also proved: an odd `n` with odd `σ(n)`
  is a square.  Via the prime-factor product, oddness of `σ(n)` forces every
  exponent `v_p(n)` to be even, and then `n = (∏ p^{v_p(n)/2})²`.
-/
namespace Erdos470

/-- A product of odd numbers is odd. -/
theorem prod_odd_of_forall {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ s, Odd (f x)) : Odd (s.prod f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx]
      exact Nat.odd_mul.mpr ⟨h x (Finset.mem_insert_self x s),
        ih (fun y hy => h y (Finset.mem_insert_of_mem hy))⟩

/-- For odd `p`, the sum `1 + p + … + p^k` is `≡ k+1 (mod 2)`. -/
theorem sum_pow_odd {p : ℕ} (hp : Odd p) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), p ^ i) % 2 = (k + 1) % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ (f := fun i => p ^ i) (n := k + 1)]
      have hpow : p ^ (k + 1) % 2 = 1 := by
        rw [Nat.pow_mod]
        simp [Nat.odd_iff.mp hp]
      rw [Nat.add_mod, ih, hpow]
      omega

/-- Parity of `σ(p^a)` for an odd prime `p`: a sum of `a + 1` odd terms. -/
theorem sigma_prime_pow_parity {p a : ℕ} (hp : Nat.Prime p) (ho : Odd p) :
    (sigma (p ^ a) % 2 : ℕ) = (a + 1) % 2 := by
  rw [sigma_prime_pow_sum hp, sum_pow_odd (p := p) ho]

/-- For an odd prime `p`: `σ(p^a)` is odd iff `a` is even. -/
theorem sigma_prime_pow_odd_iff {p a : ℕ} (hp : Nat.Prime p) (ho : Odd p) :
    Odd (sigma (p ^ a)) ↔ Even a := by
  rw [Nat.odd_iff, sigma_prime_pow_parity hp ho, Nat.even_iff]
  omega

/-- `σ(n)` is odd whenever `n` is an odd square (Lemma 2.1, easy direction). -/
theorem sigma_square_odd {s : ℕ} (hs : Odd s) : Odd (sigma (s ^ 2)) := by
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    exact absurd hs (by simp [Nat.odd_iff])
  have hp0 : s ^ 2 ≠ 0 := fun h0 => hs0 (Nat.pow_eq_zero.mp h0).1
  rw [sigma_eq_arith,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hp0]
  refine prod_odd_of_forall _ _ ?_
  intro p hp'
  have hfac : (s ^ 2).factorization p = 2 * s.factorization p := by
    rw [Nat.factorization_pow]
    simp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp'
  have hdvd' : p ∣ s ^ 2 := (Nat.mem_primeFactors.mp hp').2.1
  have hdvd : p ∣ s * s := by
    obtain ⟨c, hc⟩ := hdvd'
    rw [Nat.pow_two] at hc
    exact ⟨c, hc⟩
  have hpdiv : p ∣ s := by
    rcases (hpprime.dvd_mul).mp hdvd with h | h
    · exact h
    · exact h
  have hpodd : Odd p := hs.of_dvd_nat hpdiv
  rw [hfac]
  simp only [Nat.mul_one]
  rw [Nat.odd_iff, sum_pow_odd (hp := hpodd)]
  omega

/-- A finite product of naturals is odd iff every factor is odd. -/
theorem odd_prod_iff {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    Odd (∏ x ∈ s, f x) ↔ ∀ x ∈ s, Odd (f x) := by
  constructor
  · intro h x hx
    by_contra hx'
    have he : Even (f x) := Nat.not_odd_iff_even.mp hx'
    have hdvd : f x ∣ ∏ y ∈ s, f y := Finset.dvd_prod_of_mem f hx
    have h2 : 2 ∣ ∏ y ∈ s, f y := he.two_dvd.trans hdvd
    exact Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr h2)
  · exact prod_odd_of_forall s f

/-- If every prime exponent in `n` is even then `n` is a square. -/
theorem exists_square_of_forall_even_factorization {n : ℕ}
    (h : ∀ p, Even (n.factorization p)) : ∃ m, n = m ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, by simp⟩
  · refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl ?_
    intro p _
    obtain ⟨k, hk⟩ := h p
    have hk2 : n.factorization p / 2 = k := by omega
    rw [hk2, ← pow_mul]
    congr 1
    omega

/-- Lemma 2.1: for odd `n`, `σ(n)` is odd iff `n` is a square. -/
theorem sigma_odd_iff_square (n : ℕ) (hn : Odd n) : Odd (sigma n) ↔ ∃ m, n = m ^ 2 := by
  constructor
  · intro hodd
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp [Nat.odd_iff] at hn
    rw [sigma_eq_arith,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn0]
      at hodd
    have hall := (odd_prod_iff _ _).mp hodd
    have heven : ∀ p, Even (n.factorization p) := by
      intro p
      by_cases hprime : p.Prime
      · by_cases hp : p ∈ n.primeFactors
        · have hfac := hall p hp
          have hfac1 : Odd (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) := by
            simpa only [mul_one] using hfac
          have hfac2 : Odd (sigma (p ^ n.factorization p)) := by
            rw [← sigma_prime_pow_sum (p := p) (a := n.factorization p) hprime] at hfac1
            exact hfac1
          exact (sigma_prime_pow_odd_iff hprime (hn.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1)).mp
            hfac2
        · have hpdvd : ¬ p ∣ n := fun hd =>
            hp (Nat.mem_primeFactors.mpr ⟨hprime, hd, hn0⟩)
          rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
          exact ⟨0, by simp⟩
      · rw [Nat.factorization_eq_zero_of_not_prime n hprime]
        exact ⟨0, by simp⟩
    exact exists_square_of_forall_even_factorization heven
  · rintro ⟨m, rfl⟩
    exact sigma_square_odd ((Nat.odd_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hn)

end Erdos470
