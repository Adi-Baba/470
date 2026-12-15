import Erdos470.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Elementary facts about `σ`

Every statement in this module is **proved** (no `sorry`).

* `sigma_pos`, `sigma_prime`, `sigma_prime_pow_sum` — directly from the divisor sum.
* `sigma_mul_of_coprime` — multiplicativity.  Mathlib already has the divisor-sum form
  `Nat.Coprime.sum_divisors_mul` (it derives multiplicativity from
  `ζ * pow k = σ k` together with `IsMultiplicative_zeta`), so the `sorry` that the
  single-file skeleton needed is gone (`todo.md` #5).
* `sigma_mul_prime_of_not_dvd`, `sigma_three_mul` — the `p ∤ n` case that drives the
  `a₁ = 1` reduction of `19_lemma42b.md` (e.g. `σ(3n) = 4 σ(n)`).
-/
namespace Erdos470

/-- Bridge to Mathlib's `ArithmeticFunction.sigma`, which carries the multiplicativity. -/
theorem sigma_eq_arith (n : ℕ) : sigma n = ArithmeticFunction.sigma 1 n :=
  (ArithmeticFunction.sigma_one_apply n).symm

theorem sigma_pos (n : ℕ) (hn : n ≠ 0) : 0 < sigma n := by
  rw [sigma_eq_arith]
  exact ArithmeticFunction.sigma_pos 1 n hn

theorem sigma_prime (p : ℕ) (hp : p.Prime) : sigma p = p + 1 := by
  rw [sigma_eq_arith, ArithmeticFunction.sigma_apply, hp.divisors]
  have h1 : (1 : ℕ) ∉ ({p} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    intro h
    have : p = 1 := h.symm
    exact (hp.ne_one) this
  rw [Finset.sum_insert h1, Finset.sum_singleton]
  show 1 ^ 1 + p ^ 1 = p + 1
  rw [Nat.pow_one, Nat.pow_one, add_comm]

/-- `σ(p^a) = 1 + p + … + p^a`. -/
theorem sigma_prime_pow_sum {p a : ℕ} (hp : p.Prime) :
    sigma (p ^ a) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  unfold sigma
  exact Nat.sum_divisors_prime_pow hp

/-- `σ` is multiplicative. -/
theorem sigma_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    sigma (m * n) = sigma m * sigma n := by
  unfold sigma
  exact Nat.Coprime.sum_divisors_mul h

/-- A prime not dividing `n` is coprime to `n`. -/
theorem coprime_of_prime_not_dvd {p n : ℕ} (hp : p.Prime) (hn : ¬ (p ∣ n)) :
    Nat.Coprime p n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p n) with h | h
  · exact h
  · exact absurd (h ▸ Nat.gcd_dvd_right p n) hn

/-- `σ(p * n) = (p + 1) * σ(n)` when `p` is prime and `p ∤ n`. -/
theorem sigma_mul_prime_of_not_dvd {p n : ℕ} (hp : p.Prime) (hn : ¬ (p ∣ n)) :
    sigma (p * n) = (p + 1) * sigma n := by
  rw [sigma_mul_of_coprime (coprime_of_prime_not_dvd hp hn), sigma_prime (p := p) hp]

/-- The `p = 3` instance used throughout the `a₁ = 1` analysis. -/
theorem sigma_three_mul {n : ℕ} (hn : ¬ (3 ∣ n)) : sigma (3 * n) = 4 * sigma n :=
  sigma_mul_prime_of_not_dvd (p := 3) (by decide) hn

end Erdos470
