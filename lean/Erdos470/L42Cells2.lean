import Erdos470.L42Cells
import Mathlib.Tactic.LinearCombination

/-!
Wave-7 W7-F scratch: peeling lemma for `a = 2, m = 4, omega(n) = 4`.
Imports integrated `Erdos470.L42Cells` (which imports `Erdos470.Qprime`).
Contents:
* `w706_sigma_prime_pow_ge`: `sigma(p^e) >= p^e + 1` for `e >= 1`.
* `w706_core_lt`: if `52 * sigma(u * s^e) = 63 * (u * s^e) + r` with
  `s` prime, `e >= 1`, `(u, s^e) = 1`, `3059 <= u`, `r <= 11` and
  `63 * u <= 52 * sigma u` (i.e. `I(u) >= 63/52`), then `False`.
  This is the peeling lemma `I(core) < 63/52` used for every prime
  factor of `n` in wave7_06_L42cells2.md (applied with
  `u = n / p^e`, complementary core `>= 7*19*23 = 3059`).
* `w706_deficit_three`: three-factor deficit inequality (from
  integrated `deficit_four` at `d = 0`).
* `w706_omega5_const`: the exact `omega >= 5` deficit constants.
-/
namespace Erdos470

/-- `sigma(p^e) >= p^e + 1` for `e >= 1`: the sum `1 + p + ... + p^e`
contains the two distinct terms `1` and `p^e`. -/
theorem w706_sigma_prime_pow_ge {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e + 1 ≤ sigma (p ^ e) := by
  rw [sigma_prime_pow_sum hp]
  have hsub : ({0, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · subst hx; simp
    · subst hx; simp
  have hpair : ∑ i ∈ ({0, e} : Finset ℕ), p ^ i = 1 + p ^ e := by
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ e)]
    simp
  have hle : ∑ i ∈ ({0, e} : Finset ℕ), p ^ i
      ≤ ∑ i ∈ Finset.range (e + 1), p ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _)
  rw [hpair] at hle
  omega

/-- **Peeling lemma.** For a coprime split `n = u * s^e` (`s` prime,
`e >= 1`) with `52 * sigma(n) = 63 * n + r`, `r <= 11` and
`3059 <= u`, one cannot have `63 * u <= 52 * sigma u`
(i.e. `I(u) >= 63/52`). Hence `I(u) < 63/52` for every such
complementary core `u >= 3059`. -/
theorem w706_core_lt {u s e r : ℕ} (hs : s.Prime) (he : 1 ≤ e)
    (hcop : Nat.Coprime u (s ^ e)) (hu : 3059 ≤ u) (hr : r ≤ 11)
    (hru : 63 * u ≤ 52 * sigma u)
    (hEq : 52 * sigma (u * s ^ e) = 63 * (u * s ^ e) + r) : False := by
  have hsig : sigma (u * s ^ e) = sigma u * sigma (s ^ e) :=
    sigma_mul_of_coprime hcop
  have hge : s ^ e + 1 ≤ sigma (s ^ e) := w706_sigma_prime_pow_ge hs he
  have hmul : 63 * u * (s ^ e + 1) ≤ (52 * sigma u) * sigma (s ^ e) :=
    Nat.mul_le_mul hru hge
  have h1 : 63 * u * (s ^ e + 1) ≤ 52 * sigma (u * s ^ e) := by
    rw [hsig]
    calc 63 * u * (s ^ e + 1) ≤ (52 * sigma u) * sigma (s ^ e) := hmul
      _ = 52 * (sigma u * sigma (s ^ e)) := by ring
  rw [hEq] at h1
  have hexp : 63 * u * (s ^ e + 1) = 63 * (u * s ^ e) + 63 * u := by ring
  omega

/-- Three-factor deficit inequality, from `deficit_four` at `d = 0`. -/
theorem w706_deficit_three {a b c : ℚ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) :
    1 - (a + b + c) ≤ (1 - a) * (1 - b) * (1 - c) := by
  have h := deficit_four ha0 hb0 hc0 (le_refl (0 : ℚ)) ha1 hb1 hc1 (by norm_num)
  simpa using h

/-- Exact `omega >= 5` deficit constants (wave7_06 S0):
`1 - I_up/Pi_min > 1/49 + 1/361 + 1/22`. -/
theorem w706_omega5_const :
    (1 : ℚ) - (63 / 52 + 11 / (52 * (7 * 19 * 23 * 29 * 31)))
        / ((7 / 6) * (19 / 18) * (23 / 22) * (29 / 28) * (31 / 30))
      > 1 / 49 + 1 / 361 + 1 / 22 := by
  norm_num

end Erdos470
