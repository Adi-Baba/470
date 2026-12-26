import Erdos470.Slack
import Mathlib.Tactic

/-!
# Wave-2 W-A scratch: first-failure structure for (R_max)

Scratch only; imports the integrated `Erdos470.Slack` /
`Erdos470.Lifting` layer.  Proved components:

* `w03_star_27`: (★) at `D = 27` whenever `27 ∣ M` (divisors `1, 3, 27`).
* `w03_psi_ge_sigma`: `σ(D) ≤ Ψ'_M(D)` for `D ∣ M` (divisors of `D` are
  divisors of `M`), hence a `σ`-slice criterion for slack.
* `w03_slack33/35/39/45`: unconditional slack at those literal composite
  divisors (via `σ`), for any `M ≠ 0` divisible by them.
* `w03_first_failure_structure`: under `M` odd, every prime divisor of `M`
  is `≤ 23` (`pmax ≤ 23`), a *first* failing divisor `D` (all smaller
  divisors of `M` have nonnegative slack) is odd, composite (not prime),
  `≥ 33`, has a consecutive predecessor `D'` with `2D' < D`,
  `slack M D' < D − 2D'`, `Ψ'_M(D') < D − 24`, and a prime divisor
  `p ∣ D` with `3 ≤ p ≤ 23` whose cofactor `D / p`-form divisor
  `e` (`e * p = D`) satisfies `e ≤ D'`.

No admissibility / deficiency hypothesis is used: this is the purely
structural reduction of any (R_max) counterexample to a first failure
as above.  The admissibility input (support/`I(M)` window) is handled
in the accompanying note `wave2_03_Rmax.md`.
-/

namespace Erdos470

/-- (★) at `D = 27` whenever `27 ∣ M`: the divisors `1, 3, 27` of `M`
already sum to `31 ≥ 2·27 − 24`. -/
theorem w03_star_27 {M : ℕ} (hM : M ≠ 0) (h27 : 27 ∣ M) :
    0 ≤ slack M 27 := by
  have hsub : ({1, 3, 27} : Finset ℕ) ⊆ M.divisors := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [Nat.mem_divisors]
    rcases he with rfl | rfl | rfl
    · exact ⟨one_dvd M, hM⟩
    · exact ⟨dvd_trans (by norm_num : 3 ∣ 27) h27, hM⟩
    · exact ⟨h27, hM⟩
  have hlt : ∀ e ∈ ({1, 3, 27} : Finset ℕ), e < 27 + 1 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> omega
  have hsum : ({1, 3, 27} : Finset ℕ).sum id = 31 := by decide
  have h := Psi_ge_sum hsub hlt
  rw [hsum] at h
  have hzi : (31 : ℤ) ≤ (Psi M (27 + 1) : ℤ) := by exact_mod_cast h
  rw [slack_nonneg_iff_star]
  push_cast
  linarith

/-- `σ(D) ≤ Ψ'_M(D)` for `D ∣ M`: every divisor of `D` is a divisor of `M`
not exceeding `D`. -/
theorem w03_psi_ge_sigma {M D : ℕ} (hM : M ≠ 0) (hD : D ∣ M) (hDpos : 0 < D) :
    sigma D ≤ Psi M (D + 1) := by
  have hsub : D.divisors ⊆ M.divisors := by
    intro e he
    rw [Nat.mem_divisors] at he ⊢
    exact ⟨dvd_trans he.1 hD, hM⟩
  have hlt : ∀ e ∈ D.divisors, e < D + 1 := by
    intro e he
    have heD : e ∣ D := (Nat.mem_divisors.mp he).1
    have := Nat.le_of_dvd hDpos heD
    omega
  have h := Psi_ge_sum hsub hlt
  unfold sigma
  exact h

/-- Slack criterion from `σ`: if `σ(D) ≥ 2D − 24` then `slack M D ≥ 0`. -/
theorem w03_slack_nonneg_of_sigma_ge {M D : ℕ} (hM : M ≠ 0) (hD : D ∣ M)
    (hDpos : 0 < D) (hσ : (2 * D : ℤ) - 24 ≤ (sigma D : ℤ)) :
    0 ≤ slack M D := by
  have h := w03_psi_ge_sigma hM hD hDpos
  have hzi : (sigma D : ℤ) ≤ (Psi M (D + 1) : ℤ) := by exact_mod_cast h
  unfold slack
  linarith

/-- Unconditional (★) at `D = 33` (`σ(33) = 48 ≥ 42`). -/
theorem w03_slack33 {M : ℕ} (hM : M ≠ 0) (hD : 33 ∣ M) : 0 ≤ slack M 33 := by
  apply w03_slack_nonneg_of_sigma_ge hM hD (by norm_num)
  have : sigma 33 = 48 := by decide
  rw [this]; norm_num

/-- Unconditional (★) at `D = 35` (`σ(35) = 48 ≥ 46`). -/
theorem w03_slack35 {M : ℕ} (hM : M ≠ 0) (hD : 35 ∣ M) : 0 ≤ slack M 35 := by
  apply w03_slack_nonneg_of_sigma_ge hM hD (by norm_num)
  have : sigma 35 = 48 := by decide
  rw [this]; norm_num

/-- Unconditional (★) at `D = 39` (`σ(39) = 56 ≥ 54`). -/
theorem w03_slack39 {M : ℕ} (hM : M ≠ 0) (hD : 39 ∣ M) : 0 ≤ slack M 39 := by
  apply w03_slack_nonneg_of_sigma_ge hM hD (by norm_num)
  have : sigma 39 = 56 := by decide
  rw [this]; norm_num

/-- Unconditional (★) at `D = 45` (`σ(45) = 78 ≥ 66`). -/
theorem w03_slack45 {M : ℕ} (hM : M ≠ 0) (hD : 45 ∣ M) : 0 ≤ slack M 45 := by
  apply w03_slack_nonneg_of_sigma_ge hM hD (by norm_num)
  have : sigma 45 = 78 := by decide
  rw [this]; norm_num

/-- A failing divisor cannot be prime, under `pmax ≤ 23`: a prime divisor
`D` of `M` is `≤ 23 ≤ 25`, where `star_le_25` already gives (★). -/
theorem w03_not_prime_of_slack_neg {M D : ℕ} (hM : M ≠ 0)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23) (hD : D ∣ M)
    (hfail : slack M D < 0) : ¬ Nat.Prime D := by
  intro hpD
  have hD23 : D ≤ 23 := hpmax D hpD hD
  have hstar := star_le_25 hM hD hpD.pos (by omega)
  have hnn : 0 ≤ slack M D := (slack_nonneg_iff_star M D).mpr hstar
  linarith

/-- A failing divisor of an odd `M` is `≥ 33`, under `pmax ≤ 23`:
`D ≤ 25` is `star_le_25`; the odd values in `[26, 32]` are `27`
(`w03_star_27`) and the primes `29, 31` (excluded by `pmax`), the rest
are even. -/
theorem w03_ge33_of_slack_neg {M D : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23) (hD : D ∣ M)
    (hfail : slack M D < 0) : 33 ≤ D := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hD hMpos
  have hDodd : Odd D := Odd.of_dvd_nat hodd hD
  have hnotprime := w03_not_prime_of_slack_neg hM hpmax hD hfail
  by_contra hlt
  push Not at hlt
  have h26 : 26 ≤ D := by
    by_contra h25
    push Not at h25
    have hstar := star_le_25 hM hD hDpos (by omega)
    have hnn : 0 ≤ slack M D := (slack_nonneg_iff_star M D).mpr hstar
    linarith
  interval_cases D
  · obtain ⟨k, hk⟩ := hDodd; omega
  · have h27 : 27 ∣ M := hD
    have hnn := w03_star_27 hM h27
    linarith
  · obtain ⟨k, hk⟩ := hDodd; omega
  · exact hnotprime (by norm_num)
  · obtain ⟨k, hk⟩ := hDodd; omega
  · exact hnotprime (by norm_num)
  · obtain ⟨k, hk⟩ := hDodd; omega

/-- **First-failure structure under `pmax ≤ 23`.**  Let `M ≠ 0` be odd,
every prime divisor of `M` at most `23`, and let `D ∈ M.divisors` be a
first failure of slack (`slack M D < 0`, nonnegative at every smaller
divisor).  Then:

* `D` is odd, not prime, and `33 ≤ D`;
* the predecessor `D'` (largest divisor `< D`) is consecutive to `D`,
  `2D' < D`, `slack M D' < D − 2D'`, and `Ψ'_M(D') < D − 24`;
* some prime `p ∣ D` has `3 ≤ p ≤ 23`, and for its cofactor `e`
  (`e * p = D`, a divisor of `M`) one has `e ≤ D'`. -/
theorem w03_first_failure_structure {M D : ℕ} (hM : M ≠ 0) (hodd : Odd M)
    (hpmax : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ 23)
    (hDmem : D ∈ M.divisors) (hfail : slack M D < 0)
    (hmin : ∀ e ∈ M.divisors, e < D → 0 ≤ slack M e) :
    Odd D ∧ ¬ Nat.Prime D ∧ 33 ≤ D ∧
      ∃ D' : ℕ, ConsecutiveDivisors M D' D ∧ 2 * D' < D ∧
        slack M D' < (D : ℤ) - 2 * (D' : ℤ) ∧
        (Psi M (D' + 1) : ℤ) < (D : ℤ) - 24 ∧
        ∃ p e : ℕ, p.Prime ∧ p ∣ D ∧ 3 ≤ p ∧ p ≤ 23 ∧ e * p = D ∧
          e ∈ M.divisors ∧ e ≤ D' := by
  have hD : D ∣ M := (Nat.mem_divisors.mp hDmem).1
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hD hMpos
  have hDodd : Odd D := Odd.of_dvd_nat hodd hD
  have hnotprime := w03_not_prime_of_slack_neg hM hpmax hD hfail
  have hge33 : 33 ≤ D := w03_ge33_of_slack_neg hM hodd hpmax hD hfail
  -- predecessor: largest divisor of M below D
  have hDgt1 : 1 < D := by omega
  set S := M.divisors.filter (fun e => e < D) with hSdef
  have hSne : S.Nonempty :=
    ⟨1, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨one_dvd M, hM⟩, hDgt1⟩⟩
  set D' := S.max' hSne with hD'def
  have hD'memS : D' ∈ S := Finset.max'_mem S hSne
  have hD'div : D' ∈ M.divisors := (Finset.mem_filter.mp hD'memS).1
  have hD'lt : D' < D := (Finset.mem_filter.mp hD'memS).2
  have hcons : ConsecutiveDivisors M D' D := by
    refine ⟨hD'div, hDmem, hD'lt, ?_⟩
    intro e he hbetween
    have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, hbetween.2⟩
    have hle := Finset.le_max' S e heS
    omega
  have hprev : 0 ≤ slack M D' := hmin D' hD'div hD'lt
  obtain ⟨hjump, hslacklt⟩ := slack_first_failure hcons hprev hfail
  have hjumpNat : 2 * D' < D := by exact_mod_cast hjump
  have hPsiLt : (Psi M (D' + 1) : ℤ) < (D : ℤ) - 24 := by
    have hdef : slack M D' = (Psi M (D' + 1) : ℤ) - 2 * (D' : ℤ) + 24 := rfl
    linarith
  -- a prime divisor of D, with its cofactor below / at D'
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
  obtain ⟨e, he⟩ : ∃ e, e * p = D := ⟨D / p, by
    rw [mul_comm]; exact Nat.mul_div_cancel' hpdvd⟩
  have hpM : p ∣ M := dvd_trans hpdvd hD
  have hp23 : p ≤ 23 := hpmax p hpprime hpM
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hpprime.two_le
    by_contra h2
    push Not at h2
    have hp2eq : p = 2 := by omega
    subst hp2eq
    have h2M : (2 : ℕ) ∣ M := hpM
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := h2M
    omega
  have hepos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp at he; omega
    · exact hpos
  have heDvdM : e ∣ M := by
    refine dvd_trans ?_ hD
    exact ⟨p, he.symm⟩
  have hemem : e ∈ M.divisors := Nat.mem_divisors.mpr ⟨heDvdM, hM⟩
  have helt : e < D := by
    have hp2 : 2 ≤ p := hpprime.two_le
    nlinarith [he]
  have hele : e ≤ D' := by
    have heS : e ∈ S := Finset.mem_filter.mpr ⟨hemem, helt⟩
    exact Finset.le_max' S e heS
  exact ⟨hDodd, hnotprime, hge33, D', hcons, hjumpNat, hslacklt, hPsiLt,
    p, e, hpprime, hpdvd, hp3, hp23, he, hemem, hele⟩

/-- Gap (c) algebra core (wave-3 #03): if `0 < L < 2`, `0 < q`, and
`2q/(q+1) < I < L` (rationals), then `q < L/(2-L)`. -/
theorem w303_q_lt_of_L_lt_two {L I q : ℚ} (_hL0 : 0 < L) (hL2 : L < 2)
    (hq : 0 < q) (h1 : 2 * q / (q + 1) < I) (h2 : I < L) :
    q < L / (2 - L) := by
  have hq1 : (0 : ℚ) < q + 1 := by linarith
  rw [div_lt_iff₀ hq1] at h1
  have h5 : I * (q + 1) < L * (q + 1) := mul_lt_mul_of_pos_right h2 hq1
  have h3 : 2 * q < L * (q + 1) := by linarith
  have h4 : q * (2 - L) < L := by linarith
  rw [lt_div_iff₀ (by linarith : (0 : ℚ) < 2 - L)]
  exact h4

end Erdos470
