import Erdos470.StepCost53h0
import Erdos470.StepCost53h4
import Mathlib.Tactic

namespace Erdos470





open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_0 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 11} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (17 * 19 * 23 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((17 * 19 * 23 : ℕ)).primeFactors = ({17, 19, 23} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 19 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 23 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 17, 19, 23, 323, 391, 437, 7429} ⊆ ((17 * 19 * 23 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (17 * 19 * 23 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((17 * 19 * 23 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((17 * 19 * 23 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((17 * 19 * 23 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((17 * 19 * 23 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaB_min17 hβ)
        omega
      · have h1 : ((17 * 19 * 23 : ℕ)).factorization 19 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 19 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 19 := (w20_betaB_min19 hβ)
        omega
      · have h1 : ((17 * 19 * 23 : ℕ)).factorization 23 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 23 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 23 := (w20_betaB_min23 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((17 * 19 * 23 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (17 * 19 * 23 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((17 * 19 * 23 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf3 : 1 ≤ D.factorization 3 := by
    have hmem : 3 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd3 : 3 ∣ D := by
    have h1 : (3 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf3
    simpa using h1
  have hf11 : 1 ≤ D.factorization 11 := by
    have hmem : 11 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D := by
    have h1 : (11 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf11
    simpa using h1
  have hfL11 : 2 ≤ D.factorization 11 := by
    have hSxy : D.primeFactors = {3, 11} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 3 = 11 ^ D.factorization 11 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 3 (by norm_num) hdvd3
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 11 ≤ 1 := by omega
    have hpow : 11 ^ D.factorization 11 ≤ 11 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL3 : 5 ≤ D.factorization 3 := by
    have hSxy : D.primeFactors = {11, 3} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 11 = 3 ^ D.factorization 3 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 11 (by norm_num) hdvd11
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 3 ≤ 4 := by omega
    have hpow : 3 ^ D.factorization 3 ≤ 3 ^ 4 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (17 * 19 * 23 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((17 * 19 * 23 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((17 * 19 * 23 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (17 * 19 * 23 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have ht0 : (((48412 : ℚ) / 29403) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 5 else (if p = 11 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (5 : ℕ) ≤ D.factorization 3
        exact hfL3
      · show (2 : ℕ) ≤ D.factorization 11
        exact hfL11)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({3, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 5 else (if p = 11 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((48412 : ℚ) / 29403) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({17, 19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 17, 19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((48412 : ℚ) / 29403) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0001
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((48412 : ℝ) / 29403) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((48412 : ℚ) / 29403) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((48412 : ℚ) / 29403) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({17, 19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 17, 19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((48412 : ℚ) / 29403) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0002
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((48412 : ℝ) / 29403) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((48412 : ℚ) / 29403) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((48412 : ℚ) / 29403) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({17, 19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 17} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 17} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((48412 : ℚ) / 29403) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0003
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1, 17} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 17} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((48412 : ℝ) / 29403) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((48412 : ℚ) / 29403) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((48412 : ℚ) / 29403) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({17, 19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 11 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((17 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((48412 : ℚ) / 29403) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0004
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({17, 19, 23} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((48412 : ℚ) / 29403) - w20Fprod ({3, 11} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((48412 : ℝ) / 29403) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((48412 : ℚ) / 29403) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((48412 : ℝ) / 29403)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((48412 : ℚ) / 29403) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_1 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 17} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (11 * 19 * 23 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((11 * 19 * 23 : ℕ)).primeFactors = ({11, 19, 23} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 19 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 23 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 11, 19, 23, 209, 253, 437, 4807} ⊆ ((11 * 19 * 23 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (11 * 19 * 23 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((11 * 19 * 23 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((11 * 19 * 23 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 19 * 23 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaB_min11 hβ)
        omega
      · have h1 : ((11 * 19 * 23 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 19 * 23 : ℕ)).factorization 19 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 19 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 19 := (w20_betaB_min19 hβ)
        omega
      · have h1 : ((11 * 19 * 23 : ℕ)).factorization 23 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 23 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 23 := (w20_betaB_min23 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((11 * 19 * 23 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (11 * 19 * 23 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((11 * 19 * 23 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf3 : 1 ≤ D.factorization 3 := by
    have hmem : 3 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd3 : 3 ∣ D := by
    have h1 : (3 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf3
    simpa using h1
  have hf17 : 1 ≤ D.factorization 17 := by
    have hmem : 17 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D := by
    have h1 : (17 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf17
    simpa using h1
  have hfL17 : 2 ≤ D.factorization 17 := by
    have hSxy : D.primeFactors = {3, 17} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 3 = 17 ^ D.factorization 17 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 3 (by norm_num) hdvd3
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 17 ≤ 1 := by omega
    have hpow : 17 ^ D.factorization 17 ≤ 17 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL3 : 5 ≤ D.factorization 3 := by
    have hSxy : D.primeFactors = {17, 3} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 17 = 3 ^ D.factorization 3 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 17 (by norm_num) hdvd17
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 3 ≤ 4 := by omega
    have hpow : 3 ^ D.factorization 3 ≤ 3 ^ 4 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 * 19 * 23 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((11 * 19 * 23 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((11 * 19 * 23 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 * 19 * 23 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have ht0 : (((111748 : ℚ) / 70227) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 5 else (if p = 17 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (5 : ℕ) ≤ D.factorization 3
        exact hfL3
      · show (2 : ℕ) ≤ D.factorization 17
        exact hfL17)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({3, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 5 else (if p = 17 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((111748 : ℚ) / 70227) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 209 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 209 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 253 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 253 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 11, 19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((111748 : ℚ) / 70227) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0005
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((111748 : ℝ) / 70227) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((111748 : ℚ) / 70227) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((111748 : ℚ) / 70227) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 209 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 209 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 253 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 253 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 11, 19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((111748 : ℚ) / 70227) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0006
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 19, 23} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((111748 : ℝ) / 70227) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((111748 : ℚ) / 70227) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((111748 : ℚ) / 70227) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 209 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 209 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 253 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 253 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 11, 19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 19) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 19) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 11, 19} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 11, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 19} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 11, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((111748 : ℚ) / 70227) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0007
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1, 11, 19} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 19} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((111748 : ℝ) / 70227) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((111748 : ℚ) / 70227) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((111748 : ℚ) / 70227) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 209 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 209 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 253 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 253 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((111748 : ℚ) / 70227) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0008
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 19, 23, 209, 253} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((111748 : ℚ) / 70227) - w20Fprod ({3, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((111748 : ℝ) / 70227) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((111748 : ℚ) / 70227) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((111748 : ℝ) / 70227)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((111748 : ℚ) / 70227) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_2 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 19} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (11 * 17 * 23 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((11 * 17 * 23 : ℕ)).primeFactors = ({11, 17, 23} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 23 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 11, 17, 23, 187, 253, 391, 4301} ⊆ ((11 * 17 * 23 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (11 * 17 * 23 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((11 * 17 * 23 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((11 * 17 * 23 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 17 * 23 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaB_min11 hβ)
        omega
      · have h1 : ((11 * 17 * 23 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaB_min17 hβ)
        omega
      · have h1 : ((11 * 17 * 23 : ℕ)).factorization 19 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 17 * 23 : ℕ)).factorization 23 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 23 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 23 := (w20_betaB_min23 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((11 * 17 * 23 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (11 * 17 * 23 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((11 * 17 * 23 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf3 : 1 ≤ D.factorization 3 := by
    have hmem : 3 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd3 : 3 ∣ D := by
    have h1 : (3 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf3
    simpa using h1
  have hf19 : 1 ≤ D.factorization 19 := by
    have hmem : 19 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D := by
    have h1 : (19 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf19
    simpa using h1
  have hfL19 : 2 ≤ D.factorization 19 := by
    have hSxy : D.primeFactors = {3, 19} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 3 = 19 ^ D.factorization 19 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 3 (by norm_num) hdvd3
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 19 ≤ 1 := by omega
    have hpow : 19 ^ D.factorization 19 ≤ 19 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL3 : 5 ≤ D.factorization 3 := by
    have hSxy : D.primeFactors = {19, 3} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 19 = 3 ^ D.factorization 3 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 19 (by norm_num) hdvd19
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 3 ≤ 4 := by omega
    have hpow : 3 ^ D.factorization 3 ≤ 3 ^ 4 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 * 17 * 23 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((11 * 17 * 23 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((11 * 17 * 23 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 * 17 * 23 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have ht0 : (((46228 : ℚ) / 29241) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 5 else (if p = 19 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (5 : ℕ) ≤ D.factorization 3
        exact hfL3
      · show (2 : ℕ) ≤ D.factorization 19
        exact hfL19)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({3, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 5 else (if p = 19 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((46228 : ℚ) / 29241) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 187 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 187 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 253 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 253 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 11, 17, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46228 : ℚ) / 29241) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0009
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((46228 : ℝ) / 29241) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((46228 : ℚ) / 29241) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46228 : ℚ) / 29241) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 187 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 187 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 253 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 253 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 11, 17, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46228 : ℚ) / 29241) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0010
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((46228 : ℝ) / 29241) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((46228 : ℚ) / 29241) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46228 : ℚ) / 29241) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 187 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 187 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 253 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 253 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 11, 17, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 23) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 23) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46228 : ℚ) / 29241) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0011
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 23} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((46228 : ℝ) / 29241) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((46228 : ℚ) / 29241) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46228 : ℚ) / 29241) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 187 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 187 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 253 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 253 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 11} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46228 : ℚ) / 29241) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0012
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 11} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 17, 23, 187, 253} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11} : Finset ℕ), (s : ℚ) * (((46228 : ℚ) / 29241) - w20Fprod ({3, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((46228 : ℝ) / 29241) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((46228 : ℚ) / 29241) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((46228 : ℝ) / 29241)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((46228 : ℚ) / 29241) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_3 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 23} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (11 * 17 * 19 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((11 * 17 * 19 : ℕ)).primeFactors = ({11, 17, 19} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 19 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 11, 17, 19, 187, 209, 323, 3553} ⊆ ((11 * 17 * 19 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (11 * 17 * 19 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((11 * 17 * 19 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((11 * 17 * 19 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 17 * 19 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaB_min11 hβ)
        omega
      · have h1 : ((11 * 17 * 19 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaB_min17 hβ)
        omega
      · have h1 : ((11 * 17 * 19 : ℕ)).factorization 19 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 19 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 19 := (w20_betaB_min19 hβ)
        omega
      · have h1 : ((11 * 17 * 19 : ℕ)).factorization 23 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((11 * 17 * 19 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (11 * 17 * 19 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((11 * 17 * 19 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf3 : 1 ≤ D.factorization 3 := by
    have hmem : 3 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd3 : 3 ∣ D := by
    have h1 : (3 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf3
    simpa using h1
  have hf23 : 1 ≤ D.factorization 23 := by
    have hmem : 23 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D := by
    have h1 : (23 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf23
    simpa using h1
  have hfL23 : 2 ≤ D.factorization 23 := by
    have hSxy : D.primeFactors = {3, 23} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 3 = 23 ^ D.factorization 23 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 3 (by norm_num) hdvd3
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 23 ≤ 1 := by omega
    have hpow : 23 ^ D.factorization 23 ≤ 23 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL3 : 6 ≤ D.factorization 3 := by
    have hSxy : D.primeFactors = {23, 3} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 23 = 3 ^ D.factorization 3 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 23 (by norm_num) hdvd23
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 3 ≤ 5 := by omega
    have hpow : 3 ^ D.factorization 3 ≤ 3 ^ 5 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 * 17 * 19 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((11 * 17 * 19 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((11 * 17 * 19 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 * 17 * 19 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have ht0 : (((604429 : ℚ) / 385641) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 6 else (if p = 23 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (6 : ℕ) ≤ D.factorization 3
        exact hfL3
      · show (2 : ℕ) ≤ D.factorization 23
        exact hfL23)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({3, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 6 else (if p = 23 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((604429 : ℚ) / 385641) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 187 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 187 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 209 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 209 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 323) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 323 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 323 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 11, 17, 19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((604429 : ℚ) / 385641) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0013
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((604429 : ℝ) / 385641) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((604429 : ℚ) / 385641) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((604429 : ℚ) / 385641) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 187 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 187 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 209 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 209 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 323) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 323 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 323 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 11, 17, 19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((604429 : ℚ) / 385641) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0014
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((604429 : ℝ) / 385641) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((604429 : ℚ) / 385641) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((604429 : ℚ) / 385641) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 187 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 187 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 209 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 209 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 323) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 323 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 323 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 11, 17, 19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (13 * 19) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 19) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((604429 : ℚ) / 385641) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0015
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((604429 : ℝ) / 385641) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((604429 : ℚ) / 385641) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((604429 : ℚ) / 385641) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 187 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 187 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 209 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 209 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 323) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa 323 (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 323 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 11, 17, 19} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (29 * 17) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 3 ≤ w20Kappa (29 * 19) (∅ : Finset ℕ) 3
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 19) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((11 * 17 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((604429 : ℚ) / 385641) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0016
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({11, 17, 19, 187, 209, 323} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 11, 17, 19} : Finset ℕ), (s : ℚ) * (((604429 : ℚ) / 385641) - w20Fprod ({3, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((604429 : ℝ) / 385641) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((604429 : ℚ) / 385641) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((604429 : ℝ) / 385641)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((604429 : ℚ) / 385641) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_4 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({11, 17} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 3 * 3 * 19 * 23 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 19 * 23 : ℕ)).primeFactors = ({3, 19, 23} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 19 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 23 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311, 3933, 11799} ⊆ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 19 * 23 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 3 * 3 * 19 * 23 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 19 * 23 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 19 * 23 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 19 * 23 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 19 * 23 : ℕ)).factorization 19 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 19 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 19 := (w20_betaB_min19 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 19 * 23 : ℕ)).factorization 23 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 23 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 23 := (w20_betaB_min23 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 3 * 3 * 19 * 23 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 3 * 3 * 19 * 23 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf11 : 1 ≤ D.factorization 11 := by
    have hmem : 11 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D := by
    have h1 : (11 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf11
    simpa using h1
  have hf17 : 1 ≤ D.factorization 17 := by
    have hmem : 17 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D := by
    have h1 : (17 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf17
    simpa using h1
  have hfL17 : 2 ≤ D.factorization 17 := by
    have hSxy : D.primeFactors = {11, 17} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 11 = 17 ^ D.factorization 17 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 11 (by norm_num) hdvd11
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 17 ≤ 1 := by omega
    have hpow : 17 ^ D.factorization 17 ≤ 17 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL11 : 3 ≤ D.factorization 11 := by
    have hSxy : D.primeFactors = {17, 11} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 17 = 11 ^ D.factorization 11 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 17 (by norm_num) hdvd17
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 11 ≤ 2 := by omega
    have hpow : 11 ^ D.factorization 11 ≤ 11 ^ 2 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 19 * 23 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 19 * 23 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have ht0 : (((449448 : ℚ) / 384659) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 11 then 3 else (if p = 17 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (3 : ℕ) ≤ D.factorization 11
        exact hfL11
      · show (2 : ℕ) ≤ D.factorization 17
        exact hfL17)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 11 then 3 else (if p = 17 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((449448 : ℚ) / 384659) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 57 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 57 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 69 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 69 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 171 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 171 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 207 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 207 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 437) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 437 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 437 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 513 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 513 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 621) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 621 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 621 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 1311) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 1311 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 1311 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171, 207} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 57) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 57) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 69) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 69) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 171) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 171) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 207) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 207) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171, 207} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171, 207} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171, 207} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171, 207} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0017
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171, 207} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171, 207} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((449448 : ℝ) / 384659) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((449448 : ℚ) / 384659) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 57 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 57 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 69 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 69 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 171 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 171 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 207 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 207 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 437) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 437 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 437 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 513 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 513 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 621) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 621 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 621 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 1311) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 1311 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 1311 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 57) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 57) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 69) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 69) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 171) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (7 * 171) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0018
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69, 171} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((449448 : ℝ) / 384659) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((449448 : ℚ) / 384659) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 57 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 57 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 69 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 69 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 171 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 171 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 207 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 207 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 437) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 437 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 437 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 513 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 513 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 621) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 621 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 621 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 1311) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 1311 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 1311 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 19) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 19) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 23) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 23) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 57) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 57) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 69) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (13 * 69) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0019
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27, 57, 69} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((449448 : ℝ) / 384659) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((449448 : ℚ) / 384659) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 57 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 57 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 69 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 69 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 171 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 171 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 207 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 207 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 437) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 437 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 437 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 513 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 513 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 621) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 621 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 621 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 1311) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 1311 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 1311 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 19, 23, 27} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 19) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 19) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 23) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 23) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 27) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 19, 23, 27} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 19, 23, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 19, 23, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0020
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 19, 23, 27, 57, 69, 171, 207, 437, 513, 621, 1311} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 19, 23, 27} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((449448 : ℝ) / 384659) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((449448 : ℚ) / 384659) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((449448 : ℝ) / 384659)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_5 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({11, 19} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 3 * 3 * 17 * 23 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 17 * 23 : ℕ)).primeFactors = ({3, 17, 23} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 23 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173, 3519, 10557} ⊆ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 17 * 23 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 3 * 3 * 17 * 23 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 17 * 23 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 17 * 23 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 17 * 23 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaB_min17 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 17 * 23 : ℕ)).factorization 19 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 17 * 23 : ℕ)).factorization 23 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 23 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 23 := (w20_betaB_min23 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 3 * 3 * 17 * 23 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 3 * 3 * 17 * 23 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf11 : 1 ≤ D.factorization 11 := by
    have hmem : 11 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D := by
    have h1 : (11 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf11
    simpa using h1
  have hf19 : 1 ≤ D.factorization 19 := by
    have hmem : 19 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D := by
    have h1 : (19 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf19
    simpa using h1
  have hfL19 : 2 ≤ D.factorization 19 := by
    have hSxy : D.primeFactors = {11, 19} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 11 = 19 ^ D.factorization 19 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 11 (by norm_num) hdvd11
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 19 ≤ 1 := by omega
    have hpow : 19 ^ D.factorization 19 ≤ 19 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL11 : 3 ≤ D.factorization 11 := by
    have hSxy : D.primeFactors = {19, 11} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 19 = 11 ^ D.factorization 11 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 19 (by norm_num) hdvd19
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 11 ≤ 2 := by omega
    have hpow : 11 ^ D.factorization 11 ≤ 11 ^ 2 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 17 * 23 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 17 * 23 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have ht0 : (((557784 : ℚ) / 480491) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 11 then 3 else (if p = 19 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (3 : ℕ) ≤ D.factorization 11
        exact hfL11
      · show (2 : ℕ) ≤ D.factorization 19
        exact hfL19)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({11, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 11 then 3 else (if p = 19 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((557784 : ℚ) / 480491) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 51 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 69 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 69 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 153 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 153 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 207 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 207 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 391) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 391 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 391 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 459 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 459 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 621) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 621 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 621 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 1173) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 1173 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 1173 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153, 207} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 51) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 51) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 69) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 69) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 153) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 153) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 207) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 207) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153, 207} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153, 207} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153, 207} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153, 207} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((557784 : ℚ) / 480491) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0021
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153, 207} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153, 207} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((557784 : ℝ) / 480491) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((557784 : ℚ) / 480491) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((557784 : ℚ) / 480491) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 51 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 69 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 69 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 153 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 153 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 207 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 207 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 391) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 391 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 391 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 459 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 459 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 621) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 621 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 621 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 1173) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 1173 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 1173 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 51) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 51) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 69) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 69) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 153) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 153) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((557784 : ℚ) / 480491) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0022
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69, 153} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((557784 : ℝ) / 480491) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((557784 : ℚ) / 480491) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((557784 : ℚ) / 480491) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 51 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 69 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 69 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 153 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 153 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 207 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 207 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 391) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 391 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 391 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 459 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 459 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 621) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 621 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 621 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 1173) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 1173 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 1173 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 23) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 23) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 51) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 51) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 69) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 69) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((557784 : ℚ) / 480491) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0023
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27, 51, 69} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((557784 : ℝ) / 480491) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((557784 : ℚ) / 480491) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((557784 : ℚ) / 480491) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 51 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 69 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 69 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 153 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 153 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 207 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 207 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 391) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 391 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 391 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 459 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 459 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 621) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 621 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 621 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 1173) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 1173 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 1173 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 17, 23, 27} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 17) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 23) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 23) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 27) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 17, 23, 27} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 17, 23, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 17, 23, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((557784 : ℚ) / 480491) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0024
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17, 23, 27, 51, 69, 153, 207, 391, 459, 621, 1173} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 23, 27} : Finset ℕ), (s : ℚ) * (((557784 : ℚ) / 480491) - w20Fprod ({11, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((557784 : ℝ) / 480491) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((557784 : ℚ) / 480491) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((557784 : ℝ) / 480491)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((557784 : ℚ) / 480491) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_6 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({11, 23} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 3 * 3 * 17 * 19 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 17 * 19 : ℕ)).primeFactors = ({3, 17, 19} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 19 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969, 2907, 8721} ⊆ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 17 * 19 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 3 * 3 * 17 * 19 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 17 * 19 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 17 * 19 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 17 * 19 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaB_min17 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 17 * 19 : ℕ)).factorization 19 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 19 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 19 := (w20_betaB_min19 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 17 * 19 : ℕ)).factorization 23 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 3 * 3 * 17 * 19 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 3 * 3 * 17 * 19 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf11 : 1 ≤ D.factorization 11 := by
    have hmem : 11 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D := by
    have h1 : (11 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf11
    simpa using h1
  have hf23 : 1 ≤ D.factorization 23 := by
    have hmem : 23 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D := by
    have h1 : (23 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf23
    simpa using h1
  have hfL23 : 2 ≤ D.factorization 23 := by
    have hSxy : D.primeFactors = {11, 23} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 11 = 23 ^ D.factorization 23 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 11 (by norm_num) hdvd11
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 23 ≤ 1 := by omega
    have hpow : 23 ^ D.factorization 23 ≤ 23 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL11 : 3 ≤ D.factorization 11 := by
    have hSxy : D.primeFactors = {23, 11} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 23 = 11 ^ D.factorization 11 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 23 (by norm_num) hdvd23
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 11 ≤ 2 := by omega
    have hpow : 11 ^ D.factorization 11 ≤ 11 ^ 2 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 17 * 19 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 17 * 19 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have ht0 : (((809592 : ℚ) / 704099) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 11 then 3 else (if p = 23 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (3 : ℕ) ≤ D.factorization 11
        exact hfL11
      · show (2 : ℕ) ≤ D.factorization 23
        exact hfL23)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({11, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 11 then 3 else (if p = 23 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((809592 : ℚ) / 704099) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 51 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 57 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 57 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 153 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 153 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 171 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 171 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 323) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 323 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 323 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 459 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 459 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 513 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 513 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 969) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 969 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 969 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 51) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 51) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 57) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 57) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 153) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 153) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 171) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 171) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((809592 : ℚ) / 704099) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0025
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((809592 : ℝ) / 704099) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((809592 : ℚ) / 704099) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((809592 : ℚ) / 704099) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 51 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 57 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 57 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 153 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 153 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 171 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 171 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 323) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 323 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 323 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 459 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 459 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 513 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 513 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 969) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 969 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 969 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 51) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 51) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 57) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 57) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 153) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 153) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (7 * 171) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 171) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((809592 : ℚ) / 704099) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0026
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57, 153, 171} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((809592 : ℝ) / 704099) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((809592 : ℚ) / 704099) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((809592 : ℚ) / 704099) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 51 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 57 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 57 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 153 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 153 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 171 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 171 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 323) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 323 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 323 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 459 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 459 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 513 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 513 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 969) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 969 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 969 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 19) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 19) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 51) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 51) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (13 * 57) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 57) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((809592 : ℚ) / 704099) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0027
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27, 51, 57} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((809592 : ℝ) / 704099) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((809592 : ℚ) / 704099) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((809592 : ℚ) / 704099) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 3 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 9 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 27 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 51 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 51 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 57 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 57 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 153 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 153 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 171 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 171 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 323) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 323 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 323 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 459 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 459 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 513 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 513 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 969) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 969 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 969 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 17, 19, 27} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 19) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 19) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 27) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 27) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 17, 19, 27} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 17, 19, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 17, 19, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 17 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((809592 : ℚ) / 704099) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0028
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 17, 19, 27, 51, 57, 153, 171, 323, 459, 513, 969} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 17, 19, 27} : Finset ℕ), (s : ℚ) * (((809592 : ℚ) / 704099) - w20Fprod ({11, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((809592 : ℝ) / 704099) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((809592 : ℚ) / 704099) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((809592 : ℝ) / 704099)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((809592 : ℚ) / 704099) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_7 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({17, 19} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 3 * 3 * 11 * 23 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 11 * 23 : ℕ)).primeFactors = ({3, 11, 23} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 23 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297, 621, 759, 2277, 6831} ⊆ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 11 * 23 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 3 * 3 * 11 * 23 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 11 * 23 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 11 * 23 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaB_min11 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 11 * 23 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 11 * 23 : ℕ)).factorization 19 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 11 * 23 : ℕ)).factorization 23 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 23 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 23 := (w20_betaB_min23 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 3 * 3 * 11 * 23 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 3 * 3 * 11 * 23 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf17 : 1 ≤ D.factorization 17 := by
    have hmem : 17 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D := by
    have h1 : (17 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf17
    simpa using h1
  have hf19 : 1 ≤ D.factorization 19 := by
    have hmem : 19 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D := by
    have h1 : (19 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf19
    simpa using h1
  have hfL19 : 2 ≤ D.factorization 19 := by
    have hSxy : D.primeFactors = {17, 19} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 17 = 19 ^ D.factorization 19 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 17 (by norm_num) hdvd17
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 19 ≤ 1 := by omega
    have hpow : 19 ^ D.factorization 19 ≤ 19 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL17 : 2 ≤ D.factorization 17 := by
    have hSxy : D.primeFactors = {19, 17} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 19 = 17 ^ D.factorization 17 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 19 (by norm_num) hdvd19
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 17 ≤ 1 := by omega
    have hpow : 17 ^ D.factorization 17 ≤ 17 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 11 * 23 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 11 * 23 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have ht0 : (((116967 : ℚ) / 104329) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 17 then 2 else (if p = 19 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (2 : ℕ) ≤ D.factorization 17
        exact hfL17
      · show (2 : ℕ) ≤ D.factorization 19
        exact hfL19)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({17, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 17 then 2 else (if p = 19 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((116967 : ℚ) / 104329) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 33 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 69 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 69 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 99 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 99 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 207 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 207 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 253 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 253 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 297 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 297 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11, 23, 27, 33, 69} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 23) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 33) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 69) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (5 * 69) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11, 23, 27, 33, 69} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11, 23, 27, 33, 69} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 23, 27, 33, 69} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11, 23, 27, 33, 69} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((116967 : ℚ) / 104329) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0029
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 23, 27, 33, 69} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 23, 27, 33, 69} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((116967 : ℝ) / 104329) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((116967 : ℚ) / 104329) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((116967 : ℚ) / 104329) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 33 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 69 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 69 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 99 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 99 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 207 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 207 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 253 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 253 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 297 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 297 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11, 23, 27, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 23) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (7 * 33) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11, 23, 27, 33} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11, 23, 27, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 23, 27, 33} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11, 23, 27, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((116967 : ℚ) / 104329) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0030
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 23, 27, 33} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 23, 27, 33} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((116967 : ℝ) / 104329) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((116967 : ℚ) / 104329) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((116967 : ℚ) / 104329) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 33 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 69 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 69 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 99 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 99 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 207 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 207 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 253 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 253 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 297 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 297 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11, 23, 27} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 23) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 23) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11, 23, 27} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11, 23, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 23, 27} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11, 23, 27} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((116967 : ℚ) / 104329) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0031
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 23, 27} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 23, 27} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((116967 : ℝ) / 104329) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((116967 : ℚ) / 104329) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((116967 : ℚ) / 104329) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 23 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 33 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 69) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 69 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 69 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 99 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 99 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 207) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 207 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 207 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 253) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 253 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 253 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 297 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa 297 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 19 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((116967 : ℚ) / 104329) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0032
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 23, 27, 33, 69, 99, 207, 253, 297} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (((116967 : ℚ) / 104329) - w20Fprod ({17, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((116967 : ℝ) / 104329) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((116967 : ℚ) / 104329) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((116967 : ℝ) / 104329)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((116967 : ℚ) / 104329) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_8 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({17, 23} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 3 * 3 * 11 * 19 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 11 * 19 : ℕ)).primeFactors = ({3, 11, 19} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 19 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513, 627, 1881, 5643} ⊆ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 11 * 19 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 3 * 3 * 11 * 19 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 11 * 19 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 11 * 19 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaB_min11 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 11 * 19 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 11 * 19 : ℕ)).factorization 19 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 19 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 19 := (w20_betaB_min19 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 11 * 19 : ℕ)).factorization 23 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 3 * 3 * 11 * 19 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 3 * 3 * 11 * 19 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf17 : 1 ≤ D.factorization 17 := by
    have hmem : 17 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D := by
    have h1 : (17 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf17
    simpa using h1
  have hf23 : 1 ≤ D.factorization 23 := by
    have hmem : 23 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D := by
    have h1 : (23 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf23
    simpa using h1
  have hfL23 : 2 ≤ D.factorization 23 := by
    have hSxy : D.primeFactors = {17, 23} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 17 = 23 ^ D.factorization 23 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 17 (by norm_num) hdvd17
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 23 ≤ 1 := by omega
    have hpow : 23 ^ D.factorization 23 ≤ 23 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL17 : 2 ≤ D.factorization 17 := by
    have hSxy : D.primeFactors = {23, 17} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 23 = 17 ^ D.factorization 17 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 23 (by norm_num) hdvd23
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 17 ≤ 1 := by omega
    have hpow : 17 ^ D.factorization 17 ≤ 17 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 11 * 19 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 11 * 19 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have ht0 : (((169771 : ℚ) / 152881) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 17 then 2 else (if p = 23 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (2 : ℕ) ≤ D.factorization 17
        exact hfL17
      · show (2 : ℕ) ≤ D.factorization 23
        exact hfL23)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({17, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 17 then 2 else (if p = 23 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((169771 : ℚ) / 152881) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 33 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 57 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 57 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 99 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 99 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 171 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 171 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 209 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 209 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 297 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 297 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 513 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 513 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57, 99} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 19) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 33) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 57) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 57) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (5 * 99) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 99) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57, 99} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57, 99} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57, 99} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57, 99} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((169771 : ℚ) / 152881) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0033
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57, 99} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57, 99} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((169771 : ℝ) / 152881) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((169771 : ℚ) / 152881) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((169771 : ℚ) / 152881) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 33 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 57 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 57 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 99 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 99 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 171 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 171 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 209 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 209 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 297 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 297 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 513 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 513 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 19) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 33) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (7 * 57) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 57) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((169771 : ℚ) / 152881) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0034
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33, 57} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((169771 : ℝ) / 152881) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((169771 : ℚ) / 152881) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((169771 : ℚ) / 152881) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 33 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 57 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 57 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 99 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 99 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 171 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 171 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 209 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 209 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 297 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 297 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 513 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 513 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11, 19, 27, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 19) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 19) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (13 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 33) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11, 19, 27, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((169771 : ℚ) / 152881) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0035
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 19, 27, 33} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((169771 : ℝ) / 152881) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((169771 : ℚ) / 152881) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((169771 : ℚ) / 152881) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 9 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 19 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 27 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 33 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 57) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 57 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 57 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 99 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 99 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 171) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 171 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 171 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 209) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 209 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 209 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 297 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 297 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 513) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa 513 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 513 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 17 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 19 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((169771 : ℚ) / 152881) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0036
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 19, 27, 33, 57, 99, 171, 209, 297, 513} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11} : Finset ℕ), (s : ℚ) * (((169771 : ℚ) / 152881) - w20Fprod ({17, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((169771 : ℝ) / 152881) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((169771 : ℚ) / 152881) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((169771 : ℝ) / 152881)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((169771 : ℚ) / 152881) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]




open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_9 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({19, 23} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 3 * 3 * 11 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 3 * 3 * 11 * 17 : ℕ)).primeFactors = ({3, 11, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459, 561, 1683, 5049} ⊆ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 3 * 3 * 11 * 17 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 3 * 3 * 11 * 17 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 3 * 3 * 11 * 17 : ℕ)).factorization 3 = 3 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 3 ≤ M.factorization 3 := (le_trans (by norm_num) (w20_betaB_min3 hβ))
        omega
      · have h1 : ((3 * 3 * 3 * 11 * 17 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaB_min11 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 11 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaB_min17 hβ)
        omega
      · have h1 : ((3 * 3 * 3 * 11 * 17 : ℕ)).factorization 19 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 3 * 3 * 11 * 17 : ℕ)).factorization 23 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 3 * 3 * 11 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 3 * 3 * 11 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf19 : 1 ≤ D.factorization 19 := by
    have hmem : 19 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D := by
    have h1 : (19 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf19
    simpa using h1
  have hf23 : 1 ≤ D.factorization 23 := by
    have hmem : 23 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd23 : 23 ∣ D := by
    have h1 : (23 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf23
    simpa using h1
  have hfL23 : 2 ≤ D.factorization 23 := by
    have hSxy : D.primeFactors = {19, 23} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 19 = 23 ^ D.factorization 23 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 19 (by norm_num) hdvd19
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 23 ≤ 1 := by omega
    have hpow : 23 ^ D.factorization 23 ≤ 23 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL19 : 2 ≤ D.factorization 19 := by
    have hSxy : D.primeFactors = {23, 19} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 23 = 19 ^ D.factorization 19 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 23 (by norm_num) hdvd23
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 19 ≤ 1 := by omega
    have hpow : 19 ^ D.factorization 19 ≤ 19 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 11 * 17 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 3 * 3 * 11 * 17 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  have ht0 : (((210693 : ℚ) / 190969) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 19 then 2 else (if p = 23 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (2 : ℕ) ≤ D.factorization 19
        exact hfL19
      · show (2 : ℕ) ≤ D.factorization 23
        exact hfL23)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({19, 23} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 19 then 2 else (if p = 23 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((210693 : ℚ) / 190969) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 33 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 33 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 51 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 51 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 99 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 99 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 153 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 153 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 187 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 187 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 297 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 297 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 459 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 459 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51, 99} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 27) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (5 * 33) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 33) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (5 * 51) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 51) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (5 * 99) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (5 * 99) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51, 99} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51, 99} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51, 99} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51, 99} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((210693 : ℚ) / 190969) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0037
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51, 99} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51, 99} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((210693 : ℝ) / 190969) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((210693 : ℚ) / 190969) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((210693 : ℚ) / 190969) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 33 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 33 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 51 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 51 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 99 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 99 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 153 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 153 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 187 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 187 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 297 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 297 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 459 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 459 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 27) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (7 * 33) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 33) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (7 * 51) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (7 * 51) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (7 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((210693 : ℚ) / 190969) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0038
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33, 51} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((210693 : ℝ) / 190969) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((210693 : ℚ) / 190969) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969)) + 1 / 1000) ≤
        (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((210693 : ℚ) / 190969) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 33 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 33 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 51 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 51 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 99 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 99 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 153 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 153 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 187 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 187 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 297 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 297 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 459 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 459 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11, 17, 27, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 27) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (13 * 33) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (13 * 33) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11, 17, 27, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (13 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((210693 : ℚ) / 190969) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0039
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17, 27, 33} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((210693 : ℝ) / 190969) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((210693 : ℚ) / 190969) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969)) + 1 / 1000) ≤
        (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((210693 : ℚ) / 190969) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 3 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 3 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 9 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 9 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 11 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 11 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 17 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 27) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 27 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 27 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 33 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 33 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 51 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 51 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 99) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 99 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 99 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 153) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 153 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 153 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 187) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 187 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 187 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 297) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 297 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 297 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 459) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa 459 (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa 459 (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 9, 11, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 9) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 9) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 19 ≤ w20Kappa (29 * 17) (∅ : Finset ℕ) 19
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 23 ≤ w20Kappa (29 * 17) (∅ : Finset ℕ) 23
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 9, 11, 17} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 9, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 9, 11, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 3 * 3 * 11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((210693 : ℚ) / 190969) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Bnq_0040
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 9, 11, 17, 27, 33, 51, 99, 153, 187, 297, 459} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 9, 11, 17} : Finset ℕ), (s : ℚ) * (((210693 : ℚ) / 190969) - w20Fprod ({19, 23} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((210693 : ℝ) / 190969) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((210693 : ℚ) / 190969) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((210693 : ℝ) / 190969)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((210693 : ℚ) / 190969) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_10 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 11, 17} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (19 * 23 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((19 * 23 : ℕ)).primeFactors = ({19, 23} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 19 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 23 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 19, 23, 437} ⊆ ((19 * 23 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (19 * 23 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((19 * 23 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((19 * 23 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((19 * 23 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((19 * 23 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((19 * 23 : ℕ)).factorization 19 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 19 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 19 := (w20_betaB_min19 hβ)
        omega
      · have h1 : ((19 * 23 : ℕ)).factorization 23 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 23 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 23 := (w20_betaB_min23 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((19 * 23 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 19 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (19 * 23 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((19 * 23 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf3 : 1 ≤ D.factorization 3 := by
    have hmem : 3 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd3 : 3 ∣ D := by
    have h1 : (3 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf3
    simpa using h1
  have hf11 : 1 ≤ D.factorization 11 := by
    have hmem : 11 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D := by
    have h1 : (11 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf11
    simpa using h1
  have hf17 : 1 ≤ D.factorization 17 := by
    have hmem : 17 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D := by
    have h1 : (17 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf17
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (19 * 23 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((19 * 23 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((19 * 23 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (19 * 23 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  by_cases hb3 : D.factorization 3 ≤ 1
  · have hb3eqD : D.factorization 3 = 1 := by omega
    have ht0 : (((288 : ℚ) / 187) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((288 : ℚ) / 187) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 19 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 23 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1, 19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (5 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 19) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (5 * 19) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (5 * 19) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (5 * 19) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 23) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (5 * 23) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (5 * 23) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (5 * 23) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1, 19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (5 * s))) ≤
          ∑ s ∈ ({1, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1, 19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0041
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) + (5 : ℚ) * (∑ s ∈ ({1, 19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) =
            (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((288 : ℝ) / 187) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((288 : ℚ) / 187) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 19 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 23 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (7 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (7 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (7 * s)))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0043
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (7 * s)))) =
            (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (7 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((288 : ℝ) / 187) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((288 : ℚ) / 187) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 19 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 23 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (13 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (13 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (13 * s)))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0045
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (13 * s)))) =
            (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (13 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((288 : ℝ) / 187) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((288 : ℚ) / 187) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 19 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 23 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (29 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (29 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (29 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (29 * 1) ({3} : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (29 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0047
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) + (29 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) =
            (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) s)) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((288 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((288 : ℝ) / 187) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((288 : ℚ) / 187) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((288 : ℝ) / 187)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((288 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((312 : ℚ) / 187) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 17
          exact hf17)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 17 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((312 : ℚ) / 187) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (5 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (5 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0042
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) =
            (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((312 : ℝ) / 187) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((312 : ℚ) / 187) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (7 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (7 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (7 * s)))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0044
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (7 * s)))) =
            (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (7 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((312 : ℝ) / 187) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((312 : ℚ) / 187) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (13 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (13 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (13 * s)))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0046
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (13 * s)))) =
            (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (13 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((312 : ℝ) / 187) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((312 : ℚ) / 187) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({19, 23} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 19 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 19 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 19 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 23) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 23 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 23 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa 23 (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (29 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 17 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 17
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (29 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((19 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0048
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) + (29 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) =
            (D : ℚ) * (∑ s ∈ ({19, 23} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) s)) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((312 : ℚ) / 187) - w20Bval ({3, 11, 17} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((312 : ℝ) / 187) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((312 : ℚ) / 187) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((312 : ℝ) / 187)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((312 : ℚ) / 187) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapB_nq_11 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaB M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsB)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 11, 19} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (17 * 23 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((17 * 23 : ℕ)).primeFactors = ({17, 23} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 23 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 17, 23, 391} ⊆ ((17 * 23 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (17 * 23 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((17 * 23 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 11, 17, 19, 23} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((17 * 23 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((17 * 23 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((17 * 23 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaB_min17 hβ)
        omega
      · have h1 : ((17 * 23 : ℕ)).factorization 19 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((17 * 23 : ℕ)).factorization 23 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 23 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 23 := (w20_betaB_min23 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have hp19 : p ≠ 19 := by intro h; subst h; exact hpPV (by decide)
      have hp23 : p ≠ 23 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((17 * 23 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num), Nat.Prime.factorization (show Nat.Prime 23 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp11, hp17, hp19, hp23]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (17 * 23 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((17 * 23 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf3 : 1 ≤ D.factorization 3 := by
    have hmem : 3 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd3 : 3 ∣ D := by
    have h1 : (3 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf3
    simpa using h1
  have hf11 : 1 ≤ D.factorization 11 := by
    have hmem : 11 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D := by
    have h1 : (11 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf11
    simpa using h1
  have hf19 : 1 ≤ D.factorization 19 := by
    have hmem : 19 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd19 : 19 ∣ D := by
    have h1 : (19 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf19
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (17 * 23 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((17 * 23 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((17 * 23 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (17 * 23 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hfil : D.divisors.filter (fun u => s * u ≤ D / q) =
          D.divisors.filter (fun u => q * s * u ≤ D) := by
        apply Finset.filter_congr
        intro u _
        rw [Nat.le_div_iff_mul_le hq.pos]
        have heq : s * u * q = q * s * u := by ring
        omega
      rw [hfil, w20_pairing_eq hD0]
      ring
    rw [h2] at h
    exact h
  have hpart : ∀ c : ℕ, (∑ e ∈ D.divisors.filter (fun e => e < c), (1 : ℚ) / (e : ℚ)) +
      (∑ e ∈ D.divisors.filter (fun e => c ≤ e), (1 : ℚ) / (e : ℚ)) = I D :=
    fun c => w20_sum_inv_split hD0 c
  by_cases hb3 : D.factorization 3 ≤ 1
  · have hb3eqD : D.factorization 3 = 1 := by omega
    have ht0 : (((320 : ℚ) / 209) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 19
          exact hf19)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 11 then 1 else (if p = 19 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((320 : ℚ) / 209) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 209) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0049
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((320 : ℝ) / 209) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((320 : ℚ) / 209) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 209) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (7 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 209) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0051
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (7 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((320 : ℝ) / 209) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((320 : ℚ) / 209) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 209) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (13 * 1) ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 209) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0053
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (13 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((320 : ℝ) / 209) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((320 : ℚ) / 209) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 209) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 ({3} : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 209) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0055
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((320 : ℚ) / 209) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((320 : ℝ) / 209) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((320 : ℚ) / 209) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((320 : ℝ) / 209)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((320 : ℚ) / 209) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((1040 : ℚ) / 627) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11
        · show (1 : ℕ) ≤ D.factorization 19
          exact hf19)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 11, 19} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 11 then 1 else (if p = 19 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((1040 : ℚ) / 627) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 627) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0050
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1040 : ℝ) / 627) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1040 : ℚ) / 627) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 627) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 7 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 7 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (7 * 1) (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (7 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) ≤ (7 : ℚ) * (Psi M (D / 7 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 7 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (7 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 627) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0052
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (7 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (7 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1040 : ℝ) / 627) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1040 : ℚ) / 627) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627)) + 1 / 1000) ≤
          (Psi (M * 7) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 627) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 7) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 13 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa (13 * 1) (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (13 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) ≤ (13 : ℚ) * (Psi M (D / 13 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 13 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (13 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 627) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0054
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (13 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (13 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1040 : ℝ) / 627) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1040 : ℚ) / 627) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627)) + 1 / 1000) ≤
          (Psi (M * 13) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 627) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 13) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 19 ≤ w20Kappa 17 (∅ : Finset ℕ) 19
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((17 * 23 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 627) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Bnq_0056
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({17} : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((1040 : ℚ) / 627) - w20Fprod ({3, 11, 19} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((1040 : ℝ) / 627) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((1040 : ℚ) / 627) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((1040 : ℝ) / 627)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((1040 : ℚ) / 627) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

end Erdos470
