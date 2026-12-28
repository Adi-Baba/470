import Erdos470.StepCost53h0
import Erdos470.StepCost53h1
import Mathlib.Tactic

namespace Erdos470





open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_6 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({7, 17} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 11 * 13 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 11 * 13 : ℕ)).primeFactors = ({3, 11, 13} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 11, 13, 33, 39, 143, 429} ⊆ ((3 * 11 * 13 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 11 * 13 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 11 * 13 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 11 * 13 : ℕ)).factorization 3 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 3 := (w20_betaA_min3 hβ)
        omega
      · have h1 : ((3 * 11 * 13 : ℕ)).factorization 7 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 11 * 13 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((3 * 11 * 13 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((3 * 11 * 13 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 11 * 13 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 11 * 13 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 11 * 13 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf7 : 1 ≤ D.factorization 7 := by
    have hmem : 7 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd7 : 7 ∣ D := by
    have h1 : (7 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf7
    simpa using h1
  have hf17 : 1 ≤ D.factorization 17 := by
    have hmem : 17 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D := by
    have h1 : (17 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf17
    simpa using h1
  have hfL17 : 2 ≤ D.factorization 17 := by
    have hSxy : D.primeFactors = {7, 17} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 7 = 17 ^ D.factorization 17 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 7 (by norm_num) hdvd7
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 17 ≤ 1 := by omega
    have hpow : 17 ^ D.factorization 17 ≤ 17 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL7 : 3 ≤ D.factorization 7 := by
    have hSxy : D.primeFactors = {17, 7} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 17 = 7 ^ D.factorization 7 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 17 (by norm_num) hdvd17
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 7 ≤ 2 := by omega
    have hpow : 7 ^ D.factorization 7 ≤ 7 ^ 2 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 11 * 13 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 11 * 13 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 11 * 13 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 11 * 13 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) *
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
  have ht0 : (((122800 : ℚ) / 99127) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 7 then 3 else (if p = 17 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (3 : ℕ) ≤ D.factorization 7
        exact hfL7
      · show (2 : ℕ) ≤ D.factorization 17
        exact hfL17)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({7, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 7 then 3 else (if p = 17 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((122800 : ℚ) / 99127) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 11, 13, 33, 39} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 7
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
        · show e.factorization 7 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (5 * 13) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 13) (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa (5 * 33) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (5 * 39) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 39) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 11, 13, 33, 39} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 11, 13, 33, 39} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 11, 13, 33, 39} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 11, 13, 33, 39} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0073
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3, 11, 13, 33, 39} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 11, 13, 33, 39} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (19 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (19 * 11) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (19 * 13) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (19 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0074
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * (∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 11, 13} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (23 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (23 * 11) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (23 * 13) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (23 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0075
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * (∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 11, 13} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 7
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
        · show e.factorization 7 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0076
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (31 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (31 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (31 * 11) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 11) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (31 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0077
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * (∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 11} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (37 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (37 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (37 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (37 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (37 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0078
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (41 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (41 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (41 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (41 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (41 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0079
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (43 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (43 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (43 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (43 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (43 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0080
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (47 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (47 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (47 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (47 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (47 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0081
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (53 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (53 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (53 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (53 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (53 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0082
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (59 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (59 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (59 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (59 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (59 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0083
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 3 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 3 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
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
        · show e.factorization 7 ≤ w20Kappa 33 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 39 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 143) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa 143 (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 143 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (61 * 1) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (61 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 7 ≤ w20Kappa (61 * 3) (∅ : Finset ℕ) 7
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (61 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (61 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 11 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0084
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 11, 13, 33, 39, 143} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3} : Finset ℕ), (s : ℚ) * (((122800 : ℚ) / 99127) - w20Fprod ({7, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((122800 : ℝ) / 99127) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((122800 : ℚ) / 99127) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((122800 : ℝ) / 99127)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((122800 : ℚ) / 99127) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_7 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({11, 13} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 7 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 7 * 17 : ℕ)).primeFactors = ({3, 7, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 7, 17, 21, 51, 119, 357} ⊆ ((3 * 7 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 7 * 17 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 7 * 17 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 7 * 17 : ℕ)).factorization 3 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 3 := (w20_betaA_min3 hβ)
        omega
      · have h1 : ((3 * 7 * 17 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((3 * 7 * 17 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 7 * 17 : ℕ)).factorization 13 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 7 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 7 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 7 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 7 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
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
  have hf13 : 1 ≤ D.factorization 13 := by
    have hmem : 13 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd13 : 13 ∣ D := by
    have h1 : (13 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf13
    simpa using h1
  have hfL13 : 2 ≤ D.factorization 13 := by
    have hSxy : D.primeFactors = {11, 13} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 11 = 13 ^ D.factorization 13 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 11 (by norm_num) hdvd11
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 13 ≤ 1 := by omega
    have hpow : 13 ^ D.factorization 13 ≤ 13 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL11 : 3 ≤ D.factorization 11 := by
    have hSxy : D.primeFactors = {13, 11} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 13 = 11 ^ D.factorization 11 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 13 (by norm_num) hdvd13
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 11 ≤ 2 := by omega
    have hpow : 11 ^ D.factorization 11 ≤ 11 ^ 2 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 7 * 17 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 7 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 7 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 7 * 17 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) *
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
  have ht0 : (((267912 : ℚ) / 224939) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 11 then 3 else (if p = 13 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (3 : ℕ) ≤ D.factorization 11
        exact hfL11
      · show (2 : ℕ) ≤ D.factorization 13
        exact hfL13)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({11, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 11 then 3 else (if p = 13 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((267912 : ℚ) / 224939) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21, 51, 119} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (5 * 7) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (5 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (5 * 21) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (5 * 51) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 119) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (5 * 119) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21, 51, 119} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21, 51, 119} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21, 51, 119} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21, 51, 119} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0085
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21, 51, 119} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21, 51, 119} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (19 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (19 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (19 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (19 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 51) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (19 * 51) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (19 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0086
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (23 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (23 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (23 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (23 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 51) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 51) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (23 * 51) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (23 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0087
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21, 51} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (29 * 7) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (29 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (29 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0088
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (31 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (31 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (31 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (31 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (31 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (31 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (31 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (31 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (31 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (31 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (31 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0089
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (37 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (37 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (37 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (37 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (37 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (37 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (37 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (37 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (37 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (37 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (37 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0090
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (41 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (41 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (41 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (41 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (41 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (41 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (41 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (41 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (41 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (41 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (41 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0091
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (43 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (43 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (43 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (43 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (43 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (43 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (43 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (43 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (43 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (43 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (43 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0092
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (47 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (47 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (47 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (47 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (47 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (47 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (47 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (47 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (47 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (47 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (47 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0093
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (53 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (53 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (53 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (53 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (53 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (53 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (53 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (53 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (53 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (53 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (53 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0094
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (59 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (59 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (59 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (59 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (59 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (59 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (59 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (59 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (59 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (59 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (59 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0095
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 17 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 51 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 119) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 119 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 119 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 357) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 357 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa 357 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (61 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (61 * 1) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (61 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (61 * 3) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (61 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (61 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (61 * 17) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (61 * 17) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (61 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 13 ≤ w20Kappa (61 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (61 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0096
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 17, 21, 51, 119, 357} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 17, 21} : Finset ℕ), (s : ℚ) * (((267912 : ℚ) / 224939) - w20Fprod ({11, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((267912 : ℝ) / 224939) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((267912 : ℚ) / 224939) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((267912 : ℝ) / 224939)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((267912 : ℚ) / 224939) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_8 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({11, 17} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 7 * 13 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 7 * 13 : ℕ)).primeFactors = ({3, 7, 13} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 7, 13, 21, 39, 91, 273} ⊆ ((3 * 7 * 13 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 7 * 13 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 7 * 13 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 7 * 13 : ℕ)).factorization 3 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 3 := (w20_betaA_min3 hβ)
        omega
      · have h1 : ((3 * 7 * 13 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((3 * 7 * 13 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 7 * 13 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((3 * 7 * 13 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 7 * 13 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 7 * 13 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 7 * 13 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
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
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 7 * 13 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 7 * 13 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 7 * 13 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 7 * 13 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) *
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
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21, 39, 91} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 39) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 39) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (5 * 91) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 91) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21, 39, 91} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21, 39, 91} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39, 91} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21, 39, 91} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0097
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39, 91} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39, 91} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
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
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (19 * 39) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 39) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (19 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0098
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) := by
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
        (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (23 * 39) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 39) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (23 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0099
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) := by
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
        (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (29 * 39) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 39) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0100
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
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
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (31 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (31 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (31 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (31 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (31 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (31 * 39) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 39) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (31 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0101
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21, 39} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) := by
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
        (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (37 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (37 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (37 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (37 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (37 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (37 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (37 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (37 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (37 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (37 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (37 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0102
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) := by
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
        (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (41 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (41 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (41 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (41 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (41 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (41 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (41 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (41 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (41 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (41 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (41 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0103
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) := by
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
        (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (43 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (43 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (43 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (43 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (43 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (43 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (43 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (43 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (43 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (43 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (43 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0104
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) := by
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
        (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (47 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (47 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (47 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (47 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (47 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (47 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (47 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (47 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (47 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (47 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (47 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0105
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) := by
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
        (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (53 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (53 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (53 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (53 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (53 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (53 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (53 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (53 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (53 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (53 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (53 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0106
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) := by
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
        (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (59 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (59 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (59 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (59 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (59 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (59 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (59 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (59 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (59 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (59 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (59 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0107
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) := by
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
        (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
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
      · have hG3 := w20_sum_inv_le (D := D) (c := 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 7 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 13 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 21 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 39) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 39 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 39 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 91) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 91 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 91 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 273) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa 273 (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 273 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (61 * 1) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (61 * 1) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (61 * 3) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (61 * 3) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 7) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (61 * 7) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (61 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (61 * 13) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (61 * 13) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 21) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 11 ≤ w20Kappa (61 * 21) (∅ : Finset ℕ) 11
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (61 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (61 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 13 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0108
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 13, 21} : Finset ℕ), (s : ℚ) * (((449448 : ℚ) / 384659) - w20Fprod ({11, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) := by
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
        (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((449448 : ℚ) / 384659) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

end Erdos470
