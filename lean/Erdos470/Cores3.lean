import Erdos470.StepCost53h0
import Erdos470.StepCost53h1
import Mathlib.Tactic

namespace Erdos470





open Finset

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_9 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({13, 17} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (3 * 7 * 11 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((3 * 7 * 11 : ℕ)).primeFactors = ({3, 7, 11} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 3 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 7 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 3, 7, 11, 21, 33, 77, 231} ⊆ ((3 * 7 * 11 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (3 * 7 * 11 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((3 * 7 * 11 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((3 * 7 * 11 : ℕ)).factorization 3 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 3 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 3 := (w20_betaA_min3 hβ)
        omega
      · have h1 : ((3 * 7 * 11 : ℕ)).factorization 7 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 7 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 7 := (w20_betaA_min7 hβ)
        omega
      · have h1 : ((3 * 7 * 11 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((3 * 7 * 11 : ℕ)).factorization 13 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((3 * 7 * 11 : ℕ)).factorization 17 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((3 * 7 * 11 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 3 by norm_num), Nat.Prime.factorization (show Nat.Prime 7 by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (3 * 7 * 11 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((3 * 7 * 11 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
    rw [hR0pf] at h1
    have h2 : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpD, hDne⟩
    rw [hS] at h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h <;> norm_num at h
  have hIlt2 : I D < 2 := w20_I_lt_two_of_sigma2 hσ2 hD0
  have hgapQ : (Psi (M * q) (D + 1) : ℚ) = (Psi M (D + 1) : ℚ) + (q : ℚ) * (Psi M (D / q + 1) : ℚ) :=
    w20_Psi_mul_prime hq hqnM hMne
  have hf13 : 1 ≤ D.factorization 13 := by
    have hmem : 13 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd13 : 13 ∣ D := by
    have h1 : (13 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf13
    simpa using h1
  have hf17 : 1 ≤ D.factorization 17 := by
    have hmem : 17 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd17 : 17 ∣ D := by
    have h1 : (17 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf17
    simpa using h1
  have hfL17 : 2 ≤ D.factorization 17 := by
    have hSxy : D.primeFactors = {13, 17} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 13 = 17 ^ D.factorization 17 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 13 (by norm_num) hdvd13
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 17 ≤ 1 := by omega
    have hpow : 17 ^ D.factorization 17 ≤ 17 ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfL13 : 3 ≤ D.factorization 13 := by
    have hSxy : D.primeFactors = {17, 13} := by rw [hS, Finset.pair_comm]
    have hcof : w8Cofactor D 17 = 13 ^ D.factorization 13 :=
      w20_cofactor_pair hDne hSxy (by norm_num) (by norm_num)
    have hle := hres 17 (by norm_num) hdvd17
    rw [hcof] at hle
    by_contra hc
    have hc1 : D.factorization 13 ≤ 2 := by omega
    have hpow : 13 ^ D.factorization 13 ≤ 13 ^ 2 := pow_le_pow_right₀ (by norm_num) hc1
    norm_num at hle hpow
    omega
  have hfam2 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 7 * 11 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((3 * 7 * 11 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((3 * 7 * 11 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (3 * 7 * 11 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) *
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
  have ht0 : (((42980 : ℚ) / 37349) : ℚ) ≤ I D := by
    have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 13 then 3 else (if p = 17 then 2 else 1)))) (by
      intro p hp
      rw [hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · show (3 : ℕ) ≤ D.factorization 13
        exact hfL13
      · show (2 : ℕ) ≤ D.factorization 17
        exact hfL17)
    rw [hS] at hprod
    have heval : (∏ p ∈ ({13, 17} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 13 then 3 else (if p = 17 then 2 else 1)))) p + 1), (1 / (p : ℚ)) ^ k) =
        ((42980 : ℚ) / 37349) := by
      norm_num [Finset.prod_insert, Finset.sum_range_succ]
    exact le_trans (le_of_eq heval.symm) hprod
  simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (5 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (5 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 7) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (5 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 21) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (5 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (5 * 77) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 77) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 5 * 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (5 * 231) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (5 * 231) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (5 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0109
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (19 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (19 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 7) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (19 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (19 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (19 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (19 * 77) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (19 * 77) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (19 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0110
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (23 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (23 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 7) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (23 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (23 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (23 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (23 * 77) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (23 * 77) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (23 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0111
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33, 77} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (29 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (29 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (29 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 7) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (29 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 29 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (29 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (29 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (29 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0112
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (31 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (31 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (31 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 7) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (31 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (31 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (31 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (31 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (31 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0113
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (37 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (37 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (37 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (37 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (37 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (37 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (37 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (37 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (37 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (37 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (37 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0114
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (41 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (41 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (41 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (41 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (41 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (41 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (41 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (41 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (41 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (41 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (41 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0115
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (43 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (43 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (43 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (43 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (43 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (43 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (43 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (43 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (43 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (43 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (43 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0116
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (47 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (47 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (47 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (47 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (47 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (47 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (47 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (47 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (47 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (47 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (47 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0117
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (53 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (53 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (53 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (53 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (53 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (53 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (53 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (53 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 53 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (53 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (53 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (53 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0118
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (59 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (59 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (59 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (59 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (59 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (59 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (59 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (59 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 59 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (59 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (59 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (59 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0119
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]
  · have hBle1 : ∀ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 3) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 3 (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa 7 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 7 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 11 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 21 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 21 (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa 33 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 33 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 77) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 77 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 77 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 231) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa 231 (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa 231 (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hBle2 : ∀ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)) := by
      intro s hs
      fin_cases hs
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (61 * 1) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (61 * 3) (∅ : Finset ℕ) 13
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
        · show e.factorization 13 ≤ w20Kappa (61 * 7) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (61 * 7) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (61 * 11) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (61 * 11) (∅ : Finset ℕ) 17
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
        · show e.factorization 13 ≤ w20Kappa (61 * 21) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (61 * 21) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      · have hG3 := w20_sum_inv_le (D := D) (c := 61 * 33) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
        intro p hpS e heD hec
        rw [hS] at hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
        rcases hpS with rfl | rfl
        · show e.factorization 13 ≤ w20Kappa (61 * 33) (∅ : Finset ℕ) 13
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
        · show e.factorization 17 ≤ w20Kappa (61 * 33) (∅ : Finset ℕ) 17
          unfold w20Kappa
          rw [if_neg (by decide)]
          exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
        rw [hS] at hG3
        exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
    have hA1 : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle1 s hs
      have h2 := hpart s
      linarith [h1, h2, ht0]
    have hA2 : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)))) ≤
        ∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
      have h1 := hBle2 s hs
      have h2 := hpart (61 * s)
      linarith [h1, h2, ht0]
    have hD1 : (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hsub : (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
      linarith [hmul, hfam2]
    have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
      have hsub : (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
          ∑ s ∈ ((3 * 7 * 11 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
          (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
      linarith [hmul2, hfam1]
    have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
      have hcert := w20cert_Anq_0120
      have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
      have hring : (D : ℚ) * ((∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) =
          (D : ℚ) * (∑ s ∈ ({3, 7, 11, 21, 33, 77, 231} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1, 3, 7, 11, 21, 33} : Finset ℕ), (s : ℚ) * (((42980 : ℚ) / 37349) - w20Fprod ({13, 17} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) := by
        try simp only [Finset.sum_empty]
        ring
      rw [hring] at hmul
      linarith [hmul, hD1, hD2, hgapQ]
    have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
      unfold I
      push_cast
      ring
    have htR : ((42980 : ℝ) / 37349) ≤ (sigma D : ℝ) / (D : ℝ) := by
      have h1 : ((((42980 : ℚ) / 37349) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
      push_cast at h1
      rwa [hID] at h1
    have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
    have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
    have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
        (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349))) := by
      have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
          (41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [htR]
      have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
          (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
        field_simp <;> try ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 hDposR.le
    have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((42980 : ℝ) / 37349)) + 1 / 1000) ≤
        (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
      have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((42980 : ℚ) / 37349) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
          (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
      push_cast at h2
      exact h2
    linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_10 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 7, 11} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (13 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((13 * 17 : ℕ)).primeFactors = ({13, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 13 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 13, 17, 221} ⊆ ((13 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (13 * 17 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((13 * 17 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((13 * 17 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((13 * 17 : ℕ)).factorization 7 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((13 * 17 : ℕ)).factorization 11 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((13 * 17 : ℕ)).factorization 13 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 13 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 13 := (w20_betaA_min13 hβ)
        omega
      · have h1 : ((13 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((13 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 13 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (13 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((13 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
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
  have hf7 : 1 ≤ D.factorization 7 := by
    have hmem : 7 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd7 : 7 ∣ D := by
    have h1 : (7 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf7
    simpa using h1
  have hf11 : 1 ≤ D.factorization 11 := by
    have hmem : 11 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd11 : 11 ∣ D := by
    have h1 : (11 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf11
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (13 * 17 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((13 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((13 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (13 * 17 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) *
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
    have ht0 : (((128 : ℚ) / 77) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 7
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 7, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 7 then 1 else (if p = 11 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((128 : ℚ) / 77) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (5 * s) := by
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
          · show e.factorization 7 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (5 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0121
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (5 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (19 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (19 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa (19 * 1) ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (19 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (19 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (19 * s)))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0123
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (19 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (19 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (19 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (23 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (23 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa (23 * 1) ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (23 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (23 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (23 * s)))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0125
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (23 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (23 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (23 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (29 * s) := by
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
          · show e.factorization 7 ≤ w20Kappa (29 * 1) ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (29 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (29 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0127
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (29 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (29 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (31 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 31 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (31 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa (31 * 1) ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (31 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (31 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (31 * s)))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0129
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (31 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (31 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (31 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (37 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 37 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (37 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa (37 * 1) ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (37 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (37 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (37 * s)))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0131
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (37 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (37 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (37 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (41 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 41 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (41 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa (41 * 1) ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (41 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (41 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (41 * s)))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0133
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (41 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (41 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (41 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (43 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 43 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (43 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa (43 * 1) ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (43 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (43 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (43 * s)))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0135
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (43 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (43 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (43 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (47 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 47 * 1) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (47 * 1) ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa (47 * 1) ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (47 * 1) ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (47 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (47 * s)))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0137
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (47 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (47 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (47 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (53 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (53 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (53 * s)))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0139
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (53 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (59 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (59 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (59 * s)))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0141
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (59 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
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
          · show e.factorization 7 ≤ w20Kappa 17 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 ({3} : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (61 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (61 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (61 * s)))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0143
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) s)) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((128 : ℚ) / 77) - w20Bval ({3, 7, 11} : Finset ℕ) ({3} : Finset ℕ) (61 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((128 : ℝ) / 77) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((128 : ℚ) / 77) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((128 : ℝ) / 77)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((128 : ℚ) / 77) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((416 : ℚ) / 231) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 7
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 11
          exact hf11)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 7, 11} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 7 then 1 else (if p = 11 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((416 : ℚ) / 231) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (5 * s) := by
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
          · show e.factorization 7 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (5 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0122
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (5 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (19 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 19 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (19 * 1) (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (19 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (19 * s)))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0124
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (19 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (19 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (19 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (23 * s) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 23 * 1) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa (23 * 1) (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (23 * s))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (23 * s)))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0126
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (23 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (23 * s)))) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (23 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (29 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (29 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0128
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (29 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (31 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (31 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (31 * s)))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0130
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (31 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (31 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (37 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (37 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (37 * s)))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0132
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (37 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (37 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (41 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (41 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (41 * s)))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0134
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (41 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (41 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (43 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (43 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (43 * s)))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0136
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (43 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (43 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (47 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (47 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (47 * s)))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0138
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (47 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (47 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (53 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (53 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (53 * s)))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0140
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (53 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (59 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (59 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (59 * s)))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0142
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (59 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({13, 17} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 13) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 13 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 13 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 13 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
        · have hG3 := w20_sum_inv_le (D := D) (c := 17) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 17 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 17 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 11 ≤ w20Kappa 17 (∅ : Finset ℕ) 11
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact hG3
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (61 * s) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤
          ∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (61 * s))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (61 * s)))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((13 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0144
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({13, 17} : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) s)) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((416 : ℚ) / 231) - w20Bval ({3, 7, 11} : Finset ℕ) (∅ : Finset ℕ) (61 * s)))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((416 : ℝ) / 231) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((416 : ℚ) / 231) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((416 : ℝ) / 231)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((416 : ℚ) / 231) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

set_option maxHeartbeats 6400000 in
theorem w19gapA_nq_11 {M q D : ℕ} (hq : q.Prime) (hqnM : ¬ q ∣ M) (hqodd : Odd q) (hM0 : 0 < M) (hModd : Odd M) (hpmax : w606PmaxLE23 M)
    (hβ : w8BetaA M) (hDdvdMq : D ∣ M * q) (hDlt : D < M * q) (hgt : 276 < D)
    (hres : w8ResidualCase D) (hσ2 : sigma D + 2 ≤ 2 * D) (hqmem : q ∈ w12QsA)
    (hqD : ¬ q ∣ D) (hS : D.primeFactors = ({3, 7, 13} : Finset ℕ)) :
    (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) + (D : ℝ) / 1000 ≤
      (Psi (M * q) (D + 1) : ℝ) - (sigma D : ℝ) := by
  have hMne : M ≠ 0 := by omega
  have hD0 : 0 < D := by omega
  have hDne : D ≠ 0 := by omega
  have hDM : D ∣ M := by
    have hcop : Nat.Coprime D q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqD).symm
    exact hcop.dvd_of_dvd_mul_right hDdvdMq
  have hR0val : (11 * 17 : ℕ) ≠ 0 := by norm_num
  have hR0pf : ((11 * 17 : ℕ)).primeFactors = ({11, 17} : Finset ℕ) := by rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (show Nat.Prime 11 by norm_num), Nat.Prime.primeFactors (show Nat.Prime 17 by norm_num)]; ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] <;> try tauto
  have hDivList : {1, 11, 17, 187} ⊆ ((11 * 17 : ℕ)).divisors := by
    intro s hs
    fin_cases hs <;> norm_num [Nat.mem_divisors]
  have hR0dvd : (11 * 17 : ℕ) ∣ M / D := by
    rw [← Nat.factorization_le_iff_dvd hR0val (Nat.div_pos (Nat.le_of_dvd hM0 hDM) hD0).ne', Finsupp.le_iff]
    intro p _
    rw [Nat.factorization_div hDM]
    show ((11 * 17 : ℕ)).factorization p ≤ M.factorization p - D.factorization p
    by_cases hpPV : p ∈ ({3, 7, 11, 13, 17} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpPV
      rcases hpPV with rfl | rfl | rfl | rfl | rfl
      · have h1 : ((11 * 17 : ℕ)).factorization 3 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 17 : ℕ)).factorization 7 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 17 : ℕ)).factorization 11 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 11 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 11 := (w20_betaA_min11 hβ)
        omega
      · have h1 : ((11 * 17 : ℕ)).factorization 13 = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        rw [h1]
        exact Nat.zero_le _
      · have h1 : ((11 * 17 : ℕ)).factorization 17 = 1 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply]
        have h2 : D.factorization 17 = 0 :=
          w20_exp_eq_zero_of_not_mem (by rw [hS]; decide)
        have h3 : 1 ≤ M.factorization 17 := (w20_betaA_min17 hβ)
        omega
    · have hp3 : p ≠ 3 := by intro h; subst h; exact hpPV (by decide)
      have hp7 : p ≠ 7 := by intro h; subst h; exact hpPV (by decide)
      have hp11 : p ≠ 11 := by intro h; subst h; exact hpPV (by decide)
      have hp13 : p ≠ 13 := by intro h; subst h; exact hpPV (by decide)
      have hp17 : p ≠ 17 := by intro h; subst h; exact hpPV (by decide)
      have h1 : ((11 * 17 : ℕ)).factorization p = 0 := by rw [Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization (show Nat.Prime 11 by norm_num), Nat.Prime.factorization (show Nat.Prime 17 by norm_num)]; simp [Finsupp.add_apply, Finsupp.single_apply, hp3, hp7, hp11, hp13, hp17]
      rw [h1]
      exact Nat.zero_le _
  have hdisj : ∀ p : ℕ, p.Prime → p ∣ (11 * 17 : ℕ) → ¬ p ∣ D := by
    intro p hp hpR hpD
    have h1 : p ∈ ((11 * 17 : ℕ)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpR, hR0val⟩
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
  have hf7 : 1 ≤ D.factorization 7 := by
    have hmem : 7 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd7 : 7 ∣ D := by
    have h1 : (7 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf7
    simpa using h1
  have hf13 : 1 ≤ D.factorization 13 := by
    have hmem : 13 ∈ D.primeFactors := by rw [hS]; decide
    exact (Nat.mem_primeFactors.mp hmem).1.factorization_pos_of_dvd hDne (Nat.mem_primeFactors.mp hmem).2.1
  have hdvd13 : 13 ∣ D := by
    have h1 : (13 : ℕ) ^ 1 ∣ D := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hDne).mpr hf13
    simpa using h1
  have hfam2 : (D : ℚ) * (∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 * 17 : ℕ)) (X := D) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [w20_pairing_eq hD0]
      ring
    rw [h2] at h
    have hmem1 : (1 : ℕ) ∈ ((11 * 17 : ℕ)).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hR0val⟩
    have hsplit := Finset.add_sum_erase ((11 * 17 : ℕ)).divisors
      (fun s => (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) hmem1
    have hf1 : (∑ e ∈ D.divisors.filter (fun e => (1 : ℕ) ≤ e), (1 : ℚ) / (e : ℚ)) = I D := by
      have hfil : D.divisors.filter (fun e => (1 : ℕ) ≤ e) = D.divisors :=
        Finset.filter_true_of_mem (fun e he => Nat.pos_of_mem_divisors he)
      rw [hfil]
      exact w20_sum_inv_eq_I hD0
    rw [hf1] at hsplit
    simp only [Nat.cast_one, one_mul] at hsplit
    have hσ : (sigma D : ℚ) = (D : ℚ) * I D := w20_sigma_eq hD0
    have h4 : (D : ℚ) * (∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) =
        (D : ℚ) * (∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) *
          (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) - (D : ℚ) * I D := by
      rw [← hsplit]
      ring
    linarith [h, h4, hσ]
  have hfam1 : (D : ℚ) * (∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) *
        (∑ e ∈ D.divisors.filter (fun e => q * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
      (Psi M (D / q + 1) : ℚ) := by
    have h := w20_Psi_ge_family (N := M) (D := D) (R0 := (11 * 17 : ℕ)) (X := D / q) hMne hDne hDM hR0dvd (by norm_num) hdisj
    have h2 : (∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) *
          ∑ u ∈ D.divisors.filter (fun u => s * u ≤ D / q), (u : ℚ)) =
        (D : ℚ) * ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) *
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
    have ht0 : (((64 : ℚ) / 39) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (1 : ℕ) ≤ D.factorization 3
          exact hf3
        · show (1 : ℕ) ≤ D.factorization 7
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 13
          exact hf13)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 1 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((64 : ℚ) / 39) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)) := by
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
          · show e.factorization 7 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa (5 * 1) ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0145
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (5 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0147
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (19 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (19 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0149
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (23 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (23 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0151
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (29 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0153
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (31 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (31 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0155
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (37 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (37 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0157
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (41 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (41 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0159
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (43 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (43 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0161
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (47 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (47 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0163
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (53 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0165
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (59 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := ({3} : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 ({3} : Finset ℕ) 3
            unfold w20Kappa
            rw [if_pos (by decide)]
            apply le_min
            · have hle3 : e.factorization 3 ≤ D.factorization 3 :=
                (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0).ne' hDne).mpr (Nat.mem_divisors.mp heD).1 3
              rw [hb3eqD] at hle3
              exact hle3
            · exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 ({3} : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 ({3} : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0167
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s ({3} : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((64 : ℚ) / 39) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (61 * s) ({3} : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((64 : ℝ) / 39) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((64 : ℚ) / 39) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((64 : ℝ) / 39)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((64 : ℚ) / 39) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
  · have hfL3 : 2 ≤ D.factorization 3 := by omega
    have ht0 : (((16 : ℚ) / 9) : ℚ) ≤ I D := by
      have hprod := w20_prod_f_le_I hDne (L := (fun p => (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) (by
        intro p hp
        rw [hS] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · show (2 : ℕ) ≤ D.factorization 3
          exact hfL3
        · show (1 : ℕ) ≤ D.factorization 7
          exact hf7
        · show (1 : ℕ) ≤ D.factorization 13
          exact hf13)
      rw [hS] at hprod
      have heval : (∏ p ∈ ({3, 7, 13} : Finset ℕ), ∑ k ∈ Finset.range (((fun p => (if p = 3 then 2 else (if p = 7 then 1 else (if p = 13 then 1 else 1))))) p + 1), (1 / (p : ℚ)) ^ k) =
          ((16 : ℚ) / 9) := by
        norm_num [Finset.prod_insert, Finset.sum_range_succ]
      exact le_trans (le_of_eq heval.symm) hprod
    simp only [w12QsA, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ ({1} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 5 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)) := by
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
          · show e.factorization 7 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa (5 * 1) (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (5 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) ≤ (5 : ℚ) * (Psi M (D / 5 + 1) : ℚ) := by
        have hsub : (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 5 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (5 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0146
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (5 : ℚ) * ((D : ℚ) * (∑ s ∈ ({1} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (5 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 5) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 5) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 19 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (19 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) ≤ (19 : ℚ) * (Psi M (D / 19 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 19 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (19 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0148
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (19 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (19 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 19) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 19) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 23 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (23 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) ≤ (23 : ℚ) * (Psi M (D / 23 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 23 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (23 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0150
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (23 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (23 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 23) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 23) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 29 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (29 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) ≤ (29 : ℚ) * (Psi M (D / 29 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 29 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (29 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0152
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (29 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (29 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 29) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 29) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 31 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (31 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) ≤ (31 : ℚ) * (Psi M (D / 31 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 31 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (31 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0154
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (31 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (31 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 31) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 31) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 37 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (37 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) ≤ (37 : ℚ) * (Psi M (D / 37 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 37 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (37 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0156
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (37 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (37 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 37) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 37) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 41 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (41 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) ≤ (41 : ℚ) * (Psi M (D / 41 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 41 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (41 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0158
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (41 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (41 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 41) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 41) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 43 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (43 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) ≤ (43 : ℚ) * (Psi M (D / 43 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 43 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (43 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0160
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (43 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (43 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 43) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 43) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 47 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (47 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) ≤ (47 : ℚ) * (Psi M (D / 47 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 47 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (47 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0162
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (47 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (47 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 47) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 47) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 53 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (53 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) ≤ (53 : ℚ) * (Psi M (D / 53 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 53 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (53 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0164
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (53 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (53 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 53) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 53) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 59 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (59 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) ≤ (59 : ℚ) * (Psi M (D / 59 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 59 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (59 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0166
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (59 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (59 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 59) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 59) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]
    · have hBle1 : ∀ s ∈ ({11} : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
        · have hG3 := w20_sum_inv_le (D := D) (c := 11) (C := (∅ : Finset ℕ)) hDne (by norm_num) (by
          intro p hpS e heD hec
          rw [hS] at hpS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl
          · show e.factorization 3 ≤ w20Kappa 11 (∅ : Finset ℕ) 3
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 7 ≤ w20Kappa 11 (∅ : Finset ℕ) 7
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec
          · show e.factorization 13 ≤ w20Kappa 11 (∅ : Finset ℕ) 13
            unfold w20Kappa
            rw [if_neg (by decide)]
            exact w20_exp_le_log (by norm_num) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp heD).1 hD0) hec)
          rw [hS] at hG3
          exact le_trans hG3 (sub_le_self _ w20Cross2_nonneg)
      have hBle2 : ∀ s ∈ (∅ : Finset ℕ), (∑ e ∈ D.divisors.filter (fun e => e < 61 * s), (1 : ℚ) / (e : ℚ)) ≤ w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)) := by
        intro s hs
        fin_cases hs
      
      have hA1 : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤
          ∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle1 s hs
        have h2 := hpart s
        linarith [h1, h2, ht0]
      have hA2 : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ)))) ≤
          ∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
        have h1 := hBle2 s hs
        have h2 := hpart (61 * s)
        linarith [h1, h2, ht0]
      have hD1 : (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) ≤ (Psi M (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hsub : (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors.erase 1, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) (Finset.erase_subset_erase 1 hDivList))
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA1 hsub) (Nat.cast_nonneg D)
        linarith [hmul, hfam2]
      have hD2 : (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) ≤ (61 : ℚ) * (Psi M (D / 61 + 1) : ℚ) := by
        have hsub : (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ))) ≤
            ∑ s ∈ ((11 * 17 : ℕ)).divisors, (s : ℚ) * (∑ e ∈ D.divisors.filter (fun e => 61 * s ≤ e), (1 : ℚ) / (e : ℚ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_trans (by decide) hDivList)
            (fun s _ _ => by apply mul_nonneg (Nat.cast_nonneg _); apply Finset.sum_nonneg; intro e _; positivity)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hA2 hsub) (Nat.cast_nonneg D)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (61 : ℕ))
        linarith [hmul2, hfam1]
      have hgapQ2 : (D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) := by
        have hcert := w20cert_Anq_0168
        have hmul := mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg D)
        have hring : (D : ℚ) * ((∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * (0 : ℚ)) =
            (D : ℚ) * (∑ s ∈ ({11} : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa s (∅ : Finset ℕ)))) + (61 : ℚ) * ((D : ℚ) * (∑ s ∈ (∅ : Finset ℕ), (s : ℚ) * (((16 : ℚ) / 9) - w20Fprod ({3, 7, 13} : Finset ℕ) (w20Kappa (61 * s) (∅ : Finset ℕ))))) := by
          try simp only [Finset.sum_empty]
          ring
        rw [hring] at hmul
        linarith [hmul, hD1, hD2, hgapQ]
      have hID : ((I D : ℚ) : ℝ) = (sigma D : ℝ) / (D : ℝ) := by
        unfold I
        push_cast
        ring
      have htR : ((16 : ℝ) / 9) ≤ (sigma D : ℝ) / (D : ℝ) := by
        have h1 : ((((16 : ℚ) / 9) : ℚ) : ℝ) ≤ ((I D : ℚ) : ℝ) := Rat.cast_le.mpr ht0
        push_cast at h1
        rwa [hID] at h1
      have hsqrt : (D : ℝ) / 1000 ≤ (D : ℝ) / 1000 := le_rfl
      have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      have hmain : (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) ≤
          (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9))) := by
        have h1 : (41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ)) ≤
            (41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith [htR]
        have h2 : (D : ℝ) * ((41 / 20 : ℝ) * (2 - (sigma D : ℝ) / (D : ℝ))) =
            (41 / 20 : ℝ) * (2 * (D : ℝ) - (sigma D : ℝ)) := by
          field_simp <;> try ring
        rw [← h2]
        exact mul_le_mul_of_nonneg_left h1 hDposR.le
      have hgapR : (D : ℝ) * ((41 / 20 : ℝ) * (2 - ((16 : ℝ) / 9)) + 1 / 1000) ≤
          (Psi (M * 61) (D + 1) : ℝ) - (sigma D : ℝ) := by
        have h2 : (((D : ℚ) * ((41 / 20 : ℚ) * (2 - (((16 : ℚ) / 9) : ℚ)) + 1 / 1000) : ℚ) : ℝ) ≤
            (((Psi (M * 61) (D + 1) : ℚ) - (sigma D : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hgapQ2
        push_cast at h2
        exact h2
      linarith [hmain, hsqrt, hgapR]

end Erdos470
